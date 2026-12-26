module

public import Idempotent_Ultrafilters.JumpCompile
public import Idempotent_Ultrafilters.JumpValues

/-!
# Elementary prefix truth and the simultaneous finite jumps

The fixed update below interprets a prefix string at a numerical assignment
by looking up the subformulas at the previous stage. The empty string
reserves a column for the parameter. The length of the original string is
a sufficient stage bound. Thus the reduction does not assume a recursive
syntax decoder, a pre-existing truth relation, or a choice of witnesses.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Internal.Jump

open Encodable Denumerable
open Truth (Rel Primitive Expr Program)

namespace Prefix

def addr (l : Program) (n : ℕ) : ℕ := Nat.pair (encode l) n
def tape (z : ℕ) : Program := ofNat Program z.unpair.1
def arg (z : ℕ) : ℕ := z.unpair.2
def tag (z : ℕ) := if (tape z).length = 0 then 9 else ((tape z).getI 0).1
def param (z : ℕ) := ((tape z).getI 0).2
def output (z : ℕ) := value (arg z) (param z)
def s (z : ℕ) := value (arg z) (param z).unpair.1
def t (z : ℕ) := value (arg z) (param z).unpair.2
def body (z : ℕ) := (tape z).tail
def second (z : ℕ) := (body z).drop (span (body z))

theorem addr_pr : Primrec₂ addr :=
  (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) Primrec.snd).to₂

theorem tape_pr : Primrec tape := (Primrec.ofNat Program).comp (Primrec.fst.comp Primrec.unpair)

theorem arg_pr : Primrec arg := Primrec.snd.comp Primrec.unpair

theorem tag_pr : Primrec tag :=
  Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp tape_pr) (Primrec.const 0))
    (Primrec.const 9) (Primrec.fst.comp (Primrec.list_getI.comp tape_pr (Primrec.const 0)))

theorem param_pr : Primrec param :=
  Primrec.snd.comp (Primrec.list_getI.comp tape_pr (Primrec.const 0))

theorem output_pr : Primrec output := value_pr.comp arg_pr param_pr

theorem s_pr : Primrec s :=
  value_pr.comp arg_pr (Primrec.fst.comp (Primrec.unpair.comp param_pr))

theorem t_pr : Primrec t :=
  value_pr.comp arg_pr (Primrec.snd.comp (Primrec.unpair.comp param_pr))

theorem body_pr : Primrec body := Primrec.list_tail.comp tape_pr

theorem second_pr : Primrec second := Primrec.list_drop.comp (span_pr.comp body_pr) body_pr

theorem tape_addr (l : Program) (n : ℕ) : tape (addr l n) = l := by
  simp [tape,addr]

theorem arg_addr (l : Program) (n : ℕ) : arg (addr l n) = n := by
  simp [arg,addr]

theorem tag_addr (l : Program) (n i a : ℕ) : tag (addr ((i,a) :: l) n) = i := by
  simp [tag,tape_addr]

theorem param_addr (l : Program) (n i a : ℕ) : param (addr ((i,a) :: l) n) = a := by
  rw [param,tape_addr]
  rfl

theorem body_addr (l : Program) (n i a : ℕ) : body (addr ((i,a) :: l) n) = l := by
  rw [body,tape_addr]
  rfl

def mux (k : ℕ) (p q : Formula) : Formula :=
  let a := Formula.test (fun n => tag n = k) (Primrec.eq.comp tag_pr (Primrec.const k))
  .both (.neg (.both a (.neg p))) (.neg (.both (.neg a) (.neg q)))

theorem mux_eval (k : ℕ) (p q : Formula) (Y : Rel) (z : ℕ) :
    (mux k p q).eval Y z ↔ if tag z = k then p.eval Y z else q.eval Y z := by
  by_cases h : tag z = k <;> simp [mux,Formula.eval,Formula.eval_test,h]

def probe : Formula :=
  .pre (fun z => addr [] (output z)) (addr_pr.comp (Primrec.const []) output_pr) .read

def flipped : Formula :=
  probe.iff' (Formula.test (fun z => (output z).unpair.1 = 0)
    (Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp output_pr)) (Primrec.const 0)))

def sub : Formula :=
  .pre (fun z => addr (body z) (arg z)) (addr_pr.comp body_pr arg_pr) .read

def next : Formula :=
  .pre (fun z => addr (second z) (arg z)) (addr_pr.comp second_pr arg_pr) .read

def quantified : Formula :=
  .ex (.pre (fun z => addr (body z.unpair.1) (Nat.pair (arg z.unpair.1) z.unpair.2))
    (addr_pr.comp (body_pr.comp (Primrec.fst.comp Primrec.unpair))
      (Primrec₂.natPair.comp (arg_pr.comp (Primrec.fst.comp Primrec.unpair))
        (Primrec.snd.comp Primrec.unpair))) .read)

def step : Formula :=
  mux 0 (Formula.test (fun z => s z = t z) (Primrec.eq.comp s_pr t_pr)) <|
  mux 1 (Formula.test (fun z => s z < t z) (Primrec.nat_lt.comp s_pr t_pr)) <|
  mux 2 probe <| mux 3 flipped <| mux 4 probe <| mux 5 (.neg sub) <|
  mux 6 (.both sub next) <| mux 7 quantified <|
  mux 8 (.pre (fun z => addr (body z) (output z)) (addr_pr.comp body_pr output_pr) .read) .read

variable {B : Rel} {Y : ℕ → Rel}

theorem empty (h₀ : ∀ z, Y 0 z ↔ B (arg z))
    (hs : ∀ r z, Y (r+1) z ↔ step.eval (Y r) z) (r n : ℕ) :
    Y r (addr [] n) ↔ B n := by
  induction r with
  | zero => rw [h₀,arg_addr]
  | succ r ih =>
    rw [hs]
    have h : tag (addr [] n) = 9 := by simp [tag,tape_addr]
    simpa [step,mux_eval,h,Formula.eval] using ih

/-- Trailing instructions are arbitrary. This is what permits the first
operand of a conjunction to be interpreted directly at the current tail. -/
theorem step_eval (h₀ : ∀ z, Y 0 z ↔ B (arg z))
    (hs : ∀ r z, Y (r+1) z ↔ step.eval (Y r) z)
    (p : Expr) (l : Program) (n r : ℕ) (hr : p.code.length ≤ r) :
    Y r (addr (p.code ++ l) n) ↔ p.eval B B n := by
  have hE := empty h₀ hs
  induction p generalizing n r l with
  | eq a b | lt a b =>
    cases r with
    | zero => simp [Expr.code] at hr
    | succ r =>
      rw [hs]
      simp [Expr.code,step,mux_eval,tag_addr,Formula.eval_test,s,t,arg_addr,param_addr,
        value_eq,Expr.eval]
  | probe a | prev a =>
    cases r with
    | zero => simp [Expr.code] at hr
    | succ r =>
      rw [hs]
      simp [Expr.code,step,mux_eval,tag_addr,probe,Formula.eval,hE,output,arg_addr,param_addr,
        value_eq,Expr.eval]
  | switched a =>
    cases r with
    | zero => simp [Expr.code] at hr
    | succ r =>
      rw [hs]
      by_cases h : (a.val n).unpair.1 = 0 <;>
        simp [Expr.code,step,mux_eval,tag_addr,flipped,Formula.eval_iff',Formula.eval_test,probe,
          Formula.eval,hE,output,arg_addr,param_addr,value_eq,Expr.eval,Truth.switch,h]
  | neg p ih =>
    cases r with
    | zero => simp [Expr.code] at hr
    | succ r =>
      simp only [Expr.code,List.length_cons,Nat.succ_le_succ_iff] at hr
      rw [hs]
      simp [Expr.code,step,mux_eval,tag_addr,sub,Formula.eval,arg_addr,body_addr,Expr.eval,
        ih l n r hr]
  | ex p ih =>
    cases r with
    | zero => simp [Expr.code] at hr
    | succ r =>
      simp only [Expr.code,List.length_cons,Nat.succ_le_succ_iff] at hr
      rw [hs]
      simp [Expr.code,step,mux_eval,tag_addr,quantified,Formula.eval,arg_addr,body_addr,Expr.eval,
        fun m => ih l m r hr]
  | atArg a p ih =>
    cases r with
    | zero => simp [Expr.code] at hr
    | succ r =>
      simp only [Expr.code,List.length_cons,Nat.succ_le_succ_iff] at hr
      rw [hs]
      simp [Expr.code,step,mux_eval,tag_addr,Formula.eval,output,arg_addr,param_addr,body_addr,
        value_eq,Expr.eval,ih l (a.val n) r hr]
  | conj p q ih jh =>
    cases r with
    | zero => simp [Expr.code] at hr
    | succ r =>
      simp only [Expr.code,List.length_cons,List.length_append,Nat.succ_le_succ_iff] at hr
      have h₁ := ih (q.code ++ l) n r (by omega)
      have h₂ := jh l n r (by omega)
      rw [hs]
      simp [Expr.code,step,mux_eval,tag_addr,Formula.eval,sub,next,second,arg_addr,body_addr,
        Expr.eval,span_eq,h₁,h₂]

end Prefix

open Prefix

variable {D : Domain}

theorem prefix_of_omega (H : Primitive D) (h : OmegaJumps D) : Truth.TruthSets D := by
  intro B hB
  obtain ⟨Y,cY,h₀,hs⟩ := ((h _ (H.map hB arg_pr)).truth H).iterate H step
  have g : Primrec (fun a : Program × ℕ => (a.1.length,addr a.1 a.2)) :=
    (Primrec.list_length.comp Primrec.fst).pair (addr_pr.comp Primrec.fst Primrec.snd)
  refine ⟨_, H.map cY g, Truth.sat_of_sound ?_⟩
  intro p n
  simpa only [List.append_nil] using step_eval h₀ hs p [] n p.code.length le_rfl

/-- For standard-number domains closed under primitive recursive tests
and reindexings, truth for the elementary prefix language is equivalent to
the existence of the simultaneous finite diagonal oracle jumps. -/
theorem prefix_truth_iff_omega (H : Primitive D) : Truth.TruthSets D ↔ OmegaJumps D :=
  ⟨omega_of_prefix H,prefix_of_omega H⟩

end Idempotent_Ultrafilters.Higher.Internal.Jump
