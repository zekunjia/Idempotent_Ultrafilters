module

public import Idempotent_Ultrafilters.JumpDefine

/-!
# Compiling finite-rank arithmetic truth to the finite jumps

For each rank bound, a program emits a finite trace of signed questions
to the preceding jump. The certificate is a witness for a quantifier,
or an evaluation bound for the ordinary program in a substitution.
The compiler works uniformly in the rank by primitive recursion.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Internal.Jump

open Encodable Denumerable Nat.Partrec
open Truth (Rel Primitive)

namespace Compiler

def reject : Trace := [(0,0),(0,1)]

theorem never (B : Rel) : ¬ Matches B reject := by
  simp [reject,matches_cons,matches_nil]

def base (pc n : ℕ) : Trace :=
  if pc.unpair.1 = 0 then if n = 0 then [] else reject else [(n,1)]

theorem base_pr : Primrec (fun z : ℕ => encode (base z.unpair.1.unpair.1 z.unpair.1.unpair.2)) :=
  let a := Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)
  let tag := Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp a))
  let n := Primrec.snd.comp a
  Primrec.encode.comp (Primrec.ite (Primrec.eq.comp tag (Primrec.const 0))
    (Primrec.ite (Primrec.eq.comp n (Primrec.const 0)) (Primrec.const ([] : Trace))
      (Primrec.const reject))
    (Primrec.list_cons.comp (n.pair (Primrec.const 1)) (Primrec.const [])))

def lookup (e : Code) (pc n : ℕ) := index e (Nat.pair pc n)

theorem lookup_pr {e : ℕ → Code} {p n : ℕ → ℕ} (he : Primrec e)
    (hp : Primrec p) (hn : Primrec n) : Primrec (fun z => lookup (e z) (p z) (n z)) :=
  index_primrec.comp he (Primrec₂.natPair.comp hp hn)

def subquery (e : Code) (pc : ℕ) (y : Option ℕ) : Trace :=
  if y = Option.none then reject else [(lookup e pc (y.getD 0),1)]

def emit (e : Code) (pc n w : ℕ) : Trace :=
  let tag := pc.unpair.1
  let u := pc.unpair.2
  if tag = 0 then if n = 0 then [] else reject
  else if tag = 1 then [(lookup e pc n,1)]
  else if tag = 2 then [(lookup e u n,0)]
  else if tag = 3 then [(lookup e u.unpair.1 n,1),(lookup e u.unpair.2 n,1)]
  else if tag = 4 then [(lookup e u (Nat.pair n w),1)]
  else subquery e u.unpair.2 (Code.evaln w (ofNat Code u.unpair.1) n)

theorem push_pr {q : ℕ → ℕ} {l : ℕ → Trace} (hq : Primrec q) (b : ℕ) (hl : Primrec l) :
    Primrec (fun z => (q z,b) :: l z) :=
  Primrec.list_cons.comp (hq.pair (Primrec.const b)) hl

theorem emit_pr : Primrec (fun z : ℕ => encode (emit (ofNat Code z.unpair.1)
    z.unpair.2.unpair.1.unpair.1 z.unpair.2.unpair.1.unpair.2 z.unpair.2.unpair.2)) := by
  let e := (Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.unpair)
  let aw := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
  let w := Primrec.snd.comp aw
  let a := Primrec.unpair.comp (Primrec.fst.comp aw)
  let n := Primrec.snd.comp a
  let pc := Primrec.fst.comp a
  let tag := Primrec.fst.comp (Primrec.unpair.comp pc)
  let u := Primrec.snd.comp (Primrec.unpair.comp pc)
  let v := Primrec.fst.comp (Primrec.unpair.comp u)
  let t := Primrec.snd.comp (Primrec.unpair.comp u)
  let y := Code.primrec_evaln.comp ((w.pair ((Primrec.ofNat Code).comp v)).pair n)
  let emp := Primrec.const (α := ℕ) ([] : Trace)
  apply Primrec.encode.comp
  exact Primrec.ite (Primrec.eq.comp tag (Primrec.const 0))
    (Primrec.ite (Primrec.eq.comp n (Primrec.const 0)) emp (Primrec.const reject))
    (Primrec.ite (Primrec.eq.comp tag (Primrec.const 1)) (push_pr (lookup_pr e pc n) 1 emp)
    (Primrec.ite (Primrec.eq.comp tag (Primrec.const 2)) (push_pr (lookup_pr e u n) 0 emp)
    (Primrec.ite (Primrec.eq.comp tag (Primrec.const 3))
      (push_pr (lookup_pr e v n) 1 (push_pr (lookup_pr e t n) 1 emp))
    (Primrec.ite (Primrec.eq.comp tag (Primrec.const 4))
      (push_pr (lookup_pr e u (Primrec₂.natPair.comp n w)) 1 emp)
    (Primrec.ite (Primrec.eq.comp y (Primrec.const Option.none)) (Primrec.const reject)
      (push_pr (lookup_pr e t (Primrec.option_getD.comp y (Primrec.const 0))) 1 emp))))))

noncomputable def worker : ℕ → Code :=
  Nat.rec (program base_pr) (fun _ e => (program emit_pr).curry (encode e))

theorem worker_primrec : Primrec worker :=
  Primrec.nat_rec₁ (f := fun _ e => (program emit_pr).curry (encode e)) (program base_pr)
    (Code.primrec₂_curry.comp (Primrec.const (program emit_pr))
      (Primrec.encode.comp Primrec.snd)).to₂

theorem base_eval (pc n w : ℕ) :
    (worker 0).eval (Nat.pair (Nat.pair pc n) w) = Part.some (encode (base pc n)) := by
  simp only [worker,Nat.rec_zero,program_eval,Nat.unpair_pair]

theorem emit_eval (r pc n w : ℕ) :
    (worker (r+1)).eval (Nat.pair (Nat.pair pc n) w) =
      Part.some (encode (emit (worker r) pc n w)) := by
  change ((program emit_pr).curry (encode (worker r))).eval _ = _
  simp only [Code.eval_curry,program_eval,Nat.unpair_pair,ofNat_encode]

theorem subquery_iff (A : Rel) (e : Code) (pc n : ℕ) {f : ℕ → ℕ} (hf : Primrec f) :
    (∃ w, Matches A (subquery e pc (Code.evaln w (program hf) n))) ↔
      A (lookup e pc (f n)) := by
  constructor
  · rintro ⟨w,hw⟩
    cases he : Code.evaln w (program hf) n with
    | none => simp [he,subquery,never] at hw
    | some y =>
      have hy := Code.evaln_sound (show y ∈ Code.evaln w (program hf) n from he)
      rw [program_eval,Part.mem_some_iff] at hy
      subst y
      simpa [he,subquery,matches_cons,matches_nil] using hw
  · intro ha
    obtain ⟨w,hw⟩ := Code.evaln_complete.mp
      (show f n ∈ (program hf).eval n by rw [program_eval,Part.mem_some_iff])
    rw [Option.mem_def] at hw
    exact ⟨w,by simpa [hw,subquery,matches_cons,matches_nil] using ha⟩

variable {B : Rel} {J : ℕ → Rel}

/-- One fixed program for each rank bound suffices on every valid input
up to that rank, with the same program for all oracles. -/
theorem solve (h : OmegaJump B J) (r : ℕ) (p : Formula) (n : ℕ) (hr : p.rank ≤ r) :
    J (r+1) (lookup (worker r) p.code n) ↔ p.eval B n := by
  induction r generalizing p n with
  | zero =>
    refine (h.2 0 _).trans ((jump_generated (f := fun _ => base p.code n)
      (base_eval p.code n)).trans ?_)
    cases p with
    | zero => by_cases hn : n = 0 <;> simp [Formula.code,base,Formula.eval,hn,matches_nil,never]
    | read => simp [Formula.code,base,Formula.eval,matches_cons,matches_nil,h.1]
    | _ => simp [Formula.rank] at hr
  | succ r ih =>
    refine (h.2 (r+1) _).trans ((jump_generated (f := fun w => emit (worker r) p.code n w)
      (emit_eval r p.code n)).trans ?_)
    cases p with
    | zero => by_cases hn : n = 0 <;> simp [Formula.code,emit,Formula.eval,hn,matches_nil,never]
    | read =>
      simpa [Formula.code,emit,Formula.eval,matches_cons,matches_nil] using
        ih .read n (Nat.zero_le _)
    | neg p =>
      have hp : p.rank ≤ r := Nat.le_of_succ_le_succ hr
      simp [Formula.code,emit,Formula.eval,matches_cons,matches_nil,ih p n hp]
    | both p q =>
      simp only [Formula.rank] at hr
      have hp : p.rank ≤ r := by omega
      have hq : q.rank ≤ r := by omega
      simp [Formula.code,emit,Formula.eval,matches_cons,matches_nil,ih p n hp,ih q n hq]
    | ex p =>
      have hp : p.rank ≤ r := Nat.le_of_succ_le_succ hr
      simp [Formula.code,emit,Formula.eval,matches_cons,matches_nil,fun t => ih p t hp]
    | pre f hf p =>
      have hp : p.rank ≤ r := Nat.le_of_succ_le_succ hr
      simp [Formula.code,emit,Formula.eval,subquery_iff,ih p (f n) hp]

end Compiler

open Compiler

variable {D : Domain} {B : Rel}

theorem HasOmega.truth (h : HasOmega D B) (H : Primitive D) : HasTruth D B := by
  obtain ⟨J,cJ,hJ⟩ := h
  have g : Primrec (fun a : ℕ × ℕ × ℕ => (a.1+1, lookup (worker a.1) a.2.1 a.2.2)) :=
    (Primrec.succ.comp Primrec.fst).pair (index_primrec.comp (worker_primrec.comp Primrec.fst)
      (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
  exact ⟨_, H.map cJ g, sat_iff.mpr fun p n => solve hJ p.rank p n le_rfl⟩

/-- Pointwise equivalence: no coded choice of truth sets or of jumps is needed. -/
theorem hasTruth_iff_hasOmega (H : Primitive D) : HasTruth D B ↔ HasOmega D B :=
  ⟨fun h => h.omega H,fun h => h.truth H⟩

/-- Equivalence of closure properties for standard-number domains. -/
theorem truth_iff_omega (H : Primitive D) : TruthSets D ↔ OmegaJumps D :=
  ⟨fun h B hb => (h B hb).omega H,fun h B hb => (h B hb).truth H⟩

end Idempotent_Ultrafilters.Higher.Internal.Jump
