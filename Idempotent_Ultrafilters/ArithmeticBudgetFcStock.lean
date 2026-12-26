module

public import Idempotent_Ultrafilters.ArithmeticMinimalFc
public import Idempotent_Ultrafilters.FcProgramAxioms
public import Idempotent_Ultrafilters.ProgramCoreVocabulary

/-!
# A finite definitional basis for strict tails

All the closed equations below are instances of the numerical program
scheme. Only one connects a binary symbol to a program; the others
unfold the component programs for predecessor and truncated subtraction.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Minimal

open Term Search Programs
open PRCode (v1 v2 v3)

noncomputable section

variable {Γ : Ctx} {H : List (Form Γ)}

def base : PRCode 1 := .get 0
def dec : PRCode 3 := PRCode.pred.at1 (.get 1)

def lower (x : Term Γ N) := run PRCode.pred (v1 x)
def minus (x i : Term Γ N) := run (.prec base dec) (v2 i x)
def project (k : Fin 2) (x y : Term Γ N) := run (.get k) (v2 x y)
def middle (x y z : Term Γ N) := run (.get 1) (v3 x y z)
def lowerMid (x y z : Term Γ N) := run dec (v3 x y z)

def law1 (p : Term (N::Γ) N → Form (N::Γ)) :=
  Form.all N (p (.var .here))

def law2 (p : Term (N::N::Γ) N → Term (N::N::Γ) N → Form (N::N::Γ)) :=
  Form.all N (.all N (p (.var .here) (.var (.there .here))))

def law3 (p : Term (N::N::N::Γ) N → Term (N::N::N::Γ) N →
    Term (N::N::N::Γ) N → Form (N::N::N::Γ)) :=
  Form.all N (.all N (.all N (p (.var .here) (.var (.there .here))
    (.var (.there (.there .here))))))

def stock (Γ : Ctx) : List (Form Γ) :=
  [.eq (run .zero Fin.elim0) zero,
   .eq (lower zero) (run .zero Fin.elim0),
   law1 fun x => .eq (lower x.succ) (project 0 x (lower x)),
   law2 fun x y => .eq (project 0 x y) x,
   law2 fun x y => .eq (project 1 x y) y,
   law1 fun x => .eq (run base (v1 x)) x,
   law3 fun x y z => .eq (middle x y z) y,
   law3 fun x y z => .eq (lowerMid x y z) (lower (middle x y z)),
   law1 fun x => .eq (minus x zero) (run base (v1 x)),
   law2 fun i x => .eq (minus x i.succ) (lowerMid i (minus x i) x),
   law2 fun x i => .eq (run PRCode.sub (v2 x i)) (minus (project 0 x i) (project 1 x i)),
   law2 fun x i => .eq (diff x i) (run PRCode.sub (v2 x i))]

open PRCode.Vocabulary in
theorem stock_scheme {V : PRCode.Vocabulary} (a : V.Core) :
    ∀ p ∈ stock [], Scheme V p := by
  have e : V.twoCode Primrec.nat_sub = PRCode.sub := prescribed V.second
    (a.two (by simp [core2])) (funext fun x => funext (PRCode.std_minus x)) _
  simp only [stock,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff]
  refine ⟨⟨0,.zero 0,rfl⟩, ⟨0,.start .zero (.get 0),rfl⟩,
    ⟨1,.step .zero (.get 0),rfl⟩, ⟨2,.get 0,rfl⟩, ⟨2,.get 1,rfl⟩,
    ⟨1,.get 0,rfl⟩, ⟨3,.get 1,rfl⟩, ⟨3,.comp PRCode.pred (v1 (.get 1)),rfl⟩,
    ⟨1,.start base dec,rfl⟩, ⟨2,.step base dec,rfl⟩,
    ⟨2,.comp (.prec base dec) (v2 (.get 1) (.get 0)),rfl⟩,
    ⟨2,.binary Primrec.nat_sub,?_⟩,fun _ => trivial⟩
  change _ = law2 (fun x i => .eq (diff x i) (run (V.twoCode Primrec.nat_sub) (v2 x i)))
  rw [e]

def Available (H : List (Form Γ)) := stock Γ ⊆ H

theorem Available.wk (a : Available H) (t : Ty) : Available (up H t) := by
  have e : stock (t::Γ) = up (stock Γ) t := rfl
  unfold Available
  rw [e]
  exact List.map_subset _ a

theorem Available.add (a : Available H) {p : Form Γ} : Available (p::H) :=
  fun _ h => List.mem_cons_of_mem _ (a h)

private theorem Available.get (a : Available H) (i : Fin 12) :
    Trace H ((stock Γ).get i) :=
  .hyp (a (List.get_mem _ _))

namespace Available

variable (a : Available H)
include a

theorem lower_zero : Trace H (.eq (lower zero) zero) :=
  .trans (a.get 1) (a.get 0)

theorem lower_step (x : Term Γ N) : Trace H (.eq (lower x.succ) x) := by
  have d : Trace H (.eq (project 0 x ((lower x).wk.subst (plug x))) x) :=
    .spec x (.spec (lower x) (a.get 3))
  rw [Term.drop_wk] at d
  exact .trans (.spec x (a.get 2)) d

theorem minus_zero (x : Term Γ N) : Trace H (.eq (minus x zero) x) :=
  .trans (.spec x (a.get 8)) (.spec x (a.get 5))

theorem minus_step (x i : Term Γ N) : Trace H (.eq (minus x i.succ) (lower (minus x i))) := by
  have e : Trace H (.eq (minus (x.wk.subst (plug i)) i.succ)
      (lowerMid i (minus (x.wk.subst (plug i)) i) (x.wk.subst (plug i)))) :=
    .spec i (.spec x (a.get 9))
  rw [Term.drop_wk] at e
  let y := minus x i
  let z := (x.wk.wk.subst (lift (plug y))).subst (plug i)
  have f : Trace H (.eq (lowerMid i (y.wk.subst (plug i)) z)
      (lower (middle i (y.wk.subst (plug i)) z))) :=
    .spec i (.spec y (.spec x (a.get 7)))
  have g : Trace H (.eq (middle i (y.wk.subst (plug i)) z) (y.wk.subst (plug i))) :=
    .spec i (.spec y (.spec x (a.get 6)))
  dsimp only [z] at f g
  rw [Term.drop_wk,drop_middle,Term.drop_wk] at f g
  exact e.trans (f.trans (g.congr (lower (.var .here))))

theorem diff_eq (x i : Term Γ N) : Trace H (.eq (diff x i) (minus x i)) := by
  have e : Trace H (.eq (diff x (i.wk.subst (plug x)))
      (run PRCode.sub (v2 x (i.wk.subst (plug x))))) :=
    .spec x (.spec i (a.get 11))
  have f : Trace H (.eq (run PRCode.sub (v2 x (i.wk.subst (plug x))))
      (minus (project 0 x (i.wk.subst (plug x))) (project 1 x (i.wk.subst (plug x))))) :=
    .spec x (.spec i (a.get 10))
  have b : Trace H (.eq (project 0 x (i.wk.subst (plug x))) x) :=
    .spec x (.spec i (a.get 3))
  have c : Trace H (.eq (project 1 x (i.wk.subst (plug x))) (i.wk.subst (plug x))) :=
    .spec x (.spec i (a.get 4))
  rw [Term.drop_wk] at e f b c
  let y := project 1 x i
  have r : Trace H (.eq (minus (project 0 x i) (y.wk.subst (plug (project 0 x i))))
      (minus x (y.wk.subst (plug x)))) := b.congr (minus (.var .here) y.wk)
  have s : Trace H (.eq (minus (x.wk.subst (plug y)) y)
      (minus (x.wk.subst (plug i)) i)) := c.congr (minus x.wk (.var .here))
  rw [Term.drop_wk,Term.drop_wk] at r s
  exact e.trans (f.trans (r.trans s))

end Available

end

end Idempotent_Ultrafilters.Higher.Fc.Minimal
