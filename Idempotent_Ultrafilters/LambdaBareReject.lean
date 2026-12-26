module

public import Idempotent_Ultrafilters.LambdaBareCover

/-! # Complementation by deciding whether a positive extension exists -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

noncomputable section

variable {C : Chain .recursion}

variable [C.Selects]

namespace Chain

namespace OpenPlan

variable (a : OpenPlan C)

def rejects (i p : C.Num) := ∀ q, C.Grows p q → ¬ a.pos i q

theorem rejects_up (i : C.Num) : C.Upward (a.rejects i) :=
  fun _ _ h e q g => h q (e.trans g)

theorem rejects_test {i p : Args C Γ → C.Num} (hi : Poly C Γ i) (hp : Poly C Γ p) :
    Checkable C Γ fun v => a.rejects (i v) (p v) :=
  Checkable.all (P := fun v q => C.Grows (p v) q → ¬ a.pos (i v) q)
    ((hp.wk.grows Poly.last).imp (a.test hi.wk Poly.last).neg)

theorem decides (i : C.Num) : C.Dense fun p => a.pos i p ∨ a.rejects i p := by
  intro p
  by_cases e : ∃ q, C.Grows p q ∧ a.pos i q
  · obtain ⟨q,h,d⟩ := e
    exact ⟨q,h,Or.inl d⟩
  exact ⟨p,C.grows_refl p,Or.inr fun q g h => e ⟨q,g,h⟩⟩

def complement : OpenPlan C where
  pos := a.rejects
  req i j p := a.req i j p ∧ (a.pos i p ∨ a.rejects i p)
  test := a.rejects_test
  uniform i j p := (a.uniform i j p).and ((a.test i p).or (a.rejects_test i p))
  up := a.rejects_up
  large i j := ⟨fun _ _ d g =>
    ⟨(a.large i j).1 d.1 g,d.2.imp (fun e => a.up i e g) (fun e => a.rejects_up i e g)⟩,
    (a.large i j).2.inter (a.large i j).1 (a.decides i)⟩

theorem excludes {i p q : C.Num} {x : Elem C R} (h : C.Fits p x) (g : C.Fits q x)
    (n : a.rejects i p) (e : a.pos i q) : False := by
  rcases h.compare g with r|r
  · exact n q r e
  exact n p (C.grows_refl _) (a.up i e r)

end OpenPlan

namespace Covered

variable {P Q : C.Num → Elem C R → Prop}

theorem neg (h : C.Covered P) : C.Covered fun i x => ¬ P i x := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a.complement,fun i x b d => ?_⟩
  have old : C.Meets (a.req i) x := fun j => (d j).imp fun _ e => ⟨e.1,e.2.1⟩
  constructor
  · intro n
    obtain ⟨p,f,_,s|s⟩ := d C.zero
    · exact (n ((ha i x b old).mpr ⟨p,f,s⟩)).elim
    exact ⟨p,f,s⟩
  · rintro ⟨p,f,e⟩ u
    obtain ⟨q,g,r⟩ := (ha i x b old).mp u
    exact a.excludes f g e r

theorem imp (h : C.Covered P) (g : C.Covered Q) :
    C.Covered fun i x => P i x → Q i x :=
  (h.and g.neg).neg.congr fun _ _ _ => by tauto

theorem all {V : C.Num → Elem C R → C.Num → Prop}
    (h : C.Covered (fun i x => V (C.fst i) x (C.snd i))) :
    C.Covered fun i x => ∀ n, V i x n :=
  (ex (V := fun i x n => ¬ V i x n) h.neg).neg.congr fun _ _ _ => by simp

theorem trivial_plan (P : Prop) : C.Covered fun _ _ => P := by
  let a : C.OpenPlan := {
    pos := fun _ _ => P
    req := fun _ _ _ => True
    test := fun _ _ => Checkable.const _
    uniform := fun _ _ _ => Checkable.const _
    up := fun _ _ _ h _ => h
    large := fun _ _ => ⟨fun _ _ _ _ => trivial,fun p => ⟨p,C.grows_refl _,trivial⟩⟩ }
  exact ⟨a,fun _ _ h _ => ⟨fun e => ⟨_,h.fits C.zero,e⟩,fun ⟨_,_,e⟩ => e⟩⟩

end Covered
end Chain

end

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
