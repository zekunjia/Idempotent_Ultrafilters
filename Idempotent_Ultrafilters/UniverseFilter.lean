module

public import Idempotent_Ultrafilters.UniverseMixed

/-!
# A first-order test for free ultrafilters in transitive models

The test first excludes objects with non-real members. Quantification over
reals is then restricted to the model's own reals. An intersection or a
complement belongs to the proposed family exactly when a member of that
family has the required digits; this avoids quantifying over extra reals.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {k : ℕ} {M : Set V} {x : Env k → V}

namespace FilterTest

def members (a : V) : Mixed.Family := {X | real X ∈ a}

@[simp] theorem members_family (W : Mixed.Family) : members (family W) = W :=
  Set.ext fun _ => mem_family

theorem subset (h : TransitiveZF M) {a : V} (ha : a ∈ M) : members a ⊆ reals M :=
  fun _ he => h.transitive ha he

theorem code (h : TransitiveZF M) (hx : Term M x) :
    Definable M fun v => family (members (x v)) = x v := by
  have a := first M k
  apply ((a.mem hx.weaken).imp (a.mem (Term.param (reals_mem h)))).all.congr
  intro v hv
  simp only [Fin.cons_zero,drop_cons]
  constructor
  · intro e
    apply ZFSet.ext
    intro z
    rw [mem_family_iff]
    constructor
    · rintro ⟨X,hX,rfl⟩
      exact hX
    · intro hz
      obtain ⟨X,_,rfl⟩ := mem_family_iff.mp (e z (h.transitive (hx.closed v hv) hz) hz)
      exact ⟨X,hz,rfl⟩
  · intro e z hz he
    rw [← e] at he
    obtain ⟨X,_,rfl⟩ := mem_family_iff.mp he
    exact mem_family.mpr hz

theorem forallReal (h : TransitiveZF M) (P : Env k → Set ℕ → Prop)
    (hp : Definable M (fun v : Env (k+1) => P (drop v) (asReal (v 0)))) :
    Definable M fun v => ∀ X ∈ reals M, P v X :=
  (exReal h (fun v X => ¬P v X) hp.neg).neg.congr fun _ _ => by simp

theorem digit {f : Env k → ℕ} {A : Env k → Set ℕ}
    (hf : Number M f) (ha : RealTerm M A) :
    Definable M fun v => f v ∈ A v := (hf.mem ha).congr fun _ _ => mem_real

/-- Membership of a set presented by its defining number predicate. -/
theorem containsByRule (h : TransitiveZF M) (hx : Term M x)
    (P : Env k → ℕ → Prop)
    (hp : Definable M (fun v : Env (k+1) => P (drop v) (num (v 0)))) :
    Definable M fun v => {n | P v n} ∈ members (x v) := by
  have he : Definable M (fun v => ∃ X ∈ reals M, X ∈ members (x v) ∧
      ∀ n, n ∈ X ↔ P v n) := by
    apply exReal h
    have a := (first M k).toReal h
    apply (a.mem hx.weaken).and
    apply allNat h
    apply (digit ((first M (k+1)).num h) a.weaken).iff
    let u : Fin (k+1) → Fin (k+2) := Fin.cons 0 (fun i => i.succ.succ)
    apply (hp.reindex u).congr
    intro v _
    have e : drop (v ∘ u) = drop (drop v) := by funext i; simp [u,drop]
    rw [e]
    simp [u]
  apply he.congr
  intro v hv
  constructor
  · rintro ⟨X,_,ha,hp'⟩
    rwa [← (show X = {n | P v n} from Set.ext hp')]
  · intro ha
    exact ⟨_,subset h (hx.closed v hv) ha,ha,fun _ => Iff.rfl⟩

theorem univ (h : TransitiveZF M) (hx : Term M x) :
    Definable M fun v => Set.univ ∈ members (x v) := by
  have e : real Set.univ = ZFSet.omega := by
    apply ZFSet.ext
    intro z
    simp [mem_real_iff,mem_omega]
  exact ((Term.param h.infinity).mem hx).congr fun _ _ => by simp [members,e]

theorem proper (h : TransitiveZF M) (hx : Term M x) :
    Definable M fun v => ∅ ∉ members (x v) :=
  ((Term.param h.empty).mem hx).neg.congr fun _ _ => by simp [members]

theorem upward (h : TransitiveZF M) (hx : Term M x) :
    Definable M fun v => ∀ A ∈ reals M, ∀ B ∈ reals M,
      A ∈ members (x v) → A ⊆ B → B ∈ members (x v) := by
  apply forallReal h
  apply forallReal h
  have a := ((first M k).toReal h).weaken
  have b := (first M (k+1)).toReal h
  have d : Definable M fun v : Env (k+2) => ∀ n : ℕ, n ∈ asReal (drop v 0) →
      n ∈ asReal (v 0) := by
    apply allNat h
    have hn := (first M (k+2)).num h
    exact (digit hn a.weaken).imp (digit hn b.weaken)
  apply (a.mem hx.weaken.weaken).imp
  have ds : Definable M (fun v : Env (k+2) => asReal (drop v 0) ⊆ asReal (v 0)) :=
    d.congr fun _ _ => ⟨fun e _ t => e _ t,fun e _ t => e t⟩
  exact ds.imp (b.mem hx.weaken.weaken)

theorem inter (h : TransitiveZF M) (hx : Term M x) :
    Definable M fun v => ∀ A ∈ reals M, ∀ B ∈ reals M,
      A ∈ members (x v) → B ∈ members (x v) → A ∩ B ∈ members (x v) := by
  apply forallReal h
  apply forallReal h
  have a := ((first M k).toReal h).weaken
  have b := (first M (k+1)).toReal h
  apply (a.mem hx.weaken.weaken).imp
  apply (b.mem hx.weaken.weaken).imp
  have hn := (first M (k+2)).num h
  exact containsByRule h hx.weaken.weaken (fun v n => n ∈ asReal (drop v 0) ∧
    n ∈ asReal (v 0)) ((digit hn a.weaken).and (digit hn b.weaken))

theorem either (h : TransitiveZF M) (hx : Term M x) :
    Definable M fun v => ∀ A ∈ reals M, A ∈ members (x v) ∨ Aᶜ ∈ members (x v) := by
  apply forallReal h
  have a := (first M k).toReal h
  apply (a.mem hx.weaken).or
  exact containsByRule h hx.weaken (fun v n => n ∉ asReal (v 0))
    (digit ((first M (k+1)).num h) a.weaken).neg

theorem free (h : TransitiveZF M) (hx : Term M x) :
    Definable M fun v => ∀ n : ℕ, {n} ∉ members (x v) := by
  apply allNat h
  have a := (first M k).num h
  have b := (first M (k+1)).num h
  exact (containsByRule h hx.weaken (fun v n => n = num (v 0))
    ((b.eq a.lift).congr fun _ _ => nat_inj.eq_iff)).neg

end FilterTest

open FilterTest in
/-- A first-order definition of an internal free ultrafilter, with the
putative family supplied as a term rather than a fixed parameter. -/
theorem freeOn (h : TransitiveZF M) (hx : Term M x) :
    Definable M fun v => ∃ W, family W = x v ∧ Mixed.FreeOn (reals M) W := by
  apply ((code h hx).and ((univ h hx).and ((proper h hx).and ((upward h hx).and
    ((inter h hx).and ((either h hx).and (free h hx))))))).congr
  intro v hv
  have hs := FilterTest.subset h (hx.closed v hv)
  constructor
  · rintro ⟨he,hu,hp,hup,hi,hd,hf⟩
    exact ⟨members (x v),he,hs,hu,hp,
      fun a b e => hup _ (hs a) _ b a e,fun a b => hi _ (hs a) _ (hs b) a b,hd,hf⟩
  · rintro ⟨W,he,hw⟩
    rw [← he,members_family]
    exact ⟨rfl,hw.univ,hw.empty,fun _ _ _ b e => hw.upward e b,
      fun _ _ _ _ => hw.inter,hw.either,hw.free⟩

end Idempotent_Ultrafilters.Universe
