module

public import Idempotent_Ultrafilters.FragmentAbsolute

/-!
# Ordering values by the least ordinal and seed presenting them

First minimize the ordinal. At that ordinal the absolute order of pure
seeds picks a least code. The comparisons quantify over all presentations
of the right-hand side, so no simultaneous choice of codes is required.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Fragment

open ForcingName SeedOrder

/-- Strict lexicographic comparison of an ordinal and a pure seed. -/
def Before (a p b q : V) : Prop :=
  a ∈ b ∨ (a = b ∧ Absolute p q ∧ p ≠ q)

/-- Some presentation of x is strictly before every presentation of y. -/
def Compare (P : V → V → V → Prop) (x y : V) : Prop :=
  ∃ a p, P a p x ∧ ∀ b q, P b q y → Before a p b q

variable {a b c p q r x y z : V} {P : V → V → V → Prop} {M : Set V}

theorem Before.irrefl (a p : V) : ¬ Before a p a p :=
  fun e => e.elim (ZFSet.mem_irrefl a) fun t => t.2.2 rfl

theorem Before.asymm (e : Before a p b q) : ¬ Before b q a p := by
  rintro (f | ⟨rfl,h,_⟩)
  · rcases e with e | ⟨rfl,_⟩
    · exact ZFSet.mem_asymm e f
    · exact ZFSet.mem_irrefl _ f
  · rcases e with e | ⟨_,g,n⟩
    · exact ZFSet.mem_irrefl _ e
    · exact n (g.antisymm h)

theorem Before.trans (e : Before a p b q) (d : Before b q c r) (oc : c.IsOrdinal) :
    Before a p c r := by
  rcases e with e | ⟨rfl,h,n⟩
  · rcases d with d | ⟨rfl,_⟩
    · exact Or.inl (oc.mem_trans e d)
    · exact Or.inl e
  rcases d with d | ⟨rfl,t,_⟩
  · exact Or.inl d
  exact Or.inr ⟨rfl,h.trans t,fun f => n (h.antisymm (f.symm ▸ t))⟩

/-- Lexicographic minimization also applies when the available codes
are not known to form an internal set. -/
theorem Before.least {Q : V → V → Prop}
    (good : ∀ a p, Q a p → a.IsOrdinal ∧ PureSeed p) (ne : ∃ a p, Q a p) :
    ∃ a p, Q a p ∧ ∀ b q, Q b q → Before a p b q ∨ (a = b ∧ p = q) := by
  obtain ⟨a,⟨p,hp⟩,min⟩ := ZFSet.mem_wf.has_min {b : V | ∃ q, Q b q} ne
  have oa := (good a p hp).1
  obtain ⟨u,hu,first⟩ := Absolute.least {t | Q a t} (fun _ h => (good _ _ h).2) ⟨p,hp⟩
  refine ⟨a,u,hu,fun b q e => ?_⟩
  have ob := (good b q e).1
  rcases oa.mem_trichotomous ob with f | rfl | f
  · exact Or.inl (Or.inl f)
  · by_cases eq : u = q
    · exact Or.inr ⟨rfl,eq⟩
    · exact Or.inl (Or.inr ⟨rfl,first q e,eq⟩)
  · exact (min b ⟨q,e⟩ f).elim

theorem Compare.ne (h : Compare P x y) : x ≠ y := by
  rintro rfl
  obtain ⟨a,p,hp,e⟩ := h
  exact Before.irrefl a p (e a p hp)

theorem Compare.trans (good : ∀ a p x, P a p x → a.IsOrdinal ∧ PureSeed p)
    (e : Compare P x y) (d : Compare P y z) : Compare P x z := by
  obtain ⟨a,p,ha,h⟩ := e
  obtain ⟨b,q,hb,g⟩ := d
  exact ⟨a,p,ha,fun c r hc => (h b q hb).trans (g c r hc) (good c r z hc).1⟩

/-- Every nonempty collection of represented reals has a minimal member.
Uniqueness of the value of a code is not needed for this part. -/
theorem compare_wf (good : ∀ a p x, P a p x → a.IsOrdinal ∧ PureSeed p)
    (total : ∀ X ∈ reals M, ∃ a p, P a p (real X)) :
    WellFounded fun X Y : reals M => Compare P (real X.val) (real Y.val) := by
  apply WellFounded.wellFounded_iff_has_min.mpr
  intro S ne
  let Q (a p : V) := ∃ X ∈ S, P a p (real X.val)
  obtain ⟨X,hx⟩ := ne
  obtain ⟨a,p,e⟩ := total X.val X.property
  have ok (a p) (h : Q a p) : a.IsOrdinal ∧ PureSeed p := by
    obtain ⟨_,_,t⟩ := h
    exact good _ _ _ t
  obtain ⟨b,q,⟨Y,hy,u⟩,first⟩ := Before.least ok ⟨a,p,X,hx,e⟩
  refine ⟨Y,hy,?_⟩
  rintro Z hz ⟨c,r,v,d⟩
  have h := d b q u
  rcases first c r ⟨Z,hz,v⟩ with f | ⟨rfl,rfl⟩
  · exact h.asymm f
  · exact Before.irrefl _ _ h

theorem compare_tri (good : ∀ a p x, P a p x → a.IsOrdinal ∧ PureSeed p)
    (uniq : ∀ a p x y, P a p x → P a p y → x = y)
    (total : ∀ X ∈ reals M, ∃ a p, P a p (real X)) :
    ∀ X ∈ reals M, ∀ Y ∈ reals M,
      Compare P (real X) (real Y) ∨ X = Y ∨ Compare P (real Y) (real X) := by
  intro X mx Y _
  by_cases eq : X = Y
  · exact Or.inr (Or.inl eq)
  let Q (a p : V) := P a p (real X) ∨ P a p (real Y)
  have ok (a p) (h : Q a p) : a.IsOrdinal ∧ PureSeed p :=
    h.elim (good _ _ _) (good _ _ _)
  obtain ⟨a,p,e⟩ := total X mx
  obtain ⟨b,q,h,first⟩ := Before.least ok ⟨a,p,Or.inl e⟩
  rcases h with h | h
  · refine Or.inl ⟨b,q,h,fun c r v => ?_⟩
    apply (first c r (Or.inr v)).resolve_right
    rintro ⟨rfl,rfl⟩
    exact eq (real_inj (uniq _ _ _ _ h v))
  · refine Or.inr (Or.inr ⟨b,q,h,fun c r v => ?_⟩)
    apply (first c r (Or.inl v)).resolve_right
    rintro ⟨rfl,rfl⟩
    exact eq (real_inj (uniq _ _ _ _ v h))

theorem compare_trans (good : ∀ a p x, P a p x → a.IsOrdinal ∧ PureSeed p) :
    ∀ X ∈ reals M, ∀ Y ∈ reals M, ∀ Z ∈ reals M,
      Compare P (real X) (real Y) → Compare P (real Y) (real Z) →
        Compare P (real X) (real Z) :=
  fun _ _ _ _ _ _ => Compare.trans good

end Idempotent_Ultrafilters.Universe.Fragment
