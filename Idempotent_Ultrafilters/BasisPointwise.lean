module

public import Idempotent_Ultrafilters.BasisIdempotent

/-! # A pointwise short-order criterion on the model's own reals

Only the comparisons of two members of the real sort are specified.
The individual covers of the strict predecessor sets need neither be
uniform in the last element nor omit points outside the segment.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Bases

variable {M : Set V} {R : OrderRel}

theorem short_order_of_rel (h : TransitiveZF M) (hd : Mixed.PlainOrderOn (reals M) R)
    (wf : WellFounded fun X Y : reals M => R X.val Y.val)
    (tri : ∀ X ∈ reals M, ∀ Y ∈ reals M, R X Y ∨ X = Y ∨ R Y X)
    (tr : ∀ X ∈ reals M, ∀ Y ∈ reals M, ∀ Z ∈ reals M, R X Y → R Y Z → R X Z)
    (small : ∀ A ∈ reals M, ∃ f : ℕ → Set ℕ, omegaGraph (fun i => real (f i)) ∈ M ∧
      ∀ X ∈ reals M, R X A → ∃ i, f i = X) :
    ∃ L ∈ M, ShortOrder M (family (reals M)) L ∧ ∀ X ∈ reals M, ∀ Y ∈ reals M,
      R X Y ↔ ZFSet.pair (real X) (real Y) ∈ L ∧ X ≠ Y := by
  let D := family (reals M)
  have md : D ∈ M := reals_mem h
  have test := BasisOrder.pair_relation (P := R) h (hd.apply 0 1)
    ((first M 1).toReal h) ((first M 0).weaken.toReal h)
  obtain ⟨L,ml,el⟩ := relation_set h md md (R := fun x y => R (asReal x) (asReal y) ∨ x = y)
    (test.or ((first M 1).eq (first M 0).weaken))
  have edge (X) (mx : X ∈ reals M) (Y) (my : Y ∈ reals M) :
      ZFSet.pair (real X) (real Y) ∈ L ↔ R X Y ∨ X = Y := by
    rw [el]
    constructor
    · rintro ⟨x,_,y,_,e,p⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp p
      simpa only [asReal_real,real_inj.eq_iff] using e
    · intro e
      exact ⟨_,mem_family.mpr mx,_,mem_family.mpr my,
        by simpa only [asReal_real,real_inj.eq_iff],rfl⟩
  have no (X) (mx : X ∈ reals M) : ¬ R X X := wf.irrefl.irrefl ⟨X,mx⟩
  refine ⟨L,ml,⟨⟨?_,?_,?_⟩,?_⟩,?_⟩
  · intro x mx y my
    obtain ⟨X,mX,rfl⟩ := mem_family_iff.mp mx
    obtain ⟨Y,mY,rfl⟩ := mem_family_iff.mp my
    rw [edge _ mX _ mY,edge _ mY _ mX]
    rintro (xy|rfl) yx
    · exact congrArg real (yx.resolve_left (fun e => no X mX (tr _ mX _ mY _ mX xy e))).symm
    · rfl
  · intro x mx y my z mz
    obtain ⟨X,mX,rfl⟩ := mem_family_iff.mp mx
    obtain ⟨Y,mY,rfl⟩ := mem_family_iff.mp my
    obtain ⟨Z,mZ,rfl⟩ := mem_family_iff.mp mz
    rw [edge _ mX _ mY,edge _ mY _ mZ,edge _ mX _ mZ]
    rintro (xy|rfl) (yz|rfl)
    · exact Or.inl (tr _ mX _ mY _ mZ xy yz)
    · exact Or.inl xy
    · exact Or.inl yz
    · exact Or.inr rfl
  · intro C _ sub ne
    let T := {x : reals M | real x.val ∈ C}
    obtain ⟨x,mx⟩ := ne
    obtain ⟨X,mX,rfl⟩ := mem_family_iff.mp (sub mx)
    obtain ⟨Y,my,least⟩ := wf.has_min T ⟨⟨X,mX⟩,mx⟩
    refine ⟨real Y.val,my,?_⟩
    intro z mz
    obtain ⟨Z,mZ,rfl⟩ := mem_family_iff.mp (sub mz)
    rw [edge _ Y.property _ mZ]
    exact (tri _ Y.property _ mZ).imp_right
      (fun e => e.resolve_right (least ⟨Z,mZ⟩ mz))
  · intro y my
    obtain ⟨Y,mY,rfl⟩ := mem_family_iff.mp my
    obtain ⟨f,mf,onto⟩ := small Y mY
    have s : SmallSet M (family {X ∈ reals M | R X Y}) := by
      refine ⟨_,mf,Diagonal.functional _,?_⟩
      intro x mx
      obtain ⟨X,⟨mX,lt⟩,rfl⟩ := mem_family_iff.mp mx
      obtain ⟨i,rfl⟩ := onto X mX lt
      exact ⟨i,pair_mem_omegaGraph.mpr rfl⟩
    obtain ⟨g,mg,fg,hit⟩ := SmallSet.insert h s (mem_reals.mp mY)
    refine ⟨g,mg,fg,?_⟩
    intro x mx
    obtain ⟨X,mX,rfl⟩ := mem_family_iff.mp mx
    rw [edge _ mX _ mY]
    rintro (lt|rfl)
    · exact hit _ (ZFSet.mem_insert_of_mem _ (mem_family.mpr ⟨mX,lt⟩))
    · exact hit _ (ZFSet.mem_insert _ _)
  · intro X mx Y my
    rw [edge _ mx _ my]
    exact ⟨fun e => ⟨Or.inl e,fun a => no X mx (a.symm ▸ e)⟩,
      fun ⟨e,ne⟩ => e.resolve_right ne⟩

theorem plain_of_short_rel (h : TransitiveZF M) (hd : Mixed.PlainOrderOn (reals M) R)
    (wf : WellFounded fun X Y : reals M => R X.val Y.val)
    (tri : ∀ X ∈ reals M, ∀ Y ∈ reals M, R X Y ∨ X = Y ∨ R Y X)
    (tr : ∀ X ∈ reals M, ∀ Y ∈ reals M, ∀ Z ∈ reals M, R X Y → R Y Z → R X Z)
    (small : ∀ A ∈ reals M, ∃ f : ℕ → Set ℕ, omegaGraph (fun i => real (f i)) ∈ M ∧
      ∀ X ∈ reals M, R X A → ∃ i, f i = X) : HasPlainIdempotent M := by
  obtain ⟨L,ml,order,eq⟩ := short_order_of_rel h hd wf tri tr small
  obtain ⟨φ,p,d⟩ := hd
  exact plain_of_short_order h ml order
    ⟨φ,p,fun X mx Y my => (eq X mx Y my).symm.trans (d X mx Y my)⟩

theorem no_witness_of_short_rel (h : TransitiveZF M) (hd : Mixed.PlainOrderOn (reals M) R)
    (wf : WellFounded fun X Y : reals M => R X.val Y.val)
    (tri : ∀ X ∈ reals M, ∀ Y ∈ reals M, R X Y ∨ X = Y ∨ R Y X)
    (tr : ∀ X ∈ reals M, ∀ Y ∈ reals M, ∀ Z ∈ reals M, R X Y → R Y Z → R X Z)
    (small : ∀ A ∈ reals M, ∃ f : ℕ → Set ℕ, omegaGraph (fun i => real (f i)) ∈ M ∧
      ∀ X ∈ reals M, R X A → ∃ i, f i = X) : ¬ HasWitness M :=
  (plain_of_short_rel h hd wf tri tr small).no_witness

end Idempotent_Ultrafilters.Universe
