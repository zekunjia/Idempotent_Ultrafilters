module

public import Idempotent_Ultrafilters.BasisLookup
public import Idempotent_Ultrafilters.OrderInitial
public import Idempotent_Ultrafilters.UniverseReadAt

/-! # Restricting a coded short order to the real sort -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.BasisOrder

open ForcingName Bases
open scoped Classical

variable {M : Set V} {L : V}

def strict (M : Set V) (L : V) : OrderRel := fun X Y =>
  X ∈ reals M ∧ Y ∈ reals M ∧ ZFSet.pair (real X) (real Y) ∈ L ∧ X ≠ Y

theorem founded (h : TransitiveZF M) (ml : L ∈ M)
    (o : IndexOrder M (family (reals M)) L) : WellFounded (strict M L) := by
  apply WellFounded.wellFounded_iff_has_min.mpr
  intro S ne
  by_cases sub : S ⊆ reals M
  · have sub' : family S ⊆ family (reals M) := by
      intro x hx
      obtain ⟨X,mx,rfl⟩ := mem_family_iff.mp hx
      exact mem_family.mpr (sub mx)
    obtain ⟨A,ha⟩ := ne
    obtain ⟨x,ex,least⟩ := o.external_least h (reals_mem h) ml sub' ⟨_,mem_family.mpr ha⟩
    obtain ⟨X,mx,rfl⟩ := mem_family_iff.mp ex
    refine ⟨X,mx,fun Y my e => e.2.2.2 (real_inj ?_)⟩
    exact o.antisymm _ (mem_family.mpr (sub my)) _ (mem_family.mpr (sub mx))
      e.2.2.1 (least _ (mem_family.mpr my))
  · obtain ⟨x,hx,out⟩ := Set.not_subset.mp sub
    exact ⟨x,hx,fun _ _ e => out e.2.1⟩

/-- A cover by a partial function suffices. Undefined and extraneous
values are replaced by the top element of the segment. -/
theorem segment (h : TransitiveZF M) (ml : L ∈ M)
    (o : ShortOrder M (family (reals M)) L) {A : Set ℕ} (ma : A ∈ reals M) :
    ∃ d ∈ reals M, ∀ X, (strict M L X A ∨ X = A) ↔ ∃ i, row d i = X := by
  obtain ⟨f,mf,fn,cover⟩ := o.2 _ (mem_family.mpr ma)
  let r (i : ℕ) := asReal (readAt f i)
  let test (X : Set ℕ) := ZFSet.pair (real X) (real A) ∈ L
  let b (i : ℕ) := if test (r i) then r i else A
  have read {k : ℕ} {i : Env k → ℕ} (hi : Number M i) : RealTerm M fun v => r (i v) :=
    ((Term.param mf).readAt hi h).toReal h
  have mb : pack b ∈ reals M := by
    apply array_pack h
    apply omegaGraph_of_term h
    apply realAbstraction h (fun v n => n ∈ b (num (v 0)))
    have x := read ((first M 0).num h).lift
    have y : RealTerm M (fun _ : Env 2 => A) := Term.param ma
    have n := (first M 1).num h
    have p := (x.pair y h).mem (Term.param ml)
    apply ((p.and (FilterTest.digit n x)).or (p.neg.and (FilterTest.digit n y))).congr
    intro v _
    by_cases e : test (r (num (drop v 0))) <;> simp [b,test] at e ⊢ <;> simp [e]
  refine ⟨_,mb,fun X => ?_⟩
  constructor
  · intro e
    have a := mem_family.mpr ma
    have valid : X ∈ reals M ∧ test X := by
      rcases e with e|rfl
      · exact ⟨e.1,e.2.2.1⟩
      · exact ⟨ma,(o.1.comparable h (reals_mem h) a a).elim id id⟩
    obtain ⟨i,hi⟩ := cover _ (mem_family.mpr valid.1) valid.2
    have eq : r i = X := by
      rw [show r i = asReal (readAt f i) from rfl,readAt,checkedGraph,
        ite_eq_left fn,fn.apply_eq hi,asReal_real]
    exact ⟨i,by simp [b,eq,valid.2]⟩
  · rintro ⟨i,rfl⟩
    have mr : r i ∈ reals M :=
      (read (i := fun _ => i) (Term.param (nat_mem_model h i))).closed Fin.elim0
        (fun j => Fin.elim0 j)
    rw [row_pack]
    unfold b
    split
    · rename_i hi
      exact or_iff_not_imp_right.mpr fun ne => ⟨mr,ma,hi,ne⟩
    · exact Or.inr rfl

theorem scheme (h : TransitiveZF M) (ml : L ∈ M) (o : ShortOrder M (family (reals M)) L)
    (hd : Mixed.PlainOrderOn (reals M)
      (fun A B => ZFSet.pair (real A) (real B) ∈ L ∧ A ≠ B)) :
    Scheme M (strict M L) := by
  refine ⟨fun _ _ e => ⟨e.1,e.2.1⟩,?_,founded h ml o.1,?_,?_,fun _ => segment h ml o⟩
  · obtain ⟨φ,p,e⟩ := hd
    exact ⟨φ,p,fun X mx Y my =>
      (and_iff_right mx).trans ((and_iff_right my).trans (e X mx Y my))⟩
  · rintro X Y Z ⟨mx,my,xy,ne⟩ ⟨_,mz,yz,_⟩
    have a := mem_family.mpr mx
    have b := mem_family.mpr my
    refine ⟨mx,mz,o.1.trans _ a _ b _ (mem_family.mpr mz) xy yz,?_⟩
    rintro rfl
    exact ne (real_inj (o.1.antisymm _ a _ b xy yz))
  · intro X Y mx my
    by_cases eq : X = Y
    · exact Or.inr (Or.inl eq)
    rcases o.1.comparable h (reals_mem h) (mem_family.mpr mx) (mem_family.mpr my) with xy|yx
    · exact Or.inl ⟨mx,my,xy,eq⟩
    · exact Or.inr (Or.inr ⟨my,mx,yx,Ne.symm eq⟩)

end Idempotent_Ultrafilters.Universe.BasisOrder
