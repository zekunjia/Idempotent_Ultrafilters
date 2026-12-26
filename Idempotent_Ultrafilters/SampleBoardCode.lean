module

public import Idempotent_Ultrafilters.SampleBoard
public import Idempotent_Ultrafilters.SampleDiagramTest
public import Idempotent_Ultrafilters.RawProductSite

/-!
# Coding an enumerated forcing diagram

The order relation is transported by its ground graph. Quantification over
conditions in a decision can then be replaced by quantification over
indices, even when the enumeration contains repetitions.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Board

open ForcingName Set

variable {B W : Set V} {I : Type} [Preorder I] {S : Site B I} {N : SampleNames S}
  {D : Board N} {l : ℕ}

theorem Indexed.labels_mem (ix : D.Indexed W) (h : TransitiveZF W) {U : Set ℕ}
    (hu : U ∈ reals W) : S.labels (D.p '' U) ∈ W := by
  obtain ⟨L,hL,e⟩ := (Diagonal.term h ix.1 ((first W 0).num h)).image h (mem_reals.mp hu)
  have eq : L = S.labels (D.p '' U) := by
    apply ZFSet.ext
    intro z
    rw [e,Site.labels,ZFSet.mem_range]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨i,hi,rfl⟩ := mem_real_iff.mp hx
      refine ⟨⟨_,mem_image_of_mem D.p hi⟩,?_⟩
      simp only [num_nat]
    · rintro ⟨⟨q,i,hi,rfl⟩,rfl⟩
      exact ⟨nat i,mem_real.mpr hi,by simp only [num_nat]⟩
  rwa [← eq]

private theorem together_def (h : TransitiveZF W)
    (le : Diagonal.BinaryTest W D.diagram.le) : Diagonal.BinaryTest W D.diagram.compatible := by
  intro k i j hi hj
  have m := (first W k).num h
  have z := exNat h (fun v s => D.p s ≤ D.p (i v) ∧ D.p s ≤ D.p (j v))
    ((le m hi.lift).and (le m hj.lift))
  apply z.congr
  intro v _
  constructor
  · exact fun ⟨s,t⟩ => ⟨D.p s,t⟩
  · rintro ⟨r,t⟩
    obtain ⟨s,rfl⟩ := D.onto r
    exact ⟨s,t⟩

private theorem says_def (h : TransitiveZF W) (le : Diagonal.BinaryTest W D.diagram.le)
    {T : Env l → V} (ht : Definable W fun v : Env (l+1) =>
      S.code (D.p (num (v 0))) ∈ T (drop v)) (b : Bool)
    {i : Env l → ℕ} (hi : Number W i) :
    Definable W fun v => S.Says (T v) (D.p (i v)) b := by
  have m := (first W l).num h
  cases b with
  | true =>
    have z := exNat h (fun v s => D.p (i v) ≤ D.p s ∧ S.code (D.p s) ∈ T v)
      ((le hi.lift m).and ht)
    apply z.congr
    intro v _
    rw [Site.Says,S.code_down]
    constructor
    · exact fun ⟨s,t⟩ => ⟨D.p s,t⟩
    · rintro ⟨r,t⟩
      obtain ⟨s,rfl⟩ := D.onto r
      exact ⟨s,t⟩
  | false =>
    have z := exNat h (fun v s => Site.Together (D.p (i v)) (D.p s) ∧ S.code (D.p s) ∈ T v)
      ((together_def h le hi.lift m).and ht)
    apply z.neg.congr
    intro v _
    constructor
    · intro e q hq hq'
      obtain ⟨r,qr,tr⟩ := (S.code_down _ _).mp hq'
      obtain ⟨s,rfl⟩ := D.onto r
      exact e ⟨s,⟨q,hq,qr⟩,tr⟩
    · rintro e ⟨s,⟨q,hq,qs⟩,tr⟩
      exact e q hq ((S.code_down _ _).mpr ⟨D.p s,qs,tr⟩)

private theorem Indexed.report (ix : D.Indexed W) (h : TransitiveZF W)
    (le : Diagonal.BinaryTest W D.diagram.le) {P : V} (hp : P ∈ W)
    {x : Env l → V} (hx : Term W x) (b : Bool) {i : Env l → ℕ} (hi : Number W i) :
    Definable W fun v => S.Says (S.region P (x v)) (D.p (i v)) b := by
  apply says_def h le (T := fun v => S.region P (x v)) _ b hi
  exact ((Term.param hp).relation (Diagonal.term h ix.1 ((first W l).num h)) hx.weaken h).congr
    fun _ _ => (S.code_region _ _ _).symm

theorem Indexed.coded (ix : D.Indexed W) (hb : TransitiveZF B) (h : TransitiveZF W)
    (sub : B ⊆ W) : D.diagram.Coded W := by
  have le : Diagonal.BinaryTest W D.diagram.le := by
    obtain ⟨L,hl,el⟩ := S.order_graph hb
    intro k i j hi hj
    exact ((Term.param (sub hl)).relation (Diagonal.term h ix.1 hi) (Diagonal.term h ix.1 hj)
      h).congr fun _ _ => el _ _
  refine ⟨le,together_def h le,?_,?_,?_,?_⟩
  · intro k n i hn hi
    exact (Diagonal.term h ix.1 hi).mem (Diagonal.term h ix.2.2 hn)
  · intro b k i j hi hj
    have a := Term.param (n := k) (sub (hb.transitive N.labels_mem D.mask_mem))
    exact ix.report h le (sub N.rows_mem) (a.pair hj h) b hi
  · intro b k i j m hi hj hm
    have a := Diagonal.term h ix.2.1 hj
    have y (s : Bool) := ix.report h le (sub N.yes_mem) a s hi
    have r (s : Bool) := ix.report h le (sub N.rows_mem) (a.pair hm h) s hi
    cases b with
    | false =>
      apply (((y false).and (r true)).or ((y true).and (r false))).congr
      intro v _
      simp [diagram,Bool.exists_bool]
    | true =>
      apply (((y false).and (r false)).or ((y true).and (r true))).congr
      intro v _
      simp [diagram,Bool.exists_bool]
  · intro b k i hi
    exact says_def h le (T := fun _ => D.positive)
      ((Diagonal.term h ix.1 ((first W k).num h)).mem (Term.param (sub D.pos_mem))) b hi

end Idempotent_Ultrafilters.Universe.Sample.Board
