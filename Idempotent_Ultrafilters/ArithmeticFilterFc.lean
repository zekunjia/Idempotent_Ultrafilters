module

public import Idempotent_Ultrafilters.ArithmeticFilterLaws
public import Idempotent_Ultrafilters.FcCalibration

/-! # The zero-set laws in degree-two combinatory arithmetic -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

open Henkin Ty

/-- The number argument of each zero test is explicitly bound.
No abstraction of a property of the functional is required. -/
def filterBody : Form [R,R,R,F] :=
  let x : Term [R,R,R,F] R := .var (.there (.there .here))
  let y : Term [R,R,R,F] R := .var (.there .here)
  let z : Term [R,R,R,F] R := .var .here
  let u : Term [R,R,R,F] F := .var (.there (.there (.there .here)))
  let Z : Term [R,R,R,F] R → Form [N,R,R,R,F] := fun a =>
    isZero (a.wk.atNum (.var .here))
  let gt : Form [N,N,R,R,R,F] :=
    (isZero (test₂ Nat.sub Primrec.nat_sub (.var .here) (.var (.there .here)))).neg
  .and (.imp (.all N (.imp (Z x) (Z y))) (.imp (mem u x) (mem u y))) <|
  .and (.imp (.all N ((Z x).iff (Z y))) ((mem u x).iff (mem u y))) <|
  .and (.imp (.all N ((Z z).iff (.and (Z x) (Z y))))
    (.imp (mem u x) (.imp (mem u y) (mem u z)))) <|
  .and (.imp (.all N ((Z x).iff (Z y).neg)) ((mem u x).iff (mem u y).neg)) <|
  .and (.imp (mem u x) (.all N (.ex N (.and gt (isZero (x.wk.wk.atNum (.var .here))))))) <|
  .all N (.imp (.all N (.imp gt
    ((isZero (x.wk.wk.atNum (.var .here))).iff
      (isZero (y.wk.wk.atNum (.var .here)))))) ((mem u.wk x.wk).iff (mem u.wk y.wk)))

def filterSentence : Form [] :=
  .all F (.imp (free (.var .here)) (.all R (.all R (.all R filterBody))))

theorem Henkin.Chain.Framed.filter_body {rules : ArithmeticRules} {C : Chain rules}
    {indexed : Bool} (d : C.Framed indexed) (u : Thread C.tower F)
    (x y z : Thread C.tower R) (e : Assignment C.tower []) :
    C.Holds (Assignment.cons z (Assignment.cons y (Assignment.cons x (Assignment.cons u e))))
      filterBody ↔ d.model.FilterMatrix (embed C u) (embed C x) (embed C y) (embed C z)
        (embed C (σ := N)) := by
  simp only [filterBody,mem,isZero,Chain.holds_iff,Chain.holds_neg,Chain.holds_and,
    Chain.holds_imp,Chain.holds_all,Chain.holds_ex,Chain.holds_eq]
  rfl

theorem Henkin.Chain.Framed.filter_sentence {rules : ArithmeticRules} {C : Chain rules}
    {indexed : Bool} (d : C.Framed indexed) (e : Assignment C.tower []) :
    C.Holds e filterSentence := by
  simp only [filterSentence,Chain.holds_all,Chain.holds_imp]
  intro u m x y z
  exact (d.filter_body u x y z e).mpr ((d.tests (Chain.free_of_holds m)).matrix
    (embed_surjective C N) (embed C x) (embed C y) (embed C z))

open PRCode.Vocabulary Programs

theorem Programs.filter_laws {V : PRCode.Vocabulary} (k : V.WordOps) :
    Programs.Proves V filterSentence := by
  apply Programs.prove
  intro C d
  exact (Chain.basicLaws (d.implements.base_tests k d.arithmetic)).filter_sentence _

theorem filter_presentation :
    ∃ heads extra, BasicProof (presentation machines heads extra) filterSentence := by
  obtain ⟨i,j,d⟩ := common_presentation (V := machines) [filterSentence]
    (by simpa using Programs.filter_laws machines_ops.toWordOps)
  exact ⟨i,j,d _ (List.mem_cons_self ..)⟩

theorem Programs.presentation_mono {V : PRCode.Vocabulary}
    {a c : List Head} {b d : List Root} (ac : a ⊆ c) (bd : b ⊆ d) :
    presentation V a b ⊆ presentation V c d := by
  have mapped {α β : Type} {p q : List α} (i : p ⊆ q) (f : α → β) :
      p.map f ⊆ q.map f := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨y,i hy,rfl⟩
  apply mapped
  intro r hr
  rcases List.mem_append.mp hr with c₁|c₂
  · exact List.mem_append.mpr (.inl (mapped ac _ c₁))
  obtain ⟨p,hp,t⟩ := List.mem_flatMap.mp c₂
  have roots : p ∈ d ++ c.map (Head.program V) :=
    List.mem_append.mpr ((List.mem_append.mp hp).imp (fun m => bd m)
      (fun m => mapped ac _ m))
  exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨p,roots,t⟩))

/-- Extend a library by further genuine program definitions. Soundness,
not proof weakening, preserves the negative comparisons. -/
theorem Calibration.Comparison.extend {H K : List (Form [])}
    (h : Calibration.Comparison H) (i : H ⊆ K)
    (d : ∀ q ∈ K, Scheme machines q) : Calibration.Comparison K := by
  obtain ⟨p,a,k,n⟩ := Calibration.negative
  have no := n K fun q m => (d q m).sound
  have t : truthSets :: H ⊆ truthSets :: K :=
    fun _ m => List.mem_cons.mpr ((List.mem_cons.mp m).imp id (@i _))
  exact ⟨d,h.search.mono i,⟨p,a,fun x y => (no x y).1⟩,⟨k,fun x y => (no x y).2⟩,
    Programs.no_truth d,h.variableTree.mono t,h.codedQuery.mono i,h.calibration.mono i,
    fun {_} g {_} b => (h.comprehension g b).mono t⟩

theorem Calibration.comparison_with_filter_laws :
    ∃ heads extra, let H := presentation machines heads extra
      Comparison H ∧ BasicProof H filterSentence := by
  obtain ⟨a,b,h⟩ := comparison
  obtain ⟨c,d,f⟩ := filter_presentation
  exact ⟨a ++ c,b ++ d,h.extend (presentation_mono (List.subset_append_left _ _)
    (List.subset_append_left _ _)) (presentation_scheme _ _ _),
    f.mono (presentation_mono (List.subset_append_right _ _) (List.subset_append_right _ _))⟩

end Idempotent_Ultrafilters.Higher.Fc
