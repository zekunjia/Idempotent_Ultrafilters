module

public import Idempotent_Ultrafilters.InternalIdealRule

/-! # Every internal endpoint ideal yields a total coherent array rule -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Arrays

open ForcingName Set Binary Words

variable {M : Set V} {J : Mixed.Family} {I : Instance} {C : Set ℕ} {f : ℕ → Set ℕ}

theorem Menu.numbers_mem (m : Menu M J C I f) (h : TransitiveZF M) :
    omegaGraph (fun i => real (numbers (I.test i))) ∈ M := by
  simp only [← m.rows,numbers_eq]
  have z : RealTerm M (fun _ : Env 1 => {0}) := Term.param (Two.finite_real h (finite_singleton 0))
  exact omegaGraph_of_term h (diffReal h (omegaReal h m.code ((first M 0).num h)) z)

theorem Menu.sound (m : Menu M J C I f) (h : TransitiveZF M) (hj : EndpointIdeal M J)
    {S : Solution I} (e : ∀ i, S.bit i = true ↔ Accept J C (f i))
    (ys : range S.y ⊆ C) (my : range S.y ∈ reals M) : Sound J S := by
  intro i
  have keep {A : Set ℕ} {B : Mask} (a : A ∈ reals M) (eq : mask A = B)
      (d : Accept J C (sign A (Accept J C (f i)))) :
      Accept J (range S.y) (numbers (signed B (S.bit i))) := by
    have nod : 0 ∉ range S.y := fun z => m.nz (ys z)
    have same : mask (numbers (signed B (S.bit i))) = mask (sign A (Accept J C (f i))) := by
      rw [mask_numbers,← propext (e i),sign_mask,eq]
    exact (accept_mask nod same).mpr (d.restrict h hj (sign_mem h a _) my ys)
  exact ⟨keep (m.row h i) (m.rows i) (m.all i).sign,
    keep (hits_mem h hj m.mem (m.row h i)) (m.sharp S e i).symm (m.return_sign h hj i)⟩

theorem Menu.solve (m : Menu M J C I f) (h : TransitiveZF M) (dc : DependentChoice M)
    (hj : EndpointIdeal M J) (mx : I.X ∈ reals M) (br : BooleanRange I) :
    ∃ S, rule M J I S := by
  obtain ⟨s,d⟩ := run_exists h dc hj m.mem m.inf (m.coded h hj) (m.active h hj)
  obtain ⟨S,sy,sw,se,ys⟩ := Run.build m d
  have my : MapCode M S.y := by
    rw [sy]
    exact omegaGraph_of_term h (low_number h (apply_number h d.ml ((first M 0).num h)))
  have mb : {i | S.bit i = true} ∈ reals M := by
    simp only [se]
    exact m.bit_mem h hj
  have mw : omegaGraph (fun i => omegaGraph fun j => nat (encode (S.w i j))) ∈ M := by
    simp only [sw,d.sum]
    apply omegaGraph_of_term h
    apply Term.graph_by h
    exact plus h (apply_number h d.mr ((first M 1).num h))
      (apply_number h d.ml ((first M 0).num h).lift)
  exact ⟨S,record_in h S (m.numbers_mem h) mb mx my mw,br,m.sound h hj se ys (ranged h my)⟩

theorem rule_total (h : TransitiveZF M) (dc : DependentChoice M) (hj : EndpointIdeal M J) :
    Total M (rule M J) := by
  rintro I mi ⟨f,mf,rows⟩ br
  obtain ⟨C,mc,sub,inf,nz,all⟩ := decide_menu h dc hj mf mi I.inf
  exact Menu.solve (C := C) ⟨mf,rows,mc,sub,inf,nz,all⟩ h dc hj mi br

end Idempotent_Ultrafilters.Universe.Arrays

namespace Idempotent_Ultrafilters.Universe

open ForcingName

/-- The family is internal and contains every internally coded solution
on a Boolean section algebra satisfying the two error requirements. -/
theorem EndpointIdeal.arrays {M : Set V} {J : Mixed.Family} (hj : EndpointIdeal M J)
    (h : TransitiveZF M) (dc : DependentChoice M) :
    Arrays.Internal M (Arrays.rule M J) ∧ Arrays.Total M (Arrays.rule M J) ∧
      Words.Coherent (Arrays.rule M J) :=
  ⟨Arrays.rule_internal h hj.internal,Arrays.rule_total h dc hj,Arrays.rule_coherent h hj⟩

end Idempotent_Ultrafilters.Universe
