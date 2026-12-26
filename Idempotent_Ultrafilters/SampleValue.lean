module

public import Idempotent_Ultrafilters.SampleNames
public import Idempotent_Ultrafilters.RawValuation

/-!
# A single name for the answer family and a designated test

Each affirmative event contributes a name for its row. Ground collection
provides a common bound for the row names before the generic is chosen.
Nothing in the construction depends on an enumeration of the labels.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.SampleNames

open ForcingName
open Law (Tests Sample testSet)

variable {B : Set V} {I : Type} [Preorder I] {S : Site B I}
    (N : SampleNames S) {k : ℕ}

private def Digit (z p x : V) : Prop :=
  ∃ n : ℕ, S.standard (nat n) = x ∧ ZFSet.pair p (ZFSet.pair z (nat n)) ∈ N.rows

private theorem digit_def (h : TransitiveZF B) {z p x : Env k → V}
    (hz : Term B z) (hp : Term B p) (hx : Term B x) :
    Definable B fun v => N.Digit (z v) (p v) (x v) := by
  unfold Digit
  apply exNat h
  have i := (first B k).num h
  exact ((S.standard_term h i).eq hx.weaken).and
    ((Term.param N.rows_mem).relation hp.weaken (hz.weaken.pair i h) h)

private def RowName (z y : V) : Prop :=
  ∀ p ∈ S.carrier, ∀ x ∈ B, ZFSet.pair p x ∈ y ↔ N.Digit z p x

private theorem rowName_def (h : TransitiveZF B) {z y : Env k → V}
    (hz : Term B z) (hy : Term B y) :
    Definable B fun v => N.RowName (z v) (y v) := by
  unfold RowName
  apply Tower.ball h (Term.param S.inside)
  apply Hierarchy.allValue
  have p := (first B k).weaken
  have x := first B (k+1)
  exact (hy.weaken.weaken.relation p x h).iff (N.digit_def h hz.weaken.weaken p x)

private theorem row_name (h : TransitiveZF B) (z : V) (hz : z ∈ N.labels) :
    ∃ y ∈ B, N.RowName z y := by
  obtain ⟨A,ha,ea⟩ := (S.standard_term h (first B 0)).image h h.infinity
  obtain ⟨y,hy,ey⟩ := relation_set h S.inside ha (R := N.Digit z)
    (N.digit_def h (Term.param (h.transitive N.labels_mem hz)) (first B 1) (first B 0).weaken)
  refine ⟨y,hy,fun p hp x _ => ?_⟩
  rw [ey]
  constructor
  · rintro ⟨a,_,b,_,d,e⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    exact d
  · rintro ⟨n,rfl,d⟩
    exact ⟨_,hp,_,(ea _).mpr ⟨_,nat_mem_omega n,rfl⟩,⟨n,rfl,d⟩,rfl⟩

private theorem row_value (h : TransitiveZF B) {z y : V} (hy : y ∈ B)
    (e : N.RowName z y) {G : Set I} (hg : S.GroundGeneric G) :
    S.value G y = real (N.row G z) := by
  apply ZFSet.ext
  intro x
  rw [S.mem_value,mem_real_iff]
  constructor
  · rintro ⟨p,hp,u,hu,rfl⟩
    obtain ⟨n,rfl,d⟩ := (e _ (S.point p) _ (pair_value_mem h hy hu)).mp hu
    exact ⟨n,⟨p,hp,d⟩,(S.standard_value hg.1.inhabited _).symm⟩
  · rintro ⟨n,⟨p,hp,d⟩,rfl⟩
    exact ⟨p,hp,_,(e _ (S.point p) _ (S.standard_mem h (nat_mem_model h n))).mpr
      ⟨n,rfl,d⟩,S.standard_value hg.1.inhabited _⟩

theorem family_name (h : TransitiveZF B) :
    ∃ u ∈ B, ∀ G, S.GroundGeneric G → ∀ F s, N.Reads G F s →
      S.value G u = family (answerFamily F s) := by
  obtain ⟨C,hc,ec⟩ := collect h (R := N.RowName)
    (N.rowName_def h (first B 0).weaken (first B 1)) N.labels_mem (N.row_name h)
  let R (p y : V) := ∃ z ∈ N.labels, ZFSet.pair p z ∈ N.yes ∧ N.RowName z y
  have d : Definable B fun v : Env 2 => R (v 0) (v 1) := by
    unfold R
    apply Tower.bex h (Term.param N.labels_mem)
    have z := first B 2
    exact ((Term.param N.yes_mem).relation (first B 1).weaken z h).and
      (N.rowName_def h z (first B 0).weaken.weaken)
  obtain ⟨u,hu,eu⟩ := relation_set h S.inside hc (R := R) d
  refine ⟨u,hu,?_⟩
  intro G hg F s hr
  obtain ⟨ℓ,hℓ,surj,yes,row⟩ := hr
  have eq (i) : N.row G (ℓ i) = testSet F s i := Set.ext fun n => (row i n).symm
  apply ZFSet.ext
  intro x
  rw [S.mem_value,mem_family_iff]
  constructor
  · rintro ⟨p,hp,y,hy,rfl⟩
    obtain ⟨a,_,b,hb,⟨z,hz,dz,ez⟩,e⟩ := (eu _).mp hy
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    obtain ⟨i,rfl⟩ := surj z hz
    exact ⟨_,⟨i,rfl,(yes i).mpr ⟨p,hp,dz⟩⟩,by
      rw [N.row_value h (h.transitive hc hb) ez hg,eq]⟩
  · rintro ⟨X,⟨i,rfl,b⟩,rfl⟩
    obtain ⟨p,hp,ep⟩ := (yes i).mp b
    obtain ⟨y,hy,ey⟩ := ec _ (hℓ i)
    exact ⟨p,hp,_,(eu _).mpr ⟨_,S.point p,_,hy,⟨_,hℓ i,ep,ey⟩,rfl⟩,by
      rw [N.row_value h (h.transitive hc hy) ey hg,eq]⟩

theorem response_name (h : TransitiveZF B) {z : V} (hz : z ∈ N.labels) :
    ∃ u ∈ B, ∀ G, S.GroundGeneric G → ∀ F s, N.Reads G F s →
      S.value G u = ZFSet.pair (family (answerFamily F s)) (real (N.row G z)) := by
  obtain ⟨x,hx,ex⟩ := N.family_name h
  obtain ⟨y,hy,ey⟩ := N.row_name h z hz
  have t := S.orderedName_term h (Term.param (n := 0) hx) (Term.param hy)
  refine ⟨S.orderedName x y,t.closed Fin.elim0 (fun i => Fin.elim0 i),?_⟩
  intro G hg F s hr
  rw [S.orderedName_value hg.1.inhabited,ex G hg F s hr,N.row_value h hy ey hg]

end Idempotent_Ultrafilters.Universe.SampleNames
