module

public import Idempotent_Ultrafilters.GroundArrayBase
public import Idempotent_Ultrafilters.RawClosedReals
public import Idempotent_Ultrafilters.UniverseSmall

/-!
# Approximating reals on a new infinite set with a ground array

For each condition consider the set of numbers whose membership in the
given name is possible below it. Internal countability lets one ground
array realize every finite binary pattern on every unbounded such set.
A generic filter meets a condition deciding whether a given pattern
occurs past a given bound. Infinitude of the actual interpretation
eliminates the negative decision, without any global forcing assumption
on the name.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName Bases

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P) {G : Set P}

/-- A ground predicate attainable below every member of the generic
filter holds at some member of the filter. -/
theorem hit_if_attainable (h : TransitiveZF M) (hg : S.GroundGeneric G) {D : V → Prop}
    (hd : Definable M (fun v : Env 1 => D (v 0)))
    (he : ∀ p ∈ G, ∃ q ≤ p, D (S.code q)) : ∃ q ∈ G, D (S.code q) := by
  have test : Definable M fun v : Env 1 =>
      D (v 0) ∨ ∀ q ∈ S.carrier, S.refines q (v 0) → ¬D q := by
    apply hd.or
    apply Tower.ball h (Term.param S.inside)
    exact (S.test (first M 1) (first M 0).weaken).imp
      (hd.reindex (fun _ : Fin 1 => (0 : Fin 2))).neg
  obtain ⟨t,ht,et⟩ := test.separate h S.inside
  have den : Dense {p : P | S.code p ∈ t} := by
    intro p
    by_cases e : ∃ q ≤ p, D (S.code q)
    · obtain ⟨q,l,d⟩ := e
      exact ⟨q,(et _).mpr ⟨S.point q,Or.inl d⟩,l⟩
    · refine ⟨p,(et _).mpr ⟨S.point p,Or.inr ?_⟩,le_rfl⟩
      intro z hz l d
      obtain ⟨q,rfl⟩ := (S.elements _).mp hz
      exact e ⟨q,(S.law _ _).mp l,d⟩
  obtain ⟨p,hp,ep⟩ := hg.2 t ht den
  obtain ⟨q,l,d⟩ := he p hp
  exact ⟨p,hp,((et _).mp ep).2.resolve_right fun hn =>
    hn _ (S.point q) ((S.law _ _).mpr l) d⟩

private def Possible (x p : V) (k : ℕ) :=
  ∃ q ∈ S.carrier, S.refines q p ∧ S.memberAt q (S.standard (nat k)) x

private theorem possible_array (h : TransitiveZF M) (hs : SmallSet M S.carrier) {x : V}
    (hx : x ∈ M) :
    ∃ y ∈ reals M, ∀ p : P, (∀ a, ∃ k ≥ a, S.Possible x (S.code p) k) →
      ∀ (t N : ℕ), ∃ k > N, S.Possible x (S.code p) k ∧
        ∀ i, cell i k ∈ y ↔ t.testBit i = true := by
  obtain ⟨f,hf,hu,cover⟩ := hs
  let A (j k : ℕ) := S.Possible x (applyGraph f (nat j)) k
  have hd : Diagonal.BinaryTest M A := by
    intro l j k hj hk
    apply Tower.bex h (Term.param S.inside)
    have q := first M l
    have p := (Term.param hf).app hj.lift h (fun _ _ => hu)
    exact (S.test q p).and (S.memberAt_def h q (S.standard_term h hk.lift) (Term.param hx))
  obtain ⟨y,my,hy⟩ := GroundArray.columns h hd
  refine ⟨y,my,fun p => ?_⟩
  obtain ⟨j,hj⟩ := cover _ (S.point p)
  simpa only [A,hu.apply_eq hj] using hy j

private theorem word_def (h : TransitiveZF M) {x : V} (hx : x ∈ M)
    {y : Set ℕ} (my : y ∈ reals M) (t N : ℕ) :
    Definable M fun v : Env 1 => ∃ k > N, S.memberAt (v 0) (S.standard (nat k)) x ∧
      ∀ i, cell i k ∈ y ↔ t.testBit i = true := by
  apply exNat h
  have k := (first M 1).num h
  have b : Number M (fun _ : Env 2 => N) := Term.param (nat_mem_model h N)
  apply ((b.mem k).congr fun _ _ => nat_mem).and
  apply (S.memberAt_def h (first M 0).weaken (S.standard_term h k) (Term.param hx)).and
  apply allNat h
  have i := (first M 2).num h
  have a : RealTerm M (fun _ : Env 3 => y) := Term.param my
  have w : Number M (fun _ : Env 3 => t) := Term.param (nat_mem_model h t)
  exact (FilterTest.digit (numbered h i k.lift) a).iff (bit_def h w i)

/-- The array depends only on the name of the infinite set, not on the
real being approximated. Even external reals are allowed as targets. -/
theorem ground_array (h : TransitiveZF M) (hs : SmallSet M S.carrier)
    (hg : S.GroundGeneric G) {X : Set ℕ} (hx : X ∈ reals (S.ext G)) (hi : X.Infinite) :
    ∃ y ∈ reals M, ∀ (r : Set ℕ) (m N : ℕ), ∃ k ∈ X, N < k ∧
      ∀ i < m, cell i k ∈ y ↔ i ∈ r := by
  obtain ⟨x,mx,ex⟩ := (S.mem_ext G (real X)).mp hx
  have bit (k : ℕ) : k ∈ X ↔ ∃ p ∈ G, (S.bitTest x k).forces p := by
    have e := S.atomic_mem_truth hg.1 (S.meets h hg)
      (S.standard_mem h (nat_mem_model h k)) mx
    rw [S.standard_value hg.1.inhabited,ex,mem_real] at e
    exact e
  have unbounded (p : P) (hp : p ∈ G) (a : ℕ) : ∃ k ≥ a, S.Possible x (S.code p) k := by
    obtain ⟨k,l,hk⟩ := Diagonal.high hi a
    obtain ⟨q,hq,eq⟩ := (bit k).mp hk
    obtain ⟨u,_,up,uq⟩ := hg.1.common hp hq
    exact ⟨k,l,_,S.point u,(S.law _ _).mpr up,
      (S.bit_forces h mx k u).mpr ((S.bitTest x k).stronger uq eq)⟩
  obtain ⟨y,my,hy⟩ := S.possible_array h hs mx
  refine ⟨y,my,fun r m N => ?_⟩
  have fin : (r ∩ Set.Iio m).Finite := (Set.finite_Iio m).subset Set.inter_subset_right
  let t := ∑ j ∈ fin.toFinset, 2 ^ j
  have bits (i : ℕ) (l : i < m) : t.testBit i = true ↔ i ∈ r := by
    rw [← Nat.mem_bitIndices,← List.mem_toFinset,Finset.toFinset_bitIndices_sum_two_pow,
      Set.Finite.mem_toFinset]
    exact ⟨fun he => he.1,fun he => ⟨he,l⟩⟩
  have hit : ∃ p ∈ G, ∃ k > N, S.memberAt (S.code p) (S.standard (nat k)) x ∧
      ∀ i, cell i k ∈ y ↔ t.testBit i = true := by
    apply S.hit_if_attainable h hg (D := fun p => ∃ k > N,
      S.memberAt p (S.standard (nat k)) x ∧ ∀ i, cell i k ∈ y ↔ t.testBit i = true)
      (S.word_def h mx my t N)
    intro p hp
    obtain ⟨k,l,⟨z,hz,le,hz'⟩,pat⟩ := hy p (unbounded p hp) t N
    obtain ⟨q,rfl⟩ := (S.elements _).mp hz
    exact ⟨q,(S.law _ _).mp le,k,l,hz',pat⟩
  obtain ⟨p,hp,k,l,ek,pat⟩ := hit
  exact ⟨k,(bit k).mpr ⟨p,hp,(S.bit_forces h mx k p).mp ek⟩,l,
    fun i li => (pat i).trans (bits i li)⟩

end Idempotent_Ultrafilters.Universe.Site
