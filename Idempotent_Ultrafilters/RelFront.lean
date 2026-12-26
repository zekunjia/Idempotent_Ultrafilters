module

public import Idempotent_Ultrafilters.RelFrontStep

/-!
# Regeneration from a coded monotone certificate

If the empty stem had no computed separator, simultaneous selection
would give an ultrafilter member with no good initial segment. Finite
separation rules this out. At the empty stem the separator agrees with
the entire given ultrafilter.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {p r : Mixed.Family} {c : V}

namespace Front

theorem empty_good (h : TransitiveZF M) (hc : InternalChoice M)
    (hp : SelectiveOn M p) (wp : family p ∈ M) (hr : IsUF M r)
    (wc : c ∈ M) (e : ∀ X ∈ reals M, X ∈ r ↔ ∃ Y ∈ p, Cube c X Y) :
    Good M p c ∅ := by
  by_contra bad
  let P (s B : Set ℕ) := ¬ Good M p c s → ∀ j ∈ B, ¬ Good M p c (insert j s)
  have hd : Pure.StemTest M P := by
    intro k s b hs hb
    apply (good_def h wp wc hs).neg.imp
    apply allNat h
    have j := (first M k).num h
    exact (FilterTest.digit j hb.weaken).imp
      (FilterTest.digit j (next_term h wp wc hs).weaken).neg
  have total (s : Set ℕ) (hs : s.Finite) : ∃ B ∈ p, P s B := by
    have t : RealTerm M (fun _ : Env 0 => s) := Term.param (Two.finite_real h hs)
    have hw := (next_term h wp wc t).closed Fin.elim0 (fun i => Fin.elim0 i)
    rcases hp.1.either _ hw with hgood | hbad
    · exact ⟨_,hp.1.univ,fun hn => (hn (Good.previous h (hc.dependentChoice h)
        hp.1 wp wc hs hgood)).elim⟩
    · exact ⟨_,hbad,fun _ _ hj => hj⟩
  obtain ⟨A,ha,hit⟩ := Pure.select_stems h hc wp hp hd total
  obtain ⟨i,hi⟩ := (of_free wp hp.1).nonempty ha
  let B := A ∩ Ioi i
  have hb : B ∈ p := hp.1.inter ha (Pure.tail h hp.1 i)
  have avoid (n : ℕ) : ¬ Good M p c (B ∩ Iio n) := by
    induction n with
    | zero => simpa using bad
    | succ n ih =>
      by_cases hn : n ∈ B
      · obtain ⟨k,hk,_,kn,upper⟩ := Pure.last_before hi hn.2
        have sk : B ∩ Iio n ⊆ Iic k := fun j hj => upper j hj.1.1 hj.2
        obtain ⟨_,_,hstep,tail⟩ := hit k hk _ sk
        have eq : B ∩ Iio (n+1) = insert n (B ∩ Iio n) := by
          ext j
          simp only [mem_inter_iff,mem_Iio,mem_insert_iff]
          by_cases hj : j = n
          · simp [hj,hn]
          · simp only [hj,false_or]
            exact and_congr Iff.rfl (by omega)
        rw [eq]
        exact hstep ih n (tail n hn.1 kn)
      · have eq : B ∩ Iio (n+1) = B ∩ Iio n := by
          ext j
          simp only [mem_inter_iff,mem_Iio]
          exact and_congr_right fun hj => by
            have ne : j ≠ n := fun eq => hn (eq ▸ hj)
            omega
        rwa [eq]
  obtain ⟨n,hn⟩ := finite_separation h (hc.dependentChoice h) hp.1 wp hr wc e hb
  exact avoid n (hn.good h wc ((finite_Iio n).subset inter_subset_right))

end Front

theorem of_cube (h : TransitiveZF M) (hc : InternalChoice M)
    (hp : SelectiveOn M p) (wp : family p ∈ M) (hr : IsUF M r)
    {c : V} (wc : c ∈ M) (e : ∀ X ∈ reals M, X ∈ r ↔ ∃ Y ∈ p, Cube c X Y) :
    Computed M p r := by
  obtain ⟨u,hu,he⟩ := Front.empty_good h hc hp wp hr wc e
  have pass (X : Set ℕ) (hx : X ∈ r) : X ∈ u ∧ Xᶜ ∉ u := by
    obtain ⟨Y,hy,hy'⟩ := (e X (hr.subset hx)).mp hx
    exact he X (hr.subset hx) Y (hp.1.subset hy) hy (by simpa using hy')
  have eq : u = r := by
    ext X
    refine ⟨fun hx => ?_,fun hx => (pass X hx).1⟩
    apply (hr.either _ (domain h hu.internal hx)).resolve_right
    exact fun hy => (pass _ hy).2 (by simpa)
  exact eq ▸ hu

end Idempotent_Ultrafilters.Universe.Rel
