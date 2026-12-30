module

public import Idempotent_Ultrafilters.IdealExtraRecovery
public import Idempotent_Ultrafilters.CollapseArrayCriterion

/-!
# The generic ultrafilter is the least one in the extension

Let `N` be the least inner model containing the reals and ordinals of the Lévy collapse, and
let `u` be generic over `N` for the infinite subsets of `ω` under almost inclusion. Every free
ultrafilter in `N[u]` has `u` as its image under a finite-to-one surjection that belongs to `N`.
So `u` is Rudin–Keisler below every free ultrafilter of `N[u]`.

`ramsey_recovery` provides finite-to-one maps. This file adds surjectivity and states the
result for the collapse in one theorem.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V}

theorem Recovery.surjective_def {k : ℕ} {a : Env k → Set ℕ} (h : TransitiveZF M)
    (ha : RealTerm M a) : Definable M (fun v => Function.Surjective (Recovery.decode (a v))) := by
  apply allNat h
  apply exNat h
  have i := ((first M k).num h).lift
  have d := Recovery.decode_term h ha.weaken.weaken ((first M (k+1)).num h)
  exact (d.eq i).congr fun _ _ => nat_inj.eq_iff

theorem test_surjective_recovery (h : TransitiveZF M) {x : V} (hx : x ∈ M) :
    OpenTest M (fun _ : Env 0 => fun H => ∃ g, MapCode M g ∧ Function.Surjective g ∧
      (∀ i, {n | g n = i}.Finite) ∧
      Projection M (readFamily h x H) (genericFamily H) g) := by
  have ht : OpenTest M (fun _ : Env 0 => fun H => ∃ A ∈ reals M,
      (Function.Surjective (Recovery.decode A) ∧ ∀ i, {n | Recovery.decode A n = i}.Finite) ∧
      Projection M (readFamily h x H) (genericFamily H) (Recovery.decode A)) := by
    apply OpenTest.exReal h
    have a := (first M 0).toReal h
    refine (OpenTest.const ((Recovery.surjective_def h a).and (Recovery.finite_def h a))).and ?_ h
    unfold Projection
    apply OpenTest.allReal h
    have b := (first M 1).toReal h
    exact (OpenTest.read h hx (Recovery.pull h a.weaken b)).iff (OpenTest.filter b) h
  apply ht.congr
  intro _ _ H _
  constructor
  · exact fun ⟨A,ha,he⟩ => ⟨_,Recovery.map_code h ha,he.1.1,he.1.2,he.2⟩
  · rintro ⟨g,hg,hs,hf,he⟩
    refine ⟨_,numeric_real h hg,?_⟩
    rw [Recovery.leftInverse]
    exact ⟨⟨hs,hf⟩,he⟩

/-- Every free ultrafilter in the extension is mapped to the generic one by a finite-to-one
surjection in the ground model. -/
theorem surjective_recovery (h : TransitiveZF M) (hm : M.Countable) (hc : DependentChoice M)
    (hr : RamseyDomain M) (hu : UniformDomain M) {G : Set (Reservoir M)} (hg : Generic G)
    {U : Mixed.Family} (mu : family U ∈ (reservoirSite h).ext G)
    (hf : Mixed.FreeOn (reals M) U) :
    ∃ g, MapCode M g ∧ Function.Surjective g ∧ (∀ i, {n | g n = i}.Finite) ∧
      Projection M U (genericFamily G) g := by
  obtain ⟨x,hx,he⟩ := ((reservoirSite h).mem_ext G _).mp mu
  have eq : readFamily h x G = U := by
    ext A
    change real A ∈ (reservoirSite h).value G x ↔ _
    rw [he,mem_family]
  rw [← eq] at hf ⊢
  by_contra hn
  have ht := (test_free (k := 0) h hc hx).and ((test_surjective_recovery h hx).neg h) h
  obtain ⟨p,_,hp⟩ := ht.stabilize hg ⟨hf,hn⟩
  have fr (H : Set (Reservoir M)) (hh : Generic H) (hq : p.val ∈ genericFamily H) :
      Mixed.FreeOn (reals M) (readFamily h x H) := by
    obtain ⟨q,hq,e⟩ := hq
    cases p
    cases q
    cases e
    exact (hp H hh hq).1
  obtain ⟨r,mr,rp,ri,k,π,_,_,_,_,_,mg,sg,fg,_,pg⟩ :=
    interval_recovery h hm hc hr hu hx p.mem p.inf fr
  let q : Reservoir M := ⟨r,mr,ri⟩
  obtain ⟨H,hh,hq⟩ := exists_generic hm q
  exact (hp H hh (hh.1.upward hq (Reservoir.of_subset rp))).2
    ⟨π ∘ k,mg,sg,fg,(pg H hh ⟨q,hq,rfl⟩).1⟩

namespace Collapse

open RelativeL

variable {D : Set V} {K : V} {G : Set (P K)}

/-- Let `N = L(ℝ)` be computed in the Lévy collapse, and let `F` be generic over `N`. For every
free ultrafilter `U` in `N[F]` there is a finite-to-one surjection in `N` that maps `U` to the
generic ultrafilter. -/
theorem least_over_reals (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let N := overReals ((site h e.height).ext G)
    let n := least_reals (models e h hc hg).outer
    ∀ F : Set (Reservoir N), Generic F → ∀ U : Mixed.Family,
      family U ∈ (reservoirSite n.zf).ext F → Mixed.FreeOn (reals N) U →
        ∃ g, MapCode N g ∧ Function.Surjective g ∧ (∀ i, {n | g n = i}.Finite) ∧
          Projection N U (genericFamily F) g := by
  intro N n F hf U mu fu
  have mo := models e h hc hg
  have hw : ((site h e.height).ext G).Countable := ((site h e.height).names_countable hm).image _
  have ram : RamseyDomain N := by
    intro X hX A ha hi
    simpa only [Set.empty_union] using
      over_reals_completely_ramsey e h hm hc hg X hX ∅ Set.finite_empty A ha hi
        (fun _ hi => hi.elim)
  exact surjective_recovery n.zf (hw.mono n.sub)
    (n.dependent mo.outer (mo.choice.dependentChoice mo.outer)) ram
    (over_reals_uniform e h hm hc hg) hf mu fu

end Collapse

end Idempotent_Ultrafilters.Universe
