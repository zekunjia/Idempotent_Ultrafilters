module

public import Idempotent_Ultrafilters.CollapseRamsey
public import Idempotent_Ultrafilters.ParameterPack
public import Idempotent_Ultrafilters.UniformTests

/-!
# Spreading truth from a given Mathias real

Truth in the full collapse can be tested in the smaller Mathias
extension. A condition in the given generic filter secures this test.
Removing its finite stem leaves a tail on which *every* infinite subset
in the full extension recovers the same truth after restoring the stem.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName

variable {M D : Set V} {K a : V} {G : Set (P K)}

private theorem secure (h : TransitiveZF M) {x : V} (hk : K ∈ M) (hx : x ∈ M)
    (ψ : Formula 3) {H : Set (Mathias.Condition M)} (hh : (Mathias.site h).GroundGeneric H)
    (ht : ψ.sat ((Mathias.site h).ext H) (Fin.cons (real (Mathias.path H)) (args K x))) :
    ∃ q ∈ H, ∀ J, (Mathias.site h).GroundGeneric J → q ∈ J →
      ψ.sat ((Mathias.site h).ext J) (Fin.cons (real (Mathias.path J)) (args K x)) := by
  let S := Mathias.site h
  obtain ⟨z,hz,ez⟩ := Mathias.path_name h
  let b : Env 3 := Fin.cons z (fun i : Fin 2 => S.standard (args K x i))
  have hb : ∀ i, b i ∈ M := Definable.cons_mem hz
    (fun i => S.standard_mem h (Definable.cons_mem (v := fun _ : Fin 1 => K) hx (fun _ => hk) i))
  have eq (J : Set (Mathias.Condition M)) (hj : S.GroundGeneric J) :
      (fun i => S.value J (b i)) = Fin.cons (real (Mathias.path J)) (args K x) := by
    funext i
    cases i using Fin.cases with
    | zero => exact ez J hj.1.inhabited
    | succ i => simp only [b,Fin.cons_succ,S.standard_value hj.1.inhabited]
  rw [← eq H hh] at ht
  obtain ⟨q,hq,e⟩ := (S.truth h hh ψ hb).mp ht
  refine ⟨q,hq,fun J hj hjq => ?_⟩
  rw [← eq J hj]
  exact (S.truth h hj ψ hb).mpr ⟨q,hjq,e⟩

theorem spread (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (ha : a ∈ K)
    {H : Set (Mathias.Condition ((site h (h.transitive e.height ha)).ext (trace a G)))}
    (hh : (Mathias.site (stage_zf e h hg ha)).GroundGeneric H)
    (hy : Mathias.path H ∈ reals ((site h e.height).ext G))
    (φ : Formula 2) {x : V} (hx : x ∈ (site h (h.transitive e.height ha)).ext (trace a G))
    (ht : φ.sat ((site h e.height).ext G) (args x (real (Mathias.path H)))) :
    let W := (site h e.height).ext G
    ∃ s : Set ℕ, s.Finite ∧ s ⊆ Mathias.path H ∧ ∃ B ∈ reals W,
      B ⊆ Mathias.path H ∧ B.Infinite ∧ (∀ i ∈ s, ∀ j ∈ B, i < j) ∧
      ∀ E ∈ reals W, E ⊆ B → E.Infinite → φ.sat W (args x (real (s ∪ E))) := by
  intro W
  let S := site h (h.transitive e.height ha)
  have ag := trace_generic h e.height (h.transitive e.height ha) (e.ordinal.subset_of_mem ha) hg
  have hn := stage_zf e h hg ha
  have dc := (S.full_choice h ag.1 hn hc).dependentChoice hn
  have hk := S.includes h ag.1 e.height
  let T := Mathias.site hn
  obtain ⟨ψ,spec⟩ := possible_formula φ
  have tr : ∀ J, T.GroundGeneric J → Mathias.path J ∈ reals W →
      (ψ.sat (T.ext J) (Fin.cons (real (Mathias.path J)) (args K x)) ↔
        φ.sat W (args x (real (Mathias.path J)))) := by
    intro J hj jr
    have sx := T.includes hn hj.1 hx
    have sy := Mathias.path_real hn hj
    exact (spec _ (T.generic_extension hn hj) K (T.includes hn hj.1 hk) x sx _ sy).trans
      (mathias_transfer e h hm hc hg ha hj jr φ x sx _ sy)
  obtain ⟨q,hq,fix⟩ := secure hn hk hx ψ hh ((tr H hh hy).mpr ht)
  have hw := (site h e.height).generic_extension h hg
  have hs := Two.finite_real hw q.fin
  have bounds := Mathias.path_bounds hh.1 hq
  let B := Mathias.path H \ q.s
  have bq : B ⊆ q.A := fun _ hj => (bounds.2 hj.1).resolve_left hj.2
  refine ⟨q.s,q.fin,bounds.1,B,diff_real hw hy hs,Set.sdiff_subset,
    (Mathias.path_infinite hn hh).sdiff q.fin,fun i hi j hj => q.lt i hi j (bq hj),?_⟩
  intro E he eb ei
  have ys : q.s ∪ E ⊆ Mathias.path H := Set.union_subset bounds.1 (eb.trans Set.sdiff_subset)
  have yi : (q.s ∪ E).Infinite := ei.mono Set.subset_union_right
  obtain ⟨J,hj,ej⟩ := Mathias.hereditary hn dc (Mathias.strong_sweep hn dc) hh ys yi
  have jq : q ∈ J := by
    rw [Mathias.mem_iff hn hj,ej]
    exact ⟨Set.subset_union_left,Set.union_subset_union_right _ (eb.trans bq)⟩
  have jr : Mathias.path J ∈ reals W := ej.symm ▸ union_real hw hs he
  have result := (tr J hj jr).mp (fix J hj jq)
  rwa [ej] at result

theorem spread_board (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (ha : a ∈ K)
    {H : Set (Mathias.Condition ((site h (h.transitive e.height ha)).ext (trace a G)))}
    (hh : (Mathias.site (stage_zf e h hg ha)).GroundGeneric H)
    (hy : Mathias.path H ∈ reals ((site h e.height).ext G))
    {A B p U : V}
    (ha' : A ∈ (site h (h.transitive e.height ha)).ext (trace a G))
    (hb : B ∈ (site h (h.transitive e.height ha)).ext (trace a G))
    (hp : p ∈ (site h (h.transitive e.height ha)).ext (trace a G))
    (hu : U ∈ (site h (h.transitive e.height ha)).ext (trace a G))
    (ht : Board.Admits ((site h e.height).ext G) A B p U (real (Mathias.path H))) :
    let W := (site h e.height).ext G
    ∃ s : Set ℕ, s.Finite ∧ s ⊆ Mathias.path H ∧ ∃ Y ∈ reals W,
      Y ⊆ Mathias.path H ∧ Y.Infinite ∧ (∀ i ∈ s, ∀ j ∈ Y, i < j) ∧
      ∀ E ∈ reals W, E ⊆ Y → E.Infinite → Board.Admits W A B p U (real (s ∪ E)) := by
  intro W
  have hn := stage_zf e h hg ha
  have hw := (site h e.height).generic_extension h hg
  have sub := trace_subset h e.height (h.transitive e.height ha) hg
  have named := Board.admits_named hw hn sub ha' hb hp hu
  obtain ⟨x,hx,φ,spec⟩ := pack_named hw hn.empty
    (fun _ hy _ hz => ordered_mem hn hy.2 hz.2) named
  obtain ⟨s,fs,ss,Y,hY,ys,yi,lt,all⟩ := spread e h hm hc hg ha hh hy φ hx.2 ((spec _ hy).mp ht)
  refine ⟨s,fs,ss,Y,hY,ys,yi,lt,fun E he ey ei => ?_⟩
  exact (spec _ (union_real hw (Two.finite_real hw fs) he)).mpr (all E he ey ei)

end Idempotent_Ultrafilters.Universe.Collapse
