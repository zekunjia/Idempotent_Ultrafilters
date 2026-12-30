module

public import Idempotent_Ultrafilters.FefermanLabelAllowed
public import Idempotent_Ultrafilters.RawFullChoice

/-! # A finite-row extension lies in the finite-stage real model

Encode the generic of the smaller site by a single real, using the
ground enumeration of all conditions. The evaluation theorem then puts
the whole smaller extension in the model, not just its real domain.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman

open ForcingName Collapse

variable {M : Set V} {h : TransitiveZF M} {G : Set (P rows)} {a : V}

theorem stage_inside (hg : (cohen h).GroundGeneric G) (hl : M = RelativeL.build M ∅)
    (fa : FiniteV a) (sa : a ⊆ rows) : stage h G fa sa ⊆ model h G := by
  let S := site h (stage_mem h fa sa)
  let W := S.ext (trace a G)
  let N := model h G
  have v := stage_generic h hg fa sa
  have w : TransitiveZF W := S.generic_extension h v
  have z : TransitiveZF N := zf h hg
  have inc := lower h hg hl
  have m : S.labels (trace a G) ∈ W := S.generic_mem h v.1
  have s : S.labels (trace a G) ⊆ (cohen h).carrier := by
    intro x hx
    obtain ⟨⟨q,p,hp,e⟩,rfl⟩ := ZFSet.mem_range.mp hx
    exact ((cohen h).elements _).mpr ⟨p,e.symm⟩
  obtain ⟨f,mf,fn,onto⟩ := small h
  let E := {i : ℕ | applyGraph f (nat i) ∈ S.labels (trace a G)}
  have e : E ∈ reals N := by
    apply finite_real h hg fa sa
    have t := (Term.param (S.includes h v.1 mf)).app ((first W 0).num w) w (fun _ _ => fn)
    exact (realAbstraction w (fun _ : Env 0 => fun i =>
      applyGraph f (nat i) ∈ S.labels (trace a G)) (t.mem (Term.param m))).closed
        Fin.elim0 (fun i => Fin.elim0 i)
  apply S.minimal h z inc
  change S.labels (trace a G) ∈ N
  have t := (Term.param (inc mf)).app ((first N 0).num z) z (fun _ _ => fn)
  obtain ⟨D,mD,eq⟩ := t.image z (mem_reals.mp e)
  suffices D = S.labels (trace a G) by rwa [← this]
  apply ZFSet.ext
  intro x
  rw [eq]
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨i,hi,rfl⟩ := mem_real_iff.mp hu
    simp only [num_nat]
    exact hi
  · intro hx
    obtain ⟨i,hi⟩ := onto x (s hx)
    refine ⟨nat i,mem_real.mpr (show applyGraph f (nat i) ∈ _ by rwa [fn.apply_eq hi]),?_⟩
    simpa only [num_nat] using fn.apply_eq hi

theorem stage_order (hg : (cohen h).GroundGeneric G) (hc : InternalChoice M)
    (fa : FiniteV a) (sa : a ⊆ rows) :
    ∃ L ∈ stage h G fa sa, IndexOrder (model h G) (family (reals (stage h G fa sa))) L := by
  have z := stage_zf h hg fa sa
  have w := (site h (stage_mem h fa sa)).full_choice h (stage_generic h hg fa sa).1 z hc
  obtain ⟨L,m,d⟩ := w.wellOrder z (reals_mem z)
  exact ⟨L,m,d.upward z (reals_mem z) m⟩

end Idempotent_Ultrafilters.Universe.Feferman
