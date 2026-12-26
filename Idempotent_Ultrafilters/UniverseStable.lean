module

public import Idempotent_Ultrafilters.UniverseMaximal

/-! # The product of a stable filter with an extension -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V} {F U : Mixed.Family} {A B : Set ℕ}

theorem trace_mono (h : TransitiveZF M) (hu : FreeBase (reals M) U)
    (hb : B ∈ reals M) (ha : A ⊆ B) : traceOf U A ⊆ traceOf U B :=
  fun n hn => hu.upward hn (shift_mem h hb n) (fun _ hx => ha hx)

theorem trace_inter (h : TransitiveZF M) (hu : FreeBase (reals M) U)
    (ha : A ∈ reals M) (hb : B ∈ reals M) :
    traceOf U (A ∩ B) = traceOf U A ∩ traceOf U B := by
  ext n
  exact ⟨fun e => ⟨trace_mono h hu ha Set.inter_subset_left e,
    trace_mono h hu hb Set.inter_subset_right e⟩,
    fun e => hu.inter e.1 e.2⟩

theorem stable_into (h : TransitiveZF M) (hf : FreeBase (reals M) F) (hs : Stable F)
    (hm : family U ∈ M) (he : F ⊆ U) : F ⊆ product (reals M) F U :=
  fun _ ha => ⟨hf.subset ha,hf.upward (hs _ ha) (trace_mem h hm (hf.subset ha))
    (fun _ hn => he hn)⟩

theorem product_base (h : TransitiveZF M) (hf : FreeBase (reals M) F) (hs : Stable F)
    (hm : family U ∈ M) (hu : FreeBase (reals M) U) (he : F ⊆ U) :
    FreeBase (reals M) (product (reals M) F U) where
  subset := fun _ e => e.1
  univ := stable_into h hf hs hm he hf.univ
  empty := by
    intro e
    have r : traceOf U ∅ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ => hu.empty
    exact hf.empty (r ▸ e.2)
  upward := fun e hy s => ⟨hy,hf.upward e.2 (trace_mem h hm hy) (trace_mono h hu hy s)⟩
  inter := by
    intro X Y hx hy
    refine ⟨inter_mem_reals h hx.1 hy.1,?_⟩
    rw [trace_inter h hu hx.1 hy.1]
    exact hf.inter hx.2 hy.2
  tails := fun n => stable_into h hf hs hm he (hf.tails n)

theorem product_stable (h : TransitiveZF M) (hf : FreeBase (reals M) F) (hs : Stable F)
    (hm : family U ∈ M) (he : F ⊆ U) : Stable (product (reals M) F U) := by
  intro A ha
  have e : traceOf (product (reals M) F U) A = traceOf F (traceOf U A) := by
    ext n
    change shift A n ∈ reals M ∧ traceOf U (shift A n) ∈ F ↔ shift (traceOf U A) n ∈ F
    rw [shift_trace,and_iff_right (shift_mem h ha.1 n)]
  rw [e]
  exact stable_into h hf hs hm he (hs _ ha.2)

def MaximalStable (M : Set V) (F : Mixed.Family) :=
  ∀ G, family G ∈ M → FreeBase (reals M) G → Stable G → F ⊆ G → G ⊆ F

theorem absorbs (h : TransitiveZF M) (hfm : family F ∈ M)
    (hf : FreeBase (reals M) F) (hs : Stable F) (hx : MaximalStable M F)
    (hm : family U ∈ M) (hu : FreeBase (reals M) U) (he : F ⊆ U) :
    product (reals M) F U ⊆ F :=
  hx _ (product_mem h hfm hm) (product_base h hf hs hm hu he)
    (product_stable h hf hs hm he) (stable_into h hf hs hm he)

end Idempotent_Ultrafilters.Universe
