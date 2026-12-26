module

public import Idempotent_Ultrafilters.CollapseMassPower

/-! # Transferring enumerability of internal power sets along covers -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {N W : Set V} {A C : V}

/-- A cover need not have range contained in the target. Its direct
image operation, restricted to the target, recovers each internal
subset from its internal preimage. -/
theorem SmallSet.power_of_cover (h : TransitiveZF N) (hw : TransitiveZF W)
    (sub : N ⊆ W) (ma : A ∈ N) (mc : C ∈ N) (small : SmallSet W (internalPower N C))
    {f : V → V} (hf : Endomap N f) (cover : ∀ a ∈ A, ∃ x ∈ C, f x = a) :
    SmallSet W (internalPower N A) := by
  let direct (Y : V) := ZFSet.sep (fun a => ∃ x ∈ Y, f x = a) A
  have hd : Endomap N direct := by
    intro k y hy
    apply (Term.param ma).comprehend h (fun v a => ∃ x ∈ y v, f x = a)
    apply Tower.bex h hy.weaken
    exact (hf (first N (k+1))).eq (first N k).weaken
  obtain ⟨g,mg,func,graph⟩ := hd.graph h (internalPower_mem h mc)
  apply small.of_cover hw (sub mg) func
  intro B hb
  obtain ⟨mb,ba⟩ := mem_internalPower.mp hb
  obtain ⟨Y,my,ey⟩ := ((hf (first N 0)).mem (Term.param mb)).separate h mc
  have hy : Y ∈ internalPower N C := mem_internalPower.mpr ⟨my,fun _ m => ((ey _).mp m).1⟩
  have eq : direct Y = B := by
    ext a
    unfold direct
    rw [ZFSet.mem_sep]
    constructor
    · rintro ⟨_,x,hx,rfl⟩
      exact ((ey _).mp hx).2
    · intro m
      obtain ⟨x,hx,rfl⟩ := cover _ (ba m)
      exact ⟨ba m,x,(ey _).mpr ⟨hx,m⟩,rfl⟩
  exact ⟨Y,hy,eq ▸ graph Y hy⟩

namespace Collapse

variable {M D : Set V} {K : V} {G : Set (P K)}

theorem small_power_of_cover (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (m : Intermediate e h G N) (ma : A ∈ N)
    (cov : ∃ C ∈ D, ∃ f : V → V, Endomap N f ∧ ∀ a ∈ A, ∃ x ∈ C, f x = a) :
    SmallSet ((site h e.height).ext G) (internalPower N A) := by
  obtain ⟨C,mc,f,hf,cover⟩ := cov
  exact SmallSet.power_of_cover m.zf ((site h e.height).generic_extension h hg)
    (m.sub hg) ma (m.base (e.part mc)) (small_power e h hc hg m mc) hf cover

end Collapse

end Idempotent_Ultrafilters.Universe
