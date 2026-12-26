module

public import Idempotent_Ultrafilters.ComparisonExactPoles
public import Idempotent_Ultrafilters.TransferExtraTest

/-! # Comparison for every admissible parameter of the record family -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName RelativeL Set Words Arrays

variable {M D : Set V} {K : V} {G : Set (P K)}

/-- Only the top test in the ambient universe is needed.  In particular,
the test is not required to mention occurrences or their supports. -/
def RecordParameter (W : Set V) (K : V) (R : Words.Family) (z : Set ℕ) :=
  ∃ δ ∈ W, δ.IsOrdinal ∧ ∃ φ : Formula 3, ∀ c ∈ reals W,
    c ∈ serials R ↔ topTest (overPair W z c) K φ (Fin.cons (real c) (args δ (real z)))

theorem record_parameter (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hl : build M ∅ = M)
    (hg : (site h e.height).GroundGeneric G) :
    let W := (site h e.height).ext G
    ∀ R : Words.Family, Internal (overReals W) R → ∃ z ∈ reals W, RecordParameter W K R z := by
  intro W R t
  have hw := (site h e.height).generic_extension h hg
  obtain ⟨φ,f⟩ := absolute_test e h hm hc hl hg
  obtain ⟨z,mz,δ,md,od,u⟩ := f _ (t.serials_mem (least_reals hw).zf)
  exact ⟨z,mz,δ,md,od,φ,fun c mc =>
    mem_family.symm.trans (u c mc W hw Subset.rfl (fun _ a _ => a) mz mc)⟩

theorem Intermediate.compare_records {e : InaccessibleCut M D K} {h : TransitiveZF M}
    {B : Set V} (m : Intermediate e h G B) (hm : M.Countable) (hc : InternalChoice M)
    (hl : build M ∅ = M) (hg : (site h e.height).GroundGeneric G) :
    let W := (site h e.height).ext G
    ∀ R : Words.Family, Internal (overReals W) R → Coherent R → Arrays.Total (overReals W) R →
      ∀ z ∈ reals B, RecordParameter W K R z →
      ∀ A ∈ reals B, ∀ w, family w ∈ B → Mixed.FreeOn (reals B) w →
        ∃! t : Bool, ∀ X ∈ reals W, Pseudo w X → SoundOn R (mask A) t X := by
  intro W R int co tot z bz test A ba w wb wf
  obtain ⟨δ,md,od,φ,read⟩ := test
  have hw : TransitiveZF W := (site h e.height).generic_extension h hg
  have n := least_reals hw
  have i : Internal W R := by
    obtain ⟨x,mx,r⟩ := int
    exact ⟨x,n.sub mx,r⟩
  have sub := m.sub hg
  have bd := ((site h e.height).ordinals h hg.1 δ od).mp md
  have mz : z ∈ reals W := sub bz
  have sat (c) (mc : c ∈ reals W) : c ∈ serials R ↔
      φ.sat W (Fin.cons (real c) (args δ (real z))) := by
    have ho := (e.ordinals _).mpr ⟨e.core.infinity,omega_ordinal⟩
    have j : Intermediate e h G (overPair W z c) :=
      (bounded_intermediate e h hc hl hg ho (SeedCode.zip_mem hw mz mc) (real_subset_omega _)).1
    obtain ⟨a,b⟩ := overPair_reals hw mz mc
    exact (read c mc).trans (j.top_iff hm hc hg φ
      (Definable.cons_mem b (Definable.cons_mem a (fun _ => j.base bd))))
  have tests := Arrays.Serial.named_section hw m.zf sub bz (m.base bd) ba i sat
  obtain ⟨x,mx,ψ,f⟩ := tests false
  obtain ⟨y,my,χ,t⟩ := tests true
  obtain ⟨a,ha,below⟩ := m.below
  have ne := pseudo_below e h hc hg ha m.zf below w wb wf
  have sa : reals (overReals W) = reals W := n.same
  have ma : A ∈ reals (overReals W) := sa.symm ▸ (show A ∈ reals W from sub ba)
  rw [← sa] at ne ⊢
  refine uniform_bit n.zf int co tot ma ne ?_
  rw [sa]
  intro X nx Y ny px py fx ty
  simp only [Pole,sa] at fx ty
  obtain ⟨P,wp,Q,wq,ep,eq,inf⟩ := m.compare_formula hm hc hg w wb wf x mx y my ψ χ
    X nx Y ny px py ((f X nx).mp fx) ((t Y ny).mp ty)
  obtain ⟨Z,nz,oz,qz⟩ := (t Q wq).mpr eq
  exact (f P wp).mpr ep Z nz oz (inf.mono (inter_subset_inter Subset.rfl qz))

/-- Every bounded-parameter inner model containing the membership
parameter works, regardless of how that parameter was obtained. -/
theorem array_comparison_any (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hl : build M ∅ = M)
    (hg : (site h e.height).GroundGeneric G) {a b : V}
    (ha : a ∈ K) (mb : b ∈ (site h e.height).ext G) (sb : b ⊆ a) :
    let W := (site h e.height).ext G
    let B := overSubset W a b
    ∀ R : Words.Family, Internal (overReals W) R → Coherent R → Arrays.Total (overReals W) R →
      ∀ z ∈ reals B, RecordParameter W K R z →
      ∀ A ∈ reals B, ∀ w, family w ∈ B → Mixed.FreeOn (reals B) w →
        ∃! t : Bool, ∀ X ∈ reals W, Pseudo w X → SoundOn R (mask A) t X :=
  (bounded_intermediate e h hc hl hg ha mb sb).1.compare_records hm hc hl hg

end Idempotent_Ultrafilters.Universe.Collapse
