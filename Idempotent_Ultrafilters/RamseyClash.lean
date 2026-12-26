module

public import Idempotent_Ultrafilters.RamseyReject
public import Idempotent_Ultrafilters.UniverseTwo

/-!
# Incompatibility of uniform rejection with freeness

Two internal inputs have infinitely many common selected centers, and
their two neighborhoods cover a tail. A generic through the intersection
would reject both neighborhoods, contradicting the tail cover.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V}

theorem reach_real (h : TransitiveZF M) {D B : Set ℕ}
    (hd : D ∈ reals M) (hb : B ∈ reals M) :
    Words.reach (Words.band D) B ∈ reals M := by
  have d : RealTerm M (fun _ : Env 0 => D) := Term.param hd
  have b : RealTerm M (fun _ : Env 0 => B) := Term.param hb
  exact (reach_term h d b).closed Fin.elim0 (fun i => Fin.elim0 i)

theorem free_tail_cover (h : TransitiveZF M) {U : Mixed.Family}
    (hu : Mixed.FreeOn (reals M) U) {A B : Set ℕ} (ha : A ∈ reals M) (hb : B ∈ reals M)
    {b : ℕ} (he : ∀ n : ℕ, b ≤ n → n ∈ A ∪ B) : A ∈ U ∨ B ∈ U := by
  obtain ⟨C,hc,hs⟩ := free_avoid hu (fun i => {i}) b
    (fun i _ => Two.finite_real h (finite_singleton i)) (fun i _ => hu.free i)
  apply free_union hu ha hb
  exact hu.upward hc (union_real h ha hb)
    (fun n hn => he n (le_of_not_gt fun e => hs n hn n e rfl))

theorem no_bad_table (h : TransitiveZF M) (hm : M.Countable) (hc : DependentChoice M)
    {x : V} {Z : Set ℕ} (hz : Z ∈ reals M) (hi : Z.Infinite)
    (hf : ∀ G, Generic G → Z ∈ genericFamily G → Mixed.FreeOn (reals M) (readFamily h x G))
    {t : Words.Table} (ht : family {s ∈ reals M | t s} ∈ M)
    (hs : ∀ D ∈ reals M, D ⊆ Z → D.Infinite →
      Words.selected t D ∈ reals M ∧ Bad h x D (Words.selected t D)) : False := by
  obtain ⟨D,hd,E,he,sd,se,id',ie,hboth,_,hcover⟩ :=
    two_inputs h hc hz hi ht (fun A ha sa ia => (hs A ha sa ia).2.2.1)
  obtain ⟨hd',bd⟩ := hs D hd sd id'
  obtain ⟨he',be⟩ := hs E he se ie
  let p : Reservoir M := ⟨_,inter_mem_reals h hd' he',hboth⟩
  obtain ⟨G,hg,hp⟩ := exists_generic hm p
  have hg' := hg.free h
  have hcap : Words.selected t D ∩ Words.selected t E ∈ genericFamily G := ⟨p,hp,rfl⟩
  have hD := hg'.upward hcap hd' inter_subset_left
  have hE := hg'.upward hcap he' inter_subset_right
  have hu := hf G hg (hg'.upward hD hz (bd.1.trans sd))
  exact (free_tail_cover h hu (reach_real h hd hd') (reach_real h he he') hcover).elim
    (bd.2.2 G hg hD) (be.2.2 G hg hE)

end Idempotent_Ultrafilters.Universe
