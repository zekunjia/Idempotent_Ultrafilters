module

public import Idempotent_Ultrafilters.MassHit

/-! # Volume bounds from finite partitions in generic filters -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Space

open ForcingName
open scoped Classical

variable {M : Set V} (d : Space M) {u : V} {ι : Type*}

theorem constant_event {A : V} (a : A ∈ d.C) : d.Event (constant A) :=
  ⟨constant_mem d.model (d.model.transitive d.alg.family a),
    constant_stream d.model d.alg d.charge a⟩

theorem hit_total {H : Set d.P} (hg : d.site.GroundGeneric H) :
    d.Hit H (constant d.X) := by
  obtain ⟨p,hp⟩ := hg.1.inhabited
  refine ⟨p,hp,Below.of_subset d.model d.charge (fun i => ?_)⟩
  rw [readAt_constant]
  exact d.alg.sub _ ((d.unpack p).stream.2.1 i)

theorem volume_le_cover (hm : M.Countable) (hu : d.Event u)
    (B : ι → V) (F : Finset ι) (ev : ∀ i, d.Event (B i))
    (cover : ∀ H, d.site.GroundGeneric H → d.Hit H u → ∃ i ∈ F, d.Hit H (B i)) :
    volume d.w u ≤ ∑ i ∈ F, volume d.w (B i) := by
  induction F using Finset.induction_on generalizing u with
  | empty =>
    rw [Finset.sum_empty]
    apply le_of_not_gt
    intro pos
    obtain ⟨H,hg,h⟩ := d.exists_hit hm hu pos
    obtain ⟨i,m,_⟩ := cover H hg h
    exact Finset.notMem_empty i m
  | @insert i F hi ih =>
    have a := hu.meet (ev i)
    have b := hu.diff (ev i)
    have eq := hu.2.partition (ev i).2 d.model d.alg d.charge a.2 b.2
      (readAt_meet _ _) (readAt_diff _ _)
    rw [eq,Finset.sum_insert hi]
    refine add_le_add ((Below.meet_right d.model d.charge _ _).mono
      d.model d.alg d.charge a.2 (ev i).2) (ih b ?_)
    intro H hg hit
    obtain ⟨h,n⟩ := (d.hit_diff hg hu (ev i)).mp hit
    obtain ⟨j,m,y⟩ := cover H hg h
    exact ⟨j,(Finset.mem_insert.mp m).resolve_left (by rintro rfl; contradiction),y⟩

/-- A name has fair law if the mass of every specified finite string
of initial digits is precisely its dyadic weight. -/
def Fair (t : ℕ → V) :=
  ∀ n (b : Fin n → Bool), ∃ v, d.Event v ∧ volume d.w v = 1 / 2 ^ n ∧
    ∀ H, d.site.GroundGeneric H →
      (d.Hit H v ↔ ∀ i, (d.Hit H (t (i : Fin n).val) ↔ b i = true))

theorem volume_le_words (hm : M.Countable) (hu : d.Event u) {t : ℕ → V}
    (law : d.Fair t) (n : ℕ) (F : Finset (Fin n → Bool))
    (accept : ∀ H, d.site.GroundGeneric H → d.Hit H u →
      ∃ b ∈ F, ∀ i, d.Hit H (t (i : Fin n).val) ↔ b i = true) :
    volume d.w u ≤ F.card / (2 : ℝ) ^ n := by
  choose a ha ea ra using law n
  apply (d.volume_le_cover hm hu a F ha (fun H hg hit => by
    obtain ⟨b,hb,m⟩ := accept H hg hit
    exact ⟨b,hb,(ra b H hg).mpr m⟩)).trans
  simp only [ea,Finset.sum_const,nsmul_eq_mul,mul_one_div,le_refl]

end Idempotent_Ultrafilters.Universe.Mass.Space
