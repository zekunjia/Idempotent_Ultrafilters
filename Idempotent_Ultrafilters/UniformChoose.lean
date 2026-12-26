module

public import Idempotent_Ultrafilters.UniformReach

/-! # A single internal graph selecting compatible witnesses -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Board
variable {A B p U X H : V}

namespace Schedule
variable (L : Schedule M) {r s : V} {n : ℕ}

def Chosen (X H : V) :=
  H ⊆ L.A ∧ ∀ b ∈ L.A, (b ∈ H ↔ L.Reaches X b)

theorem chosen_def (h : TransitiveZF M) :
    Definable M (fun v : Env 2 => L.Chosen (v 0) (v 1)) := by
  apply (subset_test h (first M 0).weaken (Term.param L.hA)).and
  apply Tower.ball h (Term.param L.hA)
  exact ((first M 2).mem (first M 0).weaken.weaken).iff
    (L.reach_def h (first M 1).weaken (first M 2))

theorem chosen_exists (h : TransitiveZF M) (hx : X ∈ M) : ∃ H ∈ M, L.Chosen X H := by
  obtain ⟨H,hH,e⟩ := (L.reach_def h (Term.param hx) (first M 0)).separate h L.hA
  exact ⟨H,hH,fun _ a => ((e _).mp a).1,fun b hb => (e b).trans (and_iff_right hb)⟩

theorem succeeds (h : TransitiveZF M) (hc : Closed M L.A L.B L.p L.U)
    (hx : X ∈ M) (hs : X ⊆ ZFSet.omega) (ha : Admits M L.A L.B L.p L.U X)
    (sub : ∀ d ∈ L.B, d ⊆ L.A) (hh : H ∈ M) (he : L.Chosen X H) :
    Covers L.A L.B L.p H ∧ Reads L.U H X := by
  obtain ⟨f,hz,hg,hf⟩ := L.path ha
  have mem (b) (hb : b ∈ L.A) : b ∈ H ↔ ∃ i, b ⊆ f i :=
    (he.2 b hb).trans (L.reach_iff h hz hg hf b)
  have fm (i) := (mem _ (L.good_mem (hg i))).mpr ⟨i,fun _ ht => ht⟩
  have ok (i : ℕ) : L.OK X i (f i) (f (i+1)) := by
    obtain ⟨_,_,ho,_⟩ := hf i
    exact ho
  have mono (i j : ℕ) (e : i ≤ j) : f i ⊆ f j := by
    induction j, e using Nat.le_induction with
    | base => exact fun _ ht => ht
    | succ j _ ih => exact fun _ ht => (ok j).1 (ih ht)
  have cov : Covers L.A L.B L.p H := by
    refine ⟨he.1,hz ▸ fm 0,?_,?_,?_⟩
    · intro a aH b bA ba
      obtain ⟨i,ei⟩ := (mem a (he.1 aH)).mp aH
      exact (mem b bA).mpr ⟨i,fun _ e => ei (ba e)⟩
    · intro a aH b bH
      obtain ⟨i,ei⟩ := (mem a (he.1 aH)).mp aH
      obtain ⟨j,ej⟩ := (mem b (he.1 bH)).mp bH
      exact ⟨_,fm (max i j),fun _ t => mono i _ (le_max_left i j) (ei t),
        fun _ t => mono j _ (le_max_right i j) (ej t)⟩
    · intro d hd
      obtain ⟨i,eq⟩ := L.eb d hd
      have e := (ok i).2.2
      rw [eq] at e
      obtain ⟨z,hz',ez⟩ := e hd
      exact ⟨z,(mem _ (sub d hd hz')).mpr ⟨i+1,ez⟩,hz'⟩
  refine ⟨cov,hc _ hx hs _ hh cov ?_⟩
  intro b hb
  obtain ⟨i,ei⟩ := (mem _ (he.1 hb)).mp hb
  obtain ⟨J,hj,c,r,m⟩ := hg i
  exact ⟨J,hj,c,r,c.2.2.1 _ m _ (he.1 hb) ei⟩

theorem graph (h : TransitiveZF M) :
    ∃ g ∈ M, Functional g ∧ ∀ X ∈ reals M, ∃ H ∈ M, L.Chosen (real X) H ∧
      ZFSet.pair (real X) H ∈ g := by
  obtain ⟨B,hb,eb⟩ := h.power _ L.hA
  obtain ⟨g,hg,eg⟩ := relation_set h (reals_mem h) hb (R := L.Chosen) (L.chosen_def h)
  have test {x y} (hy : ZFSet.pair x y ∈ g) : L.Chosen x y := by
    obtain ⟨a,_,b,_,e,eq⟩ := (eg _).mp hy
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    exact e
  refine ⟨g,hg,?_,?_⟩
  · intro x y z ey ez
    have a := test ey
    have b := test ez
    exact ZFSet.ext fun r =>
      ⟨fun e => (b.2 r (a.1 e)).mpr ((a.2 r (a.1 e)).mp e),
       fun e => (a.2 r (b.1 e)).mpr ((b.2 r (b.1 e)).mp e)⟩
  · intro X hX
    obtain ⟨H,hH,e⟩ := L.chosen_exists h hX
    exact ⟨H,hH,e,(eg _).mpr ⟨_,mem_family.mpr hX,_,(eb H).mpr ⟨hH,e.1⟩,e,rfl⟩⟩

end Schedule

end Board

end Idempotent_Ultrafilters.Universe
