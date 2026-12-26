module

public import Idempotent_Ultrafilters.UniverseLogic
public import Idempotent_Ultrafilters.UniverseReals

/-!
# Transitive collapse of a membership substructure

Collapse is defined for any external collection of sets, using only
the predecessors of each individual set. Relative extensionality
then ensures that it identifies no two members of the collection.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

open Universe

noncomputable def collapse (S : Set V) : V → V :=
  ZFSet.mem_wf.fix fun x ih =>
    ZFSet.range fun y : {z : V // z ∈ ZFSet.sep (· ∈ S) x} =>
      ih y.val (ZFSet.mem_sep.mp y.property).1

def Separating (S : Set V) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ z ∈ S, ¬(z ∈ x ↔ z ∈ y)

variable {S D : Set V} {x y z : V}

theorem mem_collapse : z ∈ collapse S x ↔ ∃ y ∈ S, y ∈ x ∧ collapse S y = z := by
  unfold collapse
  rw [WellFounded.fix_eq,ZFSet.mem_range]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨hx,hs⟩ := ZFSet.mem_sep.mp y.property
    exact ⟨y.val,hs,hx,hy⟩
  · rintro ⟨y,hs,hx,hy⟩
    exact ⟨⟨y,ZFSet.mem_sep.mpr ⟨hx,hs⟩⟩,hy⟩

theorem collapse_of_mem (hx : x ∈ S) (he : x ∈ y) : collapse S x ∈ collapse S y :=
  mem_collapse.mpr ⟨x,hx,he,rfl⟩

theorem collapse_inj (hs : Separating S) : Set.InjOn (collapse S) S := by
  intro x hx y hy e
  induction x using ZFSet.inductionOn generalizing y with
  | h x ih =>
    by_contra ne
    obtain ⟨z,hz,hn⟩ := hs x hx y hy ne
    apply hn
    constructor
    · intro hzx
      have hm := collapse_of_mem hz hzx
      rw [e] at hm
      obtain ⟨w,hw,hwy,hwz⟩ := mem_collapse.mp hm
      rwa [ih z hzx hz hw hwz.symm]
    · intro hzy
      have hm := collapse_of_mem hz hzy
      rw [← e] at hm
      obtain ⟨w,hw,hwx,hwz⟩ := mem_collapse.mp hm
      rwa [← ih w hwx hw hz hwz]

theorem collapse_mem (hs : Separating S) (hx : x ∈ S) :
    collapse S x ∈ collapse S y ↔ x ∈ y := by
  refine ⟨?_,collapse_of_mem hx⟩
  intro he
  obtain ⟨z,hz,hzy,ez⟩ := mem_collapse.mp he
  rwa [← collapse_inj hs hz hx ez]

theorem collapse_image_transitive (hd : ∀ x ∈ D, ∀ y ∈ x, y ∈ D) :
    ∀ x ∈ collapse S '' (S ∩ D), ∀ y ∈ x, y ∈ collapse S '' (S ∩ D) := by
  rintro _ ⟨x,⟨_,hx⟩,rfl⟩ y hy
  obtain ⟨z,hz,hzx,ez⟩ := mem_collapse.mp hy
  exact ⟨z,⟨hz,hd x hx z hzx⟩,ez⟩

theorem collapse_fixed (hx : ∀ y ∈ x, y ∈ S ∧ collapse S y = y) : collapse S x = x := by
  apply ZFSet.ext
  intro z
  rw [mem_collapse]
  constructor
  · rintro ⟨y,_,hy,rfl⟩
    rwa [(hx y hy).2]
  · exact fun hz => ⟨z,(hx z hz).1,hz,(hx z hz).2⟩

theorem collapse_nat_of_domain (D : Set V) (tr : ∀ x ∈ D, ∀ y ∈ x, y ∈ D)
    (hs : ∀ n, nat n ∈ D → nat n ∈ S) (n : ℕ) (hn : nat n ∈ D) :
    collapse S (nat n) = nat n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    apply collapse_fixed
    intro y hy
    obtain ⟨m,hm,rfl⟩ := mem_nat_iff.mp hy
    have e := tr _ hn _ hy
    exact ⟨hs m e,ih m hm e⟩

theorem collapse_real_of_domain (D : Set V) (tr : ∀ x ∈ D, ∀ y ∈ x, y ∈ D)
    (hs : ∀ n, nat n ∈ D → nat n ∈ S) (X : Set ℕ) (hx : real X ∈ D) :
    collapse S (real X) = real X := by
  apply collapse_fixed
  intro y hy
  obtain ⟨m,_,rfl⟩ := mem_real_iff.mp hy
  have e := tr _ hx _ hy
  exact ⟨hs m e,collapse_nat_of_domain D tr hs m e⟩

theorem collapse_nat (hs : ∀ n, nat n ∈ S) (n : ℕ) : collapse S (nat n) = nat n :=
  collapse_nat_of_domain Set.univ (fun _ _ _ _ => trivial) (fun i _ => hs i) n trivial

theorem collapse_real (hs : ∀ n, nat n ∈ S) (X : Set ℕ) : collapse S (real X) = real X :=
  collapse_real_of_domain Set.univ (fun _ _ _ _ => trivial) (fun i _ => hs i) X trivial

end Idempotent_Ultrafilters.Constructible
