module

public import Idempotent_Ultrafilters.UniverseTwoPath
public import Idempotent_Ultrafilters.GalvinDomain

/-!
# From internal acceptance to arbitrary infinite subsets

An external infinite set avoiding every pattern gives a branch of
finite bad prefixes. Well-foundedness absoluteness and internal dependent
choice yield a coded branch, whose union is then an internal counterexample.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V}

/-- A non-well-founded coded relation has a descending sequence coded in
the model. The original non-well-founded part need not belong to it. -/
theorem internal_descent (h : TransitiveZF M) (hc : DependentChoice M)
    {A R : V} (ha : A ∈ M) (hr : R ∈ M) {C : Set V}
    (sub : ∀ x ∈ C, x ∈ A) (hne : C.Nonempty)
    (child : ∀ x ∈ C, ∃ y ∈ C, ZFSet.pair y x ∈ R) :
    ∃ u : ℕ → V, omegaGraph u ∈ M ∧ (∀ i, u i ∈ A) ∧
      ∀ i, ZFSet.pair (u (i+1)) (u i) ∈ R := by
  have bad : ¬ ∀ B ∈ M, B ⊆ A → (∃ x, x ∈ B) →
      ∃ x ∈ B, ∀ y ∈ B, ZFSet.pair y x ∉ R := by
    intro hi
    obtain ⟨x,hx,hm⟩ := external_minimal h ha hr hi C sub hne
    obtain ⟨y,hy,e⟩ := child x hx
    exact hm y hy e
  push Not at bad
  obtain ⟨B,hb,sb,⟨x,hx⟩,next⟩ := bad
  obtain ⟨D,hd,ed⟩ := relation_set h hb hb (R := fun a b => ZFSet.pair b a ∈ R)
    ((Term.param hr).relation (first M 0).weaken (first M 1) h)
  have serial : Serial B D := by
    intro z hz
    obtain ⟨y,hy,e⟩ := next z hz
    exact ⟨y,hy,(ed _).mpr ⟨_,hz,_,hy,e,rfl⟩⟩
  obtain ⟨u,hu,_,mem,step⟩ := hc B hb D hd serial x hx
  refine ⟨u,hu,fun i => sb (mem i),fun i => ?_⟩
  obtain ⟨a,_,b,_,e,ep⟩ := (ed _).mp (step i)
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp ep
  exact e

namespace Galvin

private theorem segment (h : TransitiveZF M) {k : ℕ}
    {a : Env k → Set ℕ} {n : Env k → ℕ} (ha : RealTerm M a) (hn : Number M n) :
    RealTerm M (fun v => a v ∩ Iio (n v)) := by
  have i := (first M k).num h
  exact realAbstraction h (fun v j => j ∈ a v ∧ j < n v)
    ((FilterTest.digit i ha.weaken).and ((i.mem hn.lift).congr fun _ _ => nat_mem))

private def Avoid (F : Mixed.Family) (s A : Set ℕ) :=
  ∀ n : ℕ, s ∪ (A ∩ Iio n) ∉ F

private theorem avoid_mem (h : TransitiveZF M) {F : Mixed.Family} (hf : family F ∈ M)
    {s A : Set ℕ} (hs : s ∈ reals M) (ha : A ∈ reals M) :
    family {X ∈ reals M | X ⊆ A ∧ Avoid F s X} ∈ M := by
  apply byRule h
  have x := (first M 0).toReal h
  have a : RealTerm M (fun _ : Env 1 => A) := Term.param ha
  have t : RealTerm M (fun _ : Env 2 => s) := Term.param hs
  apply (subsetReal h x a).and
  unfold Avoid
  apply allNat h
  have r := Ramp.join h t (segment h x.weaken ((first M 1).num h))
  exact (r.mem (Term.param hf)).neg.congr fun _ _ => not_congr mem_family

private def Longer (Y X : Set ℕ) :=
  ∃ n ∈ Y, X = Y ∩ Iio n

private theorem longer_relation (h : TransitiveZF M) :
    ∃ R ∈ M, ∀ (X Y : Set ℕ), X ∈ reals M → Y ∈ reals M →
      (ZFSet.pair (real Y) (real X) ∈ R ↔ Longer Y X) := by
  have hd : Definable M (fun v : Env 2 => Longer (asReal (v 0)) (asReal (v 1))) := by
    unfold Longer
    apply exNat h
    have y := ((first M 1).toReal h).weaken
    have x := ((first M 0).toReal h).weaken.weaken
    have n := (first M 2).num h
    exact (FilterTest.digit n y).and ((x.eq (segment h y n)).congr fun _ _ => real_inj.eq_iff)
  obtain ⟨R,hr,e⟩ := relation_set h (reals_mem h) (reals_mem h)
    (R := fun y x => Longer (asReal y) (asReal x)) hd
  refine ⟨R,hr,fun X Y hx hy => ?_⟩
  rw [e]
  constructor
  · rintro ⟨a,_,b,_,hl,ep⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp ep
    rwa [asReal_real,asReal_real] at hl
  · intro hl
    exact ⟨_,mem_family.mpr hy,_,mem_family.mpr hx,by rwa [asReal_real,asReal_real],rfl⟩

private theorem chain_union {w : ℕ → Set ℕ} (step : ∀ i, Longer (w (i+1)) (w i)) :
    (⋃ i, w i).Infinite ∧ ∀ i, (⋃ j, w j) ∩ Iio i = w i ∩ Iio i := by
  choose k hk eq using step
  have inc : StrictMono k := strictMono_nat_of_lt_succ fun i => by
    have e := hk i
    rw [eq (i+1)] at e
    exact e.2
  have hw : Monotone w := monotone_nat_of_le_succ fun i => by
    rw [eq i]
    exact inter_subset_left
  constructor
  · intro hf
    obtain ⟨n,hn⟩ := hf.bddAbove
    exact (Nat.not_succ_le_self n) ((inc.id_le (n+1)).trans (hn (mem_iUnion.mpr ⟨_,hk (n+1)⟩)))
  · intro i
    ext x
    constructor
    · rintro ⟨hx,hxi⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      refine ⟨?_,hxi⟩
      induction j with
      | zero => exact hw (Nat.zero_le i) hj
      | succ j ih =>
        rcases le_or_gt i j with h|h
        · apply ih
          rw [eq j]
          exact ⟨hj,lt_of_lt_of_le hxi (h.trans (inc.id_le j))⟩
        · exact hw h hj
    · exact fun e => ⟨mem_iUnion.mpr ⟨i,e.1⟩,e.2⟩

private theorem next_segment {E : Set ℕ} (hi : E.Infinite) (n : ℕ) :
    ∃ m : ℕ, Longer (E ∩ Iio m) (E ∩ Iio n) := by
  classical
  have ex : ∃ j ∈ E, n ≤ j := by
    obtain ⟨j,hj,e⟩ := hi.exists_gt n
    exact ⟨j,hj,e.le⟩
  let j := Nat.find ex
  obtain ⟨hj,hjn⟩ := Nat.find_spec ex
  refine ⟨j+1,j,⟨hj,Nat.lt_succ_self _⟩,?_⟩
  ext i
  constructor
  · rintro ⟨he,hi'⟩
    have ht : i < j := lt_of_lt_of_le hi' hjn
    exact ⟨⟨he,ht.trans (Nat.lt_succ_self _)⟩,ht⟩
  · rintro ⟨⟨he,_⟩,ht⟩
    exact ⟨he,lt_of_not_ge fun e => Nat.find_min ex ht ⟨he,e⟩⟩

theorem Accept.absolute (h : TransitiveZF M) (hc : DependentChoice M)
    {F : Mixed.Family} (hf : family F ∈ M) {s A : Set ℕ} (hs : s ∈ reals M)
    (ha : A ∈ reals M) (ht : Accept M F s A) {E : Set ℕ} (he : E ⊆ A)
    (hi : E.Infinite) : ∃ n : ℕ, s ∪ (E ∩ Iio n) ∈ F := by
  by_contra bad
  let T := {X ∈ reals M | X ⊆ A ∧ Avoid F s X}
  let C := range (fun i => real (E ∩ Iio i))
  have inside (i : ℕ) : E ∩ Iio i ∈ reals M :=
    Two.finite_real h ((finite_Iio _).subset inter_subset_right)
  have sub : ∀ z ∈ C, z ∈ family T := by
    rintro _ ⟨i,rfl⟩
    refine mem_family.mpr ⟨inside i,inter_subset_left.trans he,fun n e => ?_⟩
    rw [inter_assoc,Iio_inter_Iio] at e
    exact bad ⟨_,e⟩
  obtain ⟨R,hr,er⟩ := longer_relation h
  have child : ∀ x ∈ C, ∃ y ∈ C, ZFSet.pair y x ∈ R := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,e⟩ := next_segment hi i
    exact ⟨_,⟨j,rfl⟩,(er _ _ (inside i) (inside j)).mpr e⟩
  obtain ⟨u,hu,hm,hstep⟩ := internal_descent h hc (avoid_mem h hf hs ha) hr
    sub ⟨_,⟨0,rfl⟩⟩ child
  choose w hw eq using fun i => mem_family_iff.mp (hm i)
  have eu : (fun i => real (w i)) = u := funext eq
  rw [← eu] at hu hstep
  obtain ⟨inf,initial⟩ := chain_union (w := w)
    (fun i => (er _ _ (hw i).1 (hw (i+1)).1).mp (hstep i))
  obtain ⟨n,e⟩ := ht _ (Two.union_mem h hu) (iUnion_subset fun i => (hw i).2.1) inf
  rw [initial n] at e
  exact (hw n).2.2 n e

end Galvin
end Idempotent_Ultrafilters.Universe
