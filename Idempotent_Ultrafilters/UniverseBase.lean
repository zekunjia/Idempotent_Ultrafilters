module

public import Idempotent_Ultrafilters.UniverseAddition
public import Idempotent_Ultrafilters.UniverseFilter

/-!
# Internal filters containing the tails

A filter on the model's reals contains every numerical tail, and hence
cannot contain a singleton. The least such filter is the family of
internal sets containing a tail. All of its members have every shift
again in the filter.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {k : ℕ} {M : Set V} {A B : Set ℕ} {S F : Mixed.Family} {x : Env k → V}

structure FreeBase (S F : Mixed.Family) : Prop where
  subset : F ⊆ S
  univ : Set.univ ∈ F
  empty : ∅ ∉ F
  upward : ∀ {X Y}, X ∈ F → Y ∈ S → X ⊆ Y → Y ∈ F
  inter : ∀ {X Y}, X ∈ F → Y ∈ F → X ∩ Y ∈ F
  tails : ∀ n : ℕ, {m | n ≤ m} ∈ F

theorem FreeBase.free (hf : FreeBase S F) (n : ℕ) : {n} ∉ F := by
  intro e
  have h := hf.inter e (hf.tails (n+1))
  exact hf.empty (by simpa using h)

theorem FreeBase.freeOn (hf : FreeBase S F)
    (hd : ∀ A ∈ S, A ∈ F ∨ Aᶜ ∈ F) : Mixed.FreeOn S F :=
  ⟨hf.subset,hf.univ,hf.empty,hf.upward,hf.inter,hd,hf.free⟩

theorem inter_mem_reals (h : TransitiveZF M) (ha : A ∈ reals M) (hb : B ∈ reals M) :
    A ∩ B ∈ reals M := by
  have a : RealTerm M (fun _ : Env 1 => A) := Term.param ha
  have b : RealTerm M (fun _ : Env 1 => B) := Term.param hb
  have n := (first M 0).num h
  have d := realAbstraction h (fun _ : Env 0 => fun i => i ∈ A ∧ i ∈ B)
    ((FilterTest.digit n a).and (FilterTest.digit n b))
  exact d.closed Fin.elim0 (fun i => Fin.elim0 i)

theorem compl_mem_reals (h : TransitiveZF M) (ha : A ∈ reals M) :
    Aᶜ ∈ reals M := by
  have a : RealTerm M (fun _ : Env 1 => A) := Term.param ha
  have d := realAbstraction h (fun _ : Env 0 => fun i => i ∉ A)
    (FilterTest.digit ((first M 0).num h) a).neg
  exact d.closed Fin.elim0 (fun i => Fin.elim0 i)

private theorem le_test {a b : Env k → ℕ} (ha : Number M a) (hb : Number M b) :
    Definable M (fun v => a v ≤ b v) :=
  (hb.mem ha).neg.congr fun _ _ => by simp

theorem tailTerm (h : TransitiveZF M) {a : Env k → ℕ} (ha : Number M a) :
    RealTerm M (fun v => {m | a v ≤ m}) :=
  realAbstraction h (fun v m => a v ≤ m) (le_test ha.lift ((first M k).num h))

theorem tail_mem_reals (h : TransitiveZF M) (n : ℕ) : {m | n ≤ m} ∈ reals M := by
  have a : Number M (fun _ : Env 0 => n) := Term.param (nat_mem_model h n)
  exact (tailTerm h a).closed Fin.elim0 (fun i => Fin.elim0 i)

open FilterTest in
theorem freeBase (h : TransitiveZF M) (hx : Term M x) :
    Definable M fun v => ∃ W, family W = x v ∧ FreeBase (reals M) W := by
  have ht : Definable M fun v => ∀ n : ℕ, {m | n ≤ m} ∈ members (x v) := by
    apply allNat h
    exact (tailTerm h ((first M k).num h)).mem hx.weaken
  apply ((code h hx).and ((univ h hx).and ((proper h hx).and ((upward h hx).and
    ((inter h hx).and ht))))).congr
  intro v hv
  have hs := FilterTest.subset h (hx.closed v hv)
  constructor
  · rintro ⟨he,hu,hp,hup,hi,ht'⟩
    exact ⟨members (x v),he,hs,hu,hp,
      fun a b e => hup _ (hs a) _ b a e,fun a b => hi _ (hs a) _ (hs b) a b,ht'⟩
  · rintro ⟨W,he,hw⟩
    rw [← he,members_family]
    exact ⟨rfl,hw.univ,hw.empty,fun _ _ _ b e => hw.upward e b,
      fun _ _ _ _ => hw.inter,hw.tails⟩

/-- The cofinite filter restricted to the model's reals. -/
def tailFamily (M : Set V) : Mixed.Family :=
  {A | A ∈ reals M ∧ ∃ n : ℕ, ∀ m ≥ n, m ∈ A}

theorem tailFamily_mem (h : TransitiveZF M) : family (tailFamily M) ∈ M := by
  have d : Definable M (fun v : Env 1 => ∃ n : ℕ, ∀ m ≥ n, m ∈ asReal (v 0)) := by
    apply exNat h
    apply allNat h
    have a := ((first M 0).toReal h).weaken.weaken
    have n := ((first M 1).num h).lift
    have m := (first M 2).num h
    exact (le_test n m).imp (FilterTest.digit m a)
  obtain ⟨y,hy,he⟩ := d.separate h (reals_mem h)
  suffices family (tailFamily M) = y by rwa [this]
  apply ZFSet.ext
  intro z
  rw [he,mem_family_iff,mem_family_iff]
  constructor
  · rintro ⟨X,⟨hx,hp⟩,rfl⟩
    exact ⟨⟨X,hx,rfl⟩,by rwa [asReal_real]⟩
  · rintro ⟨⟨X,hx,rfl⟩,hp⟩
    rw [asReal_real] at hp
    exact ⟨X,⟨hx,hp⟩,rfl⟩

theorem tailFamily_base (h : TransitiveZF M) : FreeBase (reals M) (tailFamily M) where
  subset := fun _ e => e.1
  univ := by
    refine ⟨?_,0,fun _ _ => trivial⟩
    have he : real Set.univ = ZFSet.omega := by
      ext
      simp [mem_real_iff,mem_omega]
    exact mem_reals.mpr (he ▸ h.infinity)
  empty := by
    rintro ⟨_,n,hn⟩
    exact hn n le_rfl
  upward := by
    rintro X Y ⟨_,n,hn⟩ hy he
    exact ⟨hy,n,fun m hm => he (hn m hm)⟩
  inter := by
    rintro X Y ⟨hx,n,hn⟩ ⟨hy,m,hm⟩
    exact ⟨inter_mem_reals h hx hy,max n m, fun i hi =>
      ⟨hn i (le_trans (le_max_left _ _) hi),hm i (le_trans (le_max_right _ _) hi)⟩⟩
  tails := fun n => ⟨tail_mem_reals h n,n,fun _ he => he⟩

theorem tail_base (h : TransitiveZF M) :
    ∃ F, family F ∈ M ∧ FreeBase (reals M) F ∧
      ∀ A ∈ F, {j | {m | m+j ∈ A} ∈ F} ∈ F := by
  refine ⟨tailFamily M,tailFamily_mem h,tailFamily_base h,?_⟩
  rintro A ⟨ha,n,hn⟩
  obtain ⟨hs,ht⟩ := shifts_mem h ha (tailFamily_mem h)
  exact ⟨ht,0,fun j _ => ⟨hs j,n,fun m hm => hn (m+j) (hm.trans (Nat.le_add_right _ _))⟩⟩

end Idempotent_Ultrafilters.Universe
