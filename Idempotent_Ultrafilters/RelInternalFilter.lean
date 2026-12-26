module

public import Idempotent_Ultrafilters.PrimaryZF
public import Idempotent_Ultrafilters.UniverseSetTerms
public import Idempotent_Ultrafilters.RelProduct

/-! # Ultrafilters on arbitrary internal sets -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Carrier

open ForcingName Set

variable {M : Set V} {I : V} {u : Mixed.Family}

/-- The family and all its tests live in the given transitive domain.
The alternatives use complement relative to the carrier. -/
structure On (M : Set V) (I U : V) : Prop where
  internal : U ∈ M
  subset : U ⊆ internalPower M I
  top : I ∈ U
  proper : ∅ ∉ U
  upward : ∀ {A B : V}, A ∈ U → B ∈ internalPower M I → A ⊆ B → B ∈ U
  meet : ∀ {A B : V}, A ∈ U → B ∈ U → A ∩ B ∈ U
  either : ∀ A ∈ internalPower M I, A ∈ U ∨ I \ A ∈ U

/-- A Boolean test sends subsets of the carrier to sets of indices. -/
structure Test (M : Set V) (I : V) (t : V → Set ℕ) : Prop where
  term : RealTerm M (fun v : Env 1 => t (v 0))
  top : t I = univ
  bot : t ∅ = ∅
  meet : ∀ {A B}, A ∈ M → B ∈ M → t (A ∩ B) = t A ∩ t B
  compl : ∀ {A}, A ∈ M → t (I \ A) = (t A)ᶜ

noncomputable def pull (M : Set V) (I : V) (t : V → Set ℕ) (u : Mixed.Family) : V :=
  ZFSet.sep (fun A => t A ∈ u) (internalPower M I)

variable {t : V → Set ℕ} {A : V}

@[simp] theorem mem_pull : A ∈ pull M I t u ↔ A ∈ internalPower M I ∧ t A ∈ u :=
  ZFSet.mem_sep

theorem Test.on (d : Test M I t) (h : TransitiveZF M) (hi : I ∈ M)
    (hu : IsUF M u) : On M I (pull M I t u) where
  internal := by
    have p : Definable M fun v : Env 1 => t (v 0) ∈ u :=
      (d.term.mem (Term.param hu.internal)).congr fun _ _ => mem_family
    obtain ⟨y,my,e⟩ := p.separate h (internalPower_mem h hi)
    rwa [show pull M I t u = y from ZFSet.ext fun a => mem_pull.trans (e a).symm]
  subset := fun _ ha => (mem_pull.mp ha).1
  top := mem_pull.mpr ⟨mem_internalPower.mpr ⟨hi,fun _ e => e⟩,d.top.symm ▸ hu.univ⟩
  proper := fun ha => hu.empty (d.bot ▸ (mem_pull.mp ha).2)
  upward := by
    intro A B ha hb hab
    obtain ⟨ma,a⟩ := mem_pull.mp ha
    have mb := (mem_internalPower.mp hb).1
    have eq : A ∩ B = A := ZFSet.ext fun x =>
      ZFSet.mem_inter.trans (and_iff_left_of_imp (fun hx => hab hx))
    have e := d.meet (mem_internalPower.mp ma).1 mb
    rw [eq] at e
    exact mem_pull.mpr ⟨hb,hu.upward a (d.term.closed (fun _ => B) (fun _ => mb))
      fun _ x => (show _ ∈ t A ∩ t B from e ▸ x).2⟩
  meet := by
    intro A B ha hb
    obtain ⟨ma,a⟩ := mem_pull.mp ha
    obtain ⟨mb,b⟩ := mem_pull.mp hb
    obtain ⟨xa,sa⟩ := mem_internalPower.mp ma
    obtain ⟨xb,_⟩ := mem_internalPower.mp mb
    have m := ((Term.param (n := 0) xa).intersection (Term.param xb) h).closed
      Fin.elim0 (fun i => Fin.elim0 i)
    exact mem_pull.mpr ⟨mem_internalPower.mpr ⟨m,fun _ x => sa (ZFSet.mem_inter.mp x).1⟩,
      (d.meet xa xb).symm ▸ hu.inter a b⟩
  either := by
    intro A ha
    have ma := (mem_internalPower.mp ha).1
    rcases hu.either _ (d.term.closed (fun _ => A) (fun _ => ma)) with a|a
    · exact Or.inl (mem_pull.mpr ⟨ha,a⟩)
    have m := ((Term.param (n := 0) hi).difference (Term.param ma) h).closed
      Fin.elim0 (fun i => Fin.elim0 i)
    exact Or.inr (mem_pull.mpr ⟨mem_internalPower.mpr ⟨m,fun _ x => (ZFSet.mem_sdiff.mp x).1⟩,
      (d.compl ma).symm ▸ a⟩)

/-- The codomain need not be countable and the map need not be onto. -/
theorem image (h : TransitiveZF M) (hi : I ∈ M) {f : ℕ → V}
    (hf : omegaGraph f ∈ M) (fi : ∀ n, f n ∈ I) (hu : IsUF M u) :
    ∃ U, On M I U ∧ ∀ A ∈ internalPower M I, A ∈ U ↔ {n | f n ∈ A} ∈ u := by
  let t (A : V) := {n | f n ∈ A}
  have d : Test M I t := by
    constructor
    · apply realAbstraction h
      exact (Diagonal.term h hf ((first M 1).num h)).mem (first M 0).weaken
    · exact Set.eq_univ_of_forall fi
    · ext n
      simp [t]
    · exact fun _ _ => Set.ext fun _ => ZFSet.mem_inter
    · exact fun _ => Set.ext fun n => ZFSet.mem_sdiff.trans (and_iff_right (fi n))
  exact ⟨_,d.on h hi hu,fun _ ha => mem_pull.trans (and_iff_right ha)⟩

end Idempotent_Ultrafilters.Universe.Rel.Carrier
