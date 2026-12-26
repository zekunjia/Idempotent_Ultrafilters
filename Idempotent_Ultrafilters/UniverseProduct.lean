module

public import Idempotent_Ultrafilters.UniverseTransfer
public import Idempotent_Ultrafilters.UniverseAddition
public import Idempotent_Ultrafilters.UniverseFilter

/-! # Products of internally coded families of sets of numbers -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V} {A B : Set ℕ} {U F : Mixed.Family} {k : ℕ}

theorem family_sub : family F ⊆ family U ↔ F ⊆ U := by
  constructor
  · exact fun h _ ha => mem_family.mp (h (mem_family.mpr ha))
  · intro h z hz
    obtain ⟨A,ha,rfl⟩ := mem_family_iff.mp hz
    exact mem_family.mpr (h ha)

theorem domain (h : TransitiveZF M) (hf : family F ∈ M) : F ⊆ reals M :=
  fun _ ha => h.transitive hf (mem_family.mpr ha)

theorem byRule (h : TransitiveZF M) (P : Set ℕ → Prop)
    (hp : Definable M fun v : Env 1 => P (asReal (v 0))) :
    family {A ∈ reals M | P A} ∈ M := by
  obtain ⟨y,hy,he⟩ := hp.separate h (reals_mem h)
  convert hy using 1
  ext z
  rw [he,mem_family_iff,mem_family_iff]
  constructor
  · rintro ⟨X,⟨hx,hp'⟩,rfl⟩
    exact ⟨⟨X,hx,rfl⟩,by rwa [asReal_real]⟩
  · rintro ⟨⟨X,hx,rfl⟩,hp'⟩
    rw [asReal_real] at hp'
    exact ⟨X,⟨hx,hp'⟩,rfl⟩

def shift (A : Set ℕ) (j : ℕ) : Set ℕ := {m | m + j ∈ A}
def traceOf (U : Mixed.Family) (A : Set ℕ) : Set ℕ := {j | shift A j ∈ U}

theorem shift_trace (U : Mixed.Family) (A : Set ℕ) (n : ℕ) :
    shift (traceOf U A) n = traceOf U (shift A n) := by
  simp [shift,traceOf,Nat.add_assoc]

theorem trace_mem (h : TransitiveZF M) (hu : family U ∈ M) (ha : A ∈ reals M) :
    traceOf U A ∈ reals M := (shifts_mem h ha hu).2

theorem shift_mem (h : TransitiveZF M) (ha : A ∈ reals M) (n : ℕ) :
    shift A n ∈ reals M := (shifts_mem h ha (reals_mem h)).1 n

theorem traced (h : TransitiveZF M) {a : Env k → Set ℕ}
    (ha : RealTerm M a) (hu : family U ∈ M) :
    RealTerm M fun v => traceOf U (a v) := by
  simpa only [mem_family,traceOf,shift] using reads h ha (Term.param hu)

def product (S F U : Mixed.Family) := {A ∈ S | traceOf U A ∈ F}

theorem product_mem (h : TransitiveZF M) (hf : family F ∈ M) (hu : family U ∈ M) :
    family (product (reals M) F U) ∈ M :=
  byRule h (fun A => traceOf U A ∈ F)
    (((traced h ((first M 0).toReal h) hu).mem (Term.param hf)).congr
      fun _ _ => mem_family)

def Stable (F : Mixed.Family) := ∀ A ∈ F, traceOf F A ∈ F

theorem stable_def (h : TransitiveZF M) {x : Env k → V} (hx : Term M x) :
    Definable M fun v => Stable (FilterTest.members (x v)) := by
  let a := (first M k).toReal h
  have g := FilterTest.forallReal h (fun v A => real A ∈ x v →
    real {j | real {m | m + j ∈ A} ∈ x v} ∈ x v)
    ((a.mem hx.weaken).imp ((reads h a hx.weaken).mem hx.weaken))
  apply g.congr
  intro v hv
  exact ⟨fun p _ ha => p _ (FilterTest.subset h (hx.closed _ hv) ha) ha,
    fun p _ _ => p _⟩

end Idempotent_Ultrafilters.Universe
