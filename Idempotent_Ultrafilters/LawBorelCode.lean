module

public import Idempotent_Ultrafilters.RelTagInternal
public import Mathlib.Topology.GDelta.Basic

/-!
# A real code for countable intersections of open sample tests

A code records, for each test, a collection of acceptable finite binary
strings. Its interpretation is defined on arbitrary ambient samples,
without restricting the input bits to the reals of a model.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample

open ForcingName Set Words Track

def GCode (r A : Set ℕ) :=
  ∀ n, ∃ c, Bases.cell n c ∈ r ∧ ∀ i < size c, (i ∈ A ↔ entry c i = 1)

def region (r : Set ℕ) : Set Law.Sample := {z | GCode r (Rel.Profile.Tag.raw z)}

theorem region_gdelta (r : Set ℕ) : IsGδ (region r) := by
  let v := Dyadic.sampleDigits (Dyadic.weave numbers)
  let U (c : ℕ) := {z | Dyadic.word c (v z)}
  have op (c) : IsOpen (U c) := by
    have eq : U c = ⋂ i ∈ Finset.range (size c), {z | v z i = true ↔ entry c i = 1} := by
      ext z
      simp only [U,Dyadic.word,mem_ofPred_eq,mem_iInter,Finset.mem_range]
    rw [eq]
    apply isOpen_biInter_finset
    intro i _
    exact (isOpen_discrete {b : Bool | b = true ↔ entry c i = 1}).preimage
      ((continuous_apply i).comp (Dyadic.sampleDigits_continuous _))
  have e : region r = ⋂ n, ⋃ c, ⋃ (_ : Bases.cell n c ∈ r), U c := by
    ext z
    simp only [region,mem_ofPred_eq,GCode,mem_iInter,mem_iUnion,exists_prop,U]
    rfl
  rw [e]
  exact IsGδ.iInter_of_isOpen fun n => isOpen_iUnion fun c => isOpen_iUnion fun _ => op c

variable {W : Set V}

theorem gcode_def (h : TransitiveZF W) {r : Set ℕ} (mr : r ∈ reals W)
    {k} {a : Env k → Set ℕ} (ma : RealTerm W a) :
    Definable W fun v => GCode r (a v) := by
  unfold GCode
  apply allNat h
  apply exNat h
  have n := ((first W k).num h).lift
  have c := (first W (k+1)).num h
  apply (FilterTest.digit (numbered h n c) (A := fun _ => r) (Term.param mr)).and
  apply allNat h
  have i := (first W (k+2)).num h
  apply ((i.mem (size_def h c.lift)).congr fun _ _ => nat_mem).imp
  exact (FilterTest.digit i ma.weaken.weaken.weaken).iff
    (((entry_def h c.lift i).eq (Term.param (nat_mem_model h 1))).congr fun _ _ => nat_inj.eq_iff)

theorem gcode_trace (h : TransitiveZF W) {r : Set ℕ} (mr : r ∈ reals W) :
    family {A ∈ reals W | GCode r A} ∈ W := by
  obtain ⟨U,mu,eq⟩ := (gcode_def h mr ((first W 0).toReal h)).separate h (reals_mem h)
  suffices family {A ∈ reals W | GCode r A} = U by rwa [this]
  ext z
  rw [eq,mem_family_iff,mem_family_iff]
  constructor
  · rintro ⟨a,⟨ma,e⟩,rfl⟩
    exact ⟨⟨a,ma,rfl⟩,by simpa using e⟩
  rintro ⟨⟨a,ma,rfl⟩,e⟩
  exact ⟨a,⟨ma,by simpa using e⟩,rfl⟩

/-- A certificate for one stage uses only finitely many digits, with an
internally specified sufficient bound. -/
theorem gcode_of_local (h : TransitiveZF W) {F : ℕ → ℕ → Set ℕ → Prop}
    {R : ℕ → ℕ → ℕ → Prop}
    (df : ∀ {k} {n j : Env k → ℕ} {a : Env k → Set ℕ},
      Number W n → Number W j → RealTerm W a → Definable W fun v => F (n v) (j v) (a v))
    (dr : ∀ {k} {n j b : Env k → ℕ}, Number W n → Number W j → Number W b →
      Definable W fun v => R (n v) (j v) (b v))
    (bound : ∀ n j, ∃ b, R n j b)
    (locality : ∀ n j b, R n j b → ∀ A B : Set ℕ,
      (∀ i < b, i ∈ A ↔ i ∈ B) → (F n j A ↔ F n j B)) :
    ∃ r ∈ reals W, ∀ A, GCode r A ↔ ∀ n, ∃ j, F n j A := by
  let val (c : ℕ) := {i | entry c i = 1}
  let test (n c : ℕ) := ∃ j, R n j (size c) ∧ F n j (val c)
  let r := {m | ∃ n c, Bases.cell n c = m ∧ test n c}
  have mr : r ∈ reals W := by
    apply (realAbstraction h (fun _ : Env 0 => fun m => m ∈ r) _).closed Fin.elim0
      (fun i => Fin.elim0 i)
    apply exNat h
    apply exNat h
    have n := ((first W 1).num h).lift
    have c := (first W 2).num h
    apply (((numbered h n c).eq ((first W 0).num h).lift.lift).congr fun _ _ => nat_inj.eq_iff).and
    have a : RealTerm W fun v : Env 3 => val (num (v 0)) := by
      apply realAbstraction h (fun v i => entry (num (v 0)) i = 1)
      exact ((entry_def h c.lift ((first W 3).num h)).eq
        (Term.param (nat_mem_model h 1))).congr fun _ _ => nat_inj.eq_iff
    apply exNat h
    have j := (first W 3).num h
    exact (dr n.lift j (size_def h c.lift)).and (df n.lift j a.weaken)
  refine ⟨r,mr,fun A => forall_congr' fun n => ?_⟩
  constructor
  · rintro ⟨c,⟨p,q,e,j,hb,w⟩,v⟩
    obtain ⟨rfl,rfl⟩ := Bases.cell_injective e
    exact ⟨j,(locality _ _ _ hb A _ v).mpr w⟩
  rintro ⟨j,w⟩
  obtain ⟨b,hb⟩ := bound n j
  classical
  obtain ⟨c,hc,y⟩ := node_exists (fun i => (Decidable.decide (i ∈ A)).toNat) b
  have ok (i) (hi : i < size c) : i ∈ A ↔ entry c i = 1 := by
    rw [y i (hc ▸ hi)]
    simp
  have q : R n j (size c) := hc.symm ▸ hb
  exact ⟨c,⟨n,c,rfl,j,q,(locality n j _ q A (val c) ok).mp w⟩,ok⟩

end Idempotent_Ultrafilters.Universe.Sample
