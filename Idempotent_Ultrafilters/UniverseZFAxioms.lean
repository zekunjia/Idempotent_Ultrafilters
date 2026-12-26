module

public import Idempotent_Ultrafilters.UniverseZFAxiomsSchemes

/-!
# A syntactic first-order theory of ZF

The fixed axioms are sentences. Separation and replacement are indexed
by all formulas of the respective arities, retaining their parameter slots.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

namespace ZFSyntax

variable {M : Set V}

inductive Axiom : {n : ℕ} → Formula n → Prop where
  | ext : Axiom extensionality
  | emptySet : Axiom empty
  | pair : Axiom pairing
  | unions : Axiom union
  | powers : Axiom power
  | regular : Axiom foundation
  | infinite : Axiom infinity
  | separate {n : ℕ} (p : Formula (n+1)) : Axiom (separation p)
  | replace {n : ℕ} (p : Formula (n+2)) : Axiom (replacement p)

theorem sat_extensionality (v : Env 0) : extensionality.sat M v ↔
    ∀ x ∈ M, ∀ y ∈ M, (∀ z ∈ M, z ∈ x ↔ z ∈ y) → x = y := by
  simp only [extensionality,sat_all,sat_implies,sat_bicond,Formula.sat]
  rfl

theorem sat_empty (v : Env 0) : empty.sat M v ↔ ∃ x ∈ M, ∀ y ∈ M, y ∉ x := by
  simp only [empty,sat_all,Formula.sat]
  rfl

theorem sat_pairing (v : Env 0) : pairing.sat M v ↔
    ∀ x ∈ M, ∀ y ∈ M, ∃ t ∈ M, ∀ z ∈ M, z ∈ t ↔ z = x ∨ z = y := by
  simp only [pairing,sat_all,sat_bicond,sat_either,Formula.sat]
  rfl

theorem sat_union (v : Env 0) : union.sat M v ↔
    ∀ x ∈ M, ∃ t ∈ M, ∀ z ∈ M, z ∈ t ↔ ∃ y ∈ M, y ∈ x ∧ z ∈ y := by
  simp only [union,sat_all,sat_bicond,Formula.sat]
  rfl

theorem sat_power (v : Env 0) : power.sat M v ↔
    ∀ x ∈ M, ∃ t ∈ M, ∀ z ∈ M, z ∈ t ↔ ∀ y ∈ M, y ∈ z → y ∈ x := by
  simp only [power,sat_all,sat_bicond,sat_implies,Formula.sat]
  rfl

theorem sat_foundation (v : Env 0) : foundation.sat M v ↔
    ∀ x ∈ M, (∃ z ∈ M, z ∈ x) → ∃ y ∈ M, y ∈ x ∧ ∀ z ∈ M, ¬ (z ∈ y ∧ z ∈ x) := by
  simp only [foundation,sat_all,sat_implies,Formula.sat]
  rfl

theorem sat_infinity (v : Env 0) : infinity.sat M v ↔
    ∃ t ∈ M, (∃ x ∈ M, x ∈ t ∧ ∀ y ∈ M, y ∉ x) ∧
      ∀ x ∈ M, x ∈ t → ∃ y ∈ M, y ∈ t ∧ ∀ z ∈ M, z ∈ y ↔ z = x ∨ z ∈ x := by
  simp only [infinity,sat_all,sat_implies,sat_bicond,sat_either,Formula.sat]
  rfl

theorem Axiom.sound {n : ℕ} {p : Formula n} (h : TransitiveZF M) (d : Axiom p)
    (a : Env n) (ha : ∀ i, a i ∈ M) : p.sat M a := by
  cases d with
  | ext => exact (sat_extensionality a).mpr fun _ hx _ hy => h.extensionality hx hy
  | emptySet => exact (sat_empty a).mpr ⟨_,h.empty,fun _ _ => ZFSet.notMem_empty _⟩
  | pair =>
    exact (sat_pairing a).mpr fun x hx y hy =>
      ⟨_,h.pairing x hx y hy,fun _ _ => ZFSet.mem_pair⟩
  | unions =>
    refine (sat_union a).mpr fun x hx => ⟨_,h.unions x hx,fun z _ => ?_⟩
    rw [ZFSet.mem_sUnion]
    exact ⟨fun ⟨y,hy,hz⟩ => ⟨y,h.transitive hx hy,hy,hz⟩,fun ⟨y,_,hy,hz⟩ => ⟨y,hy,hz⟩⟩
  | powers =>
    rw [sat_power]
    intro x hx
    obtain ⟨t,ht,ok⟩ := h.power x hx
    refine ⟨t,ht,fun z hz => ?_⟩
    rw [ok,and_iff_right hz]
    exact ⟨fun sub _ _ e => sub e,fun f _ e => f _ (h.transitive hz e) e⟩
  | regular =>
    rw [sat_foundation]
    rintro x hx ⟨z,_,hz⟩
    obtain ⟨y,hy,e,d⟩ := h.foundation hx (by rintro rfl; exact ZFSet.notMem_empty _ hz)
    refine ⟨y,hy,e,fun w _ hw => ?_⟩
    have c : w ∈ x ∩ y := ZFSet.mem_inter.mpr hw.symm
    rw [d] at c
    exact ZFSet.notMem_empty _ c
  | infinite =>
    refine (sat_infinity a).mpr ⟨_,h.infinity,
      ⟨_,h.empty,ZFSet.omega_zero,fun _ _ => ZFSet.notMem_empty _⟩,fun x _ hx => ?_⟩
    exact ⟨_,h.transitive h.infinity (ZFSet.omega_succ hx),ZFSet.omega_succ hx,
      fun _ _ => ZFSet.mem_insert_iff⟩
  | separate q =>
    rw [sat_separation]
    intro x hx
    obtain ⟨t,ht,e⟩ := h.separates _ q a ha x hx
    exact ⟨t,ht,fun y _ => e y⟩
  | replace q =>
    rw [sat_replacement]
    intro u hu f
    obtain ⟨t,ht,e⟩ := h.replaces _ q a ha u hu (fun x hx => f x (h.transitive hu hx) hx)
    refine ⟨t,ht,fun y hy => ?_⟩
    rw [e,and_iff_right hy]
    exact ⟨fun ⟨x,hx,g⟩ => ⟨x,h.transitive hu hx,hx,g⟩,fun ⟨x,_,hx,g⟩ => ⟨x,hx,g⟩⟩

end ZFSyntax

def zf : Theory := fun n => {p : Formula n | ZFSyntax.Axiom p}

theorem zf_holds {M : Set V} (h : TransitiveZF M) : zf.Holds M :=
  fun _ _ d => ZFSyntax.Axiom.sound h d

end Idempotent_Ultrafilters.Universe
