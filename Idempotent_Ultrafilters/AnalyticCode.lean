module

public import Idempotent_Ultrafilters.Selective

/-!
# Closed witnesses and continuous outputs

A witness codes both a binary sequence and a sequence of numbers. Its
output copies the binary sequence while the finite prefixes are compatible
with the closed set. An incompatible point has only finitely many true bits.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Filter Set PiNat
open scoped Classical

def Analytic (Γ : Bits → Bits → Prop) : Prop :=
  ∃ Δ : Set (Bits × Bits × Witness), IsClosed Δ ∧ ∀ a y, Γ a y ↔ ∃ z, (a,y,z) ∈ Δ

namespace Code

abbrev Input := ℕ → Bool × ℕ

def join (z : Bits × Witness) : Input := fun i => (z.1 i, z.2 i)

def decode (x : Input) : Bits × Bits × Witness :=
  (fun i => (x i).1, fun i => decide ((Nat.unpair (x i).2).1 = 1),
    fun i => (Nat.unpair (x i).2).2)

theorem onto (a y : Bits) (z : Witness) :
    ∃ x, decode (join (a,x)) = (a,y,z) := by
  refine ⟨fun i => Nat.pair (if y i then 1 else 0) (z i), ?_⟩
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    cases h : y i <;> simp [decode, join, h]
  · funext i
    simp [decode, join]

theorem join_cont : Continuous join :=
  continuous_pi fun i => ((continuous_apply i).comp continuous_fst).prodMk
    ((continuous_apply i).comp continuous_snd)

theorem decode_cont : Continuous decode := by
  apply Continuous.prodMk
  · exact continuous_pi fun i => continuous_fst.comp (continuous_apply i)
  apply Continuous.prodMk
  · exact continuous_pi fun i =>
      (show Continuous (fun k : ℕ => decide ((Nat.unpair k).1 = 1)) from
        continuous_of_discreteTopology).comp (continuous_snd.comp (continuous_apply i))
  · exact continuous_pi fun i =>
      (show Continuous (fun k : ℕ => (Nat.unpair k).2) from
        continuous_of_discreteTopology).comp (continuous_snd.comp (continuous_apply i))

noncomputable def output (C : Set Input) (x : Input) : Bits := fun n =>
  if (cylinder x (n+1) ∩ C).Nonempty then (decode x).2.1 n else false

theorem output_cont (C : Set Input) : Continuous (output C) := by
  refine continuous_pi fun n => continuous_def.mpr fun V _ =>
    isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  refine ⟨cylinder x (n+1), ?_, isOpen_cylinder (fun _ => Bool × ℕ) _ _, self_mem_cylinder _ _⟩
  intro y hy
  have eq : output C y n = output C x n := by
    simp only [output, decode]
    rw [mem_cylinder_iff_eq.mp hy, mem_cylinder_iff.mp hy n (Nat.lt_succ_self _)]
  exact (show output C y n ∈ V from eq.symm ▸ (show output C x n ∈ V from hx))

theorem output_on {C : Set Input} {x : Input} (hx : x ∈ C) :
    output C x = (decode x).2.1 := by
  funext n
  exact ite_eq_left ⟨x, self_mem_cylinder _ _, hx⟩

theorem output_off {C : Set Input} (hc : IsClosed C) {x : Input} (hx : x ∉ C) :
    ∃ k, ∀ n ≥ k, output C x n = false := by
  obtain ⟨_, ⟨z, k, rfl⟩, hm, hsub⟩ :=
    (isTopologicalBasis_cylinders (fun _ => Bool × ℕ)).exists_subset_of_mem_open
      (show x ∈ Cᶜ from hx) hc.isOpen_compl
  rw [← mem_cylinder_iff_eq.mp hm] at hsub
  refine ⟨k, fun n hn => ite_eq_right ?_⟩
  rintro ⟨w, hw, hw'⟩
  exact hsub (cylinder_anti x (hn.trans (Nat.le_succ n)) hw) hw'

end Code

open Code

/-- Existential quantification over a closed witness and a large binary
sequence reduces to a continuous output being large for a single witness. -/
theorem Analytic.reduce {Γ : Bits → Bits → Prop} (h : Analytic Γ)
    {p : Ultrafilter ℕ} (hp : Free p) :
    ∃ Ξ : Bits × Witness → Bits, Continuous Ξ ∧ ∀ a,
      (∃ y, supp y ∈ p ∧ Γ a y) ↔ ∃ z, supp (Ξ (a,z)) ∈ p := by
  obtain ⟨Δ, hΔ, he⟩ := h
  let C := decode ⁻¹' Δ
  have hc : IsClosed C := hΔ.preimage decode_cont
  refine ⟨output C ∘ join, (output_cont C).comp join_cont, fun a => ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy, hag⟩
    obtain ⟨z, hz⟩ := (he a y).mp hag
    obtain ⟨x, hx⟩ := onto a y z
    have hm : join (a,x) ∈ C := show decode (join (a,x)) ∈ Δ from hx.symm ▸ hz
    exact ⟨x, by rw [Function.comp_apply, output_on hm, hx]; exact hy⟩
  · rintro ⟨x, hx⟩
    let w := join (a,x)
    have hm : w ∈ C := by
      by_contra hn
      obtain ⟨k, hk⟩ := output_off hc hn
      obtain ⟨n, hn', hkn⟩ := Ultrafilter.nonempty_of_mem (inter_mem hx (hp.tail k))
      exact Bool.noConfusion ((hk n hkn).symm.trans hn')
    refine ⟨(decode w).2.1, ?_, (he _ _).mpr ⟨(decode w).2.2, hm⟩⟩
    rwa [← output_on hm]

end Idempotent_Ultrafilters.Selective
