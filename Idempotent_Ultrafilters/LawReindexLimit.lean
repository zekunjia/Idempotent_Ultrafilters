module

public import Idempotent_Ultrafilters.LawReindexExpress
public import Idempotent_Ultrafilters.LawReindexLimitFast

/-!
# Closure of ground instruction readings under stream limits

The first layer of NOR gates computes the complements of tail unions.
Their NOR is the limsup and agrees almost surely with the limit. Both
layers have ground-model graphs; only the sets interpreting the events
are taken in the sheet space.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.Express

open ForcingName Set MeasureTheory Filter

set_option synthInstance.maxSize 512

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}
  {d : System N W v R} {s : V} {A : Set (Sheet d.B)}

theorem from_limit
    (nor : ∀ x : ℕ → V, omegaGraph x ∈ N → ∀ P : ℕ → Set (Sheet d.B),
      (∀ i, d.Meaning (x i) (P i)) → (∀ i, d.Express (P i)) → d.Express (⋃ i, P i)ᶜ)
    (h : d.Meaning s A)
    (e : ∀ i, ∃ Q, d.Meaning (constant (readAt s i)) Q ∧ d.Express Q) : d.Express A := by
  choose P m p using e
  obtain ⟨g,mg,ag⟩ := h.fast_ae m
  have z := d.model
  let x := fun n i => constant (readAt s (g (n+i)))
  let y := fun n => omegaGraph (x n)
  let t := fun n => Mass.diff (constant d.stage.X) (d.merge (y n))
  let B := fun n => (⋃ i, P (g (n+i)))ᶜ
  have yt {k} {n : Env k → ℕ} (mn : Number N n) :
      Term N fun u => y (n u) := by
    apply Term.graph_by z (F := fun u => x (n u))
    have j := mg (plus z mn.lift ((first N k).num z))
    exact constant_term z ((Term.param h.event.1).readAt j z)
  have my (n : ℕ) : y n ∈ N :=
    (yt (n := fun _ : Env 0 => n) (Term.param (nat_mem_model z n))).closed
      Fin.elim0 (fun i => Fin.elim0 i)
  have mt : omegaGraph t ∈ N := by
    apply omegaGraph_of_term z
    exact diff_term z (Term.param d.visible_all.event.1)
      (d.merge_term (yt ((first N 0).num z)))
  have mb (n : ℕ) : d.Meaning (t n) (B n) := by
    apply Meaning.compl
    apply Meaning.merge (my n)
    intro i
    simp only [y,readAt_graph]
    exact m _
  have eb (n : ℕ) : d.Express (B n) :=
    nor (x n) (my n) (fun i => P (g (n+i))) (fun _ => m _) (fun _ => p _)
  apply (nor t mt B mb eb).congr
  filter_upwards [ag] with w hw
  obtain ⟨k,hk⟩ := eventually_atTop.mp hw
  change (w ∉ ⋃ n, B n) ↔ w ∈ A
  constructor
  · intro a
    by_contra b
    apply a
    exact mem_iUnion.mpr ⟨k,fun u => by
      obtain ⟨i,hi⟩ := mem_iUnion.mp u
      exact b ((hk (k+i) (Nat.le_add_right _ _)).mp hi)⟩
  intro a u
  obtain ⟨n,r⟩ := mem_iUnion.mp u
  exact r (mem_iUnion.mpr ⟨k,(hk (n+k) (Nat.le_add_left _ _)).mpr a⟩)

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.Express
