module

public import Idempotent_Ultrafilters.MassLedgerLanguage
public import Idempotent_Ultrafilters.MassObserveLimit
public import Idempotent_Ultrafilters.UniverseBinary
public import Idempotent_Ultrafilters.UniverseThin

/-! # Ground-program closure under almost sure fast subsequences -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Filter
open scoped Classical Topology

variable {N : Set V}

set_option synthInstance.maxSize 512

namespace Realization

variable {d : Model N} {z : Realization d} {s : V} {A : Set d.Sample}

theorem Meaning.fast (h : z.Meaning s A) {P : ℕ → Set (d.Sample)}
    (e : ∀ i, z.Meaning (constant (readAt s i)) (P i)) :
    ∃ g : ℕ → ℕ, Unary N g ∧ ∀ n,
      z.law.toMeasure.real ((A \ P (g n)) ∪ (P (g n) \ A)) ≤ (1 / 2 : ℝ) ^ n := by
  let a := fun i => constant (readAt s i)
  let D := fun i => volume d.w (Mass.diff s (a i)) + volume d.w (Mass.diff (a i) s)
  let T := fun n i : ℕ => n ≤ i ∧ D i < frac 1 (2 ^ n)
  have hN := d.model
  have u : Stream d.stage.C d.w s := h.event.2
  have t : Tendsto D atTop (𝓝 0) := by
    simpa only [D,a,zero_add] using (u.diff_constant hN d.stage.alg d.charge).add
      (u.constant_diff hN d.stage.alg d.charge)
  have ex (n : ℕ) : ∃ i, T n i := by
    have p : 0 < frac 1 (2 ^ n) := by unfold frac; positivity
    exact ((eventually_ge_atTop n).and (t.eventually (gt_mem_nhds p))).exists
  have test : Diagonal.BinaryTest N T := by
    intro k n i mn mi
    have ms : Term N (fun _ : Env k => s) := Term.param h.event.1
    have ma := constant_term hN (ms.readAt mi hN)
    have q := mass_internal hN d.stage.alg d.charge (diff_term hN ms ma)
    have p := mass_internal hN d.stage.alg d.charge (diff_term hN ma ms)
    have two : Number N (fun _ : Env k => 2) := Term.param (nat_mem_model hN 2)
    have one : Number N (fun _ : Env k => 1) := Term.param (nat_mem_model hN 1)
    apply (Diagonal.le mn mi).and
    apply ((q.add p hN).lt (Cut.fraction hN one (exponentiation hN two mn)) hN).congr
    intro w _
    have ea : Stream d.stage.C d.w (a (i w)) := (e (i w)).event.2
    rw [(u.diff ea hN d.stage.alg d.charge).mass_eq,(ea.diff u hN d.stage.alg d.charge).mass_eq]
  refine ⟨Diagonal.pick ex,fun m => Diagonal.least hN test ex m,fun n => ?_⟩
  let i := Diagonal.pick ex n
  refine (measureReal_union_le _ _).trans ?_
  rw [(h.diff (e i)).volume_eq,((e i).diff h).volume_eq]
  apply (Diagonal.pick_spec ex n).2.le.trans
  simp only [frac,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem Meaning.fast_ae (h : z.Meaning s A) {P : ℕ → Set (d.Sample)}
    (e : ∀ i, z.Meaning (constant (readAt s i)) (P i)) :
    ∃ g : ℕ → ℕ, Unary N g ∧
      ∀ᵐ y ∂z.law.toMeasure, ∀ᶠ n in atTop, y ∈ P (g n) ↔ y ∈ A := by
  obtain ⟨g,mg,b⟩ := h.fast e
  let μ := z.law.toMeasure
  let U := fun n => (A \ P (g n)) ∪ (P (g n) \ A)
  have fin : ∑' i, μ (U i) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum
      (g := fun n => ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) ?_) ?_)
    · intro i
      change μ (U i) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ i)
      rw [← ofReal_measureReal (measure_ne_top μ (U i))]
      exact ENNReal.ofReal_le_ofReal (b i)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) summable_geometric_two]
    exact ENNReal.ofReal_lt_top
  refine ⟨g,mg,?_⟩
  filter_upwards [ae_eventually_notMem fin] with y hy
  filter_upwards [hy] with n hn
  exact ⟨fun p => by_contra fun a => hn (.inr ⟨p,a⟩),
    fun a => by_contra fun p => hn (.inl ⟨a,p⟩)⟩

theorem Express.from_limit
    (nor : ∀ x : ℕ → V, omegaGraph x ∈ N → ∀ P : ℕ → Set (d.Sample),
      (∀ i, z.Meaning (x i) (P i)) → (∀ i, z.Express (P i)) → z.Express (⋃ i, P i)ᶜ)
    (h : z.Meaning s A)
    (e : ∀ i, ∃ Q, z.Meaning (constant (readAt s i)) Q ∧ z.Express Q) : z.Express A := by
  choose P m p using e
  obtain ⟨g,mg,ag⟩ := h.fast_ae m
  have hN := d.model
  let x := fun n i => constant (readAt s (g (n+i)))
  let y := fun n => omegaGraph (x n)
  let t := fun n => Mass.diff (constant d.stage.X) (d.merge (y n))
  let B := fun n => (⋃ i, P (g (n+i)))ᶜ
  have yt {k} {n : Env k → ℕ} (mn : Number N n) :
      Term N fun u => y (n u) := by
    apply Term.graph_by hN (F := fun u => x (n u))
    have j := mg (plus hN mn.lift ((first N k).num hN))
    exact constant_term hN ((Term.param h.event.1).readAt j hN)
  have my (n : ℕ) : y n ∈ N :=
    (yt (n := fun _ : Env 0 => n) (Term.param (nat_mem_model hN n))).closed
      Fin.elim0 (fun i => Fin.elim0 i)
  have mt : omegaGraph t ∈ N := by
    apply omegaGraph_of_term hN
    exact diff_term hN (Term.param z.meaning_all.event.1)
      (d.merge_term (yt ((first N 0).num hN)))
  have mb (n : ℕ) : z.Meaning (t n) (B n) := by
    apply Meaning.compl
    apply Meaning.merge (my n)
    intro i
    simp only [y,readAt_graph]
    exact m _
  have eb (n : ℕ) : z.Express (B n) :=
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

end Realization

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
