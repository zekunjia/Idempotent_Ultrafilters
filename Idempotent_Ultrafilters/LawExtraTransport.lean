module

public import Idempotent_Ultrafilters.LawExtraSearch
public import Idempotent_Ultrafilters.CollapseSearch
public import Idempotent_Ultrafilters.SampleMenuMark

/-! # A single numerical code for the finite lookups in a coupling search -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.OrbitSearch

open Set ForcingName Words Track
open Law.Search (Triple Node)
open scoped Classical

variable {M : Set V} (c : Word ↪ ℕ) (F : Set Triple)

def markers (s : ℕ → V) : Set ℕ := {m | s m = nat 1}

def viable (n : ℕ) (X A : Set ℕ) (u : ℕ → ℕ) : Prop :=
  Law.Search.Live c F (Idempotent_Ultrafilters.bits (c ⁻¹' A),Idempotent_Ultrafilters.bits X)
    ⟨n,fun i => u i.val⟩

theorem viable_iff (hf : IsClosed F) (X A : Set ℕ) :
    (∃ u, ∀ n, viable c F n X A u) ↔
      ∃ u, (Idempotent_Ultrafilters.bits (c ⁻¹' A),Idempotent_Ultrafilters.bits X,u) ∈ F := by
  constructor
  · rintro ⟨u,h⟩
    let f (n : ℕ) : Node := ⟨n,fun i => u i.val⟩
    exact Law.Search.chain_witness (f := f) hf fun n =>
      ⟨Nat.lt_succ_self n,fun _ _ => rfl,h _⟩
  · rintro ⟨u,hu⟩
    exact ⟨u,fun _ => ⟨_,hu,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩⟩

theorem viable_mono {n m : ℕ} {X A Y B : Set ℕ} {u v : ℕ → ℕ}
    (le : n ≤ m) (ex : ∀ i < n, i ∈ X ↔ i ∈ Y)
    (ea : ∀ i < n, i ∈ A ↔ i ∈ B) (eu : ∀ i < n, u i = v i)
    (h : viable c F m X A u) : viable c F n Y B v := by
  obtain ⟨z,hz,a,b,d⟩ := h
  refine ⟨z,hz,fun i hi => ?_,fun i hi => ?_,fun i => ?_⟩
  · exact (a i (hi.trans_le le)).trans (Bool.eq_iff_iff.mpr
      (by simpa only [Idempotent_Ultrafilters.bits,decide_eq_true_eq,mem_preimage]
          using ea (c i) hi))
  · exact (b i (hi.trans_le le)).trans (Bool.eq_iff_iff.mpr
      (by simpa only [Idempotent_Ultrafilters.bits,decide_eq_true_eq] using ex i hi))
  · exact (d ⟨i.val,i.isLt.trans_le le⟩).trans (eu i.val i.isLt)

def test : Query := fun n X s u => viable c F n X (markers s) u

theorem finite_test : Query.FiniteTest (test c F) where
  parameters := by
    intro u n X Y s t e d
    have f (i) (hi : i < n) : i ∈ markers s ↔ i ∈ markers t := by
      simp only [markers,mem_ofPred_eq,d i hi]
    exact ⟨viable_mono c F le_rfl e f (fun _ _ => rfl),
      viable_mono c F le_rfl (fun i h => (e i h).symm) (fun i h => (f i h).symm)
        (fun _ _ => rfl)⟩
  choices := by
    intro X s n u v e
    exact ⟨viable_mono c F le_rfl (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) e,
      viable_mono c F le_rfl (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
        (fun i h => (e i h).symm)⟩
  down := fun _ _ _ _ _ le =>
    viable_mono c F le (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl)

def ones (j : ℕ) := {n | entry j n = 1}

def book := {m | ∃ i j k, Bases.cell i (Bases.cell j k) = m ∧
  viable c F (size i) (ones j) (ones k) (entry i)}

theorem in_book (i j k : ℕ) : Bases.cell i (Bases.cell j k) ∈ book c F ↔
    viable c F (size i) (ones j) (ones k) (entry i) := by
  constructor
  · rintro ⟨i',j',k',e,h⟩
    obtain ⟨rfl,eq⟩ := Bases.cell_injective e
    obtain ⟨rfl,rfl⟩ := Bases.cell_injective eq
    exact h
  · exact fun h => ⟨i,j,k,rfl,h⟩

theorem prefix_exists (n : ℕ) (X : Set ℕ) : ∃ j, ∀ i < n, (entry j i = 1 ↔ i ∈ X) := by
  obtain ⟨j,_,e⟩ := node_exists (fun i => if i ∈ X then 1 else 0) n
  exact ⟨j,fun i hi => by rw [e i hi]; by_cases h : i ∈ X <;> simp [h]⟩

theorem lookup (i : ℕ) (X : Set ℕ) (s : ℕ → V) :
    test c F (size i) X s (entry i) ↔
    ∃ j k, Bases.cell i (Bases.cell j k) ∈ book c F ∧
      ∀ l < size i, (entry j l = 1 ↔ l ∈ X) ∧ (entry k l = 1 ↔ s l = nat 1) := by
  constructor
  · intro ht
    obtain ⟨j,e⟩ := prefix_exists (size i) X
    obtain ⟨k,d⟩ := prefix_exists (size i) (markers s)
    refine ⟨j,k,(in_book c F i j k).mpr ?_,fun l hl => ⟨e l hl,d l hl⟩⟩
    exact viable_mono c F le_rfl (fun l h => (e l h).symm)
      (fun l h => (d l h).symm) (fun _ _ => rfl) ht
  · rintro ⟨j,k,h,hj⟩
    exact viable_mono c F le_rfl (fun l e => (hj l e).1)
      (fun l e => (hj l e).2) (fun _ _ => rfl) ((in_book c F i j k).mp h)

theorem coded (h : TransitiveZF M) (hb : book c F ∈ reals M) :
    Query.Coded M (test c F) := by
  intro d i X r hi hx hr
  simp_rw [lookup]
  apply exNat h
  apply exNat h
  have j := ((first M d).num h).lift
  have k := (first M (d+1)).num h
  apply (FilterTest.digit (A := fun _ => book c F)
    (numbered h hi.lift.lift (numbered h j k)) (Term.param hb)).and
  apply allNat h
  have l := (first M (d+2)).num h
  have one : Number M (fun _ : Env (d+3) => 1) := Term.param (nat_mem_model h _)
  apply ((l.mem (size_def h hi.lift.lift.lift)).congr fun _ _ => nat_mem).imp
  exact ((((entry_def h j.lift l).eq one).congr fun _ _ => nat_inj.eq_iff).iff
    (FilterTest.digit l hx.weaken.weaken.weaken)).and
    ((((entry_def h k.lift l).eq one).congr fun _ _ => nat_inj.eq_iff).iff
      ((hr.weaken.weaken.weaken.readAt l h).eq one))

noncomputable def signal (A : Set ℕ) :=
  seconds (Sample.MenuTable.mark (fun _ => nat 0) A)

theorem signal_mem (h : TransitiveZF M) {A : Set ℕ} (ha : A ∈ reals M) :
    omegaGraph (signal A) ∈ M :=
  seconds_mem h (Sample.MenuTable.mark_mem h
    (omegaGraph_of_term h (Term.param (nat_mem_model h 0))) ha)

theorem signal_nat (A : Set ℕ) (i : ℕ) : signal A i ∈ ZFSet.omega := by
  simp only [signal,seconds,Sample.MenuTable.mark,rightPart_pair]
  exact nat_mem_omega _

theorem markers_signal (A : Set ℕ) : markers (signal A) = A := by
  ext i
  by_cases h : i ∈ A <;>
    simp [markers,signal,seconds,Sample.MenuTable.mark,rightPart_pair,nat_inj.eq_iff,h]

theorem markers_mem (h : TransitiveZF M) {s : ℕ → V} (hs : omegaGraph s ∈ M) :
    markers s ∈ reals M :=
  (realAbstraction h (fun _ : Env 0 => fun i => s i = nat 1)
    ((Diagonal.term h hs ((first M 0).num h)).eq (Term.param (nat_mem_model h 1)))).closed
      Fin.elim0 (fun i => Fin.elim0 i)

end Idempotent_Ultrafilters.Universe.OrbitSearch
