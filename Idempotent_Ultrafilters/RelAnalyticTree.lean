module

public import Idempotent_Ultrafilters.RelAnalyticBase
public import Idempotent_Ultrafilters.RamseyGeneric

/-!
# Branches of internal trees on two binary and one numerical coordinate

A node of length n stores the two subsets below n and the graph of
the first n values of the witness. A code is a set of permitted nodes;
discarding nodes with missing predecessors does not change its branches.
All prefix tests, including validation of the complete witness graph,
are definable uniformly from the code.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Analytic

open ForcingName Set

variable {M : Set V} {k : ℕ} {a b g : Env k → Set ℕ} {n : Env k → ℕ}

noncomputable def node (X Y : Set ℕ) (z : ℕ → ℕ) (n : ℕ) : V :=
  ZFSet.pair (nat n) (ZFSet.pair (real (X ∩ Iio n))
    (ZFSet.pair (real (Y ∩ Iio n)) (real {j | ∃ i < n, Bases.cell i (z i) = j})))

def Branches (c : V) : Predicate := fun X Y z => ∀ n, node X Y z n ∈ c

theorem node_congr {X Y B C : Set ℕ} {z w : ℕ → ℕ} {n : ℕ}
    (e : ∀ i < n, (i ∈ B ↔ i ∈ X) ∧ (i ∈ C ↔ i ∈ Y) ∧ w i = z i) :
    node B C w n = node X Y z n := by
  have eq₁ : B ∩ Iio n = X ∩ Iio n := by
    ext i
    exact and_congr_left (fun h => (e i h).1)
  have eq₂ : C ∩ Iio n = Y ∩ Iio n := by
    ext i
    exact and_congr_left (fun h => (e i h).2.1)
  have eq₃ : {j | ∃ i < n, Bases.cell i (w i) = j} =
      {j | ∃ i < n, Bases.cell i (z i) = j} := by
    ext j
    exact exists_congr fun i => and_congr_right fun h => by rw [(e i h).2.2]
  unfold node
  rw [eq₁,eq₂,eq₃]

theorem branches_closed (M : Set V) (c : V) : PrefixClosed M (Branches c) := by
  intro X _ Y _ z _ approximates n
  obtain ⟨B,_,C,_,w,_,hw,e⟩ := approximates n
  rw [← node_congr e]
  exact hw n

private theorem bits_term (h : TransitiveZF M) (ha : RealTerm M a) (hn : Number M n) :
    RealTerm M fun v => a v ∩ Iio (n v) := by
  apply realAbstraction h (fun v i => i ∈ a v ∧ i < n v)
  have i := (first M k).num h
  exact (FilterTest.digit i ha.weaken).and ((i.mem hn.lift).congr fun _ _ => nat_mem)

private theorem entry_def (h : TransitiveZF M) (hg : RealTerm M g)
    {i j : Env k → ℕ} (hi : Number M i) (hj : Number M j) :
    Definable M fun v => Bases.cell (i v) (Recovery.decode (g v) (i v)) = j v :=
  ((numbered h hi (Recovery.decode_term h hg hi)).eq hj).congr fun _ _ => nat_inj.eq_iff

theorem graph_term (h : TransitiveZF M) (hg : RealTerm M g) :
    RealTerm M fun v => codeGraph (Recovery.decode (g v)) := by
  apply realAbstraction h (fun v j => ∃ i, Bases.cell i (Recovery.decode (g v) i) = j)
  apply exNat h
  exact entry_def h hg.weaken.weaken ((first M (k+1)).num h) ((first M k).num h).lift

theorem node_term (h : TransitiveZF M) (ha : RealTerm M a) (hb : RealTerm M b)
    (hg : RealTerm M g) (hn : Number M n) :
    Term M fun v => node (a v) (b v) (Recovery.decode (g v)) (n v) := by
  have d : RealTerm M fun v =>
      {j | ∃ i < n v, Bases.cell i (Recovery.decode (g v) i) = j} := by
    apply realAbstraction h
    apply exNat h
    have i := (first M (k+1)).num h
    exact ((i.mem hn.lift.lift).congr fun _ _ => nat_mem).and
      (entry_def h hg.weaken.weaken i ((first M k).num h).lift)
  exact hn.pair ((bits_term h ha hn).pair ((bits_term h hb hn).pair d h) h) h

theorem internal_of_decode (h : TransitiveZF M) {P : Predicate}
    (hd : ∀ {l : ℕ} {x y r : Env l → Set ℕ}, RealTerm M x → RealTerm M y → RealTerm M r →
      Definable M fun v => P (x v) (y v) (Recovery.decode (r v))) : Internal M P := by
  intro k a b g ha hb hg
  have d := hd ha hb hg
  have test := ((graph_term h hg).eq hg).congr
    (Q := fun v => codeGraph (Recovery.decode (g v)) = g v) fun _ _ => real_inj.eq_iff
  apply (test.and d).congr
  intro v _
  constructor
  · exact fun e => ⟨Recovery.decode (g v),e⟩
  · rintro ⟨z,ez,hz⟩
    rw [← ez,Recovery.leftInverse]
    exact ⟨rfl,hz⟩

theorem branches_internal (h : TransitiveZF M) {c : V} (hc : c ∈ M) :
    Internal M (Branches c) := by
  apply internal_of_decode h
  intro k a b g ha hb hg
  unfold Branches
  apply allNat h
  exact (node_term h ha.weaken hb.weaken hg.weaken ((first M k).num h)).mem (Term.param hc)

end Idempotent_Ultrafilters.Universe.Rel.Analytic
