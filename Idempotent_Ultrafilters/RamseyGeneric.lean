module

public import Idempotent_Ultrafilters.RawReduction
public import Idempotent_Ultrafilters.UniverseEncoding

/-!
# From local recovery below dense conditions to recovery on every generic

A recovery map is read by least-number search from a real, assigning
zero to empty rows. Thus the entire assertion of finite-fiber recovery
is an open test, including the existential quantifier on the map.
A counterexample would persist on a condition, contradicting density.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set FilterTest

variable {M : Set V} {k : ℕ} {a : Env k → Set ℕ}

namespace Recovery

open scoped Classical

def Entry (A : Set ℕ) (i j : ℕ) :=
  Bases.cell i j ∈ A ∨ ∀ n, Bases.cell i n ∉ A

theorem total (A : Set ℕ) (i : ℕ) : ∃ j, Entry A i j := by
  by_cases he : ∃ j, Bases.cell i j ∈ A
  · exact ⟨he.choose,Or.inl he.choose_spec⟩
  · exact ⟨0,Or.inr (not_exists.mp he)⟩

noncomputable def decode (A : Set ℕ) (i : ℕ) := Nat.find (total A i)

theorem leftInverse (g : ℕ → ℕ) : decode (codeGraph g) = g := by
  funext i
  rcases Nat.find_spec (total (codeGraph g) i) with e|e
  · exact (cell_mem.mp e).symm
  · exact (e _ (cell_mem.mpr rfl)).elim

theorem entry_def (h : TransitiveZF M) (ha : RealTerm M a)
    {i j : Env k → ℕ} (hi : Number M i) (hj : Number M j) :
    Definable M fun v => Entry (a v) (i v) (j v) := by
  unfold Entry
  refine (digit (numbered h hi hj) ha).or ?_
  apply allNat h
  exact (digit (numbered h hi.lift ((first M k).num h)) ha.weaken).neg

theorem decode_term (h : TransitiveZF M) (ha : RealTerm M a)
    {i : Env k → ℕ} (hi : Number M i) :
    Number M fun v => decode (a v) (i v) := by
  apply Term.of_graph (fun _ _ => nat_mem_model h _)
  have j := (first M k).num h
  have hd : Definable M (fun v : Env (k+1) =>
      Entry (a (drop v)) (i (drop v)) (num (v 0)) ∧
      ∀ n < num (v 0), ¬ Entry (a (drop v)) (i (drop v)) n) := by
    refine (entry_def h ha.weaken hi.lift j).and ?_
    apply allNat h
    have n := (first M (k+1)).num h
    exact ((n.mem j.lift).congr fun _ _ => nat_mem).imp
      (entry_def h ha.weaken.weaken hi.lift.lift n).neg
  apply (((first M k).mem (Term.param h.infinity)).and hd).congr
  intro v _
  change v 0 ∈ ZFSet.omega ∧ _ ↔ v 0 = nat (Nat.find (total (a (drop v)) (i (drop v))))
  rw [← Nat.find_eq_iff (total (a (drop v)) (i (drop v)))]
  constructor
  · rintro ⟨hm,e⟩
    rw [e,nat_num hm]
  · intro e
    rw [e,num_nat]
    exact ⟨nat_mem_omega _,rfl⟩

theorem map_code (h : TransitiveZF M) {A : Set ℕ} (ha : A ∈ reals M) :
    MapCode M (decode A) := by
  apply Unary.graph_mem _ h
  intro n i hi
  have d : RealTerm M (fun _ : Env n => A) := Term.param ha
  exact decode_term h d hi

theorem finite_def (h : TransitiveZF M) (ha : RealTerm M a) :
    Definable M (fun v => ∀ i, {n | decode (a v) n = i}.Finite) := by
  apply allNat h
  have i := (first M k).num h
  have d := decode_term h ha.weaken.weaken ((first M (k+1)).num h)
  have r := realAbstraction h (fun v n => decode (a (drop v)) n = num (v 0))
    ((d.eq i.lift).congr fun _ _ => nat_inj.eq_iff)
  exact (infinite_def h r).neg.congr fun _ _ => not_not

theorem pull (h : TransitiveZF M) (ha : RealTerm M a) {b : Env k → Set ℕ}
    (hb : RealTerm M b) : RealTerm M (fun v => decode (a v) ⁻¹' b v) :=
  realAbstraction h (fun v n => decode (a v) n ∈ b v)
    (digit (decode_term h ha.weaken ((first M k).num h)) hb.weaken)

end Recovery

theorem test_recovery (h : TransitiveZF M) {x : V} (hx : x ∈ M) :
    OpenTest M (fun _ : Env 0 => fun H => ∃ g, MapCode M g ∧
      (∀ i, {n | g n = i}.Finite) ∧
      Projection M (readFamily h x H) (genericFamily H) g) := by
  have ht : OpenTest M (fun _ : Env 0 => fun H => ∃ A ∈ reals M,
      (∀ i, {n | Recovery.decode A n = i}.Finite) ∧
      Projection M (readFamily h x H) (genericFamily H) (Recovery.decode A)) := by
    apply OpenTest.exReal h
    have a := (first M 0).toReal h
    refine (OpenTest.const (Recovery.finite_def h a)).and ?_ h
    unfold Projection
    apply OpenTest.allReal h
    have b := (first M 1).toReal h
    exact (OpenTest.read h hx (Recovery.pull h a.weaken b)).iff (OpenTest.filter b) h
  apply ht.congr
  intro _ _ H _
  constructor
  · exact fun ⟨A,ha,he⟩ => ⟨_,Recovery.map_code h ha,he⟩
  · rintro ⟨g,hg,he⟩
    exact ⟨_,numeric_real h hg,by rwa [Recovery.leftInverse]⟩

theorem dense_recovers (h : TransitiveZF M) (hm : M.Countable) (hc : DependentChoice M)
    (hd : ∀ x ∈ M, ∀ p : Reservoir M, ∃ q : Reservoir M, q ≤ p ∧
      ∀ H, Generic H → q ∈ H → Mixed.FreeOn (reals M) (readFamily h x H) →
        ∃ g, MapCode M g ∧ (∀ i, {n | g n = i}.Finite) ∧
          Projection M (readFamily h x H) (genericFamily H) g)
    {G : Set (Reservoir M)} (hg : Generic G) : RecoversAll h G := by
  intro U hu hf
  obtain ⟨x,hx,he⟩ := ((reservoirSite h).mem_ext G _).mp hu
  have eq : readFamily h x G = U := by
    ext A
    change real A ∈ (reservoirSite h).value G x ↔ _
    rw [he,mem_family]
  rw [← eq] at hf ⊢
  by_contra hn
  have ht := (test_free (k := 0) h hc hx).and ((test_recovery h hx).neg h) h
  obtain ⟨p,_,hp⟩ := ht.stabilize hg ⟨hf,hn⟩
  obtain ⟨q,hq,hr⟩ := hd x hx p
  obtain ⟨H,hh,hmq⟩ := exists_generic hm q
  obtain ⟨hfree,hbad⟩ := hp H hh (hh.1.upward hmq hq)
  exact hbad (hr H hh hmq hfree)

end Idempotent_Ultrafilters.Universe
