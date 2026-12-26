module

public import Idempotent_Ultrafilters.UniverseSmallUnion
public import Idempotent_Ultrafilters.UniverseArrays
public import Idempotent_Ultrafilters.MathiasSiteBase

/-!
# Stacking witnesses for all tails

A single real codes witnesses for every tail of an input. This converts
uniformization on a set with a fixed finite stem to uniformization on the
underlying cone, by extracting the column immediately past that stem.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {N : Set V} {R : V}

abbrev column (Z : Set ℕ) (i : ℕ) := Bases.row Z i

def Stack (R : V) (X Z : Set ℕ) :=
  ∀ i : ℕ, ZFSet.pair (real (X ∩ {j | i ≤ j})) (real (column Z i)) ∈ R

variable {k : ℕ} {x z : Env k → Set ℕ} {i : Env k → ℕ}

theorem column_term (h : TransitiveZF N) (hz : RealTerm N z) (hi : Number N i) :
    RealTerm N (fun v => column (z v) (i v)) :=
  realAbstraction h (fun v j => Bases.cell (i v) j ∈ z v)
    (FilterTest.digit (numbered h hi.lift ((first N k).num h)) hz.weaken)

private theorem tail_term (h : TransitiveZF N) (hx : RealTerm N x) (hi : Number N i) :
    RealTerm N (fun v => x v ∩ {j | i v ≤ j}) := by
  have j := (first N k).num h
  exact realAbstraction h (fun v n => n ∈ x v ∧ i v ≤ n)
    ((FilterTest.digit j hx.weaken).and (Diagonal.le hi.lift j))

theorem stack_def (h : TransitiveZF N) (hr : R ∈ N) (hx : RealTerm N x) (hz : RealTerm N z) :
    Definable N (fun v => Stack R (x v) (z v)) := by
  unfold Stack
  apply allNat h
  have n := (first N k).num h
  exact (Term.param hr).relation (tail_term h hx.weaken n) (column_term h hz.weaken n) h

theorem stack_mem (h : TransitiveZF N) (hr : R ∈ N) :
    ∃ T ∈ N, ∀ X ∈ reals N, ∀ Z ∈ reals N,
      ZFSet.pair (real X) (real Z) ∈ T ↔ Stack R X Z := by
  obtain ⟨T,ht,et⟩ := relation_set h (reals_mem h) (reals_mem h)
    (R := fun a b => Stack R (asReal a) (asReal b))
    (stack_def h hr ((first N 1).toReal h) ((first N 0).toReal h).weaken)
  refine ⟨T,ht,fun X hx Z hz => ?_⟩
  rw [et]
  constructor
  · rintro ⟨a,_,b,_,hs,e⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    rwa [asReal_real,asReal_real] at hs
  · intro hs
    exact ⟨_,mem_family.mpr hx,_,mem_family.mpr hz,by rwa [asReal_real,asReal_real],rfl⟩

theorem stack_total (h : TransitiveZF N) (hc : DependentChoice N) {A : Set ℕ}
    (ha : A ∈ reals N) (hr : R ∈ N)
    (ht : ∀ X ∈ reals N, X ⊆ A → X.Infinite →
      ∃ E ∈ reals N, ZFSet.pair (real X) (real E) ∈ R)
    {X : Set ℕ} (hx : X ∈ reals N) (xs : X ⊆ A) (xi : X.Infinite) :
    ∃ Z ∈ reals N, Stack R X Z := by
  let P (i : ℕ) (z : V) :=
    z ∈ family (reals N) ∧ ZFSet.pair (real (X ∩ {j | i ≤ j})) z ∈ R
  have hd : Definable N (fun v : Env 2 => P (num (v 0)) (v 1)) := by
    have t := tail_term h (x := fun _ => X) (Term.param hx) ((first N 1).num h)
    have z := (first N 0).weaken
    exact (z.mem (Term.param (reals_mem h))).and ((Term.param hr).relation t z h)
  have total (i) : ∃ z ∈ N, P i z := by
    have hm := inter_mem_reals h (inter_mem_reals h hx ha) (tail_mem_reals h i)
    rw [inter_eq_self_of_subset_left xs] at hm
    have inf : (X ∩ {j | i ≤ j}).Infinite :=
      (xi.sdiff (finite_Iio i)).mono
        (show X \ Iio i ⊆ X ∩ {j | i ≤ j} from fun _ e => ⟨e.1,Nat.le_of_not_lt e.2⟩)
    obtain ⟨E,he,ep⟩ := ht _ hm (inter_subset_left.trans xs) inf
    exact ⟨_,he,mem_family.mpr he,ep⟩
  obtain ⟨s,hs,es⟩ := choose_sequence h hc (P := P) hd total
  choose E _ eq using fun i => mem_family_iff.mp (es i).1
  have graph : omegaGraph (fun i => real (E i)) ∈ N := by rwa [funext eq]
  refine ⟨_,array_pack h graph,fun i => ?_⟩
  rw [column,Bases.row_pack,eq]
  exact (es i).2

private theorem cutoff {s B : Set ℕ} (hs : s.Finite)
    (lt : ∀ i ∈ s, ∀ j ∈ B, i < j) :
    ∃ n : ℕ, ∀ E ⊆ B, (s ∪ E) ∩ {j | n ≤ j} = E := by
  rcases s.eq_empty_or_nonempty with rfl|hne
  · exact ⟨0,fun E _ => by simp⟩
  refine ⟨sSup s + 1,fun E es => ?_⟩
  ext i
  constructor
  · rintro ⟨hi,en⟩
    exact hi.resolve_left fun he => (Nat.not_succ_le_self _)
      (le_trans en (le_csSup hs.bddAbove he))
  · intro hi
    exact ⟨Or.inr hi,lt _ (Nat.sSup_mem hne hs.bddAbove) _ (es hi)⟩

theorem unstack (h : TransitiveZF N) {s B : Set ℕ} (hs : s.Finite) (hb : B ∈ reals N)
    (lt : ∀ i ∈ s, ∀ j ∈ B, i < j) {g : V} (hg : g ∈ N) (hf : Functional g)
    (he : ∀ E ∈ reals N, E ⊆ B → E.Infinite →
      ∃ Z ∈ reals N, ZFSet.pair (real (s ∪ E)) (real Z) ∈ g ∧ Stack R (s ∪ E) Z) :
    ∃ g ∈ N, Functional g ∧ ∀ E ∈ reals N, E ⊆ B → E.Infinite →
      ∃ Z ∈ reals N, ZFSet.pair (real E) (real Z) ∈ g ∧ ZFSet.pair (real E) (real Z) ∈ R := by
  obtain ⟨n,cut⟩ := cutoff hs lt
  let F (x : V) := real (column (asReal (applyGraph g (real (s ∪ asReal x)))) n)
  have d : Term N (fun v : Env 1 => F (v 0)) := by
    have a := Ramp.join h (a := fun _ => s) (Term.param (Two.finite_real h hs))
      ((first N 0).toReal h)
    have t := (Term.param hg).app a h (fun _ _ => hf)
    exact column_term h (t.toReal h) (i := fun _ => n) (Term.param (nat_mem_model h n))
  obtain ⟨W,hw,ew⟩ := h.power _ hb
  obtain ⟨G,hG,eG⟩ := d.graph_mem h hw
  have law (x y) : ZFSet.pair x y ∈ G ↔ x ∈ W ∧ F x = y := by
    rw [eG]
    constructor
    · rintro ⟨z,hz,e⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
      exact ⟨hz,rfl⟩
    · exact fun e => ⟨x,e.1,by rw [e.2]⟩
  refine ⟨G,hG,fun x y z hy hz => ((law _ _).mp hy).2.symm.trans ((law _ _).mp hz).2,?_⟩
  intro E hE es ei
  obtain ⟨Z,hz,p,st⟩ := he E hE es ei
  have hm : real E ∈ W := by
    refine (ew _).mpr ⟨hE,?_⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_real_iff.mp hx
    exact mem_real.mpr (es hj)
  have q := st n
  rw [cut _ es] at q
  have hr := array_row h hz (a := fun _ : Env 0 => n) (Term.param (nat_mem_model h n))
  refine ⟨_,hr.closed Fin.elim0 (fun i => Fin.elim0 i),(law _ _).mpr ⟨hm,?_⟩,q⟩
  unfold F
  rw [asReal_real,hf.apply_eq p,asReal_real]

end Idempotent_Ultrafilters.Universe
