module

public import Idempotent_Ultrafilters.UniverseChoice
public import Idempotent_Ultrafilters.UniverseInfinite

/-! # Internal sequences through a definable family of dense requirements -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V}

namespace Fusion

/-- A set in the model containing all ordered pairs of elements of the
given sets, using two applications of internal power set. -/
theorem bound (h : TransitiveZF M) {A B : V} (ha : A ∈ M) (hb : B ∈ M) :
    ∃ Z ∈ M, ∀ x ∈ A, ∀ y ∈ B, ZFSet.pair x y ∈ Z := by
  have hu := h.unions _ (h.pairing _ ha _ hb)
  rw [ZFSet.sUnion_pair] at hu
  obtain ⟨S,hs,he⟩ := h.power _ hu
  obtain ⟨Z,hz,hz'⟩ := h.power _ hs
  refine ⟨Z,hz,fun x hx y hy => (hz' _).mpr
    ⟨ordered_mem h (h.transitive ha hx) (h.transitive hb hy),?_⟩⟩
  intro z hmem
  have hxy := ordered_mem h (h.transitive ha hx) (h.transitive hb hy)
  refine (he z).mpr ⟨h.transitive hxy hmem,?_⟩
  rw [ZFSet.pair,ZFSet.mem_pair] at hmem
  rcases hmem with rfl|rfl
  · intro t ht
    rw [ZFSet.mem_singleton] at ht
    exact ZFSet.mem_union.mpr (Or.inl (ht.symm ▸ hx))
  · intro t ht
    rw [ZFSet.mem_pair] at ht
    rcases ht with rfl|rfl
    · exact ZFSet.mem_union.mpr (Or.inl hx)
    · exact ZFSet.mem_union.mpr (Or.inr hy)

/-- An internally coded sequence has internal range. -/
theorem range_mem (h : TransitiveZF M) {s : ℕ → V} (hs : omegaGraph s ∈ M) :
    ZFSet.range s ∈ M := by
  have ht := (Term.param hs).relation ((first M 1).num h) (first M 0).weaken h
  have hp : Definable M (fun v : Env 1 => ∃ n : ℕ, ZFSet.pair (nat n) (v 0) ∈ omegaGraph s) :=
    exNat h _ ht
  have hub := h.unions _ (h.unions _ hs)
  obtain ⟨Y,hy,he⟩ := hp.separate h hub
  have e : Y = ZFSet.range s := by
    apply ZFSet.ext
    intro z
    rw [he,ZFSet.mem_range]
    simp only [pair_mem_omegaGraph]
    refine ⟨And.right,?_⟩
    rintro ⟨n,rfl⟩
    have hm : ZFSet.pair (nat n) (s n) ∈ omegaGraph s := by simp
    exact ⟨ZFSet.mem_sUnion.mpr ⟨{nat n,s n},ZFSet.mem_sUnion.mpr
      ⟨_,hm,ZFSet.mem_pair.mpr (Or.inr rfl)⟩,ZFSet.mem_pair.mpr (Or.inr rfl)⟩,n,rfl⟩
  rwa [← e]

noncomputable def state (n : ℕ) (X : Set ℕ) : V := ZFSet.pair (nat n) (real X)

@[simp] theorem state_eq {n m : ℕ} {X Y : Set ℕ} :
    state n X = state m Y ↔ n = m ∧ X = Y := by
  simp [state,nat_inj.eq_iff,real_inj.eq_iff]

def Node (M : Set V) (x : V) :=
  ∃ n : ℕ, ∃ X ∈ reals M, X.Infinite ∧ x = state n X

def Edge (M : Set V) (P : ℕ → Set ℕ → Prop) (z : V) :=
  ∃ n : ℕ, ∃ X ∈ reals M, ∃ Y ∈ reals M, X.Infinite ∧ Y.Infinite ∧
    (Y \ X).Finite ∧ P n Y ∧ z = ZFSet.pair (state n X) (state (n+1) Y)

theorem node_set (h : TransitiveZF M) : ∃ S ∈ M, ∀ z, z ∈ S ↔ Node M z := by
  obtain ⟨Z,hz,hb⟩ := bound h h.infinity (reals_mem h)
  have hp : Definable M (fun v : Env 1 => Node M (v 0)) := by
    unfold Node
    apply exNat h
    apply exReal h
    have hx := (first M 2).toReal h
    have hn := ((first M 1).num h).lift
    exact (infinite_def h hx).and ((first M 0).weaken.weaken.eq (hn.pair hx h))
  obtain ⟨S,hs,he⟩ := hp.separate h hz
  refine ⟨S,hs,fun z => (he z).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨n,X,hX,_,rfl⟩
  exact hb _ (nat_mem_omega n) _ (mem_family.mpr hX)

variable {P : ℕ → Set ℕ → Prop}

theorem edge_set (h : TransitiveZF M)
    (hp : Definable M (fun v : Env 2 => P (num (v 0)) (asReal (v 1))))
    {S : V} (hs : S ∈ M) (he : ∀ z, z ∈ S ↔ Node M z) :
    ∃ R ∈ M, ∀ z, z ∈ R ↔ Edge M P z := by
  obtain ⟨Z,hz,hb⟩ := bound h hs hs
  have hd : Definable M (fun v : Env 1 => Edge M P (v 0)) := by
    unfold Edge
    apply exNat h
    apply exReal h
    apply exReal h
    have hy := (first M 3).toReal h
    have hx := (first M 2).weaken.toReal h
    have hn := ((first M 1).num h).lift.lift
    have p : Definable M (fun v : Env 4 => P (num (drop (drop v) 0)) (asReal (v 0))) :=
      hp.reindex (Fin.cons (2 : Fin 4) (fun _ : Fin 1 => 0))
    have pair := (hn.pair hx h).pair ((Number.succ hn h).pair hy h) h
    exact (infinite_def h hx).and ((infinite_def h hy).and ((almost_def h hy hx).and
      (p.and ((first M 0).weaken.weaken.weaken.eq pair))))
  obtain ⟨R,hr,hr'⟩ := hd.separate h hz
  refine ⟨R,hr,fun z => (hr' z).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨n,X,hX,Y,hY,hi,hj,_,_,rfl⟩
  exact hb _ ((he _).mpr ⟨n,X,hX,hi,rfl⟩) _ ((he _).mpr ⟨n+1,Y,hY,hj,rfl⟩)

end Fusion

open Fusion

/-- Internal dependent choice meets a definable sequence of dense
requirements below any prescribed infinite real. The returned graph is
in the model; its existence is not merely an external sequence choice. -/
theorem fusion (h : TransitiveZF M) (hc : DependentChoice M)
    {P : ℕ → Set ℕ → Prop}
    (hp : Definable M (fun v : Env 2 => P (num (v 0)) (asReal (v 1))))
    (hd : ∀ n, ∀ A ∈ reals M, A.Infinite →
      ∃ B ∈ reals M, B.Infinite ∧ (B \ A).Finite ∧ P n B)
    {A : Set ℕ} (ha : A ∈ reals M) (hi : A.Infinite) :
    ∃ s : ℕ → Set ℕ, omegaGraph (fun i => real (s i)) ∈ M ∧ s 0 = A ∧
      (∀ n, (s n).Infinite) ∧ (∀ n, (s (n+1) \ s n).Finite) ∧
      ∀ n, P n (s (n+1)) := by
  obtain ⟨S,hs,hS⟩ := node_set h
  obtain ⟨R,hr,hR⟩ := edge_set h hp hs hS
  have ht : Serial S R := by
    intro x hxs
    obtain ⟨n,X,hx,hxi,rfl⟩ := (hS _).mp hxs
    obtain ⟨Y,hy,hyi,he,hyP⟩ := hd n X hx hxi
    exact ⟨_,(hS _).mpr ⟨n+1,Y,hy,hyi,rfl⟩,
      (hR _).mpr ⟨n,X,hx,Y,hy,hxi,hyi,he,hyP,rfl⟩⟩
  obtain ⟨u,hu,h0,hmem,hstep⟩ := hc S hs R hr ht _ ((hS _).mpr ⟨0,A,ha,hi,rfl⟩)
  choose k s _ hsi he using fun i => (hS _).mp (hmem i)
  have hzero : k 0 = 0 ∧ s 0 = A := state_eq.mp ((he 0).symm.trans h0)
  have next (i : ℕ) :
      k (i+1) = k i + 1 ∧ (s (i+1) \ s i).Finite ∧ P (k i) (s (i+1)) := by
    obtain ⟨n,X,_,Y,_,_,_,hf,hp',e⟩ := (hR _).mp (hstep i)
    rw [he,he,ZFSet.pair_inj,state_eq,state_eq] at e
    obtain ⟨⟨rfl,rfl⟩,⟨hk,rfl⟩⟩ := e
    exact ⟨hk,hf,hp'⟩
  have index (i) : k i = i := by
    induction i with
    | zero => exact hzero.1
    | succ i ih => rw [(next i).1,ih]
  refine ⟨s,?_,hzero.2,hsi,fun i => (next i).2.1,fun i => ?_⟩
  · have e : u = fun i => state i (s i) := funext fun i => by rw [he,index]
    have hm := range_mem h hu
    rw [e] at hm
    exact hm
  · simpa only [index] using (next i).2.2

end Idempotent_Ultrafilters.Universe
