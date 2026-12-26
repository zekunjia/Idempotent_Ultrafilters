module

public import Idempotent_Ultrafilters.RelPlayReach
public import Idempotent_Ultrafilters.PureDiagonal
public import Idempotent_Ultrafilters.RelLimit

/-!
# Selective play with a ground-coded strategy

A single choice graph bounds branching before the selective set is
chosen. The diagonal test ranges over all states reachable via that
graph by either skipping or taking its moves. Only then is the actual
run produced by dependent choice in the model.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Play

open ForcingName Set

variable {M : Set V} {A z c : V} {p : Mixed.Family} {T : ℕ → V → V → Prop}

def Active (A : V) (T : ℕ → V → V → Prop) (n : ℕ) (x : V) := ∃ y ∈ A, T n x y

theorem active_def (h : TransitiveZF M) (ha : A ∈ M) (ht : Rule M T)
    {k : ℕ} {i : Env k → ℕ} {x : Env k → V} (hi : Number M i) (hx : Term M x) :
    Definable M fun v => Active A T (i v) (x v) := by
  unfold Active
  apply Tower.bex h (Term.param ha)
  exact ht hi.lift hx.weaken (first M k)

private theorem diagonal (h : TransitiveZF M) (hp : SelectiveOn M p)
    (ha : A ∈ M) (hz : z ∈ A) (hc : c ∈ M) (hf : Functional c)
    (ht : Rule M T) (hw : ∀ x ∈ A, {n | Active A T n x} ∈ p) :
    ∃ H ∈ p, ∀ i ∈ H, ∀ j ∈ H, i < j →
      ∀ x ∈ A, Reach M A z c (i+1) x → Active A T j x := by
  let R (i j : ℕ) := ∀ x ∈ A, Reach M A z c (i+1) x → Active A T j x
  have test : Diagonal.BinaryTest M R := by
    intro k i j hi hj
    unfold R
    apply Tower.ball h (Term.param ha)
    have x := first M k
    exact (reach_def h ha (h.transitive ha hz) hc (Number.succ hi.lift h) x).imp
      (active_def h ha ht hj.lift x)
  apply Pure.diagonal_test h hp test
  intro i
  have fin := (reach_finite M A z hf (i+1)).inter_of_left {x | x ∈ A}
  have finite_test (B : Set V) (hb : B.Finite) (sub : ∀ x ∈ B, x ∈ A) :
      {j | ∀ x ∈ B, Active A T j x} ∈ p := by
    induction B,hb using Set.Finite.induction_on with
    | empty => simpa using hp.1.univ
    | @insert x B _ _ ih =>
      have eq : {j | ∀ y ∈ insert x B, Active A T j y} =
          {j | Active A T j x} ∩ {j | ∀ y ∈ B, Active A T j y} := by ext; simp
      rw [eq]
      exact hp.1.inter (hw _ (sub x (mem_insert _ _)))
        (ih fun y hy => sub _ (mem_insert_of_mem _ hy))
  have e := finite_test _ fin (fun _ hx => hx.2)
  convert e using 1
  ext j
  exact ⟨fun h' x hx => h' _ hx.2 hx.1,fun h' x hx hr => h' _ ⟨hr,hx⟩⟩

theorem play (h : TransitiveZF M) (hc : InternalChoice M) (hp : SelectiveOn M p)
    (ha : A ∈ M) (hz : z ∈ A) (ht : Rule M T)
    (hw : ∀ x ∈ A, {n | Active A T n x} ∈ p) :
    ∃ H ∈ p, ∃ s : ℕ → V, omegaGraph s ∈ M ∧ (∀ i, s i ∈ A) ∧
      (∀ i ∈ H, T i (s i) (s (i+1))) ∧ ∀ i ∉ H, s (i+1) = s i := by
  let L (i : ℕ) (x y : V) := Active A T i x → T i x y
  have rule : Rule M L := fun hi hx hy => (active_def h ha ht hi hx).imp (ht hi hx hy)
  have total (i : ℕ) : ∀ x ∈ A, ∃ y ∈ A, L i x y := by
    intro x hx
    by_cases e : Active A T i x
    · obtain ⟨y,hy,t⟩ := e
      exact ⟨y,hy,fun _ => t⟩
    · exact ⟨x,hx,fun he => (e he).elim⟩
  obtain ⟨B,hb,R,hr,ser,incl,next⟩ := stamped h ha rule total
  obtain ⟨c,mc,fc,spec⟩ := hc.relationChoice h B hb R hr ser
  have move (i : ℕ) (x : V) (hx : x ∈ A) : ∃ y ∈ A, Move c i x y ∧ L i x y := by
    obtain ⟨b,_,pc,pr⟩ := spec _ (incl i _ hx)
    obtain ⟨y,hy,rfl,ly⟩ := next _ _ _ pr
    exact ⟨y,hy,pc,ly⟩
  obtain ⟨K,hk,hd⟩ := diagonal h hp ha hz mc fc ht hw
  let H := K ∩ {i | Active A T i z}
  have hh : H ∈ p := hp.1.inter hk (hw z hz)
  let U (i : ℕ) (x y : V) := (i ∈ H ∧ Move c i x y) ∨ (i ∉ H ∧ y = x)
  have hu : Rule M U := by
    intro k i x y hi hx hy
    have w : RealTerm M (fun _ : Env k => H) := Term.param (hp.1.subset hh)
    have test := FilterTest.digit hi w
    exact (test.and (move_def h mc hi hx hy)).or (test.neg.and (hy.eq hx))
  have full (i : ℕ) (x : V) (hx : x ∈ A) : ∃ y ∈ A, U i x y := by
    by_cases e : i ∈ H
    · obtain ⟨y,hy,m,_⟩ := move i x hx
      exact ⟨y,hy,Or.inl ⟨e,m⟩⟩
    · exact ⟨x,hx,Or.inr ⟨e,rfl⟩⟩
  obtain ⟨s,ms,s0,sm,st⟩ := chain h (hc.dependentChoice h) ha hz hu full
  have skip (i : ℕ) (hi : i ∉ H) : s (i+1) = s i :=
    ((st i).resolve_left (fun e => hi e.1)).2
  have reach := reachable (c := c) ms s0 sm
    (fun i => (st i).elim (fun e => Or.inr e.2) (fun e => Or.inl e.2))
  have good (i : ℕ) : ∀ j ∈ H, i ≤ j → Active A T j (s i) := by
    induction i with
    | zero => rw [s0]; exact fun _ hj _ => hj.2
    | succ i ih =>
      intro j hj hij
      by_cases hi : i ∈ H
      · exact hd i hi.1 j hj.1 hij _ (sm _) (reach _)
      · rw [skip i hi]
        exact ih j hj (Nat.le_of_succ_le hij)
  refine ⟨H,hh,s,ms,sm,?_,skip⟩
  intro i hi
  obtain ⟨y,_,e,ly⟩ := move i _ (sm i)
  have m := ((st i).resolve_right (fun e => e.1 hi)).2
  rw [(ZFSet.pair_inj.mp (fc m e)).2]
  exact ly (good i i hi le_rfl)

end Idempotent_Ultrafilters.Universe.Rel.Play
