module

public import Idempotent_Ultrafilters.Ports

/-!
# Removing the first letter of selected sequences

Shifting each selected sequence forward once and fixing all remaining
letters gives a bijection onto the alphabet minus its blocked letters.
The set of selected labels can itself depend on a definable parameter.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Ports

open ForcingName

variable {M : Set V} {X A B : V} (u : Ports M X A)

def blocked (B y : V) := ∃ a ∈ B, u.port a 0 = y

def Move (B x y : V) :=
  ∃ a ∈ B, ∃ n : ℕ, u.port a n = x ∧ u.port a (n+1) = y

open scoped Classical in
noncomputable def shift (B x : V) : V :=
  if e : ∃ y, u.Move B x y then e.choose else x

theorem shift_port (ba : B ⊆ A) {a : V} (ha : a ∈ B) (n : ℕ) :
    u.shift B (u.port a n) = u.port a (n+1) := by
  have ex : ∃ y, u.Move B (u.port a n) y := ⟨_,a,ha,n,rfl,rfl⟩
  rw [shift,dite_eq_left ex]
  obtain ⟨b,hb,m,eq,em⟩ := ex.choose_spec
  obtain ⟨rfl,rfl⟩ := u.inj b (ba hb) a (ba ha) m n eq
  exact em.symm

theorem shift_fixed {x : V} (hn : ¬ ∃ a ∈ B, ∃ n : ℕ, u.port a n = x) :
    u.shift B x = x := by
  have no : ¬ ∃ y, u.Move B x y := by
    rintro ⟨_,a,ha,n,e,_⟩
    exact hn ⟨a,ha,n,e⟩
  exact dite_eq_right no

theorem shift_inj (ba : B ⊆ A) : Function.Injective (u.shift B) := by
  intro x y eq
  by_cases e : ∃ a ∈ B, ∃ n : ℕ, u.port a n = x
  · obtain ⟨a,ha,n,rfl⟩ := e
    rw [u.shift_port ba ha] at eq
    by_cases f : ∃ b ∈ B, ∃ m : ℕ, u.port b m = y
    · obtain ⟨b,hb,m,rfl⟩ := f
      rw [u.shift_port ba hb] at eq
      obtain ⟨rfl,h⟩ := u.inj _ (ba ha) _ (ba hb) _ _ eq
      rw [Nat.succ.inj h]
    · rw [u.shift_fixed f] at eq
      exact (f ⟨a,ha,n+1,eq⟩).elim
  · rw [u.shift_fixed e] at eq
    by_cases f : ∃ b ∈ B, ∃ m : ℕ, u.port b m = y
    · obtain ⟨b,hb,m,rfl⟩ := f
      rw [u.shift_port ba hb] at eq
      exact (e ⟨b,hb,m+1,eq.symm⟩).elim
    · rwa [u.shift_fixed f] at eq

theorem shift_mem (ba : B ⊆ A) {x : V} (hx : x ∈ X) : u.shift B x ∈ X := by
  by_cases e : ∃ a ∈ B, ∃ n : ℕ, u.port a n = x
  · obtain ⟨a,ha,n,rfl⟩ := e
    rw [u.shift_port ba ha]
    exact u.mem _ (ba ha) _
  · rwa [u.shift_fixed e]

theorem shift_allowed (ba : B ⊆ A) (x : V) : ¬u.blocked B (u.shift B x) := by
  rintro ⟨a,ha,eq⟩
  by_cases e : ∃ b ∈ B, ∃ n : ℕ, u.port b n = x
  · obtain ⟨b,hb,n,rfl⟩ := e
    rw [u.shift_port ba hb] at eq
    exact (Nat.succ_ne_zero _ (u.inj _ (ba ha) _ (ba hb) _ _ eq).2.symm)
  · rw [u.shift_fixed e] at eq
    exact e ⟨a,ha,0,eq⟩

theorem shift_range (ba : B ⊆ A) (y : V) :
    (∃ x ∈ X, u.shift B x = y) ↔ y ∈ X ∧ ¬u.blocked B y := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨u.shift_mem ba hx,u.shift_allowed ba x⟩
  · rintro ⟨hy,hb⟩
    by_cases e : ∃ a ∈ B, ∃ n : ℕ, u.port a n = y
    · obtain ⟨a,ha,n,rfl⟩ := e
      cases n with
      | zero => exact (hb ⟨a,ha,rfl⟩).elim
      | succ n => exact ⟨_,u.mem _ (ba ha) n,u.shift_port ba ha n⟩
    · exact ⟨y,hy,u.shift_fixed e⟩

private theorem port_iff {a : V} (ha : a ∈ A) (n : ℕ) (x : V) :
    ZFSet.pair (ZFSet.pair a (nat n)) x ∈ u.graph ↔ u.port a n = x :=
  ⟨u.fn (u.atPort a ha n),fun e => e ▸ u.atPort a ha n⟩

variable {k : ℕ} {b x y : Env k → V}

theorem blocked_def (h : TransitiveZF M) (hb : Term M b)
    (ba : ∀ v, (∀ i, v i ∈ M) → b v ⊆ A) (hy : Term M y) :
    Definable M (fun v => u.blocked (b v) (y v)) := by
  have test : Definable M (fun v => ∃ a ∈ b v,
      ZFSet.pair (ZFSet.pair a (nat 0)) (y v) ∈ u.graph) := by
    apply Tower.bex h hb
    exact (Term.param u.inside).relation
      ((first M k).pair (Term.param (nat_mem_model h 0)) h) hy.weaken h
  exact test.congr fun v hv => exists_congr fun _ =>
    and_congr_right fun ha => u.port_iff (ba v hv ha) _ _

theorem move_def (h : TransitiveZF M) (hb : Term M b)
    (ba : ∀ v, (∀ i, v i ∈ M) → b v ⊆ A) (hx : Term M x) (hy : Term M y) :
    Definable M (fun v => u.Move (b v) (x v) (y v)) := by
  have test : Definable M (fun v => ∃ a ∈ b v, ∃ n : ℕ,
      ZFSet.pair (ZFSet.pair a (nat n)) (x v) ∈ u.graph ∧
      ZFSet.pair (ZFSet.pair a (nat (n+1))) (y v) ∈ u.graph) := by
    apply Tower.bex h hb
    apply exNat h
    have a := (first M k).weaken
    have n := (first M (k+1)).num h
    exact ((Term.param u.inside).relation (a.pair n h) hx.weaken.weaken h).and
      ((Term.param u.inside).relation (a.pair (Number.succ n h) h) hy.weaken.weaken h)
  exact test.congr fun v hv => exists_congr fun _ =>
    and_congr_right fun ha => exists_congr fun _ =>
      and_congr (u.port_iff (ba v hv ha) _ _) (u.port_iff (ba v hv ha) _ _)

theorem shift_def (h : TransitiveZF M) (hb : Term M b)
    (ba : ∀ v, (∀ i, v i ∈ M) → b v ⊆ A) (hx : Term M x) (hy : Term M y) :
    Definable M (fun v => u.shift (b v) (x v) = y v) := by
  have existsMove : Definable M (fun v => ∃ z ∈ M, u.Move (b v) (x v) z) := by
    apply Hierarchy.exValue
    exact u.move_def h hb.weaken (fun v hv => ba (drop v) (fun _ => hv _)) hx.weaken (first M k)
  apply ((u.move_def h hb ba hx hy).or ((hx.eq hy).and existsMove.neg)).congr
  intro v hv
  by_cases e : ∃ a ∈ b v, ∃ n : ℕ, u.port a n = x v
  · obtain ⟨a,ha,n,e⟩ := e
    have mem := pair_value_mem h u.inside (u.atPort _ (ba v hv ha) (n+1))
    have ex : ∃ z ∈ M, u.Move (b v) (x v) z := ⟨_,mem,a,ha,n,e,rfl⟩
    rw [← e,u.shift_port (ba v hv) ha]
    constructor
    · rintro (⟨c,hc,m,eq,em⟩ | ⟨_,no⟩)
      · obtain ⟨rfl,rfl⟩ := u.inj _ (ba v hv hc) _ (ba v hv ha) _ _ eq
        exact em
      · rw [e] at no
        exact (no ex).elim
    · exact fun eq => Or.inl ⟨a,ha,n,rfl,eq⟩
  · rw [u.shift_fixed e]
    have no (z) : ¬ u.Move (b v) (x v) z := by
      rintro ⟨a,ha,n,eq,_⟩
      exact e ⟨a,ha,n,eq⟩
    exact ⟨fun t => (t.resolve_left (no _)).1,
      fun t => Or.inr ⟨t,fun ⟨z,_,hz⟩ => no z hz⟩⟩

theorem shift_term (h : TransitiveZF M) (hb : Term M b)
    (ba : ∀ v, (∀ i, v i ∈ M) → b v ⊆ A) (hx : Term M x) :
    Term M (fun v => u.shift (b v) (x v)) := by
  apply Term.of_graph
  · intro v hv
    by_cases e : ∃ a ∈ b v, ∃ n : ℕ, u.port a n = x v
    · obtain ⟨a,ha,n,eq⟩ := e
      rw [← eq,u.shift_port (ba v hv) ha]
      exact pair_value_mem h u.inside (u.atPort _ (ba v hv ha) (n+1))
    · rw [u.shift_fixed e]
      exact hx.closed v hv
  · exact (u.shift_def h hb.weaken (fun v hv => ba (drop v) (fun _ => hv _))
      hx.weaken (first M k)).congr fun _ _ => eq_comm

theorem shift_graph (h : TransitiveZF M) (hx : X ∈ M) (hb : B ∈ M) (ba : B ⊆ A) :
    ∃ g ∈ M, Functional g ∧ ∀ x ∈ X, ZFSet.pair x (u.shift B x) ∈ g := by
  have t : Endomap M (u.shift B) := fun w =>
    u.shift_term h (Term.param hb) (fun _ _ => ba) w
  exact t.graph h hx

end Idempotent_Ultrafilters.Universe.Ports
