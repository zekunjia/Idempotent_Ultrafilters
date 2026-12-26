module

public import Idempotent_Ultrafilters.MassHit
public import Idempotent_Ultrafilters.MassApproxStable
public import Idempotent_Ultrafilters.MassSandwich
public import Idempotent_Ultrafilters.UniverseSmallUnion

/-! # Uniform finite joins of coded lists of events -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName

/-- The first n events of a table of streams, joined pointwise. The
bounding set makes this operation total even for malformed tables. -/
noncomputable def initial (X t : V) (n : ℕ) : V :=
  omegaGraph fun i => ZFSet.sep (fun x => ∃ j < n, x ∈ readAt (readAt t j) i) X

variable {M : Set V} {X t x : V} {i n : ℕ}

theorem initial_term (h : TransitiveZF M) {k : ℕ} {a b : Env k → V} {m : Env k → ℕ}
    (ha : Term M a) (hb : Term M b) (hm : Number M m) :
    Term M fun v => initial (a v) (b v) (m v) := by
  unfold initial
  apply Term.graph_by h
  apply ha.weaken.comprehend h
  apply exNat h
  have j := (first M (k+2)).num h
  have i := ((first M k).num h).lift.lift
  apply ((j.mem hm.lift.lift.lift).congr fun _ _ => nat_mem).and
  exact (first M (k+1)).weaken.mem ((hb.weaken.weaken.weaken.readAt j h).readAt i h)

theorem mem_initial : x ∈ readAt (initial X t n) i ↔
    x ∈ X ∧ ∃ j < n, x ∈ readAt (readAt t j) i := by
  rw [initial,readAt_graph,ZFSet.mem_sep]

theorem initial_mono {m : ℕ} (le : n ≤ m) (i : ℕ) :
    readAt (initial X t n) i ⊆ readAt (initial X t m) i := by
  intro x hx
  obtain ⟨a,j,hj,b⟩ := mem_initial.mp hx
  exact mem_initial.mpr ⟨a,j,hj.trans_le le,b⟩

@[simp] theorem initial_zero (X t : V) : initial X t 0 = constant ∅ := by
  apply congrArg omegaGraph
  funext i
  ext x
  simp

namespace Space

variable (d : Space M)

theorem initial_succ (ev : ∀ i, d.Event (readAt t i)) (n : ℕ) :
    initial d.X t (n+1) = join (initial d.X t n) (readAt t n) := by
  apply congrArg omegaGraph
  funext i
  ext x
  rw [ZFSet.mem_sep,ZFSet.mem_union,mem_initial]
  constructor
  · rintro ⟨mx,j,hj,b⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · exact .inl ⟨mx,j,h,b⟩
    exact .inr b
  · rintro (⟨mx,j,hj,b⟩ | b)
    · exact ⟨mx,j,hj.trans (Nat.lt_succ_self _),b⟩
    exact ⟨d.alg.sub _ ((ev n).2.2.1 i) b,n,Nat.lt_succ_self n,b⟩

theorem initial_event (ev : ∀ i, d.Event (readAt t i)) (n : ℕ) :
    d.Event (initial d.X t n) := by
  induction n with
  | zero =>
    have a := d.alg.diff _ d.alg.univ _ d.alg.univ
    rw [show d.X \ d.X = ∅ by ext; simp] at a
    rw [initial_zero]
    exact ⟨constant_mem d.model d.model.empty,constant_stream d.model d.alg d.charge a⟩
  | succ n ih =>
    rw [d.initial_succ ev n]
    exact ih.join (ev n)

theorem hit_initial {H : Set d.P} (hg : d.site.GroundGeneric H)
    (ev : ∀ i, d.Event (readAt t i)) (n : ℕ) :
    d.Hit H (initial d.X t n) ↔ ∃ i < n, d.Hit H (readAt t i) := by
  induction n with
  | zero =>
    refine iff_of_false (fun a => ?_) (by simp)
    have e := a.pos (d.initial_event ev 0)
    rw [initial_zero,volume_constant,d.charge.empty d.model] at e
    exact lt_irrefl _ e
  | succ n ih =>
    rw [d.initial_succ ev,d.hit_join hg (d.initial_event ev n) (ev n),ih]
    constructor
    · rintro (⟨i,hi,a⟩ | a)
      · exact ⟨i,hi.trans (Nat.lt_succ_self _),a⟩
      exact ⟨n,Nat.lt_succ_self n,a⟩
    · rintro ⟨i,hi,a⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with e | rfl
      · exact .inl ⟨i,e,a⟩
      exact .inr a

end Space

end Idempotent_Ultrafilters.Universe.Mass
