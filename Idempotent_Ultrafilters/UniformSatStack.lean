module

public import Idempotent_Ultrafilters.RawGather

/-!
# Internal assignments for satisfaction in a set

A stack is a relation from the natural numbers to the domain. Only
agreement on the coordinates currently in use matters. Thus all stacks
are bounded by the internal power set of a single product, independently
of the formula, and inserting a bound variable is a definable shift.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Bounded

open ForcingName Hierarchy Tower

variable {M : Set V} {k n : ℕ} {W s t x : V}

/-- All addresses are finite ordinals and all entries lie in the domain. -/
def Stack (W s : V) : Prop :=
  ∀ p ∈ s, ∃ i ∈ ZFSet.omega, ∃ z ∈ W, ZFSet.pair i z = p

def Succ (M : Set V) (i j : V) : Prop :=
  ∀ u ∈ M, u ∈ j ↔ u = i ∨ u ∈ i

def NextCell (M : Set V) (s x i z : V) : Prop :=
  (i = nat 0 ∧ z = x) ∨ ∃ j ∈ ZFSet.omega, Succ M j i ∧ ZFSet.pair j z ∈ s

def Push (M : Set V) (W s x t : V) : Prop :=
  ∀ i ∈ ZFSet.omega, ∀ z ∈ W, ZFSet.pair i z ∈ t ↔ NextCell M s x i z

def Tracks (W s : V) (v : Env n) : Prop :=
  ∀ i : Fin n, ∀ z ∈ W, ZFSet.pair (nat i.val) z ∈ s ↔ z = v i

section Definability

variable {w a b u z : Env k → V}

theorem stack_def (h : TransitiveZF M) (hw : Term M w) (ha : Term M a) :
    Definable M (fun v => Stack (w v) (a v)) := by
  unfold Stack
  apply ball h ha
  apply bex h (Term.param h.infinity)
  apply bex h hw.weaken.weaken
  exact ((first M (k+1)).weaken.pair (first M (k+2)) h).eq (first M k).weaken.weaken

theorem succ_def (ha : Term M a) (hb : Term M b) :
    Definable M (fun v => Succ M (a v) (b v)) := by
  unfold Succ
  apply allValue
  have d := first M k
  exact (d.mem hb.weaken).iff ((d.eq ha.weaken).or (d.mem ha.weaken))

theorem next_def (h : TransitiveZF M) (ha : Term M a) (hu : Term M u)
    (hb : Term M b) (hz : Term M z) :
    Definable M (fun v => NextCell M (a v) (u v) (b v) (z v)) := by
  unfold NextCell
  apply ((hb.eq (Term.param (nat_mem_model h 0))).and (hz.eq hu)).or
  apply bex h (Term.param h.infinity)
  have d := first M k
  exact (succ_def d hb.weaken).and (ha.weaken.relation d hz.weaken h)

theorem push_def (h : TransitiveZF M) (hw : Term M w) (ha : Term M a)
    (hu : Term M u) (hb : Term M b) :
    Definable M (fun v => Push M (w v) (a v) (u v) (b v)) := by
  unfold Push
  apply ball h (Term.param h.infinity)
  apply ball h hw.weaken
  have i := (first M k).weaken
  have d := first M (k+1)
  exact (hb.weaken.weaken.relation i d h).iff
    (next_def h ha.weaken.weaken hu.weaken.weaken i d)

end Definability

theorem has_push (h : TransitiveZF M) (hw : W ∈ M) (hs : s ∈ M) (hx : x ∈ M) :
    ∃ t ∈ M, Stack W t ∧ Push M W s x t := by
  obtain ⟨t,ht,he⟩ := relation_set h h.infinity hw (R := NextCell M s x)
    (next_def h (Term.param hs) (Term.param hx) (first M 1) (Term.var M 1))
  refine ⟨t,ht,?_,?_⟩
  · intro p hp
    obtain ⟨i,hi,z,hz,_,e⟩ := (he p).mp hp
    exact ⟨i,hi,z,hz,e⟩
  · intro i hi z hz
    rw [he]
    constructor
    · rintro ⟨j,_,u,_,hd,e⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
      exact hd
    · exact fun e => ⟨i,hi,z,hz,e,rfl⟩

theorem succ_iff_of_nat (h : ∀ j, nat j ∈ M) (i j : ℕ) :
    Succ M (nat i) (nat j) ↔ j = i+1 := by
  constructor
  · intro hs
    apply nat_inj
    ext u
    by_cases hu : u ∈ M
    · rw [nat_succ,ZFSet.mem_insert_iff]
      exact hs u hu
    · have f (k) : u ∉ nat k := by
        intro e
        obtain ⟨l,_,rfl⟩ := mem_nat_iff.mp e
        exact hu (h l)
      simp [f]
  · rintro rfl u _
    rw [nat_succ,ZFSet.mem_insert_iff]

theorem succ_iff (h : TransitiveZF M) (i j : ℕ) :
    Succ M (nat i) (nat j) ↔ j = i+1 := succ_iff_of_nat (nat_mem_model h) i j

theorem Push.tracks_of_nat (hp : Push M W s x t) (h : ∀ j, nat j ∈ M)
    {v : Env n} (hv : Tracks W s v) : Tracks W t (Fin.cons x v) := by
  intro i z hz
  rw [hp _ (nat_mem_omega _) _ hz]
  cases i using Fin.cases with
  | zero =>
    simp only [Fin.val_zero,Fin.cons_zero,NextCell,true_and]
    refine or_iff_left ?_
    rintro ⟨j,hj,he,_⟩
    obtain ⟨i,rfl⟩ := mem_omega.mp hj
    exact Nat.zero_ne_add_one _ ((succ_iff_of_nat h _ _).mp he)
  | succ i =>
    simp only [Fin.val_succ,Fin.cons_succ,NextCell,nat_inj.eq_iff,Nat.succ_ne_zero,
      false_and,false_or]
    constructor
    · rintro ⟨j,hj,he,hm⟩
      obtain ⟨a,rfl⟩ := mem_omega.mp hj
      obtain rfl := Nat.succ.inj ((succ_iff_of_nat h _ _).mp he).symm
      exact (hv i z hz).mp hm
    · exact fun e => ⟨_,nat_mem_omega _,(succ_iff_of_nat h i.val _).mpr rfl,(hv i z hz).mpr e⟩

theorem Push.tracks (hp : Push M W s x t) (h : TransitiveZF M)
    {v : Env n} (hv : Tracks W s v) : Tracks W t (Fin.cons x v) :=
  hp.tracks_of_nat (nat_mem_model h) hv

def Start (W s x a : V) : Prop :=
  (∀ z ∈ W, ZFSet.pair (nat 0) z ∈ s ↔ z = x) ∧
    ∀ z ∈ W, ZFSet.pair (nat 1) z ∈ s ↔ z = a

theorem start_def (h : TransitiveZF M) {w f u a : Env k → V}
    (hw : Term M w) (hf : Term M f) (hu : Term M u) (ha : Term M a) :
    Definable M (fun v => Start (w v) (f v) (u v) (a v)) := by
  have z := first M k
  unfold Start
  apply Definable.and
  · apply ball h hw
    exact (hf.weaken.relation (Term.param (nat_mem_model h 0)) z h).iff (z.eq hu.weaken)
  · apply ball h hw
    exact (hf.weaken.relation (Term.param (nat_mem_model h 1)) z h).iff (z.eq ha.weaken)

theorem start_iff {a : V} : Start W s x a ↔ Tracks W s (args a x) := by
  constructor
  · rintro ⟨h₀,h₁⟩ i
    cases i using Fin.cases with
    | zero => exact h₀
    | succ i =>
      have e : i = 0 := Subsingleton.elim _ _
      subst i
      exact h₁
  · exact fun e => ⟨e 0,e 1⟩

theorem has_start (h : TransitiveZF M) (hw : W ∈ M) {a : V} (hx : x ∈ M) (ha : a ∈ M) :
    ∃ s ∈ M, Stack W s ∧ Start W s x a := by
  obtain ⟨u,hu,_,he⟩ := has_push h hw h.empty ha
  obtain ⟨s,hs,hs',hsu⟩ := has_push h hw hu hx
  have ht : Tracks W ∅ (Fin.elim0 : Env 0) := fun i => Fin.elim0 i
  have e : Fin.cons a (Fin.elim0 : Env 0) = (fun _ : Fin 1 => a) := by
    funext i
    have ei : i = 0 := by omega
    subst i
    rfl
  have hu' := he.tracks h ht
  rw [e] at hu'
  exact ⟨s,hs,hs',start_iff.mpr (hsu.tracks h hu')⟩

/-- The extension of a predicate on internal stacks. -/
def Judges (M : Set V) (W T : V) (P : V → Prop) : Prop :=
  ∀ s ∈ M, Stack W s → (s ∈ T ↔ P s)

theorem judges_def (h : TransitiveZF M) {w t : Env k → V} (hw : Term M w)
    (ht : Term M t) (P : Env k → V → Prop)
    (hp : Definable M (fun v : Env (k+1) => P (drop v) (v 0))) :
    Definable M fun v => Judges M (w v) (t v) (P v) := by
  unfold Judges
  apply allValue
  exact (stack_def h hw.weaken (first M k)).imp (((first M k).mem ht.weaken).iff hp)

theorem judges_exist (h : TransitiveZF M) (hw : W ∈ M) {P : V → Prop}
    (hp : Definable M (fun v : Env 1 => P (v 0))) : ∃ T ∈ M, Judges M W T P := by
  obtain ⟨D,hd,he⟩ := cross_mem h h.infinity hw
  obtain ⟨B,hb,hr⟩ := h.power _ hd
  obtain ⟨T,ht,ht'⟩ := hp.separate h hb
  refine ⟨T,ht,fun s hs hstack => ?_⟩
  have sb : s ∈ B := (hr s).mpr ⟨hs,fun p hp => (he p).mpr (hstack p hp)⟩
  exact (ht' s).trans (and_iff_right sb)

end Idempotent_Ultrafilters.Universe.Bounded
