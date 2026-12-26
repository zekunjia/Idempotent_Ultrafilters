module

public import Idempotent_Ultrafilters.RelativeLLevels

/-! # Certificates for iterating the definable-subset operation -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.RelativeL

open ForcingName Set

variable {M N : Set V}

open Hierarchy Tower

variable {R T U a Y : V} {k : ℕ}

/-- A table may omit irrelevant keys; each recorded key must have
entries for all its predecessors. -/
def Row (M : Set V) (R T a Y : V) : Prop :=
  (∀ b ∈ a, ∃ B ∈ M, ZFSet.pair b B ∈ T) ∧
    ∀ x ∈ M, x ∈ Y ↔ x ∈ R ∨ ∃ b ∈ a, ∃ B ∈ M, ZFSet.pair b B ∈ T ∧ x ∈ step B

def Table (M : Set V) (R T : V) :=
  ∀ a ∈ M, ∀ Y ∈ M, ZFSet.pair a Y ∈ T → Row M R T a Y

theorem row_def (h : TransitiveZF M) {r t a y : Env k → V}
    (hr : Term M r) (ht : Term M t) (ha : Term M a) (hy : Term M y) :
    Definable M fun v => Row M (r v) (t v) (a v) (y v) := by
  unfold Row
  apply Definable.and
  · apply ball h ha
    apply exValue
    exact ht.weaken.weaken.relation (first M k).weaken (first M (k+1)) h
  apply allValue
  have x := first M k
  apply (x.mem hy.weaken).iff
  apply (x.mem hr.weaken).or
  apply bex h ha.weaken
  apply exValue
  have b := first M (k+1)
  have B := first M (k+2)
  exact (ht.weaken.weaken.weaken.relation b.weaken B h).and (x.weaken.weaken.mem (step_term h B))

theorem table_def (h : TransitiveZF M) {r t : Env k → V}
    (hr : Term M r) (ht : Term M t) : Definable M fun v => Table M (r v) (t v) := by
  unfold Table
  apply allValue
  apply allValue
  have a := (first M k).weaken
  have y := first M (k+1)
  exact (ht.weaken.weaken.relation a y h).imp
    (row_def h hr.weaken.weaken ht.weaken.weaken a y)

def Accurate (M : Set V) (R T : V) :=
  ∀ a ∈ M, ∀ Y ∈ M, ZFSet.pair a Y ∈ T →
    Y = level R a ∧ ∀ b ∈ a, ∃ B ∈ M, ZFSet.pair b B ∈ T

/-- For correctness of a table, transitivity and closure under one
definable-subset step suffice. No collection scheme is used. -/
theorem Table.accurate_of_closed (t : Table M R T)
    (d : ∀ ⦃x y : V⦄, x ∈ M → y ∈ x → y ∈ M)
    (s : ∀ x ∈ M, step x ∈ M) (mr : R ∈ M) :
    Accurate M R T := by
  intro a
  induction a using ZFSet.inductionOn with
  | _ a ih =>
    intro ma Y my e
    obtain ⟨cov,row⟩ := t a ma Y my e
    refine ⟨?_,cov⟩
    ext x
    rw [mem_level]
    constructor
    · intro hx
      rcases (row x (d my hx)).mp hx with m|⟨b,hb,B,mb,eb,m⟩
      · exact Or.inl m
      rw [(ih b hb (d ma hb) B mb eb).1] at m
      exact Or.inr ⟨b,hb,m⟩
    · rintro (m|⟨b,hb,m⟩)
      · exact (row x (d mr m)).mpr (Or.inl m)
      obtain ⟨B,mb,eb⟩ := cov b hb
      rw [← (ih b hb (d ma hb) B mb eb).1] at m
      exact (row x (d (s B mb) m)).mpr (Or.inr ⟨b,hb,B,mb,eb,m⟩)

theorem Table.accurate (t : Table M R T) (h : TransitiveZF M) (mr : R ∈ M) :
    Accurate M R T :=
  t.accurate_of_closed (fun _ _ => h.transitive) (fun _ => step_mem h) mr

theorem Accurate.table (t : Accurate M R T) (h : TransitiveZF M) : Table M R T := by
  intro a ma Y my e
  obtain ⟨rfl,cov⟩ := t a ma Y my e
  refine ⟨cov,fun x _ => ?_⟩
  rw [mem_level]
  apply or_congr_right
  constructor
  · rintro ⟨b,hb,m⟩
    obtain ⟨B,mb,eb⟩ := cov b hb
    exact ⟨b,hb,B,mb,eb,by rwa [(t b (h.transitive ma hb) B mb eb).1]⟩
  · rintro ⟨b,hb,B,mb,eb,m⟩
    exact ⟨b,hb,by rwa [← (t b (h.transitive ma hb) B mb eb).1]⟩

theorem accurate_union (h : TransitiveZF M) (mr : R ∈ M) {C : V}
    (ok : ∀ T ∈ C, Table M R T) : Accurate M R (ZFSet.sUnion C) := by
  intro a ma Y my e
  obtain ⟨T,mt,et⟩ := ZFSet.mem_sUnion.mp e
  obtain ⟨eq,cov⟩ := (ok T mt).accurate h mr a ma Y my et
  refine ⟨eq,fun b hb => ?_⟩
  obtain ⟨B,mb,eb⟩ := cov b hb
  exact ⟨B,mb,ZFSet.mem_sUnion.mpr ⟨_,mt,eb⟩⟩

theorem Accurate.extend (t : Accurate M R T)
    (cov : ∀ b ∈ a, ∃ B ∈ M, ZFSet.pair b B ∈ T) :
    Accurate M R (insert (ZFSet.pair a (level R a)) T) := by
  intro u mu U mU e
  have lift {p} (ep : p ∈ T) : p ∈ insert (ZFSet.pair a (level R a)) T :=
    ZFSet.mem_insert_of_mem _ ep
  rcases ZFSet.mem_insert_iff.mp e with eq|et
  · obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    exact ⟨rfl,fun b hb => (cov b hb).imp fun _ p => ⟨p.1,lift p.2⟩⟩
  obtain ⟨q,c⟩ := t u mu U mU et
  exact ⟨q,fun b hb => (c b hb).imp fun _ p => ⟨p.1,lift p.2⟩⟩

theorem Accurate.level_mem (t : Accurate M R T) (h : TransitiveZF M)
    (mr : R ∈ M) (mt : T ∈ M) (ma : a ∈ M)
    (cov : ∀ b ∈ a, ∃ B ∈ M, ZFSet.pair b B ∈ T) :
    level R a ∈ M := by
  have d : Definable M (fun v : Env 2 => ∃ B ∈ M,
      ZFSet.pair (v 1) B ∈ T ∧ v 0 = step B) := by
    apply exValue
    have B := first M 2
    exact ((Term.param mt).relation (Term.var M 2) B h).and
      ((first M 1).weaken.eq (step_term h B))
  have atKey (b) (hb : b ∈ a) : level R b ∈ M ∧ ZFSet.pair b (level R b) ∈ T := by
    obtain ⟨B,mb,eb⟩ := cov b hb
    rwa [← (t b (h.transitive ma hb) B mb eb).1,and_iff_right mb]
  obtain ⟨S,ms,es⟩ := d.replace h ma (by
    intro b hb
    have k := atKey b hb
    refine ⟨_,⟨step_mem h k.1,_,k.1,k.2,rfl⟩,?_⟩
    rintro z ⟨_,B,mb,eb,rfl⟩
    exact congrArg step (t b (h.transitive ma hb) B mb eb).1)
  have eq : level R a = R ∪ ZFSet.sUnion S := by
    ext x
    rw [mem_level,ZFSet.mem_union,ZFSet.mem_sUnion]
    apply or_congr_right
    constructor
    · rintro ⟨b,hb,m⟩
      have k := atKey b hb
      exact ⟨_,(es _).mpr ⟨step_mem h k.1,b,hb,_,k.1,k.2,rfl⟩,m⟩
    · rintro ⟨z,hz,hx⟩
      obtain ⟨_,b,hb,B,mb,eb,eq⟩ := (es z).mp hz
      change z = step B at eq
      rw [eq,(t b (h.transitive ma hb) B mb eb).1] at hx
      exact ⟨b,hb,hx⟩
  rw [eq]
  exact h.unions _ (h.pairing _ mr _ (h.unions _ ms))

def HasKey (M : Set V) (R a T : V) :=
  Table M R T ∧ ∃ Y ∈ M, ZFSet.pair a Y ∈ T

theorem key_def (h : TransitiveZF M) (mr : R ∈ M) {a t : Env k → V}
    (ha : Term M a) (ht : Term M t) :
    Definable M fun v => HasKey M R (a v) (t v) := by
  unfold HasKey
  apply (table_def h (Term.param mr) ht).and
  apply exValue
  exact ht.weaken.relation ha.weaken (first M k) h

theorem table_exists (h : TransitiveZF M) (mr : R ∈ M) (ma : a ∈ M) :
    ∃ T ∈ M, HasKey M R a T := by
  induction a using ZFSet.inductionOn with
  | _ a ih =>
    obtain ⟨C,mc,ec⟩ := collect h (R := HasKey M R)
      (key_def h mr (first M 0).weaken (first M 1)) ma
      (fun b hb => ih b hb (h.transitive ma hb))
    obtain ⟨D,md,ed⟩ := (table_def h (Term.param mr) (first M 0)).separate h mc
    have t := accurate_union h mr (C := D) (fun T mt => ((ed T).mp mt).2)
    have cov (b) (hb : b ∈ a) : ∃ B ∈ M, ZFSet.pair b B ∈ ZFSet.sUnion D := by
      obtain ⟨U,mu,ok,B,mb,eb⟩ := ec b hb
      exact ⟨_,mb,ZFSet.mem_sUnion.mpr ⟨_,(ed U).mpr ⟨mu,ok⟩,eb⟩⟩
    have mt := h.unions _ md
    have m := t.level_mem h mr mt ma cov
    exact ⟨_,insert_mem h (ordered_mem h ma m) mt,(t.extend cov).table h,_,m,ZFSet.mem_insert _ _⟩

theorem level_mem (h : TransitiveZF M) (mr : R ∈ M) (ma : a ∈ M) : level R a ∈ M := by
  obtain ⟨_,_,ok,Y,my,e⟩ := table_exists h mr ma
  rwa [← (ok.accurate h mr _ ma Y my e).1]

theorem level_map (h : TransitiveZF M) (mr : R ∈ M) : Endomap M (level R) := by
  intro k a ha
  apply Term.of_graph (fun v hv => level_mem h mr (ha.closed v hv))
  have t := first M (k+1)
  have d := (table_def h (Term.param mr) t).and
    (t.relation ha.weaken.weaken (first M k).weaken h)
  apply d.ex.congr
  intro v hv
  simp only [drop_cons,Fin.cons_zero]
  have ma := ha.weaken.closed v hv
  constructor
  · rintro ⟨T,_,ok,e⟩
    exact (ok.accurate h mr _ ma _ (hv 0) e).1
  · intro eq
    obtain ⟨T,mt,ok,Y,my,e⟩ := table_exists h mr ma
    have ey := (ok.accurate h mr _ ma _ my e).1
    exact ⟨T,mt,ok,by rw [eq.trans ey.symm]; exact e⟩

end Idempotent_Ultrafilters.Universe.RelativeL
