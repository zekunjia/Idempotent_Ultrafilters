module

public import Idempotent_Ultrafilters.RelGenCode
public import Idempotent_Ultrafilters.RelUniqueChoice
public import Idempotent_Ultrafilters.UniverseReadAt
public import Idempotent_Ultrafilters.UniverseTrackDiagonal

/-!
# A real code for a well-founded iteration of ultrafilter limits

The first bit distinguishes principal nodes from limit nodes. At a limit,
the remaining bits code one real per successor. The sequence of resulting
ultrafilters must have its graph in the model. To see that evaluation is
definable, we give the rules for pairs of a real and the value it computes.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Iteration

open ForcingName Set

variable {M : Set V} {p q r : Mixed.Family} {c : Set ℕ}

def child (c : Set ℕ) (i : ℕ) := {j | Bases.cell i j + 1 ∈ c}

def join (s : ℕ → Set ℕ) := {n | ∃ j ∈ Bases.pack s, j + 1 = n}

theorem join_zero (s : ℕ → Set ℕ) : 0 ∉ join s := by
  rintro ⟨_,_,h⟩
  exact Nat.succ_ne_zero _ h

theorem child_join (s : ℕ → Set ℕ) (i : ℕ) : child (join s) i = s i := by
  change {j | ∃ n ∈ Bases.pack s, n + 1 = Bases.cell i j + 1} = s i
  simpa only [Nat.add_right_cancel_iff, exists_eq_right, Bases.row] using Bases.row_pack s i

theorem child_term (h : TransitiveZF M) {k : ℕ} {a : Env k → Set ℕ} {n : Env k → ℕ}
    (ha : RealTerm M a) (hi : Number M n) : RealTerm M fun v => child (a v) (n v) :=
  realAbstraction h (fun v j => Bases.cell (n v) j + 1 ∈ a v)
    (FilterTest.digit ((numbered h hi.lift ((first M k).num h)).succ h) ha.weaken)

theorem join_mem (h : TransitiveZF M) {s : ℕ → Set ℕ}
    (hs : omegaGraph (fun i => real (s i)) ∈ M) : join s ∈ reals M := by
  have d : Definable M fun v : Env 1 => ∃ j ∈ Bases.pack s, j + 1 = num (v 0) := by
    apply exNat h
    have j := (first M 1).num h
    have t : RealTerm M (fun _ : Env 2 => Bases.pack s) := Term.param (array_pack h hs)
    exact (FilterTest.digit j t).and
      (((j.succ h).eq ((first M 0).num h).lift).congr fun _ _ => nat_inj.eq_iff)
  exact (realAbstraction h (fun _ : Env 0 => fun n => n ∈ join s) d).closed
    Fin.elim0 (fun i => Fin.elim0 i)

inductive Reads (M : Set V) (p : Mixed.Family) : Set ℕ → Mixed.Family → Prop
  | leaf {s : Set ℕ} (n : ℕ) (mark : 0 ∈ s) (label : ∀ j, j + 1 ∈ s ↔ j = n) :
      Reads M p s (point M n)
  | node {s : Set ℕ} {r : Mixed.Family} {f : ℕ → Mixed.Family}
      (mark : 0 ∉ s) (hr : IsUF M r) (hf : Seq M f) (e : Limits M p r f)
      (read : ∀ i, Reads M p (child s i) (f i)) : Reads M p s r

theorem Reads.generated (d : Reads M p c q) : Generated M p q := by
  induction d with
  | leaf n _ _ => exact .principal n
  | node _ hr hf e _ ih => exact .limit hr hf e ih

theorem Reads.unique (d : Reads M p c q) (d' : Reads M p c r) : r = q := by
  induction d generalizing r with
  | leaf n mark label =>
    cases d' with
    | leaf m _ l => rw [(label m).mp ((l m).mpr rfl)]
    | node h _ _ _ _ => exact (h mark).elim
  | @node s q f mark hq _ eq _ ih =>
    cases d' with
    | leaf _ m _ => exact (mark m).elim
    | @node _ _ g _ hr _ er read =>
      have e : g = f := funext fun i => ih i (read i)
      subst g
      exact Subset.antisymm
        (fun _ a => (eq _ (hr.subset a)).mpr ((er _ (hr.subset a)).mp a))
        (fun _ a => (er _ (hq.subset a)).mpr ((eq _ (hq.subset a)).mp a))

def Rule (M : Set V) (p : Mixed.Family) (x y : V) :=
  ∃ s ∈ reals M, ∃ a ∈ M, ZFSet.pair (real s) a = x ∧
    (∃ u, family u = a ∧ IsUF M u) ∧
    ((0 ∈ s ∧ ∃ n, (∀ j, j + 1 ∈ s ↔ j = n) ∧ ∀ A ∈ reals M, real A ∈ a ↔ n ∈ A) ∨
      (0 ∉ s ∧ ∃ g ∈ M, (∀ i, ZFSet.pair (real (child s i)) (readAt g i) ∈ y) ∧
        ∀ A ∈ reals M, real A ∈ a ↔ {i | real A ∈ readAt g i} ∈ p))

theorem rule_def (h : TransitiveZF M) (wp : family p ∈ M)
    {k : ℕ} {x y : Env k → V} (hx : Term M x) (hy : Term M y) :
    Definable M fun v => Rule M p (x v) (y v) := by
  unfold Rule
  apply exReal h
  apply Hierarchy.exValue
  have s := ((first M k).toReal h).weaken
  have a := first M (k+1)
  apply ((s.pair a h).eq hx.weaken.weaken).and
  apply (isUF_def h a).and
  have z : Number M (fun _ : Env (k+2) => 0) := Term.param (nat_mem_model h 0)
  have mark := FilterTest.digit z s
  apply Definable.or
  · apply mark.and
    apply exNat h
    have n := (first M (k+2)).num h
    apply Definable.and
    · apply allNat h
      have j := (first M (k+3)).num h
      exact (FilterTest.digit (j.succ h) s.weaken.weaken).iff
        ((j.eq n.lift).congr fun _ _ => nat_inj.eq_iff)
    apply FilterTest.forallReal h
    have t := (first M (k+3)).toReal h
    exact (t.mem a.weaken.weaken).iff (FilterTest.digit n.lift t)
  · apply mark.neg.and
    apply Hierarchy.exValue
    have g := first M (k+2)
    apply Definable.and
    · apply allNat h
      have i := (first M (k+3)).num h
      exact hy.weaken.weaken.weaken.weaken.relation (child_term h s.weaken.weaken i)
        (g.weaken.readAt i h) h
    apply FilterTest.forallReal h
    have t := (first M (k+3)).toReal h
    have r := realAbstraction h
      (fun v : Env (k+4) => fun i => real (asReal (v 0)) ∈ readAt (v 1) i)
      (t.weaken.mem (g.weaken.weaken.readAt ((first M (k+4)).num h) h))
    exact (t.mem a.weaken.weaken).iff ((r.mem (Term.param wp)).congr fun _ _ => mem_family)

theorem Reads.derivable (d : Reads M p c q) (h : TransitiveZF M) (mc : c ∈ reals M) :
    Derivable M (Rule M p) (ZFSet.pair (real c) (family q)) := by
  induction d with
  | @leaf s n mark label =>
    have u := point_uf h n
    apply Derivable.derive (ordered_mem h mc u.internal) h.empty
    · refine ⟨s,mc,_,u.internal,rfl,⟨_,rfl,u⟩,.inl ⟨mark,n,label,?_⟩⟩
      intro A ha
      exact mem_family.trans (and_iff_right ha)
    · simp
  | @node s r f mark hr hf e _ ih =>
    have a : RealTerm M (fun _ : Env 1 => s) := Term.param mc
    have i := (first M 0).num h
    let b := fun i => ZFSet.pair (real (child s i)) (family (f i))
    have mb := omegaGraph_of_term h (s := b) ((child_term h a i).pair (hf.term h i) h)
    apply Derivable.derive (ordered_mem h mc hr.internal) (Fusion.range_mem h mb)
    · refine ⟨s,mc,_,hr.internal,rfl,⟨_,rfl,hr⟩,.inr ⟨mark,_,hf,?_,?_⟩⟩
      · intro j
        rw [readAt_graph]
        exact ZFSet.mem_range.mpr ⟨j,rfl⟩
      · intro A ha
        simpa only [mem_family,readAt_graph] using e A ha
    intro x hx
    obtain ⟨j,rfl⟩ := ZFSet.mem_range.mp hx
    have t : RealTerm M (fun _ : Env 0 => s) := Term.param mc
    have j' : Number M (fun _ : Env 0 => j) := Term.param (nat_mem_model h j)
    exact ih j ((child_term h t j').closed Fin.elim0 (fun k => Fin.elim0 k))

theorem of_derivable {x : V} (d : Derivable M (Rule M p) x) (h : TransitiveZF M) :
    ∃ c ∈ reals M, ∃ r, ZFSet.pair (real c) (family r) = x ∧ Reads M p c r := by
  induction d with
  | @derive x y _ _ rule _ ih =>
    obtain ⟨s,ms,a,_,rfl,⟨u,rfl,hu⟩,rule⟩ := rule
    refine ⟨s,ms,u,rfl,?_⟩
    rcases rule with ⟨mark,n,label,e⟩|⟨mark,g,mg,hit,e⟩
    · have eu : u = point M n := by
        ext A
        exact ⟨fun ha => ⟨hu.subset ha,(e A (hu.subset ha)).mp (mem_family.mpr ha)⟩,
          fun ha => mem_family.mp ((e A ha.1).mpr ha.2)⟩
      rw [eu]
      exact .leaf n mark label
    have children (i : ℕ) :
        ∃ r, family r = readAt g i ∧ Reads M p (child s i) r := by
      obtain ⟨t,_,r,eq,read⟩ := ih _ (hit i)
      obtain ⟨eq1,eq2⟩ := ZFSet.pair_inj.mp eq
      exact ⟨r,eq2,real_inj eq1 ▸ read⟩
    choose f ef read using children
    refine .node mark hu (f := f) ?_ ?_ read
    · unfold Seq
      rw [show (fun i => family (f i)) = readAt g from funext ef]
      exact omegaGraph_of_term h ((Term.param mg).readAt ((first M 0).num h) h)
    · intro A ha
      simpa only [← ef,mem_family] using e A ha

theorem reads_iff (h : TransitiveZF M) (mc : c ∈ reals M) :
    Derivable M (Rule M p) (ZFSet.pair (real c) (family q)) ↔ Reads M p c q := by
  refine ⟨fun d => ?_,fun r => r.derivable h mc⟩
  obtain ⟨t,_,u,e,r⟩ := of_derivable d h
  obtain ⟨a,b⟩ := ZFSet.pair_inj.mp e
  rwa [← real_inj a,← family_inj b]

theorem reads_def (h : TransitiveZF M) (wp : family p ∈ M)
    {k : ℕ} {s : Env k → Set ℕ} {u : Env k → Mixed.Family}
    (hs : RealTerm M s) (hu : Term M fun v => family (u v)) :
    Definable M fun v => Reads M p (s v) (u v) := by
  have hr := rule_def h wp (first M 1) (Term.var M (1 : Fin 2))
  exact (derivable_def h hr (hs.pair hu h)).congr fun v hv =>
    reads_iff h (hs.closed _ hv)

end Idempotent_Ultrafilters.Universe.Rel.Iteration
