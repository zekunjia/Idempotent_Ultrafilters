module

public import Idempotent_Ultrafilters.CollapsePredicateBase

/-!
# Parameter-free tests for collapse conditions

Define ω as the intersection of the inductive sets in each model and
finiteness by a graph on a finite ordinal. Thus the collapse carrier is a
uniform term using only the index set.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse.Spec

open ForcingName

variable {k : ℕ} {x y : World → Env k → V}

theorem zero : UTerm (fun _ (_ : Env k) => (∅ : V)) := by
  apply UTerm.by_membership (fun w _ _ => w.zf.empty)
  exact ((top k).eq (top k)).neg.congr fun _ _ _ => by simp

theorem UTerm.succ (h : UTerm x) :
    UTerm (fun w v => insert (x w v) (x w v)) := by
  apply by_membership (fun w v hv =>
    insert_mem w.zf (h.closed w v hv) (h.closed w v hv))
  exact (((top k).eq h.weaken).or ((top k).mem h.weaken)).congr
    fun _ _ _ => ZFSet.mem_insert_iff.symm

theorem omega : UTerm (fun _ (_ : Env k) => ZFSet.omega) := by
  apply UTerm.by_membership (fun w _ _ => w.zf.infinity)
  have d : Defn (fun w (v : Env (k+1)) => ∀ Z ∈ w.M,
      ∅ ∈ Z ∧ (∀ z ∈ Z, insert z z ∈ Z) → v 0 ∈ Z) := by
    apply allValue
    have Z := top (k+1)
    exact ((zero.mem Z).and (ball Z _ ((top (k+2)).succ.mem Z.weaken))).imp ((top k).weaken.mem Z)
  apply d.congr
  intro w v _
  constructor
  · exact fun e => e _ w.zf.infinity ⟨ZFSet.omega_zero,fun _ hz => ZFSet.omega_succ hz⟩
  · intro hv Z _ hz
    obtain ⟨n,en⟩ := mem_omega.mp hv
    rw [← en]
    clear en
    induction n with
    | zero => exact hz.1
    | succ n ih => exact hz.2 _ ih

theorem functional (hx : UTerm x) : Defn (fun w v => Functional (x w v)) := by
  have d : Defn (fun w v => ∀ a ∈ w.M, ∀ b ∈ w.M, ∀ c ∈ w.M,
      ZFSet.pair a b ∈ x w v → ZFSet.pair a c ∈ x w v → b = c) := by
    apply allValue
    apply allValue
    apply allValue
    have a := (top k).weaken.weaken
    have b := (top (k+1)).weaken
    have c := top (k+2)
    have f := hx.weaken.weaken.weaken
    exact (f.relation a b).imp ((f.relation a c).imp (b.eq c))
  apply d.congr
  intro w v hv
  constructor
  · intro e a b c hb hc
    have hm := hx.closed w v hv
    obtain ⟨ha,hb'⟩ := descend_pair w.zf hm hb
    exact e a ha b hb' c (descend_pair w.zf hm hc).2 hb hc
  · exact fun e _ _ _ _ _ _ hb hc => e hb hc

theorem finite (hx : UTerm x) : Defn (fun w v => FiniteV (x w v)) := by
  have d : Defn (fun w v => ∃ n ∈ ZFSet.omega, ∃ f ∈ w.M, Functional f ∧
      ∀ z ∈ x w v, ∃ i ∈ n, ZFSet.pair i z ∈ f) := by
    apply bex omega
    apply exValue
    have f := top (k+1)
    apply (functional f).and
    apply ball hx.weaken.weaken
    apply bex (top k).weaken.weaken
    exact f.weaken.weaken.relation (top (k+3)) (top (k+2)).weaken
  apply d.congr
  intro w v hv
  rw [finiteV_iff w.zf (hx.closed w v hv)]
  constructor
  · rintro ⟨n,hn,e⟩
    obtain ⟨i,rfl⟩ := mem_omega.mp hn
    exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    exact ⟨_,nat_mem_omega i,e⟩

theorem row (hx : UTerm x) : Defn (fun w v => Row w.K (x w v)) := by
  unfold Row
  apply bex UTerm.index
  apply bex omega
  have a := (top k).weaken
  apply bex a
  exact ((a.weaken.pair (top (k+1)).weaken).pair (top (k+2))).eq hx.weaken.weaken.weaken

theorem carrier : UTerm (fun w (_ : Env k) => w.S.carrier) := by
  apply UTerm.by_membership (fun w _ _ => w.S.inside)
  have a := top k
  have r : Defn (fun w (v : Env (k+1)) => ∀ z ∈ v 0, Row w.K z) :=
    ball a (fun w _ z => Row w.K z) (row (top (k+1)))
  apply ((finite a).and ((functional a).and r)).congr
  intro w v _
  rw [w.S.elements]
  constructor
  · rintro ⟨f,g,t⟩
    let p : Condition w.K := ⟨_,f,g,t⟩
    exact ⟨(decode w.K).symm p,congrArg Condition.val ((decode w.K).apply_symm_apply p)⟩
  · rintro ⟨p,e⟩
    rw [← e]
    exact ⟨(decode w.K p).fin,(decode w.K p).graph,(decode w.K p).row⟩

theorem refines (hx : UTerm x) (hy : UTerm y) :
    Defn (fun w v => w.S.refines (x w v) (y w v)) :=
  ball hy (fun w v z => z ∈ x w v) ((top k).mem hx.weaken)

end Idempotent_Ultrafilters.Universe.Collapse.Spec
