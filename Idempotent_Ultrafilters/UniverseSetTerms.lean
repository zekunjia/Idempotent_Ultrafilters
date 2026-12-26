module

public import Idempotent_Ultrafilters.UniverseTransitive
public import Idempotent_Ultrafilters.UniverseZorn
public import Mathlib.Order.SymmDiff

/-! # Definable operations on varying set arguments in a transitive universe -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName
open scoped symmDiff

variable {M : Set V} {k : ℕ} {x y : Env k → V}

/-- Only subsets belonging to the universe are counted in this power set. -/
def internalPower (M : Set V) (a : V) := ZFSet.sep (· ∈ M) (ZFSet.powerset a)

@[simp] theorem mem_internalPower {a b : V} :
    b ∈ internalPower M a ↔ b ∈ M ∧ b ⊆ a := by
  rw [internalPower,ZFSet.mem_sep,ZFSet.mem_powerset,and_comm]

theorem internalPower_mem (h : TransitiveZF M) {a : V} (ha : a ∈ M) :
    internalPower M a ∈ M := by
  obtain ⟨b,hb,eb⟩ := h.power a ha
  have e : internalPower M a = b :=
    ZFSet.ext fun z => mem_internalPower.trans (eb z).symm
  rwa [e]

namespace Term

/-- The membership test determines a set-valued term once its range is
known to lie in the model. No test of external membership is needed. -/
theorem of_membership (h : TransitiveZF M)
    (hm : ∀ v, (∀ i, v i ∈ M) → x v ∈ M)
    (hd : Definable M (fun v : Env (k+1) => v 0 ∈ x (drop v))) : Term M x := by
  apply of_graph hm
  have d := hd.reindex (liftIndex (Fin.succ : Fin k → Fin (k+1)))
  apply (((first M (k+1)).mem (first M k).weaken).iff d).all.congr
  intro v hv
  simp only [cons_comp,drop_cons,Fin.cons_zero]
  exact ⟨fun e => h.extensionality (hv 0) (hm (drop v) (fun i => hv i.succ)) e,
    fun e z _ => by rw [e]; rfl⟩

/-- Separation with a variable bounding set and a formula with parameters. -/
theorem comprehend (hx : Term M x) (h : TransitiveZF M) (P : Env k → V → Prop)
    (hp : Definable M (fun v : Env (k+1) => P (drop v) (v 0))) :
    Term M fun v => ZFSet.sep (P v) (x v) := by
  apply of_membership h
  · intro v hv
    obtain ⟨a,ha,e⟩ := hp.slice h (hx.closed v hv) hv
    have eq : ZFSet.sep (P v) (x v) = a := by
      ext z
      simp only [e,ZFSet.mem_sep,drop_cons,Fin.cons_zero]
    rwa [eq]
  · exact (((first M k).mem hx.weaken).and hp).congr fun _ _ => ZFSet.mem_sep.symm

theorem intersection (hx : Term M x) (hy : Term M y) (h : TransitiveZF M) :
    Term M fun v => x v ∩ y v :=
  hx.comprehend h (fun v z => z ∈ y v) ((first M k).mem hy.weaken)

theorem difference (hx : Term M x) (hy : Term M y) (h : TransitiveZF M) :
    Term M fun v => x v \ y v :=
  hx.comprehend h (fun v z => z ∉ y v) ((first M k).mem hy.weaken).neg

theorem join (hx : Term M x) (hy : Term M y) (h : TransitiveZF M) :
    Term M fun v => x v ∪ y v :=
  Tower.unionTerm h (hx.unordered hy h)

theorem symmetric (hx : Term M x) (hy : Term M y) (h : TransitiveZF M) :
    Term M fun v => x v ∆ y v :=
  (hx.difference hy h).join (hy.difference hx h) h

theorem product (hx : Term M x) (hy : Term M y) (h : TransitiveZF M) :
    Term M fun v => ZFSet.prod (x v) (y v) := by
  apply of_membership h
  · intro v hv
    obtain ⟨c,hc,e⟩ := cross_mem h (hx.closed v hv) (hy.closed v hv)
    have eq : ZFSet.prod (x v) (y v) = c := by
      ext z
      rw [ZFSet.mem_prod,e]
      exact exists_congr fun _ => and_congr_right fun _ =>
        exists_congr fun _ => and_congr_right fun _ => eq_comm
    rwa [eq]
  · simp only [ZFSet.mem_prod]
    apply Tower.bex h hx.weaken
    apply Tower.bex h hy.weaken.weaken
    exact (first M k).weaken.weaken.eq ((first M (k+1)).weaken.pair (first M (k+2)) h)

theorem internalPower (hx : Term M x) (h : TransitiveZF M) :
    Term M fun v => Universe.internalPower M (x v) := by
  apply of_membership h (fun v hv => internalPower_mem h (hx.closed v hv))
  apply (Tower.sub h (first M k) hx.weaken).congr
  exact fun _ hv => (and_iff_right (hv 0)).symm.trans mem_internalPower.symm

end Term

variable {A B : V}

theorem internal_inter (h : TransitiveZF M) (ha : A ∈ M) (hb : B ∈ M) : A ∩ B ∈ M :=
  ((Term.param ha).intersection (Term.param hb) h).closed Fin.elim0 (fun i => Fin.elim0 i)

theorem internal_diff (h : TransitiveZF M) (ha : A ∈ M) (hb : B ∈ M) : A \ B ∈ M :=
  ((Term.param ha).difference (Term.param hb) h).closed Fin.elim0 (fun i => Fin.elim0 i)

end Idempotent_Ultrafilters.Universe
