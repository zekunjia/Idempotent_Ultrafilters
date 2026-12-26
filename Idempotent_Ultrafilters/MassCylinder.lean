module

public import Idempotent_Ultrafilters.MassStream
public import Idempotent_Ultrafilters.SetFinite

/-! # Events determined by finitely many coordinates of an assignment -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName

variable {M : Set V} {J A B F G X a : V} {k : ℕ}

/-- Assignments with the same restriction to the support give the same answer. -/
def Depends (X F A : V) :=
  ∀ x ∈ X, ∀ y ∈ X, x ∩ F = y ∩ F → (x ∈ A ↔ y ∈ A)

def cylinder (M : Set V) (J : V) : V :=
  ZFSet.sep (fun A => ∃ F, F ⊆ J ∧ FiniteV F ∧ Depends (internalPower M J) F A)
    (internalPower M (internalPower M J))

theorem mem_cylinder : A ∈ cylinder M J ↔
    A ∈ M ∧ A ⊆ internalPower M J ∧
      ∃ F, F ⊆ J ∧ FiniteV F ∧ Depends (internalPower M J) F A := by
  rw [cylinder,ZFSet.mem_sep,mem_internalPower,and_assoc]

theorem Depends.mono (e : Depends X F A) (sub : F ⊆ G) : Depends X G A := by
  intro x hx y hy eq
  apply e x hx y hy
  ext z
  rw [ZFSet.mem_inter,ZFSet.mem_inter]
  exact and_congr_left fun hz => by
    have en : z ∈ x ∩ G ↔ z ∈ y ∩ G := by rw [eq]
    simpa only [ZFSet.mem_inter,and_iff_left (sub hz)] using en

theorem depends_def (h : TransitiveZF M) {x f a : Env k → V}
    (hx : Term M x) (hf : Term M f) (ha : Term M a) :
    Definable M (fun v => Depends (x v) (f v) (a v)) := by
  unfold Depends
  apply Tower.ball h hx
  apply Tower.ball h hx.weaken
  have p := (first M k).weaken
  have q := first M (k+1)
  exact ((p.intersection hf.weaken.weaken h).eq (q.intersection hf.weaken.weaken h)).imp
    ((p.mem ha.weaken.weaken).iff (q.mem ha.weaken.weaken))

theorem cylinder_term (h : TransitiveZF M) {j : Env k → V} (hj : Term M j) :
    Term M fun v => cylinder M (j v) := by
  have x := hj.internalPower h
  apply (x.internalPower h).comprehend h
    (fun v A => ∃ F, F ⊆ j v ∧ FiniteV F ∧ Depends (internalPower M (j v)) F A)
  have hd : Definable M fun v : Env (k+1) =>
      ∃ F ∈ internalPower M (j (drop v)), FiniteV F ∧
        Depends (internalPower M (j (drop v))) F (v 0) := by
    apply Tower.bex h x.weaken
    exact (finiteV_def h (first M (k+1))).and
      (depends_def h x.weaken.weaken (first M (k+1)) (first M k).weaken)
  apply hd.congr
  intro v hv
  constructor
  · rintro ⟨F,m,rest⟩
    exact ⟨F,(mem_internalPower.mp m).2,rest⟩
  · rintro ⟨F,sub,fin,dep⟩
    have mf := finiteV_mem h fin fun _ z => h.transitive (hj.weaken.closed v hv) (sub z)
    exact ⟨F,mem_internalPower.mpr ⟨mf,sub⟩,fin,dep⟩

theorem cylinder_mem (h : TransitiveZF M) (mj : J ∈ M) : cylinder M J ∈ M :=
  (cylinder_term h (Term.param mj)).closed Fin.elim0 (fun i => Fin.elim0 i)

private theorem combine {C : V} {P : Prop → Prop → Prop}
    (ha : A ∈ cylinder M J) (hb : B ∈ cylinder M J)
    (mc : C ∈ M) (rule : ∀ z, z ∈ C ↔ P (z ∈ A) (z ∈ B))
    (bound : ∀ z ∈ C, z ∈ A ∨ z ∈ B) : C ∈ cylinder M J := by
  obtain ⟨_,sa,F,sf,ff,da⟩ := mem_cylinder.mp ha
  obtain ⟨_,sb,G,sg,fg,db⟩ := mem_cylinder.mp hb
  refine mem_cylinder.mpr ⟨mc,fun z hz => (bound z hz).elim (fun e => sa e) (fun e => sb e),
    F ∪ G,fun _ hz => (ZFSet.mem_union.mp hz).elim (fun e => sf e) (fun e => sg e),
    ff.union fg,?_⟩
  have ea : Depends (internalPower M J) (F ∪ G) A :=
    da.mono fun _ hz => ZFSet.mem_union.mpr (Or.inl hz)
  have eb : Depends (internalPower M J) (F ∪ G) B :=
    db.mono fun _ hz => ZFSet.mem_union.mpr (Or.inr hz)
  intro x hx y hy eq
  rw [rule,rule,ea x hx y hy eq,eb x hx y hy eq]

theorem cylinder_alg (h : TransitiveZF M) (mj : J ∈ M) :
    Algebra M (internalPower M J) (cylinder M J) where
  space := internalPower_mem h mj
  family := cylinder_mem h mj
  univ := mem_cylinder.mpr ⟨internalPower_mem h mj,fun _ hz => hz,
    ∅,ZFSet.empty_subset J,FiniteV.empty,fun _ hx _ hy _ => iff_of_true hx hy⟩
  sub _ ha := (mem_cylinder.mp ha).2.1
  diff _ ha _ hb := combine (P := fun p q => p ∧ ¬ q) ha hb
    (internal_diff h (mem_cylinder.mp ha).1 (mem_cylinder.mp hb).1)
    (fun _ => ZFSet.mem_sdiff) (fun _ hz => Or.inl (ZFSet.mem_sdiff.mp hz).1)
  join _ ha _ hb := combine (P := Or) ha hb
    (((Term.param (mem_cylinder.mp ha).1).join (Term.param (mem_cylinder.mp hb).1) h).closed
      Fin.elim0 (fun i => Fin.elim0 i))
    (fun _ => ZFSet.mem_union) (fun _ hz => ZFSet.mem_union.mp hz)

/-- The coordinate event where the assignment takes value one. -/
def bit (M : Set V) (J a : V) : V :=
  ZFSet.sep (fun x => a ∈ x) (internalPower M J)

@[simp] theorem mem_bit : X ∈ bit M J a ↔ X ∈ internalPower M J ∧ a ∈ X :=
  ZFSet.mem_sep

theorem bit_term (h : TransitiveZF M) {j a : Env k → V}
    (hj : Term M j) (ha : Term M a) : Term M fun v => bit M (j v) (a v) :=
  (hj.internalPower h).comprehend h (fun v x => a v ∈ x) (ha.weaken.mem (first M k))

theorem bit_mem (h : TransitiveZF M) (mj : J ∈ M) (ha : a ∈ J) :
    bit M J a ∈ cylinder M J := by
  have m := (bit_term h (Term.param mj) (Term.param (h.transitive mj ha))).closed
    Fin.elim0 (fun i => Fin.elim0 i)
  refine mem_cylinder.mpr ⟨m,fun _ e => (mem_bit.mp e).1,({a} : V),
    fun _ hz => (ZFSet.mem_singleton.mp hz).symm ▸ ha,FiniteV.empty.insert a,?_⟩
  intro x hx y hy eq
  have e : a ∈ x ∩ ({a} : V) ↔ a ∈ y ∩ ({a} : V) := by rw [eq]
  simpa only [mem_bit,and_iff_right hx,and_iff_right hy,ZFSet.mem_inter,
    ZFSet.mem_singleton,and_true] using e

end Idempotent_Ultrafilters.Universe.Mass
