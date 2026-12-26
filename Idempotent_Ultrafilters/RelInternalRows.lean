module

public import Idempotent_Ultrafilters.RelInternalFilter
public import Idempotent_Ultrafilters.PureBarrier
public import Idempotent_Ultrafilters.UniverseFiniteSize

/-! # The internal ordered product, with the outer factor first -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Carrier

open ForcingName Set

variable {M : Set V} {u v : Mixed.Family} {A : V}

noncomputable def plane := ZFSet.prod ZFSet.omega ZFSet.omega

def line (A : V) (i : ℕ) := {j : ℕ | ZFSet.pair (nat i) (nat j) ∈ A}

def cuts (v : Mixed.Family) (A : V) := {i | line A i ∈ v}

noncomputable def tensor (M : Set V) (u v : Mixed.Family) :=
  pull M plane (cuts v) u

theorem line_term (h : TransitiveZF M) {k : ℕ} {r : Env k → V}
    {i : Env k → ℕ} (a : Term M r) (b : Number M i) :
    RealTerm M fun w => line (r w) (i w) := by
  apply realAbstraction h
  exact a.weaken.relation b.lift ((first M k).num h) h

theorem line_mem (h : TransitiveZF M) (ha : A ∈ M) (i : ℕ) : line A i ∈ reals M :=
  (line_term h (Term.param ha) (show Number M (fun _ : Env 0 => i) from
    Term.param (nat_mem_model h i))).closed Fin.elim0 (fun j => Fin.elim0 j)

theorem mem_plane (i j : ℕ) : ZFSet.pair (nat i) (nat j) ∈ plane :=
  ZFSet.mem_prod.mpr ⟨_,nat_mem_omega i,_,nat_mem_omega j,rfl⟩

theorem cuts_test (h : TransitiveZF M) (hv : IsUF M v) : Test M plane (cuts v) where
  term := by
    apply realAbstraction h
    exact ((line_term h (first M 0).weaken ((first M 1).num h)).mem
      (Term.param hv.internal)).congr fun _ _ => mem_family
  top := by
    have e (i) : line plane i = univ := Set.eq_univ_of_forall (mem_plane i)
    exact Set.eq_univ_of_forall fun i => show line plane i ∈ v from (e i).symm ▸ hv.univ
  bot := by
    have e (i) : line ∅ i = ∅ := by ext; simp [line]
    exact Set.eq_empty_iff_forall_notMem.mpr fun i a => hv.empty ((e i) ▸ a)
  meet := by
    intro A B ma mb
    ext i
    have e : line (A ∩ B) i = line A i ∩ line B i := by ext; simp [line]
    change line (A ∩ B) i ∈ v ↔ line A i ∈ v ∧ line B i ∈ v
    rw [e]
    exact ⟨fun w => ⟨hv.upward w (line_mem h ma i) inter_subset_left,
      hv.upward w (line_mem h mb i) inter_subset_right⟩, fun w => hv.inter w.1 w.2⟩
  compl := by
    intro A ma
    ext i
    have e : line (plane \ A) i = (line A i)ᶜ :=
      Set.ext fun j => ZFSet.mem_sdiff.trans (and_iff_right (mem_plane i j))
    change line (plane \ A) i ∈ v ↔ line A i ∉ v
    rw [e,hv.compl_iff (line_mem h ma i)]

theorem ordered (h : TransitiveZF M) (hu : IsUF M u) (hv : IsUF M v) :
    On M plane (tensor M u v) :=
  (cuts_test h hv).on h
    (((Term.param (n := 0) h.infinity).product (Term.param h.infinity) h).closed
      Fin.elim0 (fun i => Fin.elim0 i)) hu

theorem tensor_iff (ma : A ∈ internalPower M plane) :
    A ∈ tensor M u v ↔ {i | {j : ℕ | ZFSet.pair (nat i) (nat j) ∈ A} ∈ v} ∈ u :=
  mem_pull.trans (and_iff_right ma)

theorem grid_iff {R : Set (ℕ × ℕ)} (hr : BinarySplit.grid R ∈ M) :
    BinarySplit.grid R ∈ tensor M u v ↔ BinarySplit.ordered u v R := by
  have ha : BinarySplit.grid R ∈ internalPower M plane := by
    refine mem_internalPower.mpr ⟨hr,?_⟩
    intro x hx
    obtain ⟨p,rfl⟩ := ZFSet.mem_range.mp hx
    exact mem_plane _ _
  have eq (i) : line (BinarySplit.grid R) i = BinarySplit.row R i :=
    Set.ext fun j => BinarySplit.mem_grid i j
  rw [tensor_iff ha]
  change {i | line (BinarySplit.grid R) i ∈ v} ∈ u ↔ _
  simp only [eq]
  exact Iff.rfl

theorem no_row (h : TransitiveZF M) (hu : Mixed.FreeOn (reals M) u)
    (hv : IsUF M v) (i : ℕ) : ZFSet.prod {nat i} ZFSet.omega ∉ tensor M u v := by
  intro a
  apply Pure.large_infinite h hu (mem_pull.mp a).2
  apply (finite_singleton i).subset
  intro m hm
  obtain ⟨j,hj⟩ := hv.nonempty hm
  change ZFSet.pair (nat m) (nat j) ∈ ZFSet.prod {nat i} ZFSet.omega at hj
  obtain ⟨x,hx,y,_,e⟩ := ZFSet.mem_prod.mp hj
  exact nat_inj ((ZFSet.pair_inj.mp e).1.trans (ZFSet.mem_singleton.mp hx))

theorem no_thin (h : TransitiveZF M) (hu : IsUF M u)
    (hv : Mixed.FreeOn (reals M) v) (thin : ∀ i, (line A i).Finite) :
    A ∉ tensor M u v := by
  intro a
  obtain ⟨i,b⟩ := hu.nonempty (mem_pull.mp a).2
  exact Pure.large_infinite h hv b (thin i)

theorem free (h : TransitiveZF M) (hu : IsUF M u)
    (hv : Mixed.FreeOn (reals M) v) (a : A ∈ tensor M u v) : ¬ FiniteV A := by
  intro fin
  apply no_thin h hu hv _ a
  intro i
  have inj : Function.Injective (fun j : ℕ => ZFSet.pair (nat i) (nat j)) :=
    fun _ _ e => nat_inj (ZFSet.pair_inj.mp e).2
  exact Set.Finite.preimage inj.injOn fin

end Idempotent_Ultrafilters.Universe.Rel.Carrier
