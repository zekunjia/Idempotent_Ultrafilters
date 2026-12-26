module

public import Idempotent_Ultrafilters.MassRealize
public import Idempotent_Ultrafilters.MassWindowReturn
public import Idempotent_Ultrafilters.MassGoodTrial

/-! # Paired generic readings from translated finite trials -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Set
open scoped symmDiff Classical

variable {M : Set V} {B H g : V} {v : Mixed.Family} {w : V → ℝ}

theorem double_labels (h : TransitiveZF M) (mb : B ∈ M) (hg : g ∈ masks M)
    (F : Finset V) (hf : ∀ a ∈ F, a ∈ B) :
    ∃ E, FiniteV E ∧ E ⊆ ZFSet.prod (masks M) B ∧
      ∀ a ∈ F, ZFSet.pair ∅ a ∈ E ∧ ZFSet.pair g a ∈ E := by
  have fe := (F.finite_toSet.image (ZFSet.pair ∅)).union (F.finite_toSet.image (ZFSet.pair g))
  have p := ((Term.param (masks_mem h)).product (Term.param mb) h).closed Fin.elim0
    (fun i => Fin.elim0 i)
  have sub : ∀ z ∈ ZFSet.pair ∅ '' (F : Set V) ∪ ZFSet.pair g '' (F : Set V),
      z ∈ ZFSet.prod (masks M) B := by
    rintro _ (⟨a,ha,rfl⟩|⟨a,ha,rfl⟩)
    · exact ZFSet.pair_mem_prod.mpr ⟨empty_mask h,hf a ha⟩
    · exact ZFSet.pair_mem_prod.mpr ⟨hg,hf a ha⟩
  obtain ⟨E,_,e⟩ := finite_collection h fe (fun _ hz => h.transitive p (sub _ hz))
  exact ⟨E,fe.subset (fun _ hz => (e _).mp hz),fun _ hz => sub _ ((e _).mp hz),
    fun a ha => ⟨(e _).mpr (Or.inl ⟨a,ha,rfl⟩),(e _).mpr (Or.inr ⟨a,ha,rfl⟩)⟩⟩

private theorem inverse_digit (h : TransitiveZF M) (mh : H ∈ M)
    {A : Set ℕ} (hg : real A ∈ masks M) (i : ℕ) :
    inverse (world M H) (turn M H (real A)) (bit M (coords M H) (nat i)) =
      if i ∈ A then world M H \ bit M (coords M H) (nat i) else bit M (coords M H) (nat i) := by
  ext x
  have into := turn_into h mh hg x
  by_cases hi : i ∈ A
  · rw [ite_eq_left hi,mem_inverse,ZFSet.mem_sdiff,mem_bit,mem_bit]
    simp only [world,nat_turn,mem_symm,mem_real,hi]
    tauto
  · rw [ite_eq_right hi,mem_inverse,mem_bit,mem_bit]
    simp only [world,nat_turn,mem_symm,mem_real,hi]
    tauto

/-- The return demands at the identity and a prescribed mask are met
at one common index. The marked row reads exactly the base digits. -/
theorem realize_paired (h : TransitiveZF M) (hm : M.Countable) (mh : H ∈ M) (mb : B ∈ M)
    (sub : B ⊆ H) (hw : Charge M (world M H) w) (good : Good M H (family v) B w)
    (L : (space h mh mb hw).Atlas) (lb : L.labels = B)
    (lr : L.row = row M (coords M H))
    (ly : L.yes = fun a => constant (bit M (coords M H) (ZFSet.pair ∅ a)))
    {z : V} (mz : z ∈ B) (rz : ∀ i, L.row z i = constant (bit M (coords M H) (nat i))) :
    L.Paired z v := by
  let d := space h mh mb hw
  apply Space.Atlas.paired_of_returns hm (lb.symm ▸ mz)
  intro X hx A ha
  have hg : real A ∈ masks M := mem_masks.mpr ⟨mem_reals.mp ha,real_subset_omega A⟩
  let u := d.pullShift (turn_map h mh hg) (turn_into h mh hg)
    (fun _ ex => turn_involution h hg ex) (fun _ ea => turn_active h mh sub hg ea) (good.1 _ hg)
  refine ⟨u,?_,?_⟩
  · intro i
    rw [rz i]
    have idig := inverse_digit h mh hg i
    by_cases hi : i ∈ A
    · rw [ite_eq_left hi] at idig ⊢
      simp only [Space.Shift.act,diff,readAt_constant]
      exact congrArg omegaGraph (funext fun _ => idig)
    · rw [ite_eq_right hi] at idig ⊢
      simp only [Space.Shift.act,readAt_constant]
      exact congrArg omegaGraph (funext fun _ => idig)
  apply Space.Atlas.returns_of_exhausts
  intro F hf k
  rw [lb] at hf
  obtain ⟨E,fin,inc,both⟩ := double_labels h mb hg F hf
  refine ⟨trial M H E (real X) k,good.2.2 E fin inc _ (mem_family.mpr hx) k,
    fun n i => h.transitive (active_alg h mh mb).family
      (trial_active h mh mb sub good.2.1 fin inc _ k n i),?_⟩
  intro n i x xx
  obtain ⟨ex,m,mn,km,mx,ok⟩ := mem_trial.mp xx
  refine ⟨m,mn,km,mem_real.mp mx,?_⟩
  intro a ea
  have e := ok _ (both a ea).1
  have f := ok _ (both a ea).2
  rw [Equation,leftPart_pair,rightPart_pair,turn_empty ex] at e
  rw [Equation,leftPart_pair,rightPart_pair] at f
  simp only [Space.Atlas.Match,ly,lr,readAt_constant]
  have into := turn_into h mh hg x ex
  have pull (D : V) : x ∈ u.pull D ↔ turn M H (real A) x ∈ D :=
    mem_inverse.trans (and_iff_right ex)
  rw [pull,pull,mem_bit,mem_bit,and_iff_right ex,and_iff_right into,
    pair_turn (empty_mask h) (sub (hf a ea)),symm_empty]
  exact ⟨e,f⟩

end Idempotent_Ultrafilters.Universe.Mass
