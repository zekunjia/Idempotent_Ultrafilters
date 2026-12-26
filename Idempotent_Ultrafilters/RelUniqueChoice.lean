module

public import Idempotent_Ultrafilters.RelLimit
public import Idempotent_Ultrafilters.UniverseSmallUnion
public import Idempotent_Ultrafilters.PureDiagonal
public import Idempotent_Ultrafilters.UniverseArrays

/-!
# Internal choices for simultaneous separation

A pair of sequences of distinguishing sets is chosen in the model.
One row separates two corresponding terms, while the second isolates
the common limit from both terms.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {p r : Mixed.Family} {f g : ℕ → Mixed.Family} {S : Set ℕ}

/-- Countable choice of reals, with the whole sequence coded in the domain. -/
theorem choose_rows (h : TransitiveZF M) (hc : DependentChoice M)
    {P : ℕ → Set ℕ → Prop}
    (hp : Definable M (fun v : Env 2 => P (num (v 0)) (asReal (v 1))))
    (he : ∀ i, ∃ X ∈ reals M, P i X) :
    ∃ s : ℕ → Set ℕ, omegaGraph (fun i => real (s i)) ∈ M ∧ ∀ i, P i (s i) := by
  let Q (i : ℕ) (z : V) := z ∈ family (reals M) ∧ P i (asReal z)
  have hd : Definable M (fun v : Env 2 => Q (num (v 0)) (v 1)) :=
    ((Term.var M (1 : Fin 2)).mem (Term.param (reals_mem h))).and hp
  have total (i : ℕ) : ∃ z ∈ M, Q i z := by
    obtain ⟨X,hX,hp'⟩ := he i
    exact ⟨real X,hX,mem_family.mpr hX,by rwa [asReal_real]⟩
  obtain ⟨a,ha,hq⟩ := choose_sequence h hc hd total
  choose s _ es using fun i => mem_family_iff.mp (hq i).1
  exact ⟨s,by rwa [show (fun i => real (s i)) = a from funext es],
    fun i => by simpa only [← es i,asReal_real] using (hq i).2⟩

theorem distinguishing_rows (h : TransitiveZF M) (hc : DependentChoice M)
    (hr : IsUF M r) (hf : Seq M f) (hg : Seq M g)
    (uf : ∀ i, IsUF M (f i)) (ug : ∀ i, IsUF M (g i))
    (hs : S ∈ reals M) (hne : ∀ i ∈ S, f i ≠ r ∧ g i ≠ r ∧ f i ≠ g i) :
    ∃ A U : ℕ → Set ℕ, omegaGraph (fun i => real (A i)) ∈ M ∧
      omegaGraph (fun i => real (U i)) ∈ M ∧ (∀ i, U i ∈ r) ∧
      ∀ i ∈ S, A i ∈ f i ∧ A i ∉ g i ∧ U i ∉ f i ∧ U i ∉ g i := by
  let i := (first M 1).num h
  let x := (Term.var M (1 : Fin 2)).toReal h
  have fi := (x.mem (Diagonal.term h hf i)).congr
    (Q := fun v => asReal (v 1) ∈ f (num (v 0))) fun _ _ => mem_family
  have gi := (x.mem (Diagonal.term h hg i)).congr
    (Q := fun v => asReal (v 1) ∈ g (num (v 0))) fun _ _ => mem_family
  have ri := (x.mem (Term.param hr.internal)).congr
    (Q := fun v => asReal (v 1) ∈ r) fun _ _ => mem_family
  have t : RealTerm M (fun _ : Env 2 => S) := Term.param hs
  have si := FilterTest.digit i t
  have da := si.imp (fi.and gi.neg)
  have du := ri.and (si.imp (fi.neg.and gi.neg))
  obtain ⟨A,hA,eA⟩ := choose_rows h hc
    (P := fun i X => i ∈ S → X ∈ f i ∧ X ∉ g i) da (by
      intro j
      by_cases e : j ∈ S
      · obtain ⟨Y,hy,hy'⟩ := (uf j).separate (ug j) (hne _ e).2.2
        exact ⟨Y,(uf j).subset hy,fun _ => ⟨hy,((ug j).compl_iff ((uf j).subset hy)).mp hy'⟩⟩
      · exact ⟨univ,hr.subset hr.univ,fun hj => (e hj).elim⟩)
  obtain ⟨U,hU,eU⟩ := choose_rows h hc
    (P := fun i X => X ∈ r ∧ (i ∈ S → X ∉ f i ∧ X ∉ g i)) du (by
      intro j
      by_cases e : j ∈ S
      · obtain ⟨Y,hy,hy'⟩ := hr.separate (uf j) (hne _ e).1.symm
        obtain ⟨Z,hz,hz'⟩ := hr.separate (ug j) (hne _ e).2.1.symm
        have hY := ((uf j).compl_iff (hr.subset hy)).mp hy'
        have hZ := ((ug j).compl_iff (hr.subset hz)).mp hz'
        exact ⟨Y ∩ Z,hr.subset (hr.inter hy hz),hr.inter hy hz,fun _ =>
          ⟨fun he => hY ((uf j).upward he (hr.subset hy) inter_subset_left),
           fun he => hZ ((ug j).upward he (hr.subset hz) inter_subset_right)⟩⟩
      · exact ⟨univ,hr.subset hr.univ,hr.univ,fun hj => (e hj).elim⟩)
  exact ⟨A,U,hA,hU,fun j => (eU j).1,fun j hj => ⟨(eA j hj).1,(eA j hj).2,(eU j).2 hj⟩⟩

end Idempotent_Ultrafilters.Universe.Rel
