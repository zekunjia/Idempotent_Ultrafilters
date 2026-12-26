module

public import Idempotent_Ultrafilters.ArrayTotal
public import Idempotent_Ultrafilters.ArrayRecordLogic
public import Idempotent_Ultrafilters.RelAnalyticObstruction
public import Idempotent_Ultrafilters.WordObstruction
public import Idempotent_Ultrafilters.UniverseArrays

/-!
# Analytic obstruction for internally enumerated section algebras

Only the positive decision needs to be analytic. A negative decision need
not come from any coded relation: soundness alone suffices. The extra
dense panels are met by a single generic filter, without an enumeration
of all reals inside the model and without assuming a continuum hypothesis.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Arrays

open ForcingName Set Words
open Rel.Analytic (Predicate Projects)

variable {M : Set V} {G : Set (Reservoir M)} {R : Words.Family} {P : Predicate}
    {D A : Set ℕ}

/-- The full negative sign is allowed, even if it has no code in the model. -/
def DenseSigns (M : Set V) (R : Words.Family) (D : Set ℕ) (P : Predicate) : Prop :=
  ∀ A ∈ reals M, ∀ X ∈ reals M, X ⊆ D → X.Infinite →
    ∃ Y ∈ reals M, Y ⊆ X ∧ Y.Infinite ∧
      (Projects M P A Y ∨ SoundOn R (mask A) false Y)

private theorem hit_positive (h : TransitiveZF M) (g : Generic G)
    (d : DenseSigns M R D P) (defP : Rel.Analytic.Internal M P)
    (hd : D ∈ genericFamily G) (ha : A ∈ reals M) {S : Set ℕ}
    (hs : S ∈ genericFamily G) (o : Occurs R (mask A) true S) :
    ∃ Y ∈ genericFamily G, Projects M P A Y := by
  have v := g.base h
  have t := v.inter hd hs
  let E (Y : Set ℕ) := ¬ (Y ∩ (D ∩ S)).Infinite ∨ Projects M P A Y
  have de : Definable M (fun x : Env 1 => E (asReal (x 0))) := by
    have y := (first M 0).toReal h
    have a : RealTerm M (fun _ : Env 1 => A) := Term.param ha
    have b : RealTerm M (fun _ : Env 1 => D ∩ S) := Term.param (v.subset t)
    exact (infinite_def h (interReal h y b)).neg.or (Rel.Analytic.projects_def h defP a y)
  have dense (p : Reservoir M) : ∃ q ≤ p, E q.val := by
    by_cases u : (p.val ∩ (D ∩ S)).Infinite
    · obtain ⟨Y,hy,ys,yi,pos⟩ := d _ ha _ (inter_mem_reals h p.mem (v.subset t))
        (inter_subset_right.trans inter_subset_left) u
      have i : (Y ∩ S).Infinite :=
        yi.mono (subset_inter Subset.rfl (ys.trans (inter_subset_right.trans inter_subset_right)))
      have he := pos.resolve_right fun neg => Bool.false_ne_true (neg _ _ o i)
      exact ⟨⟨Y,hy,yi⟩,Reservoir.of_subset (ys.trans inter_subset_left),Or.inr he⟩
    exact ⟨p,le_rfl,Or.inl u⟩
  obtain ⟨p,hp,pe⟩ := g.hit h E de dense
  have m : p.val ∈ genericFamily G := ⟨p,hp,rfl⟩
  exact ⟨_,m,pe.resolve_left (not_not.mpr (Pure.large_infinite h (g.free h) (v.inter m t)))⟩

theorem Ready.read_analytic (a : Ready R G) (h : TransitiveZF M) (g : Generic G)
    (c : Coherent R) (hd : D ∈ genericFamily G)
    (defP : Rel.Analytic.Internal M P)
    (sound : ∀ A ∈ reals M, ∀ Y ∈ reals M, Y.Infinite →
      Projects M P A Y → SoundOn R (mask A) true Y)
    (dense : DenseSigns M R D P) (ha : A ∈ reals M) :
    A ∈ output R G ↔ ∃ Y ∈ genericFamily G, Projects M P A Y := by
  constructor
  · rintro ⟨_,S,hs,o⟩
    exact hit_positive h g dense defP hd ha hs o
  rintro ⟨Y,hy,proj⟩
  obtain ⟨I,S,r,y,⟨i,hi⟩,_⟩ := a.sample ha ha ha
  have o : Occurs R (mask A) (S.bit i) (range S.y) := ⟨I,S,r,rfl,i,rfl,.inl hi.symm⟩
  have hf := g.free h
  have hs := sound A ha Y (hf.subset hy) (Pure.large_infinite h hf hy) proj
  exact ⟨ha,(bit h c g r y i (.inl hi.symm)).mpr
    (hs _ _ o (Pure.large_infinite h hf (hf.inter hy y))).symm⟩

/-- No endpoint ideal, choice of a distinguished array solution, or
definability of the negative decisions is required. Mask arguments are
the positive binary codes of words; the unused digit zero is immaterial
to their occurrences. -/
theorem Rich.no_analytic (rich : Rich M R) (h : TransitiveZF M) (hm : M.Countable)
    (hc : InternalChoice M) (recR : Recorded M R) (coh : Coherent R)
    (hd : D ∈ reals M) (hi : D.Infinite) (defP : Rel.Analytic.Internal M P)
    (clP : Rel.Analytic.PrefixClosed M P)
    (sound : ∀ A ∈ reals M, ∀ Y ∈ reals M, Y.Infinite →
      Projects M P A Y → SoundOn R (mask A) true Y)
    (dense : DenseSigns M R D P) : False := by
  obtain ⟨G,g,p,a⟩ := rich.generic hm ⟨D,hd,hi⟩
  have dp : D ∈ genericFamily G := ⟨_,p,rfl⟩
  have dc := hc.dependentChoice h
  have ext := g.adjoins h dc
  have ac := (reservoirSite h).full_choice h g.1 ext.zf hc
  have free := a.free h coh g
  have idem := a.idempotent h dc coh g recR
  rw [ext.same] at free idem
  obtain ⟨x,hx,v⟩ := recR.value h
  have mq : family (output R G) ∈ (reservoirSite h).ext G :=
    ((reservoirSite h).mem_ext G _).mpr ⟨x,hx,v G g⟩
  obtain ⟨c,mc,ec⟩ := Rel.Analytic.represent h defP clP
  apply Rel.Computed.not_idempotent (p := genericFamily G) _ ext.zf ac ext.selective
    ext.added free idem
  apply Rel.of_analytic ext.zf ac ext.selective ext.added (Rel.of_free mq free)
    (Rel.Analytic.branches_internal ext.zf (ext.includes mc))
    (Rel.Analytic.branches_closed _ c)
  intro A ha
  rw [← ext.same] at ha
  rw [a.read_analytic h g coh dp defP sound dense ha]
  apply exists_congr
  intro Y
  apply and_congr_right
  intro hy
  refine Iff.trans ?_ (Rel.Analytic.projects_iff h ext.zf ext.same (Rel.Analytic.Branches c) A Y)
  exact exists_congr fun z => and_congr_right fun mz => (ec A ha Y ((g.base h).subset hy) z mz).symm

theorem no_dense_analytic (h : TransitiveZF M) (hm : M.Countable) (hc : InternalChoice M)
    (r : Internal M R) (t : Total M R) (c : Coherent R)
    (hd : D ∈ reals M) (hi : D.Infinite) (defP : Rel.Analytic.Internal M P)
    (clP : Rel.Analytic.PrefixClosed M P)
    (sound : ∀ A ∈ reals M, ∀ Y ∈ reals M, Y.Infinite →
      Projects M P A Y → SoundOn R (mask A) true Y)
    (dense : DenseSigns M R D P) : False :=
  (t.rich h (r.support h)).no_analytic h hm hc (r.recorded h) c hd hi defP clP sound dense

variable {N : Set V}

theorem total_absolute (h : TransitiveZF M) (n : TransitiveZF N)
    (same : reals M = reals N) : Total M R ↔ Total N R := by
  simp only [Total,arrays_iff h n same,same]

/-- A family may belong to a smaller universe without choice. The closed
relation and the reservoir are allowed to be presented in the ambient
choice model sharing its reals. -/
theorem no_dense_analytic_extension (h : TransitiveZF M) (n : TransitiveZF N)
    (inc : M ⊆ N) (same : reals M = reals N) (count : N.Countable) (ac : InternalChoice N)
    (r : Internal M R) (t : Total M R) (c : Coherent R)
    (hd : D ∈ reals N) (hi : D.Infinite) (defP : Rel.Analytic.Internal N P)
    (clP : Rel.Analytic.PrefixClosed N P)
    (sound : ∀ A ∈ reals N, ∀ Y ∈ reals N, Y.Infinite →
      Projects N P A Y → SoundOn R (mask A) true Y)
    (dense : DenseSigns N R D P) : False := by
  obtain ⟨x,hx,e⟩ := r
  exact no_dense_analytic n count ac ⟨x,inc hx,e⟩ ((total_absolute h n same).mp t)
    c hd hi defP clP sound dense

end Idempotent_Ultrafilters.Universe.Arrays
