module

public import Idempotent_Ultrafilters.UniverseTrackLift
public import Idempotent_Ultrafilters.UniverseTrackCode
public import Idempotent_Ultrafilters.UniverseTrackReflect

/-! # Rank certificates on reflected paths -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Track

open ForcingName Set

variable {M N : Set V}

variable {P : ℕ → ℕ → Rule} {Q : Rule} {U K : V} {X D : Set ℕ} {w : Mixed.Family}

def Ranked (Q : Rule) (P : ℕ → ℕ → Rule) : Rule :=
  fun n X s => Q n X (firsts s) ∧
    ∀ i < n, ∀ j < n, ∀ k < n, P i j k X (firsts s) → seconds s i ∈ seconds s j

theorem ranked_local (l : Local Q) (p : ∀ i j, Local (P i j)) :
    Local (Ranked Q P) := by
  intro n X Y s t ex es
  apply and_congr (project_local l n X Y s t ex es)
  refine forall_congr' fun i => forall_congr' fun hi => forall_congr' fun j =>
    forall_congr' fun hj => forall_congr' fun k => forall_congr' fun hk => ?_
  apply imp_congr (project_local (p i j) k X Y s t (fun _ a => ex _ (lt_trans a hk))
    (fun _ a => es _ (lt_trans a hk)))
  simp only [seconds,es i hi,es j hj]

theorem ranked_internal (h : TransitiveZF M) (d : Internal M Q)
    (p : EdgeInternal M P) : Internal M (Ranked Q P) := by
  intro l n X s hn hx hs
  apply (project_internal h d hn hx hs).and
  apply allNat h
  have i := (first M l).num h
  apply ((i.mem hn.lift).congr fun _ _ => nat_mem).imp
  apply allNat h
  have j := (first M (l+1)).num h
  apply ((j.mem hn.lift.lift).congr fun _ _ => nat_mem).imp
  apply allNat h
  have k := (first M (l+2)).num h
  apply ((k.mem hn.lift.lift.lift).congr fun _ _ => nat_mem).imp
  have r := hs.weaken.weaken.weaken
  have f := p i.lift.lift j.lift k hx.weaken.weaken.weaken (r.firstsGraph h)
  apply Definable.imp _ (((r.readAt i.lift.lift h).rightPart h).mem
    ((r.readAt j.lift h).rightPart h))
  apply f.congr
  intro v _
  rw [show readAt (omegaGraph (firsts (readAt (s (drop (drop (drop v))))))) =
      firsts (readAt (s (drop (drop (drop v))))) from funext (readAt_graph _)]

def Edges (P : ℕ → ℕ → Rule) (X : Set ℕ) (s : ℕ → V) (i j : ℕ) :=
  ∃ n, P i j n X s

theorem wellFounded_of_rank {s : ℕ → V} (q : ∀ n, Ranked Q P n X s) :
    WellFounded (Edges P X (firsts s)) := by
  refine Subrelation.wf ?_ (InvImage.wf (seconds s) ZFSet.mem_wf)
  rintro i j ⟨n,hn⟩
  exact (q (i+j+n+1)).2 i (by omega) j (by omega) n (by omega) hn

theorem reflect_rank (r : BranchReflection M w D) (h : TransitiveZF M)
    (hu : U ∈ M) (hk : K ∈ M) (d : Internal M Q) (l : Local Q)
    (p : EdgeInternal M P) (localP : ∀ i j, Local (P i j)) (sx : X ⊆ D) (xi : X.Infinite)
    {s f : ℕ → V} (hs : ∀ i, s i ∈ U) (q : ∀ n, Q n X s) (hf : ∀ i, f i ∈ K)
    (decr : ∀ i j, Edges P X s i j → f i ∈ f j) :
    ∃ Y ∈ w, ∃ t, omegaGraph t ∈ M ∧ (∀ i, t i ∈ U) ∧
      (∀ n, Q n Y t) ∧ WellFounded (Edges P Y t) := by
  obtain ⟨B,hb,eb⟩ := cross_mem h hu hk
  let z := fun i => ZFSet.pair (s i) (f i)
  have bz (i) : z i ∈ B := (eb _).mpr ⟨_,hs i,_,hf i,rfl⟩
  have checks (n) : Ranked Q P n X z := by
    have a : firsts z = s := by ext1; simp [firsts,z]
    have b : seconds z = f := by ext1; simp [seconds,z]
    rw [Ranked,a,b]
    exact ⟨q n,fun i _ j _ k _ e => decr i j ⟨k,e⟩⟩
  obtain ⟨Y,hy,t,mt,bt,qt⟩ := reflect r h hb (ranked_internal h d p)
    (ranked_local l localP) sx xi bz checks
  refine ⟨_,hy,_,firsts_mem h mt,?_,fun i => (qt i).1,wellFounded_of_rank qt⟩
  intro i
  obtain ⟨a,ha,b,_,eq⟩ := (eb _).mp (bt i)
  simpa only [firsts,← eq,leftPart_pair] using ha

end Idempotent_Ultrafilters.Universe.Track
