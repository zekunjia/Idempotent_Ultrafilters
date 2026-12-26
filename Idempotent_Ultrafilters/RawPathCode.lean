module

public import Idempotent_Ultrafilters.RawPathBase
public import Idempotent_Ultrafilters.UniverseDiagonal

/-! # First-order tests for internally coded paths -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V}

def PathAt (M : Set V) (B E R a p : V) :=
  ∃ s : ℕ → V, omegaGraph s ∈ M ∧ s 0 = a ∧
    ∀ i, s i ∈ B ∧ ActiveAt E p (s i) ∧ EdgeAt R p (s i) (s (i+1))

/-- All witnesses are read from the same graph. The first clause excludes
extraneous elements; uniqueness is needed only among the indicated states. -/
def PathRecord (B E R a p t : V) :=
  (∀ z ∈ t, ∃ i : ℕ, ∃ x ∈ B, ZFSet.pair (nat i) x = z) ∧
  ∀ i : ℕ, ∃ x ∈ B, ZFSet.pair (nat i) x ∈ t ∧
    (∀ y ∈ B, ZFSet.pair (nat i) y ∈ t → y = x) ∧
    (i = 0 → x = a) ∧ ActiveAt E p x ∧
    ∀ y ∈ B, ZFSet.pair (nat (i+1)) y ∈ t → EdgeAt R p x y

theorem path_iff {B E R a p : V} :
    PathAt M B E R a p ↔ ∃ t ∈ M, PathRecord B E R a p t := by
  constructor
  · rintro ⟨s,hs,h0,hstep⟩
    refine ⟨_,hs,?_,?_⟩
    · intro z hz
      obtain ⟨i,rfl⟩ := mem_omegaGraph.mp hz
      exact ⟨i,_,(hstep i).1,rfl⟩
    · intro i
      refine ⟨s i,(hstep i).1,by simp,?_,?_,(hstep i).2.1,?_⟩
      · exact fun y _ hy => (pair_mem_omegaGraph.mp hy).symm
      · rintro rfl
        exact h0
      · intro y _ hy
        rw [← pair_mem_omegaGraph.mp hy]
        exact (hstep i).2.2
  · rintro ⟨t,ht,he,h⟩
    choose s hs hm hu h0 ha hr using h
    have eq : omegaGraph s = t := by
      apply ZFSet.ext
      intro z
      rw [mem_omegaGraph]
      constructor
      · rintro ⟨i,rfl⟩
        exact hm i
      · intro hz
        obtain ⟨i,x,hx,rfl⟩ := he z hz
        exact ⟨i,congrArg (ZFSet.pair (nat i)) (hu i x hx hz).symm⟩
    exact ⟨s,eq.symm ▸ ht,h0 0 rfl,fun i =>
      ⟨hs i,ha i,hr i _ (hs (i+1)) (hm (i+1))⟩⟩

theorem record_def (h : TransitiveZF M) {B E R a : V}
    (hb : B ∈ M) (he : E ∈ M) (hr : R ∈ M) (ha : a ∈ M)
    {k : ℕ} {p t : Env k → V} (hp : Term M p) (ht : Term M t) :
    Definable M (fun v => PathRecord B E R a (p v) (t v)) := by
  unfold PathRecord
  apply Definable.and
  · apply Tower.ball h ht
    apply exNat h
    apply Tower.bex h (Term.param hb)
    exact ((((first M (k+1)).num h).lift).pair (first M (k+2)) h).eq
      (first M k).weaken.weaken
  apply allNat h
  apply Tower.bex h (Term.param hb)
  let x := first M (k+1)
  have i := ((first M k).num h).lift
  have z : Number M (fun _ : Env (k+2) => 0) := Term.param (nat_mem_model h 0)
  have eq : Definable M (fun v : Env (k+2) => num (drop v 0) = 0) :=
    (i.eq z).congr fun _ _ => nat_inj.eq_iff
  apply ((i.pair x h).mem ht.weaken.weaken).and
  apply Definable.and
  · apply Tower.ball h (Term.param hb)
    let y := first M (k+2)
    exact ((i.lift.pair y h).mem ht.weaken.weaken.weaken).imp (y.eq x.weaken)
  apply (eq.imp (x.eq (Term.param ha))).and
  apply ((Term.param he).relation hp.weaken.weaken x h).and
  apply Tower.ball h (Term.param hb)
  let y := first M (k+2)
  exact (((Number.succ i.lift h).pair y h).mem ht.weaken.weaken.weaken).imp
    ((Term.param hr).relation hp.weaken.weaken.weaken (x.weaken.pair y h) h)

theorem path_def (h : TransitiveZF M) {B E R a : V}
    (hb : B ∈ M) (he : E ∈ M) (hr : R ∈ M) (ha : a ∈ M) :
    Definable M fun v : Env 1 => PathAt M B E R a (v 0) := by
  apply (record_def h hb he hr ha (first M 0).weaken (first M 1)).ex.congr
  intro v _
  simp only [drop_cons,Fin.cons_zero,path_iff]

/-- Applying a model-definable map pointwise preserves internal coding. -/
theorem map_omega {s : ℕ → V} (h : TransitiveZF M) (hs : omegaGraph s ∈ M)
    {F : V → V} (hf : Endomap M F) : omegaGraph (fun n => F (s n)) ∈ M := by
  have term := hf (Diagonal.term h hs ((first M 0).num h))
  obtain ⟨G,hG,hgraph⟩ := term.graph_mem h h.infinity
  have eq : G = omegaGraph (fun n => F (s n)) := by
    apply ZFSet.ext
    intro z
    rw [hgraph,mem_omegaGraph]
    constructor
    · rintro ⟨x,hx,heq⟩
      obtain ⟨i,rfl⟩ := mem_omega.mp hx
      exact ⟨i,by simpa only [num_nat] using heq⟩
    · rintro ⟨i,rfl⟩
      exact ⟨nat i,nat_mem_omega _,by simp⟩
  rwa [← eq]

end Idempotent_Ultrafilters.Universe.Site
