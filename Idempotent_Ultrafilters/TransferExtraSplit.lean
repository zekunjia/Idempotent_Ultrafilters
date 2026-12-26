module

public import Idempotent_Ultrafilters.TransferExtraTruth
public import Idempotent_Ultrafilters.UniverseTrackDiagonal
public import Idempotent_Ultrafilters.UniverseReadAt

/-! # A pair of jointly generic streams from a single collapse row -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName Set

variable {M : Set V} {X : V}

namespace SplitRow

def take (k : ℕ) (f : ℕ → V) : ℕ → V := fun i => f (i+i+k)

def Fits (X : V) (k : ℕ) (u c : V) :=
  ∀ i : ℕ, ∀ y ∈ X, Block.entry X i y ∈ u → Block.entry X (i+i+k) y ∈ c

theorem fit_def (h : TransitiveZF M) (mx : X ∈ M) (k : ℕ)
    {l : ℕ} {u c : Env l → V} (tu : Term M u) (tc : Term M c) :
    Definable M fun v => Fits X k (u v) (c v) := by
  unfold Fits
  apply allNat h
  apply Tower.ball h (Term.param mx)
  have n := ((first M l).num h).lift
  have t := first M (l+1)
  have r := plus h (plus h n n) (Term.param (nat_mem_model h k))
  exact ((Block.entry_term h (Term.param mx) n t).mem tu.weaken.weaken).imp
    ((Block.entry_term h (Term.param mx) r t).mem tc.weaken.weaken)

theorem fit_stream {k : ℕ} {p c : P {X}} {f : ℕ → V}
    (hc : c ∈ stream X f) (hp : Fits X k (decode {X} p).val (decode {X} c).val) :
    p ∈ stream X (take k f) := by
  intro i y e
  obtain ⟨j,b,hb,eq⟩ := single_row e
  obtain ⟨_,rfl,rfl⟩ := Block.entry_inj.mp eq
  exact hc _ _ (hp _ _ hb e)

theorem extend {f : ℕ → V} (hf : ∀ i, f i ∈ X) (n : ℕ)
    {p q : P {X}}
    (hp : p ≤ block X (take 0 f) (fun _ => hf _) n)
    (hq : q ≤ block X (take 1 f) (fun _ => hf _) n) :
    ∃ c ≤ block X f hf n, Fits X 0 (decode {X} p).val (decode {X} c).val ∧
      Fits X 1 (decode {X} q).val (decode {X} c).val := by
  obtain ⟨u,hu,r,ru⟩ := exists_block_le ⟨_,hf 0⟩ p
  obtain ⟨v,hv,s,sv⟩ := exists_block_le ⟨_,hf 0⟩ q
  let g := fun i : ℕ => if i % 2 = 0 then u (i/2) else v (i/2)
  have hg (i) : g i ∈ X := by unfold g; split <;> [exact hu _; exact hv _]
  have gu (i : ℕ) : g (i+i+0) = u i := by
    simp only [g,ite_eq_left (show (i+i+0) % 2 = 0 by omega),show (i+i+0)/2 = i by omega]
  have gv (i : ℕ) : g (i+i+1) = v i := by
    simp only [g,ite_eq_right (show (i+i+1) % 2 ≠ 0 by omega),show (i+i+1)/2 = i by omega]
  refine ⟨block X g hg (n+r+r+s+s+2),?_,?_,?_⟩
  · apply (block_le _ _ _ _).mpr
    refine ⟨by omega,fun i hi => ?_⟩
    rcases (show i = i/2+i/2+0 ∨ i = i/2+i/2+1 by omega) with e|e
    · rw [congrArg g e,gu,((block_le _ _ _ _).mp (ru.trans hp)).2 _ (show i/2 < n by omega)]
      exact congrArg f e.symm
    · rw [congrArg g e,gv,((block_le _ _ _ _).mp (sv.trans hq)).2 _ (show i/2 < n by omega)]
      exact congrArg f e.symm
  · intro i y _ e
    obtain ⟨hi,rfl⟩ := (mem_block hu r i y).mp (ru e)
    exact (mem_block hg _ _ _).mpr ⟨by omega,(gu i).symm⟩
  · intro i y _ e
    obtain ⟨hi,rfl⟩ := (mem_block hv s i y).mp (sv e)
    exact (mem_block hg _ _ _).mpr ⟨by omega,(gv i).symm⟩

theorem generic (h : TransitiveZF M) (mk : ({X} : V) ∈ M)
    {f : ℕ → V} (hf : ∀ i, f i ∈ X) (hg : (site h mk).GroundGeneric (stream X f)) :
    let S := site h mk
    (S.prod S h).GroundGeneric (stream X (take 0 f) ×ˢ stream X (take 1 f)) := by
  intro S
  have mx := h.transitive mk (ZFSet.mem_singleton.mpr rfl)
  refine ⟨Site.prod_filter (stream_filter (fun _ => hf _)) (stream_filter (fun _ => hf _)),?_⟩
  intro D md den
  let pass := fun c => ∃ a ∈ S.carrier, ∃ b ∈ S.carrier, ZFSet.pair a b ∈ D ∧
    Fits X 0 a c ∧ Fits X 1 b c
  have d : Definable M fun v : Env 1 => pass (v 0) := by
    unfold pass
    apply Tower.bex h (Term.param S.inside)
    apply Tower.bex h (Term.param S.inside)
    let a := (first M 1).weaken
    let b := first M 2
    let c := (first M 0).weaken.weaken
    exact ((Term.param md).relation a b h).and
      ((fit_def h mx 0 a c).and (fit_def h mx 1 b c))
  have ref (p) (_ : p ∈ stream X f) : ∃ c ≤ p, pass (S.code c) := by
    obtain ⟨t,ht,n,lt⟩ := exists_block_le ⟨_,hf 0⟩ p
    obtain ⟨q,e,l⟩ := den (block X (take 0 t) (fun _ => ht _) n,
      block X (take 1 t) (fun _ => ht _) n)
    obtain ⟨c,lc,ea,eb⟩ := extend ht n l.1 l.2
    exact ⟨c,lc.trans lt,_,S.point q.1,_,S.point q.2,e,ea,eb⟩
  obtain ⟨c,t,a,ha,b,hb,e,ea,eb⟩ := S.hit_of_refinable h hg (F := pass) d ref
  obtain ⟨p,rfl⟩ := (S.elements _).mp ha
  obtain ⟨q,rfl⟩ := (S.elements _).mp hb
  exact ⟨(p,q),⟨fit_stream t ea,fit_stream t eb⟩,e⟩

theorem graph (h : TransitiveZF M) {f : ℕ → V} (mf : omegaGraph f ∈ M) (k : ℕ) :
    omegaGraph (take k f) ∈ M := by
  apply omegaGraph_of_term h
  have i := (first M 0).num h
  have t := (Term.param mf).readAt (plus h (plus h i i) (Term.param (nat_mem_model h k))) h
  simpa only [readAt_graph,take] using t

end SplitRow

end Idempotent_Ultrafilters.Universe.Collapse
