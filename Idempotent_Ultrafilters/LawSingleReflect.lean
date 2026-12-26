module

public import Idempotent_Ultrafilters.SampleBoardExists
public import Idempotent_Ultrafilters.SampleMenuFilter
public import Idempotent_Ultrafilters.UniversePaths
public import Idempotent_Ultrafilters.UniverseDiagonal

/-!
# Reflecting countably many open requirements on generic filters

The requirements need not be dense or belong to the ground. One external
generic satisfying them suffices, provided they are uniformly presented in
the larger model and its enumeration of the dense book is internal.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {B W : Set V} {I : Type} [Preorder I]

theorem Site.reflect_chain (T : Site W I) (h : TransitiveZF W) (hc : DependentChoice W)
    {R : ℕ → V → Prop} (hr : Definable W fun v : Env 2 => R (num (v 0)) (v 1))
    {H : Set I} (hg : IsFilter H) (meets : ∀ i, ∃ p ∈ H, R i (T.code p))
    (mono : ∀ i (p q : I), q ≤ p → R i (T.code p) → R i (T.code q)) :
    ∃ s : ℕ → I, omegaGraph (fun i => T.code (s i)) ∈ W ∧
      ∀ n, s (n+1) ≤ s n ∧ R n (T.code (s (n+1))) := by
  choose p hp ap using meets
  have next (i : ℕ) (x : H) : ∃ y : H, y.val ≤ x.val ∧ R i (T.code y.val) := by
    obtain ⟨r,mr,rx,rp⟩ := hg.common x.property (hp i)
    exact ⟨⟨r,mr⟩,rx,mono i _ _ rp (ap i)⟩
  choose f step using next
  let s : ℕ → H := Nat.rec ⟨p 0,hp 0⟩ f
  let g (i : ℕ) := ZFSet.pair (nat i) (T.code (s i).val)
  obtain ⟨A,ma,ga⟩ := cross_mem h h.infinity T.inside
  have mem (i) : g i ∈ A := (ga _).mpr ⟨_,nat_mem_omega _,_,T.point _,rfl⟩
  have edges (i) : T.Transition R (g i) (g (i+1)) :=
    ⟨i,_,T.point (s i).val,_,T.point (s (i+1)).val,rfl,rfl,
      (T.law _ _).mpr (step i (s i)).1,(step i (s i)).2⟩
  obtain ⟨u,mu,u0,_,path⟩ := internal_path_of_definable h hc ma (T.transition_def h hr) mem edges
  have state (i) : ∃ p, u i = ZFSet.pair (nat i) (T.code p) := by
    induction i with
    | zero => exact ⟨(s 0).val,u0⟩
    | succ i ih =>
      obtain ⟨p,ep⟩ := ih
      obtain ⟨n,_,_,b,mb,x,y,_⟩ := path i
      have ni := nat_inj (ZFSet.pair_inj.mp (x.symm.trans ep)).1
      obtain ⟨q,rfl⟩ := (T.elements _).mp mb
      exact ⟨q,ni ▸ y⟩
  choose t et using state
  have mt := Fusion.range_mem h mu
  rw [funext et] at mt
  refine ⟨t,mt,fun i => ?_⟩
  obtain ⟨n,a,_,b,_,x,y,le,ok⟩ := path i
  rw [et,ZFSet.pair_inj,nat_inj.eq_iff] at x y
  obtain ⟨rfl,rfl⟩ := x
  obtain ⟨_,rfl⟩ := y
  exact ⟨(T.law _ _).mp le,ok⟩

theorem Sample.Board.Indexed.reflect_generic {S : Site B I} {N : SampleNames S}
    {D : Sample.Board N} (idx : D.Indexed W)
    (hb : TransitiveZF B) (h : TransitiveZF W) (hc : DependentChoice W) (sub : B ⊆ W)
    {Q : ℕ → V → Prop}
    (hq : ∀ {k} {n : Env k → ℕ} {x : Env k → V}, Number W n → Term W x →
      Definable W fun v => Q (n v) (x v))
    {H : Set I} (hg : S.GroundGeneric H) (meets : ∀ i, ∃ p ∈ H, Q i (S.code p)) :
    ∃ G, S.GroundGeneric G ∧ S.labels G ∈ W ∧ ∀ i, ∃ p ∈ G, Q i (S.code p) := by
  let T := S.rebase hb h sub
  let R (i : ℕ) (x : V) := (∃ a ∈ T.carrier, T.refines x a ∧ a ∈ D.tests i) ∧
    ∃ b ∈ T.carrier, T.refines x b ∧ Q i b
  have hr : Definable W fun v : Env 2 => R (num (v 0)) (v 1) := by
    have n := (first W 1).num h
    have x := Term.var W (1 : Fin 2)
    apply Definable.and
    · apply Tower.bex h (Term.param T.inside)
      exact (T.test x.weaken (first W 2)).and
        ((first W 2).mem (Diagonal.term h idx.2.2 n.lift))
    apply Tower.bex h (Term.param T.inside)
    exact (T.test x.weaken (first W 2)).and (hq n.lift (first W 2))
  have sat (i) : ∃ p ∈ H, R i (T.code p) := by
    obtain ⟨p,hp,rp⟩ := hg.2 _ (D.ground i) (D.dense i)
    obtain ⟨q,hq,rq⟩ := meets i
    obtain ⟨r,mr,r1,r2⟩ := hg.1.common hp hq
    exact ⟨r,mr,⟨_,T.point p,(T.law _ _).mpr r1,rp⟩,⟨_,T.point q,(T.law _ _).mpr r2,rq⟩⟩
  have mono (i) (p q : I) (le : q ≤ p) (r : R i (T.code p)) : R i (T.code q) := by
    have aux (a) (ha : a ∈ T.carrier) (pa : T.refines (T.code p) a) : T.refines (T.code q) a := by
      obtain ⟨a,rfl⟩ := (T.elements _).mp ha
      exact (T.law _ _).mpr (le.trans ((T.law _ _).mp pa))
    obtain ⟨⟨a,ma,pa,u⟩,b,mb,pb,v⟩ := r
    exact ⟨⟨a,ma,aux _ ma pa,u⟩,b,mb,aux _ mb pb,v⟩
  obtain ⟨s,ms,step⟩ := T.reflect_chain h hc hr hg.1 sat mono
  have anti : Antitone s := antitone_nat_of_succ_le fun i => (step i).1
  let G := {p | ∃ i, s i ≤ p}
  have hit (i) : (∃ p ∈ G, S.code p ∈ D.tests i) ∧ ∃ q ∈ G, Q i (S.code q) := by
    obtain ⟨⟨a,ma,pa,u⟩,b,mb,pb,v⟩ := (step i).2
    obtain ⟨p,rfl⟩ := (T.elements _).mp ma
    obtain ⟨q,rfl⟩ := (T.elements _).mp mb
    exact ⟨⟨p,⟨_,(T.law _ _).mp pa⟩,u⟩,q,⟨_,(T.law _ _).mp pb⟩,v⟩
  refine ⟨G,⟨⟨⟨s 0,0,le_rfl⟩,?_,?_⟩,?_⟩,T.labels_chain h ms,fun i => (hit i).2⟩
  · rintro _ _ ⟨i,le⟩ pq
    exact ⟨i,le.trans pq⟩
  · rintro _ _ ⟨i,le⟩ ⟨j,lt⟩
    exact ⟨s (max i j),⟨_,le_rfl⟩,(anti (le_max_left _ _)).trans le,
      (anti (le_max_right _ _)).trans lt⟩
  · intro t mt dense
    obtain ⟨i,hi⟩ := D.refines t mt dense
    obtain ⟨p,hp,e⟩ := (hit i).1
    exact ⟨p,hp,hi p e⟩

end Idempotent_Ultrafilters.Universe
