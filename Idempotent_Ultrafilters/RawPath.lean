module

public import Idempotent_Ultrafilters.RawPathBase
public import Idempotent_Ultrafilters.UniverseLayers

/-!
# Paths below a single bound in a countably closed order

Apply dependent choice inside the ground to pairs of a coded condition
and an active state. The two projections of the resulting sequence are
again ground sequences. Closure applies to the condition projection, and
monotonicity makes every transition valid at the one lower bound.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P) {B E R : V}

namespace Path

private theorem project (h : TransitiveZF M) (f : V → V → V)
    (ht : ∀ {x y : Env 3 → V}, Term M x → Term M y → Term M (fun v => f (x v) (y v)))
    (hinj : ∀ a b c d, f a b = f c d → a = c) (u v : ℕ → V)
    (hu : ∀ i, u i ∈ M) (hv : ∀ i, v i ∈ M)
    (hs : omegaGraph (fun i => f (u i) (v i)) ∈ M) : omegaGraph u ∈ M := by
  have hd : Term M (fun w : Env 1 => u (num (w 0))) := by
    apply Term.of_graph (fun _ _ => hu _)
    have test : Definable M fun w : Env 2 =>
        ∃ y ∈ M, ZFSet.pair (nat (num (drop w 0))) (f (w 0) y) ∈
          omegaGraph (fun i => f (u i) (v i)) := by
      apply Hierarchy.exValue
      exact (Term.param hs).relation (((first M 0).num h).lift.lift)
        (ht (first M 1).weaken (first M 2)) h
    apply test.congr
    intro w _
    simp only [pair_mem_omegaGraph]
    constructor
    · rintro ⟨y,_,e⟩
      exact (hinj _ _ _ _ e).symm
    · intro e
      exact ⟨_,hv _,congrArg (fun z => f z _) e.symm⟩
  obtain ⟨a,ha,he⟩ := hd.graph_mem h h.infinity
  convert ha using 1
  ext z
  rw [mem_omegaGraph,he]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨nat i,nat_mem_omega _,by simp⟩
  · rintro ⟨x,hx,e⟩
    obtain ⟨i,rfl⟩ := mem_omega.mp hx
    exact ⟨i,by simpa only [num_nat] using e⟩

theorem projections (h : TransitiveZF M) {u v : ℕ → V}
    (hs : omegaGraph (fun i => ZFSet.pair (u i) (v i)) ∈ M) :
    omegaGraph u ∈ M ∧ omegaGraph v ∈ M := by
  have both (i : ℕ) : u i ∈ M ∧ v i ∈ M := by
    have hpair : ZFSet.pair (u i) (v i) ∈ M :=
      pair_value_mem h hs ((pair_mem_omegaGraph (i := i)).mpr rfl)
    have hm : ({u i,v i} : V) ∈ M :=
      h.transitive hpair (ZFSet.mem_pair.mpr (Or.inr rfl))
    exact ⟨h.transitive hm (ZFSet.mem_pair.mpr (Or.inl rfl)),
      h.transitive hm (ZFSet.mem_pair.mpr (Or.inr rfl))⟩
  exact ⟨project h ZFSet.pair (fun x y => x.pair y h) (fun _ _ _ _ e => (ZFSet.pair_inj.mp e).1)
      u v (fun i => (both i).1) (fun i => (both i).2) hs,
    project h (fun x y => ZFSet.pair y x) (fun x y => y.pair x h)
      (fun _ _ _ _ e => (ZFSet.pair_inj.mp e).2)
      v u (fun i => (both i).2) (fun i => (both i).1) hs⟩

end Path

private theorem path_nodes (h : TransitiveZF M) (hb : B ∈ M) (he : E ∈ M) (p : P) :
    ∃ A ∈ M, ∀ z, z ∈ A ↔ ∃ q ≤ p, ∃ x ∈ B, ActiveAt E (S.code q) x ∧
      z = ZFSet.pair (S.code q) x := by
  have hd : Definable M fun v : Env 1 => ∃ c ∈ S.carrier, ∃ x ∈ B,
      S.refines c (S.code p) ∧ v 0 = ZFSet.pair c x := by
    apply Tower.bex h (Term.param S.inside)
    apply Tower.bex h (Term.param hb)
    let c := (first M 1).weaken
    exact (S.test c (Term.param (S.internal h p))).and
      ((first M 0).weaken.weaken.eq (c.pair (first M 2) h))
  obtain ⟨A,hA,hz⟩ := hd.separate h he
  refine ⟨A,hA,fun z => (hz z).trans ?_⟩
  constructor
  · rintro ⟨e,c,hc,x,hx,hcp,rfl⟩
    obtain ⟨q,rfl⟩ := (S.elements _).mp hc
    exact ⟨q,(S.law q p).mp hcp,x,hx,e,rfl⟩
  · rintro ⟨q,hq,x,hx,he',rfl⟩
    exact ⟨he',_,S.point q,x,hx,(S.law q p).mpr hq,rfl⟩

private theorem path_edges (h : TransitiveZF M) (hb : B ∈ M) (hr : R ∈ M)
    {A : V} (hA : A ∈ M) :
    ∃ T ∈ M, ∀ q r : P, ∀ x ∈ B, ∀ y ∈ B,
      ZFSet.pair (S.code q) x ∈ A → ZFSet.pair (S.code r) y ∈ A →
      (ZFSet.pair (ZFSet.pair (S.code q) x) (ZFSet.pair (S.code r) y) ∈ T ↔
        r ≤ q ∧ EdgeAt R (S.code r) x y) := by
  have hd : Definable M fun v : Env 1 => ∃ c ∈ S.carrier, ∃ d ∈ S.carrier, ∃ x ∈ B, ∃ y ∈ B,
      S.refines d c ∧ EdgeAt R d x y ∧ v 0 = ZFSet.pair (ZFSet.pair c x) (ZFSet.pair d y) := by
    apply Tower.bex h (Term.param S.inside)
    apply Tower.bex h (Term.param S.inside)
    apply Tower.bex h (Term.param hb)
    apply Tower.bex h (Term.param hb)
    let z := (first M 0).weaken.weaken.weaken.weaken
    let c := (first M 1).weaken.weaken.weaken
    let d := (first M 2).weaken.weaken
    let x := (first M 3).weaken
    let y := first M 4
    exact (S.test d c).and (((Term.param hr).relation d (x.pair y h) h).and
      (z.eq ((c.pair x h).pair (d.pair y h) h)))
  obtain ⟨Z,hz,hbound⟩ := Fusion.bound h hA hA
  obtain ⟨T,ht,he⟩ := hd.separate h hz
  refine ⟨T,ht,fun q r x hx y hy h₁ h₂ => (he _).trans ?_⟩
  constructor
  · rintro ⟨_,c,_,d,_,a,_,b,_,hdc,e,heq⟩
    rw [ZFSet.pair_inj,ZFSet.pair_inj,ZFSet.pair_inj] at heq
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := heq
    exact ⟨(S.law r q).mp hdc,e⟩
  · rintro ⟨e,ht'⟩
    exact ⟨hbound _ h₁ _ h₂,_,S.point q,_,S.point r,x,hx,y,hy,(S.law r q).mpr e,ht',rfl⟩

theorem lower_path (h : TransitiveZF M) (hc : DependentChoice M) (hcl : S.Closed)
    {B E R : V} (hb : B ∈ M) (he : E ∈ M) (hr : R ∈ M)
    (hm : ∀ (p q : P), q ≤ p → ∀ x ∈ B, ActiveAt E (S.code p) x → ActiveAt E (S.code q) x)
    (hn : ∀ (p q : P), q ≤ p → ∀ x ∈ B, ∀ y ∈ B, EdgeAt R (S.code p) x y →
      EdgeAt R (S.code q) x y)
    {p : P} (hs : S.serial_below B E R p) {a : V} (ha : a ∈ B)
    (hp : ActiveAt E (S.code p) a) :
    ∃ q ≤ p, ∃ s : ℕ → V, omegaGraph s ∈ M ∧ s 0 = a ∧
      ∀ i, s i ∈ B ∧ ActiveAt E (S.code q) (s i) ∧ EdgeAt R (S.code q) (s i) (s (i+1)) := by
  obtain ⟨A,hA,hnode⟩ := S.path_nodes h hb he p
  obtain ⟨T,hT,hedge⟩ := S.path_edges h hb hr hA
  have ht : Serial A T := by
    intro z hz
    obtain ⟨q,hq,x,hx,hact,rfl⟩ := (hnode z).mp hz
    obtain ⟨r,hrq,y,hy,hact',hxy⟩ := hs q hq x hx hact
    have hy' := (hnode _).mpr ⟨r,hrq.trans hq,y,hy,hact',rfl⟩
    exact ⟨_,hy',(hedge q r x hx y hy hz hy').mpr ⟨hrq,hxy⟩⟩
  have hstart := (hnode _).mpr ⟨p,le_rfl,a,ha,hp,rfl⟩
  obtain ⟨u,hu,h0,huA,hstep⟩ := hc A hA T hT ht _ hstart
  choose f hf s hsb hact eq using fun i => (hnode _).mp (huA i)
  have start := (ZFSet.pair_inj.mp ((eq 0).symm.trans h0)).2
  have next (i) : f (i+1) ≤ f i ∧ EdgeAt R (S.code (f (i+1))) (s i) (s (i+1)) := by
    have e := hstep i
    have e₁ := huA i
    have e₂ := huA (i+1)
    rw [eq,eq] at e
    rw [eq] at e₁ e₂
    exact (hedge _ _ _ (hsb i) _ (hsb (i+1)) e₁ e₂).mp e
  rw [funext eq] at hu
  obtain ⟨hfg,hsg⟩ := Path.projections h hu
  obtain ⟨q,hq⟩ := hcl f hfg (fun i => (next i).1)
  exact ⟨q,(hq 0).trans (hf 0),s,hsg,start,fun i =>
    ⟨hsb i,hm _ _ (hq i) _ (hsb i) (hact i),
      hn _ _ (hq (i+1)) _ (hsb i) _ (hsb (i+1)) (next i).2⟩⟩

end Idempotent_Ultrafilters.Universe.Site
