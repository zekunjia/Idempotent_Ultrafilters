module

public import Idempotent_Ultrafilters.UniverseFusion
public import Idempotent_Ultrafilters.UniverseArrays

/-! # Internal choice of real parameters along an orbit -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V} {A R g : V}

def usable (A R g x r : V) : Prop :=
  ∃ y ∈ A, ZFSet.pair x y ∈ R ∧ ZFSet.pair (ZFSet.pair x r) y ∈ g

theorem usable_def (h : TransitiveZF M) (ha : A ∈ M) (hr : R ∈ M) (hg : g ∈ M)
    {k : ℕ} {x r : Env k → V} (hx : Term M x) (hw : Term M r) :
    Definable M (fun v => usable A R g (x v) (r v)) := by
  have t := first M k
  have f := (t.mem (Term.param ha)).and
    (((hx.weaken.pair t h).mem (Term.param hr)).and
      ((((hx.pair hw h).weaken).pair t h).mem (Term.param hg)))
  apply f.ex.congr
  intro v _
  simp only [drop_cons,Fin.cons_zero]
  exact ⟨fun ⟨y,_,hy,e⟩ => ⟨y,hy,e⟩,fun ⟨y,hy,e⟩ => ⟨y,h.transitive ha hy,hy,e⟩⟩

theorem tag_relation (h : TransitiveZF M) (ha : A ∈ M) (hr : R ∈ M) (hg : g ∈ M) :
    ∃ t ∈ M, ∀ x ∈ A, ∀ r ∈ family (reals M), ZFSet.pair x r ∈ t ↔ usable A R g x r := by
  obtain ⟨Z,hz,hb⟩ := Fusion.bound h ha (reals_mem h)
  have x := (first M 1).weaken
  have r := first M 2
  have p := ((x.pair r h).eq (first M 0).weaken.weaken).and (usable_def h ha hr hg x r)
  obtain ⟨t,ht,he⟩ := p.ex.ex.separate h hz
  refine ⟨t,ht,fun a hax b hbx => ?_⟩
  rw [he,and_iff_right (hb a hax b hbx)]
  simp only [Fin.cons_zero,drop_cons,ZFSet.pair_inj]
  constructor
  · rintro ⟨_,_,_,_,⟨rfl,rfl⟩,e⟩
    exact e
  · exact fun e => ⟨a,h.transitive ha hax,b,h.transitive (reals_mem h) hbx,⟨rfl,rfl⟩,e⟩

theorem choose_route (h : TransitiveZF M) (hc : InternalChoice M)
    (ha : A ∈ M) (hr : R ∈ M) (hg : g ∈ M)
    (hp : ∀ x ∈ A, ∃ X ∈ reals M, usable A R g x (real X)) :
    ∃ f, Endomap M f ∧ ∀ x ∈ A, f x ∈ family (reals M) ∧ usable A R g x (f x) := by
  obtain ⟨t,ht,he⟩ := tag_relation h ha hr hg
  have ds : Endomap M (successors (family (reals M)) t) := successors_definable h (reals_mem h) ht
  obtain ⟨B,hb,hm⟩ := (ds (first M 0)).image h ha
  have hn : ∀ b ∈ B, ∃ y, y ∈ b := by
    intro b hbm
    obtain ⟨x,hx,rfl⟩ := (hm b).mp hbm
    obtain ⟨X,hX,e⟩ := hp x hx
    exact ⟨_,mem_successors.mpr ⟨mem_family.mpr hX,(he x hx _ (mem_family.mpr hX)).mpr e⟩⟩
  obtain ⟨f,hf,hu,hh⟩ := hc B hb hn
  refine ⟨fun x => applyGraph f (successors (family (reals M)) t x),
    fun hx => (Term.param hf).app (ds hx) h (fun _ _ => hu),fun x hx => ?_⟩
  obtain ⟨y,hy,e⟩ := hh _ ((hm _).mpr ⟨x,hx,rfl⟩)
  obtain ⟨hy',e'⟩ := mem_successors.mp hy
  dsimp only at e ⊢
  rw [hu.apply_eq e]
  exact ⟨hy',(he _ hx _ hy').mp e'⟩

theorem route_path (h : TransitiveZF M) (hc : InternalChoice M)
    (ha : A ∈ M) (hr : R ∈ M) (hg : g ∈ M) (hu : Functional g)
    (hp : ∀ x ∈ A, ∃ X ∈ reals M, usable A R g x (real X)) {a : V} (hx : a ∈ A) :
    ∃ (s : ℕ → V) (r : ℕ → Set ℕ), omegaGraph (fun i => real (r i)) ∈ M ∧ s 0 = a ∧
      (∀ i, s i ∈ A) ∧ ∀ i, ZFSet.pair (s i) (s (i+1)) ∈ R ∧
        ZFSet.pair (ZFSet.pair (s i) (real (r i))) (s (i+1)) ∈ g := by
  obtain ⟨f,hf,he⟩ := choose_route h hc ha hr hg hp
  let F (x : V) := applyGraph g (ZFSet.pair x (f x))
  have hd : Endomap M F := fun ht =>
    (Term.param hg).app (ht.pair (hf ht) h) h (fun _ _ => hu)
  let s : ℕ → V := Nat.rec a (fun _ x => F x)
  have step (n) : s (n+1) = F (s n) := rfl
  have next (n) (hn : s n ∈ A) : s (n+1) ∈ A ∧ ZFSet.pair (s n) (s (n+1)) ∈ R ∧
      ZFSet.pair (ZFSet.pair (s n) (f (s n))) (s (n+1)) ∈ g := by
    obtain ⟨y,hy,hr',hg'⟩ := (he _ hn).2
    rw [step]
    dsimp only [F]
    rw [hu.apply_eq hg']
    exact ⟨hy,hr',hg'⟩
  have mem (n) : s n ∈ A := by
    induction n with
    | zero => exact hx
    | succ i ih => exact (next i ih).1
  choose r _ er using fun i => mem_family_iff.mp (he _ (mem i)).1
  refine ⟨s,r,?_,rfl,mem,fun n => by rw [er]; exact (next n (mem n)).2⟩
  have ht := orbit_term h hd (h.transitive ha hx) (fun n => h.transitive ha (mem n))
    rfl step ((first M 0).num h)
  obtain ⟨G,hG,eq⟩ := (hf ht).graph_mem h h.infinity
  convert hG using 1
  ext z
  rw [mem_omegaGraph,eq]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨nat i,nat_mem_omega _,by simp only [num_nat,er]⟩
  · rintro ⟨x,hxm,e⟩
    obtain ⟨i,rfl⟩ := mem_omega.mp hxm
    exact ⟨i,by simpa only [num_nat,er] using e⟩

end Idempotent_Ultrafilters.Universe
