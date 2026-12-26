module

public import Idempotent_Ultrafilters.FragmentFilters
public import Idempotent_Ultrafilters.UniverseChoice
public import Idempotent_Ultrafilters.UniverseDiagonal
public import Idempotent_Ultrafilters.UniverseSmall

/-! # Uniform tests for choice and pointed dependent choice -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Fragment

open ForcingName Filter

variable {n : ℕ} {f b : Env n → V}

theorem functional (t : Expr f) : Test fun _ v => Functional (f v) := by
  have d : Test fun M v => ∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ M,
      ZFSet.pair x y ∈ f v → ZFSet.pair x z ∈ f v → y = z := by
    apply allValue
    apply allValue
    apply allValue
    have x := (top n).weaken.weaken
    have y := (top (n+1)).weaken
    have z := top (n+2)
    have g := t.weaken.weaken.weaken
    exact (g.relation x y).imp ((g.relation x z).imp (y.eq z))
  apply d.congr'
  filter_upwards [down,t.closed] with M u h v hv
  have components {x y : V} (e : ZFSet.pair x y ∈ f v) : x ∈ M ∧ y ∈ M := by
    have m : ({x,y} : V) ∈ M := u (u (h v hv) e) (ZFSet.mem_pair.mpr (Or.inr rfl))
    exact ⟨u m (ZFSet.mem_pair.mpr (Or.inl rfl)),u m (ZFSet.mem_pair.mpr (Or.inr rfl))⟩
  constructor
  · intro g x y z hy hz
    obtain ⟨mx,my⟩ := components hy
    exact g x mx y my z (components hz).2 hy hz
  · exact fun g _ _ _ _ _ _ hy hz => g hy hz

theorem small (a : Expr b) : Test fun M v => SmallSet M (b v) := by
  unfold SmallSet
  apply exValue
  have g := top n
  apply (functional g).and
  apply ball a.weaken
  apply exNat
  exact g.weaken.weaken.relation (top (n+2)).num (top (n+1)).weaken

private theorem inhabited (t : Expr b) : Test fun _ v => ∃ y, y ∈ b v :=
  (bex t (fun _ _ y => y = y) ((top n).eq (top n))).congr fun _ _ _ => by simp

theorem internalChoice : Test fun M (_ : Env 0) => InternalChoice M := by
  unfold InternalChoice
  apply allValue
  have B := top 0
  apply Test.imp
  · apply ball B
    exact inhabited (top 1)
  · apply exValue
    have g := top 1
    apply (functional g).and
    apply ball B.weaken
    have b := top 2
    apply bex b
    exact g.weaken.weaken.relation b.weaken (top 3)

theorem choice_sentence :
    ∃ φ : Formula 0, ∀ M, TransitiveZF M → (InternalChoice M ↔ φ.sat M Fin.elim0) :=
  internalChoice.sentence

/-- No extra entries are permitted, including non-pairs or entries whose
arguments are not natural numbers. Thus the witness itself codes the path. -/
def PathGraph (A R a g : V) :=
  Functional g ∧ ZFSet.pair (nat 0) a ∈ g ∧
    (∀ z ∈ g, ∃ i : ℕ, ∃ x ∈ A, ZFSet.pair (nat i) x = z) ∧
    ∀ i : ℕ, ∃ x ∈ A, ∃ y ∈ A,
      ZFSet.pair (nat i) x ∈ g ∧ ZFSet.pair (nat (i+1)) y ∈ g ∧ ZFSet.pair x y ∈ R

theorem hasPath_iff {M : Set V} {A R a : V} :
    HasPath M A R a ↔ ∃ g ∈ M, PathGraph A R a g := by
  constructor
  · rintro ⟨s,hs,ha,hm,he⟩
    refine ⟨_,hs,Diagonal.functional s,pair_mem_omegaGraph.mpr ha,?_,?_⟩
    · intro z hz
      obtain ⟨i,rfl⟩ := mem_omegaGraph.mp hz
      exact ⟨i,_,hm i,rfl⟩
    · exact fun i => ⟨_,hm i,_,hm (i+1),pair_mem_omegaGraph.mpr rfl,
        pair_mem_omegaGraph.mpr rfl,he i⟩
  · rintro ⟨g,hg,fn,start,shape,next⟩
    let s (i : ℕ) := applyGraph g (nat i)
    have at_i (i : ℕ) : ZFSet.pair (nat i) (s i) ∈ g ∧
        s i ∈ A ∧ ZFSet.pair (s i) (s (i+1)) ∈ R := by
      obtain ⟨x,hx,y,_,u,v,e⟩ := next i
      unfold s
      rw [fn.apply_eq u,fn.apply_eq v]
      exact ⟨u,hx,e⟩
    have eq : g = omegaGraph s := by
      apply ZFSet.ext
      intro z
      constructor
      · intro hz
        obtain ⟨i,x,_,rfl⟩ := shape z hz
        exact pair_mem_omegaGraph.mpr (fn.apply_eq hz)
      · intro hz
        obtain ⟨i,rfl⟩ := mem_omegaGraph.mp hz
        exact (at_i i).1
    exact ⟨s,eq ▸ hg,fn.apply_eq start,fun i => (at_i i).2.1,fun i => (at_i i).2.2⟩

variable {A R a : Env n → V}

theorem pathGraph (u : Expr A) (r : Expr R) (p : Expr a) (g : Expr f) :
    Test fun _ v => PathGraph (A v) (R v) (a v) (f v) := by
  unfold PathGraph
  apply (functional g).and
  apply (g.relation (.nat 0) p).and
  apply Test.and
  · apply ball g
    apply exNat
    apply bex u.weaken.weaken
    exact ((top (n+1)).num.weaken.pair (top (n+2))).eq (top n).weaken.weaken
  · apply allNat
    apply bex u.weaken
    apply bex u.weaken.weaken
    have i := (top n).num.weaken.weaken
    have x := (top (n+1)).weaken
    have y := top (n+2)
    have t := g.weaken.weaken.weaken
    exact (t.relation i x).and ((t.relation i.succ y).and
      (r.weaken.weaken.weaken.relation x y))

theorem hasPath (u : Expr A) (r : Expr R) (p : Expr a) :
    Test fun M v => HasPath M (A v) (R v) (a v) :=
  (exValue (fun _ v g => PathGraph (A v) (R v) (a v) g)
    (pathGraph u.weaken r.weaken p.weaken (top n))).congr fun _ _ _ => hasPath_iff.symm

theorem dependentChoice : Test fun M (_ : Env 0) => DependentChoice M := by
  unfold DependentChoice
  apply allValue
  apply allValue
  have A := (top 0).weaken
  have R := top 1
  apply Test.imp
  · unfold Serial
    apply ball A
    apply bex A.weaken
    exact R.weaken.weaken.relation (top 2).weaken (top 3)
  · apply ball A
    exact hasPath A.weaken R.weaken (top 2)

theorem dc_sentence :
    ∃ φ : Formula 0, ∀ M, TransitiveZF M → (DependentChoice M ↔ φ.sat M Fin.elim0) :=
  dependentChoice.sentence

end Idempotent_Ultrafilters.Universe.Fragment
