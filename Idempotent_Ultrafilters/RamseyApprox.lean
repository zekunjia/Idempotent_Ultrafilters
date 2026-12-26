module

public import Idempotent_Ultrafilters.RamseyDomain

/-!
# Removing the exceptional inputs of a local partial uniformization

A graph need only work on some input in each subcone. Its set of
successful inputs is internal by separation. Ramsey homogeneity then
forces success everywhere on a single subcone. We also allow an
internally enumerated menu of graphs: choose the first successful
candidate at each input, before thinning.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V} {A : Set ℕ} {R : V} {N : Mixed.Family}

/-- An exception family misses at least one internal input in every
internal subcone below the indicated reservoir. -/
def NoCone (M : Set V) (A : Set ℕ) (N : Mixed.Family) :=
  ∀ B ∈ reals M, B ⊆ A → B.Infinite →
    ∃ D ∈ reals M, D ⊆ B ∧ D.Infinite ∧ D ∉ N

theorem NoCone.remove (hn : NoCone M A N) (hr : RamseyDomain M) (ht : family N ∈ M)
    (ha : A ∈ reals M) (hi : A.Infinite) :
    ∃ B ∈ reals M, B ⊆ A ∧ B.Infinite ∧ ∀ D ∈ reals M, D ⊆ B → D.Infinite → D ∉ N := by
  obtain ⟨B,hb,hs,hbi,he⟩ := hr _ ht _ ha hi
  obtain ⟨D,hd,hdb,hdi,hout⟩ := hn B hb hs hbi
  exact ⟨B,hb,hs,hbi,fun E hE e i hmem => hout
    ((he D hd hdb hdi).mpr ((he E hE e i).mp hmem))⟩

def Hits (M : Set V) (R g : V) (D : Set ℕ) :=
  ∃ E ∈ reals M, ZFSet.pair (real D) (real E) ∈ g ∧ ZFSet.pair (real D) (real E) ∈ R

def TotalBelow (M : Set V) (A : Set ℕ) (R : V) :=
  ∀ D ∈ reals M, D ⊆ A → D.Infinite → ∃ E ∈ reals M, ZFSet.pair (real D) (real E) ∈ R

/-- A partial graph on a subcone, with all exceptions in one internal
family containing no subcone. -/
def ApproxUniformDomain (M : Set V) :=
  ∀ A ∈ reals M, A.Infinite → ∀ R ∈ M, TotalBelow M A R →
    ∃ Y ∈ reals M, Y ⊆ A ∧ Y.Infinite ∧ ∃ g ∈ M, Functional g ∧
      ∃ N : Mixed.Family, family N ∈ M ∧ NoCone M Y N ∧
        ∀ D ∈ reals M, D ⊆ Y → D.Infinite → D ∉ N → Hits M R g D

theorem ApproxUniformDomain.uniform (hu : ApproxUniformDomain M) (hr : RamseyDomain M) :
    UniformDomain M := by
  intro A ha hi R hR ht
  obtain ⟨Y,hy,ys,yi,g,hg,hf,N,hn,hno,ok⟩ := hu A ha hi R hR ht
  obtain ⟨B,hb,bs,bi,he⟩ := hno.remove hr hn hy yi
  exact ⟨B,hb,bs.trans ys,bi,g,hg,hf,fun D hd ds di =>
    ok D hd (ds.trans bs) di (he D hd ds di)⟩

/-- Only density of successful inputs is requested. Neither the graph
domain nor the exception family needs to be supplied separately. -/
def DenseGraphDomain (M : Set V) :=
  ∀ A ∈ reals M, A.Infinite → ∀ R ∈ M, TotalBelow M A R →
    ∃ Y ∈ reals M, Y ⊆ A ∧ Y.Infinite ∧ ∃ g ∈ M, Functional g ∧
      ∀ B ∈ reals M, B ⊆ Y → B.Infinite →
        ∃ D ∈ reals M, D ⊆ B ∧ D.Infinite ∧ Hits M R g D

theorem hits_def (h : TransitiveZF M) (hR : R ∈ M) {k : ℕ}
    {a : Env k → Set ℕ} {f : Env k → V} (ha : RealTerm M a) (hf : Term M f) :
    Definable M (fun v => Hits M R (f v) (a v)) := by
  unfold Hits
  apply exReal h
  have y := (first M k).toReal h
  exact (hf.weaken.relation ha.weaken y h).and ((Term.param hR).relation ha.weaken y h)

theorem DenseGraphDomain.approx (hu : DenseGraphDomain M) (h : TransitiveZF M) :
    ApproxUniformDomain M := by
  intro A ha hi R hR ht
  obtain ⟨Y,hy,ys,yi,g,hg,hf,hd⟩ := hu A ha hi R hR ht
  let N := {D ∈ reals M | ¬ Hits M R g D}
  have hn : family N ∈ M := byRule h (fun D => ¬ Hits M R g D)
    (hits_def h hR ((first M 0).toReal h) (Term.param hg)).neg
  refine ⟨Y,hy,ys,yi,g,hg,hf,N,hn,?_,?_⟩
  · intro B hb bs bi
    obtain ⟨D,hm,ds,di,he⟩ := hd B hb bs bi
    exact ⟨D,hm,ds,di,fun e => e.2 he⟩
  · exact fun _ hm _ _ e => by_contra fun bad => e ⟨hm,bad⟩

theorem DenseGraphDomain.uniform (hu : DenseGraphDomain M)
    (h : TransitiveZF M) (hr : RamseyDomain M) : UniformDomain M :=
  (hu.approx h).uniform hr

namespace Menu

variable {f : ℕ → V} {D E : Set ℕ}

def Chosen (M : Set V) (R : V) (f : ℕ → V) (D E : Set ℕ) :=
  ∃ n, ZFSet.pair (real D) (real E) ∈ f n ∧ ZFSet.pair (real D) (real E) ∈ R ∧
    ∀ j < n, ¬ Hits M R (f j) D

theorem chosen_def (h : TransitiveZF M) (hR : R ∈ M) (hf : omegaGraph f ∈ M)
    {k : ℕ} {a b : Env k → Set ℕ} (ha : RealTerm M a) (hb : RealTerm M b) :
    Definable M (fun v => Chosen M R f (a v) (b v)) := by
  unfold Chosen
  apply exNat h
  have n := (first M k).num h
  refine ((Diagonal.term h hf n).relation ha.weaken hb.weaken h).and
    (((Term.param hR).relation ha.weaken hb.weaken h).and ?_)
  apply allNat h
  have j := (first M (k+1)).num h
  exact ((j.mem n.lift).congr fun _ _ => nat_mem).imp
    (hits_def h hR ha.weaken.weaken (Diagonal.term h hf j)).neg

theorem unique (hfun : ∀ n, Functional (f n)) {T : Set ℕ}
    (he : E ∈ reals M) (ht : T ∈ reals M)
    (ha : Chosen M R f D E) (hb : Chosen M R f D T) : real E = real T := by
  obtain ⟨n,hg,hr,hn⟩ := ha
  obtain ⟨m,hg',hr',hm⟩ := hb
  rcases lt_trichotomy n m with e|rfl|e
  · exact (hm n e ⟨_,he,hg,hr⟩).elim
  · exact hfun _ hg hg'
  · exact (hn m e ⟨_,ht,hg',hr'⟩).elim

theorem assemble (h : TransitiveZF M) (hR : R ∈ M) (hf : omegaGraph f ∈ M)
    (hfun : ∀ n, Functional (f n)) :
    ∃ g ∈ M, Functional g ∧ ∀ D ∈ reals M, (∃ n, Hits M R (f n) D) → Hits M R g D := by
  classical
  obtain ⟨g,hg,eg⟩ := relation_set h (reals_mem h) (reals_mem h)
    (R := fun x y => Chosen M R f (asReal x) (asReal y))
    (chosen_def h hR hf ((first M 1).toReal h) ((first M 0).toReal h).weaken)
  have eq (x y : V) : ZFSet.pair x y ∈ g ↔
      ∃ D ∈ reals M, ∃ E ∈ reals M, Chosen M R f D E ∧ real D = x ∧ real E = y := by
    rw [eg]
    constructor
    · rintro ⟨b,hb,c,hc,hp,e⟩
      obtain ⟨D,hd,rfl⟩ := mem_family_iff.mp hb
      obtain ⟨E,he,rfl⟩ := mem_family_iff.mp hc
      exact ⟨D,hd,E,he,by rwa [asReal_real,asReal_real] at hp,ZFSet.pair_inj.mp e⟩
    · rintro ⟨D,hd,E,he,hp,rfl,rfl⟩
      exact ⟨_,mem_family.mpr hd,_,mem_family.mpr he,by rwa [asReal_real,asReal_real],rfl⟩
  refine ⟨g,hg,?_,?_⟩
  · intro x y z hy hz
    obtain ⟨D,_,E,he,ha,rfl,rfl⟩ := (eq _ _).mp hy
    obtain ⟨D',_,T,ht,hb,e,rfl⟩ := (eq _ _).mp hz
    rw [real_inj e] at hb
    exact unique hfun he ht ha hb
  · intro D hd hs
    obtain ⟨E,he,hg',hr⟩ := Nat.find_spec hs
    have chosen : Chosen M R f D E := ⟨_,hg',hr,fun j hj => Nat.find_min hs hj⟩
    exact ⟨E,he,(eq _ _).mpr ⟨D,hd,E,he,chosen,rfl,rfl⟩,hr⟩

end Menu

/-- Different inputs may require different candidate graphs. The menu
must be internal, and successful inputs need only meet every subcone. -/
def MenuDomain (M : Set V) :=
  ∀ A ∈ reals M, A.Infinite → ∀ R ∈ M, TotalBelow M A R →
    ∃ Y ∈ reals M, Y ⊆ A ∧ Y.Infinite ∧ ∃ f : ℕ → V, omegaGraph f ∈ M ∧
      (∀ n, Functional (f n)) ∧ ∀ B ∈ reals M, B ⊆ Y → B.Infinite →
        ∃ D ∈ reals M, D ⊆ B ∧ D.Infinite ∧ ∃ n, Hits M R (f n) D

theorem MenuDomain.dense (hu : MenuDomain M) (h : TransitiveZF M) : DenseGraphDomain M := by
  intro A ha hi R hR ht
  obtain ⟨Y,hy,ys,yi,f,hf,hfun,hd⟩ := hu A ha hi R hR ht
  obtain ⟨g,hg,fg,eg⟩ := Menu.assemble h hR hf hfun
  refine ⟨Y,hy,ys,yi,g,hg,fg,?_⟩
  intro B hb bs bi
  obtain ⟨D,hm,ds,di,he⟩ := hd B hb bs bi
  exact ⟨D,hm,ds,di,eg D hm he⟩

theorem MenuDomain.uniform (hu : MenuDomain M)
    (h : TransitiveZF M) (hr : RamseyDomain M) : UniformDomain M :=
  (hu.dense h).uniform h hr

end Idempotent_Ultrafilters.Universe
