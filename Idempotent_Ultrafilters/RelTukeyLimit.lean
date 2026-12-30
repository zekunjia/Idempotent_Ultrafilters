module

public import Idempotent_Ultrafilters.RelTukeyGenerated

/-!
# Closure under internal selective limits

At a limit the component maps are chosen by dependent choice. On input
`X` use component `i` only for indices in `X`, and give it the part of
`X` above `i`. Selective diagonalization supplies all the cofinality
requirements at once.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {p q r : Mixed.Family}

theorem TukeyBelow.refl (h : TransitiveZF M) (inside : p ⊆ reals M) : TukeyBelow M p p :=
  .of_rule h inside id ((first M 0).toReal h) (fun _ hx => hx)
    (fun _ _ _ _ s => s) (fun A ha => ⟨A,ha,Subset.rfl⟩)

theorem TukeyBelow.trans (a : TukeyBelow M r q) (b : TukeyBelow M q p)
    (h : TransitiveZF M) (inside : p ⊆ reals M) : TukeyBelow M r p := by
  obtain ⟨g,mg,u,mono,cof⟩ := a
  obtain ⟨f,mf,v,mono',cof'⟩ := b
  apply TukeyBelow.of_rule h inside (fun X => Tukey.value g (Tukey.value f X))
  · exact Tukey.value_term h (Term.param mg)
      (Tukey.value_term h (Term.param mf) ((first M 0).toReal h))
  · exact fun _ hx => u _ (v _ hx)
  · exact fun _ hx _ hy s => mono _ (v _ hx) _ (v _ hy) (mono' _ hx _ hy s)
  · intro A ha
    obtain ⟨Y,hy,ya⟩ := cof A ha
    obtain ⟨X,hx,xy⟩ := cof' Y hy
    exact ⟨X,hx,(mono _ (v _ hx) _ hy xy).trans ya⟩

namespace Tukey

variable {g : ℕ → V} {f : ℕ → Mixed.Family}

def combine (g : ℕ → V) (X : Set ℕ) : Set ℕ :=
  {m | ∃ i ∈ X, m ∈ value (g i) (X ∩ Ioi i)}

theorem combine_term (h : TransitiveZF M) (mg : omegaGraph g ∈ M)
    {k : ℕ} {x : Env k → Set ℕ} (hx : RealTerm M x) :
    RealTerm M fun v => combine g (x v) := by
  apply realAbstraction h (fun v m => ∃ i ∈ x v, m ∈ value (g i) (x v ∩ Ioi i))
  apply exNat h
  have i := (first M (k+1)).num h
  have t : RealTerm M (fun v : Env (k+2) => Ioi (num (v 0))) :=
    tailTerm h (Number.succ i h)
  exact (FilterTest.digit i hx.weaken.weaken).and ((Diagonal.term h mg i).relation
    (interReal h hx.weaken.weaken t) ((first M k).num h).lift h)

theorem diagonal_preimages (h : TransitiveZF M) (hc : DependentChoice M)
    (hp : SelectiveOn M p) (wp : family p ∈ M) (mf : Seq M f) (mg : omegaGraph g ∈ M)
    (maps : ∀ i, Map (g i) (f i) p) {A : Set ℕ} (ma : A ∈ reals M) :
    ∃ H ∈ p, ∀ i ∈ H, A ∈ f i → value (g i) (H ∩ Ioi i) ⊆ A := by
  let P (i : ℕ) (X : Set ℕ) := X ∈ p ∧ (A ∈ f i → value (g i) X ⊆ A)
  have total (i : ℕ) : ∃ X ∈ reals M, P i X := by
    by_cases a : A ∈ f i
    · obtain ⟨X,hx,s⟩ := (maps i).2.2 _ a
      exact ⟨_,hp.1.subset hx,hx,fun _ => s⟩
    · exact ⟨_,hp.1.subset hp.1.univ,hp.1.univ,fun m => (a m).elim⟩
  have hd : Definable M fun v : Env 2 => P (num (v 0)) (asReal (v 1)) := by
    have x := (Term.var M (1 : Fin 2)).toReal h
    have a : RealTerm M (fun _ : Env 2 => A) := Term.param ma
    have i := (first M 1).num h
    exact ((x.mem (Term.param wp)).congr fun _ _ => mem_family).and
      (((a.mem (mf.term h i)).congr fun _ _ => mem_family).imp
        (subsetReal h (value_term h (Diagonal.term h mg i) x) a))
  obtain ⟨s,ms,w⟩ := choose_rows h hc hd total
  obtain ⟨H,hh,diag⟩ := Pure.diagonal h hp ms (fun i => (w i).1)
  refine ⟨H,hh,fun i hi a => ?_⟩
  have sub : H ∩ Ioi i ⊆ s i := fun j hj => diag i hi j hj.1 hj.2
  exact ((maps i).2.1 _ (hp.1.inter hh (Pure.tail h hp.1 i)) _ (w i).1 sub).trans ((w i).2 a)

end Tukey

theorem TukeyBelow.limit (h : TransitiveZF M) (hc : DependentChoice M)
    (hp : SelectiveOn M p) (wp : family p ∈ M) (hq : IsUF M q)
    {f : ℕ → Mixed.Family} (mf : Seq M f) (e : Limits M p q f)
    (uf : ∀ i, IsUF M (f i)) (ih : ∀ i, TukeyBelow M (f i) p) : TukeyBelow M q p := by
  have d : Definable M fun v : Env 2 => Tukey.Map (v 1) (f (num (v 0))) p :=
    Tukey.map_def h (Term.var M 1) (mf.term h ((first M 1).num h)) (Term.param wp)
  obtain ⟨g,mg,maps⟩ := choose_sequence h hc (P := fun i x => Tukey.Map x (f i) p) d ih
  have tail (X : Set ℕ) (hx : X ∈ p) (i : ℕ) := hp.1.inter hx (Pure.tail h hp.1 i)
  apply TukeyBelow.of_rule h hp.1.subset (Tukey.combine g)
    (Tukey.combine_term h mg ((first M 0).toReal h))
  · intro X hx
    have a : RealTerm M (fun _ : Env 0 => X) := Term.param (hp.1.subset hx)
    have m : Tukey.combine g X ∈ reals M :=
      (Tukey.combine_term h mg a).closed Fin.elim0 (fun i => Fin.elim0 i)
    refine (e _ m).mpr (hp.1.upward hx (mf.test_mem h m) fun i hi => ?_)
    exact (uf i).upward ((maps i).1 _ (tail _ hx i)) m (fun _ hm => ⟨i,hi,hm⟩)
  · rintro X hx Y hy xy m ⟨i,hi,hm⟩
    exact ⟨i,xy hi,(maps i).2.1 _ (tail X hx i) _ (tail Y hy i)
      (fun _ hu => ⟨xy hu.1,hu.2⟩) hm⟩
  · intro A ha
    have ma := hq.subset ha
    obtain ⟨H,hh,b⟩ := Tukey.diagonal_preimages h hc hp wp mf mg maps ma
    have big := hp.1.inter hh ((e A ma).mp ha)
    refine ⟨_,big,?_⟩
    rintro m ⟨i,hi,hm⟩
    exact b i hi.1 hi.2 ((maps i).2.1 _ (tail _ big i) _ (tail _ hh i)
      (fun _ hx => ⟨hx.1.1,hx.2⟩) hm)

theorem Generated.tukeyBelow (g : Generated M p q) (h : TransitiveZF M)
    (hc : DependentChoice M) (hp : SelectiveOn M p) (wp : family p ∈ M) :
    TukeyBelow M q p := by
  induction g with
  | principal n =>
    exact TukeyBelow.of_rule h hp.1.subset (fun _ => {n})
      (Term.param (Two.finite_real h (finite_singleton n))) (fun _ _ => point_self h n)
      (fun _ _ _ _ _ => Subset.rfl) (fun _ a => ⟨_,hp.1.univ,singleton_subset_iff.mpr a.2⟩)
  | limit hr hf e hg ih =>
    exact TukeyBelow.limit h hc hp wp hr hf e (fun i => (hg i).uf h) ih

theorem tukeyBelow_iff (h : TransitiveZF M) (hc : InternalChoice M)
    (hp : SelectiveOn M p) (wp : family p ∈ M) (hq : IsUF M q) :
    TukeyBelow M q p ↔ Generated M p q :=
  ⟨fun t => t.generated h hc hp wp hq,
    fun g => g.tukeyBelow h (hc.dependentChoice h) hp wp⟩

end Idempotent_Ultrafilters.Universe.Rel
