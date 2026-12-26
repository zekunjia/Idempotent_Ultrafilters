module

public import Idempotent_Ultrafilters.MathiasPure

/-!
# Pure decision of truth about the Mathias real

The name for the real has one edge to the constant name of each
number in the stem. For an arbitrary formula the set of conditions
forcing it is a ground set. Pure decision for this set, together with
regularity of forcing, gives agreement among all generic extensions
through the chosen direct refinement.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mathias

open ForcingName

variable {M : Set V}

theorem path_name (h : TransitiveZF M) :
    ∃ w ∈ M, ∀ G : Set (Condition M), G.Nonempty →
      (site h).value G w = real (path G) := by
  let S := site h
  obtain ⟨B,hb,eb⟩ := (S.standard_term h (first M 0)).image h h.infinity
  let R (a b : V) := ∃ s ∈ family (reals M), ∃ t ∈ family (reals M),
    ZFSet.pair s t = a ∧ ∃ i ∈ s, S.standard i = b
  have defn : Definable M fun v : Env 2 => R (v 0) (v 1) := by
    unfold R
    apply Tower.bex h (Term.param (reals_mem h))
    apply Tower.bex h (Term.param (reals_mem h))
    have s := (first M 2).weaken
    have b := (first M 0).weaken.weaken.weaken
    apply ((s.pair (first M 3) h).eq (first M 1).weaken.weaken).and
    apply Tower.bex h s
    exact (S.standard_term h (first M 4)).eq b.weaken
  obtain ⟨w,hw,ew⟩ := relation_set h S.inside hb (R := R) defn
  refine ⟨w,hw,fun G hg => ZFSet.ext fun z => ?_⟩
  rw [Site.mem_value,mem_real_iff]
  constructor
  · rintro ⟨p,hp,y,hy,rfl⟩
    obtain ⟨_,_,_,_,⟨s,_,t,_,e,i,hi,ei⟩,ep⟩ := (ew _).mp hy
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp ep
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    obtain ⟨n,hn,rfl⟩ := mem_real_iff.mp hi
    rw [← ei,S.standard_value hg]
    exact ⟨n,⟨p,hp,hn⟩,rfl⟩
  · rintro ⟨i,⟨p,hp,hi⟩,rfl⟩
    refine ⟨p,hp,S.standard (nat i),?_,S.standard_value hg _⟩
    exact (ew _).mpr ⟨_,S.point p,_,(eb _).mpr ⟨_,nat_mem_omega i,rfl⟩,
      ⟨_,mem_family.mpr (Two.finite_real h p.fin),_,mem_family.mpr p.mem,rfl,
        _,mem_real.mpr hi,rfl⟩,rfl⟩

theorem decide_names (h : TransitiveZF M) (hc : DependentChoice M)
    {k : ℕ} (φ : Formula k) {a : Env k} (ha : ∀ i, a i ∈ M) (p : Condition M) :
    ∃ q ≤ p, q.s = p.s ∧ ∀ G H, (site h).GroundGeneric G → (site h).GroundGeneric H →
      q ∈ G → q ∈ H →
      (φ.sat ((site h).ext G) (fun i => (site h).value G (a i)) ↔
       φ.sat ((site h).ext H) (fun i => (site h).value H (a i))) := by
  let S := site h
  let A := φ.compile S.names (fun i => S.unpack (a i))
  have defn := S.evaluate_def h φ (a := fun _ : Env 1 => a) (first M 0)
    (fun i => Term.param (ha i))
  obtain ⟨D,hd,ed⟩ := defn.separate h S.inside
  have test (r : Condition M) : code r ∈ D ↔ A.forces r :=
    (ed _).trans ((and_iff_right (S.point r)).trans (S.evaluate_iff (S.atoms h) φ ha r))
  obtain ⟨q,le,eq,alt⟩ := pure h hc hd p
  have uniform (G : Set (Condition M)) (hg : S.GroundGeneric G) (hq : q ∈ G) :
      φ.sat (S.ext G) (fun i => S.value G (a i)) ↔ A.forces q := by
    rw [S.truth h hg φ ha]
    refine ⟨?_,fun hf => ⟨q,hq,(S.evaluate_iff (S.atoms h) φ ha q).mpr hf⟩⟩
    rintro ⟨r,hr,hr'⟩
    rcases alt with avoid | dense
    · obtain ⟨u,_,uq,ur⟩ := hg.1.common hq hr
      exact (avoid u uq ((test u).mpr
        (A.stronger ur ((S.evaluate_iff (S.atoms h) φ ha r).mp hr')))).elim
    · apply A.regular q
      intro t ht
      obtain ⟨u,hu,v,hv,uv⟩ := dense t ht
      exact ⟨u,hu,A.stronger uv ((test v).mp hv)⟩
  exact ⟨q,le,eq,fun G H hg hh hq hq' => (uniform G hg hq).trans (uniform H hh hq').symm⟩

theorem decide (h : TransitiveZF M) (hc : DependentChoice M) {K x : V}
    (hk : K ∈ M) (hx : x ∈ M) (φ : Formula 3) (p : Condition M) :
    ∃ q ≤ p, q.s = p.s ∧ ∀ G H, (site h).GroundGeneric G → (site h).GroundGeneric H →
      q ∈ G → q ∈ H →
      (φ.sat ((site h).ext G) (Fin.cons (real (path G)) (args K x)) ↔
       φ.sat ((site h).ext H) (Fin.cons (real (path H)) (args K x))) := by
  let S := site h
  obtain ⟨w,hw,ew⟩ := path_name h
  let a : Env 3 := Fin.cons w (fun i : Fin 2 => S.standard (args K x i))
  have ha : ∀ i, a i ∈ M := Definable.cons_mem hw
    (fun i => S.standard_mem h (Definable.cons_mem (v := fun _ : Fin 1 => K) hx (fun _ => hk) i))
  have eq (G : Set (Condition M)) (hg : S.GroundGeneric G) :
      (fun i => S.value G (a i)) = Fin.cons (real (path G)) (args K x) := by
    funext i
    cases i using Fin.cases with
    | zero => exact ew G hg.1.inhabited
    | succ i => simp only [a,Fin.cons_succ,S.standard_value hg.1.inhabited]
  obtain ⟨q,le,es,test⟩ := decide_names h hc φ ha p
  refine ⟨q,le,es,fun G H hg hh hq hq' => ?_⟩
  rw [← eq G hg,← eq H hh]
  exact test G H hg hh hq hq'

end Idempotent_Ultrafilters.Universe.Mathias
