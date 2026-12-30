module

public import Idempotent_Ultrafilters.FefermanMobile
public import Idempotent_Ultrafilters.FefermanLabelTagged

/-!
# Replaying finite-support choices inside the model

Each feasible edge carries a real tag. At stage n we can select the
least feasible tag in the next band, even though no well-order of all
reals is available. The new state is determined by this tag. Iteration
of the resulting internal map on (state, clock) gives the path.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman

open ForcingName Collapse

variable {M : Set V} {G : Set (P rows)} {h : TransitiveZF M}
    {A D g a c : V} {E : Agreement} {R : Labels}

theorem label_path (hg : (cohen h).GroundGeneric G) (ma : A ∈ model h G)
    (md : D ∈ model h G) (mg : g ∈ model h G) (funG : Functional g)
    (ca : Constant h G c A) (cd : Constant h G c D) (cg : Constant h G c g)
    (avail : ∀ x ∈ A, ∃ Z ∈ reals (model h G), usable A D g x (real Z))
    (ha : a ∈ A) (start : Constant h G c a)
    (mono : ∀ n J, E (n+1) J → E n J) (fixed : StableLabels h G c R E)
    (o : OrderedLabels (model h G) R) (fresh : Fresh h G c R E) :
    HasPath (model h G) A D a := by
  let N := model h G
  let U (n : ℕ) := family (R n)
  have z := zf h hg
  obtain ⟨B,mb,L,ml,well,bound⟩ := o.order
  obtain ⟨f,mf,funf,pick⟩ := well.picks z mb ml
  obtain ⟨t,mt,tag⟩ := tag_relation z ma md mg
  let options (x : V) (n : ℕ) := successors (family (reals N)) t x ∩ U (n+1)
  let choose (x : V) (n : ℕ) := applyGraph f (options x n)
  let next (x : V) (n : ℕ) := applyGraph g (ZFSet.pair x (choose x n))
  let s : ℕ → V := Nat.rec a fun n x => next x n
  have step (n) : s (n+1) = next (s n) n := rfl
  have seq : omegaGraph U ∈ N := o.internal
  have move (n) (hx : s n ∈ A) (w : State h G c E n (s n)) :
      s (n+1) ∈ A ∧ State h G c E (n+1) (s (n+1)) ∧ ZFSet.pair (s n) (s (n+1)) ∈ D := by
    obtain ⟨Z,mz,e⟩ := avail _ hx
    obtain ⟨Y,my,u⟩ := w.next hg fresh ca cd cg ma mz e
    have sy := mem_family.mpr (o.reals _ my)
    have ms := successors_mem z (reals_mem z) mt (z.transitive ma hx)
    have mu := pair_value_mem z seq (pair_mem_omegaGraph.mpr (rfl : U (n+1) = _))
    have sel : choose (s n) n ∈ options (s n) n :=
      pick _ (internal_inter z ms mu) (fun _ great => bound _ (ZFSet.mem_inter.mp great).2)
        ⟨real Y,ZFSet.mem_inter.mpr ⟨mem_successors.mpr ⟨sy,(tag _ hx _ sy).mpr u⟩,
          mem_family.mpr my⟩⟩
    obtain ⟨inT,inU⟩ := ZFSet.mem_inter.mp sel
    obtain ⟨q,mq,eq⟩ := mem_family_iff.mp inU
    obtain ⟨hq,ht⟩ := mem_successors.mp inT
    obtain ⟨y,ay,dy,gy⟩ := (tag _ hx _ hq).mp ht
    have ny : s (n+1) = y := funG.apply_eq gy
    rw [ny]
    rw [← eq] at gy
    exact ⟨ay,w.step hg mono fixed cg funG mq (z.transitive ma ay) gy,dy⟩
  have mem (n) : s n ∈ A ∧ State h G c E n (s n) := by
    induction n with
    | zero => exact ⟨ha,start.state hg⟩
    | succ i ih =>
      have m := move i ih.1 ih.2
      exact ⟨m.1,m.2.1⟩
  refine ⟨s,?_,rfl,fun n => (mem n).1,fun n => (move n (mem n).1 (mem n).2).2.2⟩
  let F (p : V) := ZFSet.pair (next (leftPart p) (num (rightPart p))) (nat (num (rightPart p)+1))
  have d : Endomap N F := by
    intro k x hx
    have i := Number.succ ((hx.rightPart z).num z) z
    have opt := (successors_definable z (reals_mem z) mt (hx.leftPart z)).intersection
      (Diagonal.term z seq i) z
    have sel := (Term.param mf).app opt z (fun _ _ => funf)
    exact ((Term.param mg).app ((hx.leftPart z).pair sel z) z (fun _ _ => funG)).pair i z
  have pairs := orbit_mem z (s := fun i => ZFSet.pair (s i) (nat i)) d
    (ordered_mem z (z.transitive ma ha) (nat_mem_model z 0)) rfl
    (fun i => by simp only [F,leftPart_pair,rightPart_pair,num_nat,step])
  exact (Site.Path.projections z pairs).1

theorem dc_of_bands (hg : (cohen h).GroundGeneric G) (d : Bands h G) :
    DependentChoice (model h G) := by
  intro A ma D md ser x hx
  obtain ⟨g,mg,funG,avail⟩ := tagged hg A ma D md ser
  have v := View.start hg
  obtain ⟨a,ha,ca⟩ := supported_name hg v ma
  obtain ⟨b,hb,cd⟩ := supported_name hg v md
  obtain ⟨r,hr,cg⟩ := supported_name hg v mg
  obtain ⟨t,ht,cx⟩ := supported_name hg v ((zf h hg).transitive ma hx)
  let c := (a ∪ b) ∪ (r ∪ t)
  obtain ⟨R,E,mono,fixed,o,fresh⟩ := d c ((ha.join hb).join (hr.join ht))
  exact label_path hg ma md mg funG
    (Constant.mono (a := a) ca (fun _ e => left_le _ _ (left_le _ _ e)))
    (Constant.mono (a := b) cd (fun _ e => left_le _ _ (right_le _ _ e)))
    (Constant.mono (a := r) cg (fun _ e => right_le _ _ (left_le _ _ e)))
    avail hx (Constant.mono (a := t) cx (fun _ e => right_le _ _ (right_le _ _ e)))
    mono fixed o fresh

end Idempotent_Ultrafilters.Universe.Feferman
