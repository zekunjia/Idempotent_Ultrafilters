module

public import Idempotent_Ultrafilters.FefermanAvoid

/-!
# Exact real domain of the finite-stage real model

To test a supported real it suffices to project its positive decisions
to the support. An arbitrary finite pattern on the remaining rows is
realized by changing finitely many bits of the given presentation.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman

open ForcingName Collapse
open Collapse.Block (entry)

variable {M : Set V} {G H : Set (P rows)} {a x : V} {h : TransitiveZF M}

theorem adjust (hg : (cohen h).GroundGeneric G) (sa : a ⊆ rows) (p : P rows) {q : P rows}
    (hq : q ∈ G) (ag : ∀ z ∈ (Collapse.decode rows p).val, Row a z → z ∈ (Collapse.decode rows q).val) :
    ∃ H, View h G H ∧ trace a H = trace a G ∧ p ∈ H := by
  let P' := Collapse.decode rows p
  have aux (Z : Set V) (f : Z.Finite) (sub : Z ⊆ {z | z ∈ P'.val}) :
      ∃ H, View h G H ∧ trace a H = trace a G ∧ ∃ r ∈ H,
        ∀ z ∈ Z, z ∈ (Collapse.decode rows r).val := by
    induction Z, f using Set.Finite.induction_on with
    | empty => exact ⟨G,View.start hg,rfl,q,hq,by simp⟩
    | @insert z Z notin _ ih =>
      obtain ⟨H,v,e,r,hr,has⟩ := ih (fun _ m => sub (.inr m))
      have mz : z ∈ P'.val := sub (.inl rfl)
      obtain ⟨i,j,b,rfl⟩ := (row_iff z).mp (P'.row z mz)
      have hi : alphabet i ∈ rows := ZFSet.mem_range.mpr ⟨i,rfl⟩
      let y := if b then (ZFSet.omega : V) else nat i
      have my : y ∈ alphabet i := by cases b <;> simp [y,alphabet]
      obtain ⟨s,hs,u,hu,mem⟩ := Coin.total h (rows_mem h) hi my v.generic j
      obtain ⟨t,ht,tr,ts⟩ := v.generic.1.common hr hs
      by_cases eq : u = y
      · subst u
        refine ⟨H,v,e,t,ht,?_⟩
        rintro w (rfl|m)
        · exact ts mem
        · exact tr (has w m)
      have out : alphabet i ∉ a := by
        intro mi
        let d := (Collapse.decode rows q).restrict a
        let w := (Collapse.decode a).symm d
        have dw : Collapse.decode a w = d := Equiv.apply_symm_apply _ _
        have gw : w ∈ trace a G := (mem_trace sa hg.1 _).mpr
          ⟨q,hq,by rw [dw]; exact fun _ m => (ZFSet.mem_sep.mp m).1⟩
        obtain ⟨f,hf,ew⟩ := (show w ∈ trace a H by rwa [e])
        have row : Row a (bit i j b) := ⟨_,mi,_,nat_mem_omega j,_,my,rfl⟩
        have m : bit i j b ∈ (Collapse.decode rows f).val := by
          rw [← ew,dw]
          exact ZFSet.mem_sep.mpr ⟨ag _ mz row,row⟩
        exact eq (Coin.single v.generic.1 (X := alphabet i) (i := j) ⟨_,hs,mem⟩ ⟨_,hf,m⟩)
      let D : V := {nat j}
      have md : D ∈ M := by simpa [D] using h.pairing _ (nat_mem_model h j) _ (nat_mem_model h j)
      have w := Toggle.view v.generic i md
      refine ⟨_,⟨w.generic,w.outer.trans v.outer,w.domain.trans v.domain⟩,
        (Toggle.avoids out D H).trans e,_,Set.mem_image_of_mem _ ht,?_⟩
      intro z m
      rw [Toggle.read,Toggle.image]
      rcases m with rfl|m
      · refine ⟨_,ts mem,?_⟩
        change Toggle.move i D (entry (alphabet i) j u) = entry (alphabet i) j y
        rcases ZFSet.mem_pair.mp hu with rfl|rfl <;> cases b <;>
          simp [entry,Toggle.swap,y,D,omega_ne i,(omega_ne i).symm] at eq ⊢
      · refine ⟨z,tr (has z m),?_⟩
        have em : z ∈ P'.val := sub (.inr m)
        obtain ⟨X,_,n,_,u,_,rfl⟩ := P'.row z em
        have diff : ¬ (X = alphabet i ∧ n ∈ D) := by
          rintro ⟨rfl,d⟩
          obtain rfl := ZFSet.mem_singleton.mp d
          have eu : u = y := P'.graph em mz
          subst u
          exact notin m
        rw [Toggle.move_pair,Toggle.swap,ite_eq_right]
        simpa only [leftPart_pair,rightPart_pair] using diff
  obtain ⟨H,v,e,r,hr,m⟩ := aux _ P'.fin (Set.Subset.refl _)
  exact ⟨H,v,e,v.generic.1.upward hr (show r ≤ p from fun z hz => m z hz)⟩

theorem real_domain (hg : (cohen h).GroundGeneric G) :
    family (reals (model h G)) = seed h G := by
  apply ZFSet.ext
  intro x
  rw [mem_internal_power]
  constructor
  · rintro ⟨mx,sx⟩
    obtain ⟨a,ha,u,mu,f,e⟩ := supported_name hg (View.start hg) mx
    let S := cohen h
    let T := site h (stage_mem h ha.1 ha.2)
    have mg := stage_generic h hg ha.1 ha.2
    have w := T.generic_extension h mg
    have sub := T.includes h mg.1
    obtain ⟨R,mr,er⟩ := relation_set h S.inside h.infinity
      (R := fun p i => S.memberAt p (S.standard i) u)
      (S.memberAt_def h (first M 1) (S.standard_term h (first M 0).weaken) (Term.param mu))
    let test (i : V) := ∃ p ∈ S.carrier, ZFSet.pair p i ∈ R ∧
      ∃ q ∈ T.labels (trace a G), ∀ z ∈ p, Row a z → z ∈ q
    have d : Definable (T.ext (trace a G)) fun v : Env 1 => test (v 0) := by
      let N := T.ext (trace a G)
      apply Tower.bex w (Term.param (sub S.inside))
      apply ((Term.param (sub mr)).relation (first N 1) (first N 0).weaken w).and
      apply Tower.bex w (Term.param (T.generic_mem h mg.1))
      apply Tower.ball w (first N 1).weaken
      exact (row_def w (sub (stage_mem h ha.1 ha.2)) (first N 3)).imp
        ((first N 3).mem (first N 2).weaken)
    obtain ⟨y,my,ey⟩ := d.separate w w.infinity
    refine (mem_seed h).mpr ⟨sx,a,ha.1,ha.2,?_⟩
    suffices y = x by rwa [← this]
    apply ZFSet.ext
    intro i
    rw [ey]
    constructor
    · rintro ⟨mi,p,_,read,q,mq,ag⟩
      obtain ⟨p,mp,j,_,r,eq⟩ := (er _).mp read
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
      obtain ⟨p,rfl⟩ := (S.elements _).mp mp
      obtain ⟨⟨t,q,hq,et⟩,rfl⟩ := ZFSet.mem_range.mp mq
      obtain ⟨H,j',eq,ph⟩ := adjust hg ha.2 p hq
        (fun z hz row => et ▸ (ag z hz row : z ∈ (Collapse.decode a t).val))
      have std := S.standard_mem h (h.transitive h.infinity mi)
      have m := (S.atomic_mem_truth j'.generic.1 (S.meets h j'.generic) std mu).mpr
        ⟨p,ph,(S.member_iff h std mu p).mp r⟩
      rw [S.standard_value j'.generic.1.inhabited,f j' (View.start hg) eq,e] at m
      exact m
    · intro hi
      have mi := sx hi
      have std := S.standard_mem h (h.transitive h.infinity mi)
      have m : S.value G (S.standard i) ∈ S.value G u := by
        rwa [S.standard_value hg.1.inhabited,e]
      obtain ⟨p,hp,r⟩ := (S.atomic_mem_truth hg.1 (S.meets h hg) std mu).mp m
      let q := (Collapse.decode a).symm ((Collapse.decode rows p).restrict a)
      have eq : Collapse.decode a q = (Collapse.decode rows p).restrict a := Equiv.apply_symm_apply _ _
      have mq := (mem_trace ha.2 hg.1 q).mpr
        ⟨p,hp,by rw [eq]; exact fun _ hz => (ZFSet.mem_sep.mp hz).1⟩
      refine ⟨mi,_,S.point p,(er _).mpr ⟨_,S.point p,_,mi,(S.member_iff h std mu p).mpr r,rfl⟩,
        _,ZFSet.mem_range.mpr ⟨⟨q,mq⟩,rfl⟩,fun z hz row => ?_⟩
      change z ∈ (Collapse.decode a q).val
      rw [eq]
      exact ZFSet.mem_sep.mpr ⟨hz,row⟩
  · intro m
    exact ⟨(zf h hg).transitive (RelativeL.seed_inside ((cohen h).generic_extension h hg) _) m,
      ((mem_seed h).mp m).1⟩

end Idempotent_Ultrafilters.Universe.Feferman
