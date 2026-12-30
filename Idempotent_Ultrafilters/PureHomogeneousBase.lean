module

public import Idempotent_Ultrafilters.PureMeet
public import Idempotent_Ultrafilters.PurePath
public import Idempotent_Ultrafilters.CollapseCount
public import Idempotent_Ultrafilters.UniverseProjectPair

/-!
# Selective pseudointersections and intermediate extensions

An internal enumeration of a small subfamily allows a selective filter
to diagonalize all of it, even when the enumeration has extra outputs.
An infinite pseudointersection of an earlier selective ultrafilter gives
an intermediate extension by restricted Mathias forcing: its labels can
be recovered from the real in any sufficiently late collapse stage.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M N : Set V} {U u : Mixed.Family} {X : Set ℕ}

namespace Pure

theorem selective_pseudo (h : TransitiveZF M) (hs : SelectiveOn M U)
    (hu : family u ∈ M) (sm : SmallSet M (family u)) (sub : u ⊆ U) :
    ∃ B ∈ U, Pseudo u B := by
  obtain ⟨f,mf,ff,cover⟩ := sm
  let F (i : ℕ) := applyGraph f (nat i)
  let P (i m : ℕ) := ∀ j < i, F j ∈ family u → nat m ∈ F j
  have test : Diagonal.BinaryTest M P := by
    intro k i m hi hm
    apply allNat h
    have j := (first M k).num h
    have t := (Term.param mf).app j h (fun _ _ => ff)
    exact ((j.mem hi.lift).congr fun _ _ => nat_mem).imp
      ((t.mem (Term.param hu)).imp (hm.lift.mem t))
  have rows (i : ℕ) : {m | P i m} ∈ U := by
    induction i with
    | zero =>
      have e : {m | P 0 m} = univ := eq_univ_of_forall fun _ _ t => (Nat.not_lt_zero _ t).elim
      exact e.symm ▸ hs.1.univ
    | succ i ih =>
      have eq : {m | P (i+1) m} =
          {m | P i m} ∩ {m | F i ∈ family u → nat m ∈ F i} := by
        ext m
        constructor
        · exact fun a => ⟨fun j t => a j (Nat.lt_succ_of_lt t),a i (Nat.lt_succ_self _)⟩
        · intro a j t
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ t) with lt|rfl
          · exact a.1 j lt
          · exact a.2
      rw [eq]
      apply hs.1.inter ih
      by_cases e : F i ∈ family u
      · obtain ⟨A,ha,ea⟩ := mem_family_iff.mp e
        simpa only [← ea,mem_family,ha,true_implies,mem_real,ofPred_mem_eq] using sub ha
      · simp only [e,false_implies,ofPred_true]
        exact hs.1.univ
  obtain ⟨B,hb,hit⟩ := diagonal_test h hs test rows
  refine ⟨B,hb,large_infinite h hs.1 hb,?_⟩
  intro A ha
  obtain ⟨j,hj⟩ := cover _ (mem_family.mpr ha)
  have eq : F j = real A := ff.apply_eq hj
  obtain ⟨i,hi,lt⟩ := (large_infinite h hs.1 hb).exists_gt j
  apply (finite_Iic i).subset
  rintro m ⟨hm,hm'⟩
  apply mem_Iic.mpr
  apply le_of_not_gt
  intro gt
  have e := hit i hi m hm gt j lt (eq.symm ▸ mem_family.mpr ha)
  rw [eq,mem_real] at e
  exact hm' e

theorem labels_through (h : TransitiveZF M) (hu : family u ∈ M) (hn : TransitiveZF N)
    (sub : M ⊆ N) (hx : X ∈ reals N) :
    (site h hu).labels (through M u X) ∈ N := by
  let T := site h hu
  let P (z : V) := asReal (leftPart z) ⊆ X ∧ X ⊆ asReal (leftPart z) ∪ asReal (rightPart z)
  have test : Definable N fun v : Env 1 => P (v 0) := by
    have s := ((first N 0).leftPart hn).toReal hn
    have A := ((first N 0).rightPart hn).toReal hn
    have Y : RealTerm N (fun _ : Env 1 => X) := Term.param hx
    exact (subsetReal hn s Y).and (subsetReal hn Y (Ramp.join hn s A))
  have fit (p : Cond M u) : P (T.code p) ↔ p ∈ through M u X := by
    change P (ZFSet.pair (real p.val.s) (real p.val.A)) ↔ Mathias.Fits p.val X
    simp only [P,leftPart_pair,rightPart_pair,asReal_real,Mathias.Fits]
  obtain ⟨B,hB,eB⟩ := test.separate hn (sub T.inside)
  have eq : B = T.labels (through M u X) := by
    apply ZFSet.ext
    intro z
    rw [eB]
    constructor
    · rintro ⟨hz,hp⟩
      obtain ⟨p,rfl⟩ := (T.elements _).mp hz
      exact T.code_mem_labels ((fit p).mp hp)
    · intro hz
      obtain ⟨⟨p,hp⟩,rfl⟩ := ZFSet.mem_range.mp hz
      exact ⟨T.point p,(fit p).mpr hp⟩
  exact eq ▸ hB

end Pure

namespace Collapse

variable {D : Set V} {K a : V} {G : Set (P K)}

theorem pure_intermediate (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (ha : a ∈ K) (hu : family u ∈ (site h (h.transitive e.height ha)).ext (trace a G))
    (hx : X ∈ reals ((site h e.height).ext G))
    (gen : (Pure.site (stage_zf e h hg ha) hu).GroundGeneric (Pure.through _ u X)) :
    Intermediate e h G ((Pure.site (stage_zf e h hg ha) hu).ext (Pure.through _ u X)) := by
  have m := stage_intermediate e h hg ha
  let T := Pure.site m.zf hu
  refine ⟨T.generic_extension m.zf gen,m.base.trans (T.includes m.zf gen.1),?_⟩
  obtain ⟨d,hd,xd⟩ := real_stage e h hc hg hx
  intro c hc'
  obtain ⟨a',ha',ca,da⟩ := common_bound e hc' hd
  obtain ⟨b,hb,ab,ba⟩ := common_bound e ha ha'
  have xb := stage_up e h hg hd hb (fun _ t => ba (da t)) xd
  have labels := Pure.labels_through m.zf hu (stage_zf e h hg hb)
    (stage_up e h hg ha hb ab) (X := X) xb
  obtain ⟨l,hl,sm,fl,eq⟩ := interval_rows e h hg ha hb ab
  rw [← eq] at labels
  obtain ⟨C,S,sc,_,_,sf,se⟩ := (site m.zf hl).factor T m.zf fl gen labels
  exact ⟨b,hb,fun _ t => ba (ca t),_,_,S,_,⟨_,e.carrier h hb,fun _ x => sm (sc x)⟩,
    sf,se.trans eq⟩

end Collapse

end Idempotent_Ultrafilters.Universe
