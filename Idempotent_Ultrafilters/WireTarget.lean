module

public import Idempotent_Ultrafilters.WireShort

/-! # Dense output requirements with prescribed initial segment -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Wire

variable {P : Type} [Preorder P] {X : V} {S : Site M P}

open Collapse Machine

variable {D : V} {n : ℕ} {f : ℕ → V} {G : Set P}

namespace Selector

variable (L : Selector S X) (p : P)

def Goal (R D a r : V) := ∃ m : ℕ, ∃ b ∈ R, a ⊆ b ∧
  Short X b m ∧ L.Runs p b b m r ∧ Hit R D b

theorem goal_def (h : TransitiveZF M) (hx : X ∈ M) {R a : V}
    (hr : R ∈ M) (hd : D ∈ M) (ha : a ∈ M) :
    Definable M (fun v : Env 1 => L.Goal p R D a (v 0)) := by
  unfold Goal
  apply exNat h
  apply Tower.bex h (Term.param hr)
  have b := first M 2
  have i := ((first M 1).num h).lift
  apply Definable.and
  · exact Tower.ball h (Term.param ha) (fun v z => z ∈ v 0) ((first M 3).mem b.weaken)
  exact (short_def h hx b i).and ((L.runs_def p h hx b b i (first M 0).weaken.weaken).and
    (hit_def h hr hd b))

theorem prescribe {q : P} (hf : ∀ i, f i ∈ X) (h : q ≤ L.state p f n) :
    ∃ g : ℕ → V, (∀ i, g i ∈ X) ∧ (∀ i < n, g i = f i) ∧ L.state p g (n+1) = q := by
  obtain ⟨x,hx,ex⟩ := L.onto _ q h
  let g (i : ℕ) := if i = n then x else f i
  have e : ∀ i < n, g i = f i := fun i hi => ite_eq_right hi.ne
  refine ⟨g,fun i => ?_,e,?_⟩
  · unfold g
    split
    · exact hx
    · exact hf _
  · rw [Machine.state,L.agree p e,show g n = x by simp [g]]
    exact ex

theorem ensure (h : TransitiveZF M) (hk : ({X} : V) ∈ M)
    (hd : Dense {b : Collapse.P {X} | raw b ∈ D}) (hf : ∀ i, f i ∈ X)
    {q : P} (e : q ≤ L.state p f n) :
    ∃ r ≤ q, L.Goal p (Collapse.site h hk).carrier D (raw (block X f hf n)) (S.code r) := by
  obtain ⟨g,hg,pre,st⟩ := L.prescribe p hf e
  obtain ⟨d,hd',ed⟩ := hd (block X g hg (n+1))
  obtain ⟨u,hu,m,um⟩ := exists_block_le ⟨_,hf 0⟩ d
  obtain ⟨nm,ag⟩ := (block_le hu hg m (n+1)).mp (um.trans ed)
  have eq : L.state p u (n+1) = q := (L.agree p ag).trans st
  have eu := L.make p h hu m
  simp only [L.output_eq] at eu
  have epre : block X u hu m ≤ block X f hf n :=
    (block_le hu hf m n).mpr ⟨Nat.le_of_succ_le nm,fun i hi =>
      (ag i (Nat.lt_succ_of_lt hi)).trans (pre i hi)⟩
  exact ⟨L.state p u m,eq ▸ L.antitone p u nm,m,_,(Collapse.site h hk).point (block X u hu m),
    epre,short_block hu m,eu,(hit_iff h hk _).mpr ⟨d,hd',um⟩⟩

theorem reach (h : TransitiveZF M) (hx : X ∈ M) (hk : ({X} : V) ∈ M)
    (hg : S.GroundGeneric G) (hD : D ∈ M) (hd : Dense {b : Collapse.P {X} | raw b ∈ D})
    (hf : ∀ i, f i ∈ X) (e : L.state p f n ∈ G) {q : P} (hq : q ∈ G) :
    ∃ g : ℕ → V, ∃ h' : ∀ i, g i ∈ X, ∃ m ≥ n, (∀ i < n, g i = f i) ∧
      L.state p g m ∈ G ∧ L.state p g m ≤ q ∧
      ∃ d : Collapse.P {X}, raw d ∈ D ∧ block X g h' m ≤ d := by
  let R := Collapse.site h hk
  let a := block X f hf n
  obtain ⟨s,hs,es,eq⟩ := hg.1.common e hq
  let F (r : V) := S.refines r (S.code q) ∧ L.Goal p R.carrier D (raw a) r
  have d : Definable M (fun v : Env 1 => F (v 0)) :=
    (S.test (first M 0) (Term.param (S.internal h q))).and
      (L.goal_def p h hx R.inside hD (R.internal h a))
  have good : ∀ x ∈ G, ∃ r ≤ x, F (S.code r) := by
    intro x hxx
    obtain ⟨y,_,yx,ys⟩ := hg.1.common hxx hs
    obtain ⟨r,ry,rh⟩ := L.ensure p h hk hd hf (ys.trans es)
    exact ⟨r,ry.trans yx,(S.law _ _).mpr (ry.trans (ys.trans eq)),rh⟩
  obtain ⟨r,hr,rq,m,b,hb,ab,short,run,hit⟩ := S.hit_of_refinable h hg d good
  obtain ⟨c,rfl⟩ := (R.elements b).mp hb
  obtain ⟨g,h',l,le⟩ := exists_block_le ⟨_,hf 0⟩ c
  have mem := (stream_filter h').upward (block_mem_stream h' l) le
  obtain ⟨endpt,cl,_⟩ := L.read p h' mem (c := c) run
  obtain rfl := S.inj endpt
  have lc := short_le h' short cl
  obtain ⟨nm,ag⟩ := (block_le h' hf m n).mp (lc.trans ab)
  obtain ⟨d,hd,cd⟩ := (hit_iff h hk c).mp hit
  exact ⟨g,h',m,nm,ag,hr,(S.law _ _).mp rq,d,hd,lc.trans cd⟩

end Selector

end Wire

end Idempotent_Ultrafilters.Universe
