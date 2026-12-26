module

public import Idempotent_Ultrafilters.RelBoxDense
public import Idempotent_Ultrafilters.RelBoxXor
public import Idempotent_Ultrafilters.RelPlay

/-! # An internal rectangle for a selective ultrafilter limit -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set
open Selective (Near)
open scoped symmDiff

variable {M : Set V} {p r : Mixed.Family} {f : ℕ → Mixed.Family}

private def Good (M : Set V) (f : ℕ → Mixed.Family) (i : ℕ) (w : V) :=
  ∃ x ∈ reals M, ∃ y ∈ reals M,
    (Near (Box.read M .mask w) (Box.read M .left w) x ∧
      Near (Box.read M .mask w) (Box.read M .right w) y) ∧
      (x ∆ y ∈ f i ↔ ¬ (x ∈ f i ↔ y ∈ f i))

private theorem good_def (h : TransitiveZF M) (hf : Seq M f) {k : ℕ}
    {i : Env k → ℕ} {w : Env k → V} (hi : Number M i) (hw : Term M w) :
    Definable M fun v => Good M f (i v) (w v) := by
  unfold Good
  apply exReal h
  apply exReal h
  have x := ((first M k).toReal h).weaken
  have y := (first M (k+1)).toReal h
  have q := hw.weaken.weaken
  have d := Box.read_term h .mask q
  have m := hf.term h hi.lift.lift
  exact ((near_def h d (Box.read_term h .left q) x).and
    (near_def h d (Box.read_term h .right q) y)).and
    ((((symm_term h x y).mem m).congr fun _ _ => mem_family).iff
      ((((x.mem m).congr fun _ _ => mem_family).iff ((y.mem m).congr fun _ _ => mem_family)).neg))

theorem rectangle (h : TransitiveZF M) (hc : InternalChoice M) (hp : SelectiveOn M p)
    (wp : family p ∈ M) (hr : IsUF M r) (hf : Seq M f) (he : Limits M p r f) :
    ∃ Q : Box M r, {i | ∀ R : Box M r, R.Inside Q →
      ∃ x ∈ reals M, ∃ y ∈ reals M, R.Has x y ∧
        (x ∆ y ∈ f i ↔ ¬ (x ∈ f i ↔ y ∈ f i))} ∈ p := by
  suffices ∃ Q : Box M r, {i | ∀ R : Box M r, R.Inside Q → Good M f i R.code} ∈ p by
    simpa only [Good,Box.read_code hr,Box.part,Box.Has] using this
  have ip := of_free wp hp.1
  obtain ⟨A,ha,ea⟩ := Box.carrier h hr
  let T (i : ℕ) (q w : V) := Box.Shrinks M w q ∧ ¬ Good M f i w
  have rule : Play.Rule M T := fun hi hx hy =>
    (Box.shrinks_def h hy hx).and (good_def h hf hi hy).neg
  by_contra hn
  replace hn := not_exists.mp hn
  have large (q) (hq : q ∈ A) : {n | Play.Active A T n q} ∈ p := by
    obtain ⟨Q,rfl⟩ := (ea _).mp hq
    have mem : {n | Play.Active A T n Q.code} ∈ reals M :=
      (realAbstraction h (fun _ : Env 0 => fun i => Play.Active A T i Q.code)
        (Play.active_def h ha rule ((first M 0).num h) (Term.param (h.transitive ha hq)))).closed
        Fin.elim0 (fun i => Fin.elim0 i)
    rcases ip.either _ mem with active|inactive
    · exact active
    · apply False.elim
      apply hn Q
      have ee : {i | ∀ R : Box M r, R.Inside Q → Good M f i R.code} =
          {n | Play.Active A T n Q.code}ᶜ := by
        ext i
        constructor
        · intro hall
          rintro ⟨w,hw,sub,bad⟩
          obtain ⟨R,rfl⟩ := (ea _).mp hw
          exact bad (hall R ((Box.shrinks_code hr R Q).mp sub))
        · intro hi R sub
          by_contra bad
          exact hi ⟨_,(ea _).mpr ⟨R,rfl⟩,(Box.shrinks_code hr R Q).mpr sub,bad⟩
      rwa [ee]
  have start := (ea _).mpr ⟨Box.start h hr,rfl⟩
  obtain ⟨H,hh,s,ms,hm,step,skip⟩ := Play.play h hc hp ha start rule large
  choose F ef using fun i => (ea _).mp (hm i)
  have seq : omegaGraph (fun i => (F i).code) ∈ M := by
    rwa [show (fun i => (F i).code) = s from funext ef]
  have sub (i : ℕ) : (F (i+1)).Inside (F i) := by
    rw [← Box.shrinks_code hr,ef,ef]
    by_cases e : i ∈ H
    · exact (step i e).1
    · rw [skip i e,← ef]
      exact (Box.shrinks_code hr _ _).mpr (.refl _)
  obtain ⟨x,hx,y,hy,ht⟩ := Box.fusion h hr seq sub
  let X := {i | x ∈ f i} ∆ {i | y ∈ f i}
  let Z := {i | x ∆ y ∈ f i}
  have mx : X ∈ reals M := symm_real h (hf.test_mem h hx) (hf.test_mem h hy)
  have mxy := symm_real h hx hy
  have mz : Z ∈ reals M := hf.test_mem h mxy
  have hz : Z ∈ p ↔ X ∈ p := by
    unfold Z X
    rw [← he _ mxy,hr.mem_xor h hx hy,ip.mem_xor h (hf.test_mem h hx) (hf.test_mem h hy),
      he x hx,he y hy]
  have neq : H ⊆ Z ∆ X := by
    intro i hi
    have bad : ¬ Good M f i (F (i+1)).code := by rw [ef]; exact (step i hi).2
    simp only [Good,Box.read_code hr,Box.part] at bad
    have ne : ¬ (x ∆ y ∈ f i ↔ ¬ (x ∈ f i ↔ y ∈ f i)) := fun e =>
      bad ⟨x,hx,y,hy,ht _,e⟩
    simp only [Z,X,mem_symmDiff,mem_ofPred_eq]
    clear * - ne
    tauto
  exact (ip.mem_xor h mz mx).mp (ip.upward hh (symm_real h mz mx) neq) hz

end Idempotent_Ultrafilters.Universe.Rel
