module

public import Idempotent_Ultrafilters.UniformBoard

/-!
# Board tests and extraction of their outputs

The bounded tests use only the given board data and ω as parameters.
Separating the triggered digits yields a unique real for each board,
so an internal graph selecting boards also selects the reals they read.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Board

open ForcingName

variable {M N : Set V} {n : ℕ} {x y : Env n → V}

private theorem asExpr (h : Term M x) : Expr M M x := by
  obtain ⟨k,a,ha,φ,hφ⟩ := h.graph
  exact ⟨h.closed,k,a,fun i => ⟨ha i,ha i⟩,φ,hφ⟩

private theorem ball (h : TransitiveZF M) (hx : Expr M N x) (P : Env n → V → Prop)
    (hp : Named M N (fun v : Env (n+1) => P (drop v) (v 0))) :
    Named M N (fun v => ∀ z ∈ x v, P v z) := by
  apply (((top M N n).mem hx.weaken).imp hp).all.congr
  intro v hv
  simp only [drop_cons,Fin.cons_zero]
  exact ⟨fun g z hz => g z (h.transitive (hx.closed _ hv) hz) hz,fun g z _ => g z⟩

private theorem bex (h : TransitiveZF M) (hx : Expr M N x) (P : Env n → V → Prop)
    (hp : Named M N (fun v : Env (n+1) => P (drop v) (v 0))) :
    Named M N (fun v => ∃ z ∈ x v, P v z) := by
  apply (((top M N n).mem hx.weaken).and hp).ex.congr
  intro v hv
  simp only [drop_cons,Fin.cons_zero]
  exact ⟨fun ⟨z,_,hz,g⟩ => ⟨z,hz,g⟩,fun ⟨z,hz,g⟩ => ⟨z,h.transitive (hx.closed _ hv) hz,hz,g⟩⟩

private theorem subset (h : TransitiveZF M) (hx : Expr M N x) (hy : Expr M N y) :
    Named M N (fun v => x v ⊆ y v) :=
  ball h hx (fun v z => z ∈ y v) ((top M N n).mem hy.weaken)

private theorem covers_named (h : TransitiveZF M) {A B p : V} (ha : A ∈ M ∩ N)
    (hb : B ∈ M ∩ N) (hp : p ∈ M ∩ N) (hh : Expr M N x) :
    Named M N (fun v => Covers A B p (x v)) := by
  unfold Covers
  apply (subset h hh (Expr.param ha)).and
  apply ((Expr.param hp).mem hh).and
  apply Named.and
  · apply ball h hh
    apply ball h (Expr.param ha)
    have r := (top M N n).weaken
    have s := top M N (n+1)
    exact (subset h s r).imp (s.mem hh.weaken.weaken)
  apply Named.and
  · apply ball h hh
    apply ball h hh.weaken
    apply bex h hh.weaken.weaken
    have r := (top M N n).weaken.weaken
    have s := (top M N (n+1)).weaken
    have t := top M N (n+2)
    exact (subset h r t).and (subset h s t)
  · apply ball h (Expr.param hb)
    apply bex h hh.weaken
    exact (top M N (n+1)).mem (top M N n).weaken

private theorem reads_named (h : TransitiveZF M) (ho : ZFSet.omega ∈ N)
    {U : V} (hu : U ∈ M ∩ N) (hh : Expr M N x) (hx : Expr M N y) :
    Named M N (fun v => Reads U (x v) (y v)) := by
  unfold Reads
  apply ball h (Expr.param ⟨h.infinity,ho⟩)
  have i := top M N n
  apply (i.mem hx.weaken).iff
  apply bex h hh.weaken
  exact ((top M N (n+1)).pair i.weaken h).mem (Expr.param hu)

theorem admits_named (h : TransitiveZF M) (hn : TransitiveZF N) (sub : N ⊆ M)
    {A B p U : V} (ha : A ∈ N) (hb : B ∈ N) (hp : p ∈ N) (hu : U ∈ N) :
    Named M N (fun v : Env 1 => Admits M A B p U (v 0)) := by
  unfold Admits
  apply Named.someValue
  have H := top M N 1
  exact (covers_named h ⟨sub ha,ha⟩ ⟨sub hb,hb⟩ ⟨sub hp,hp⟩ H).and
    (reads_named h hn.infinity ⟨sub hu,hu⟩ H (top M N 0).weaken)

theorem covers_def (h : TransitiveZF M) {A B p : V}
    (ha : A ∈ M) (hb : B ∈ M) (hp : p ∈ M) {k : ℕ} {H : Env k → V}
    (hh : Term M H) : Definable M (fun v => Covers A B p (H v)) :=
  (covers_named h ⟨ha,ha⟩ ⟨hb,hb⟩ ⟨hp,hp⟩ (asExpr hh)).forget

theorem reads_def (h : TransitiveZF M) {U : V} (hu : U ∈ M) {k : ℕ} {H X : Env k → V}
    (hh : Term M H) (hx : Term M X) : Definable M (fun v => Reads U (H v) (X v)) :=
  (reads_named h h.infinity ⟨hu,hu⟩ (asExpr hh) (asExpr hx)).forget

theorem read_real (h : TransitiveZF M) {U H : V} (hu : U ∈ M) (hh : H ∈ M) :
    ∃ Y ∈ reals M, Reads U H (real Y) := by
  have d : Definable M (fun v : Env 1 => ∃ r ∈ H, ZFSet.pair r (v 0) ∈ U) := by
    apply Tower.bex h (Term.param hh)
    exact (Term.param hu).relation (first M 1) (first M 0).weaken h
  obtain ⟨y,hy,ey⟩ := d.separate h h.infinity
  obtain ⟨Y,rfl⟩ := subset_omega_iff.mp (show y ⊆ ZFSet.omega from fun _ e => ((ey _).mp e).1)
  exact ⟨Y,hy,fun i hi => (ey i).trans (and_iff_right hi)⟩

theorem output (h : TransitiveZF M) {A V' g : V}
    (ha : A ∈ M) (hv : V' ∈ M) (hg : g ∈ M) (hf : Functional g) :
    ∃ k ∈ M, Functional k ∧ ∀ X ∈ reals M, ∀ H ∈ M, H ⊆ A →
      ZFSet.pair (real X) H ∈ g → ∃ Y ∈ reals M,
        Reads V' H (real Y) ∧ ZFSet.pair (real X) (real Y) ∈ k := by
  obtain ⟨B,hb,eb⟩ := h.power _ ha
  let R (x y : V) := ∃ H ∈ B, ZFSet.pair x H ∈ g ∧ Reads V' H y
  have d : Definable M (fun v : Env 2 => R (v 0) (v 1)) := by
    apply Tower.bex h (Term.param hb)
    exact ((Term.param hg).relation (first M 1).weaken (first M 2) h).and
      (reads_def h hv (first M 2) (first M 0).weaken.weaken)
  obtain ⟨k,hk,ek⟩ := relation_set h (reals_mem h) (reals_mem h) (R := R) d
  have spec (x y : V) (hy : ZFSet.pair x y ∈ k) : y ⊆ ZFSet.omega ∧ R x y := by
    obtain ⟨a,_,b,hb',r,e⟩ := (ek _).mp hy
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    exact ⟨(mem_internal_power.mp hb').2,r⟩
  refine ⟨k,hk,?_,?_⟩
  · intro x y z hy hz
    obtain ⟨sy,H,_,p,r⟩ := spec x y hy
    obtain ⟨sz,J,_,q,t⟩ := spec x z hz
    obtain rfl := hf p q
    apply ZFSet.ext
    intro i
    exact ⟨fun e => (t i (sy e)).mpr ((r i (sy e)).mp e),
      fun e => (r i (sz e)).mpr ((t i (sz e)).mp e)⟩
  · intro X hx H hh sub e
    obtain ⟨Y,hy,r⟩ := read_real h hv hh
    exact ⟨Y,hy,r,(ek _).mpr ⟨_,mem_family.mpr hx,_,mem_family.mpr hy,
      ⟨H,(eb _).mpr ⟨hh,sub⟩,e,r⟩,rfl⟩⟩

end Idempotent_Ultrafilters.Universe.Board
