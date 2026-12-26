module

public import Idempotent_Ultrafilters.StrongCollect
public import Idempotent_Ultrafilters.ReflectBounds
public import Idempotent_Ultrafilters.UniverseCollects

/-!
# The transitive universe below a regular limit of small layers

The ambient satisfaction test for each individual formula is obtained
by bounding all quantifiers to the union of the layers. Collection in
the union follows by bounding witnesses. The same bound applied to
ordered pairs proves closure under ambient partial functions indexed
by members of the union.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Hierarchy

variable {M : Set V} {K d A : V}

theorem bounded_sat (h : TransitiveZF M) (ha : A ∈ M) {n k : ℕ}
    (φ : Formula n) {v : Env k → Env n} (hv : Reflection.Terms M v) :
    Definable M fun e => φ.sat {x | x ∈ A} (v e) := by
  induction φ generalizing k with
  | eq i j => exact (hv i).eq (hv j)
  | mem i j => exact (hv i).mem (hv j)
  | neg a ih => exact (ih hv).neg
  | and a b ih jh => exact (ih hv).and (jh hv)
  | ex a ih =>
    simp only [Formula.sat,Set.mem_ofPred_eq]
    apply Tower.bex h (Term.param ha)
    exact ih (hv.weaken.cons (first M k))

namespace LimitStage

variable (s : LimitStage M K d)

include s

theorem separates : Separate {x | x ∈ ZFSet.sUnion d} := by
  intro n φ a ha X hx
  have terms : Reflection.Terms M (fun _ : Env 1 => a) :=
    fun i => Term.param (s.part (ha i))
  have hd := bounded_sat s.ambient s.inside φ (terms.cons (first M 0))
  obtain ⟨Y,hy,ey⟩ := hd.separate s.ambient (s.part hx)
  exact ⟨Y,s.subsets hx hy (fun _ e => ((ey _).mp e).1),ey⟩

theorem collects : Collects {x | x ∈ ZFSet.sUnion d} := by
  intro n φ a ha X hx he
  have terms : Reflection.Terms M (fun _ : Env 2 => a) :=
    fun i => Term.param (s.part (ha i))
  have hd := bounded_sat s.ambient s.inside φ
    ((terms.cons (first M 0).weaken).cons (first M 1))
  obtain ⟨Y,hy,ey⟩ := s.witnesses hx (R := Graph {x | x ∈ ZFSet.sUnion d} φ a) hd
  exact ⟨Y,hy,fun i hi => ey i hi (he i hi)⟩

theorem transitiveZF : TransitiveZF {x | x ∈ ZFSet.sUnion d} := by
  have tr : ∀ {x y : V}, x ∈ ZFSet.sUnion d → y ∈ x → y ∈ ZFSet.sUnion d :=
    fun hx hy => s.transitive hx hy
  exact ⟨tr,((s.ordinals _).mp s.limit.infinite).1,
    fun _ hx _ hy => s.pairing hx hy,fun _ hx => s.unions hx,fun _ hx => s.power hx,
    s.separates,replaces_of_collects tr s.separates s.collects⟩

theorem closed (ha : A ∈ ZFSet.sUnion d) {f : V} (hf : f ∈ M) (hu : Functional f)
    (he : ∀ z ∈ f, ∃ a ∈ A, ∃ b ∈ ZFSet.sUnion d, z = ZFSet.pair a b) :
    f ∈ ZFSet.sUnion d := by
  let R (i y : V) := y ∈ f ∧ ∃ b ∈ ZFSet.sUnion d, y = ZFSet.pair i b
  have hr : Definable M (fun v : Env 2 => R (v 1) (v 0)) := by
    unfold R
    apply ((first M 1).mem (Term.param hf)).and
    apply Tower.bex s.ambient (Term.param s.inside)
    exact (first M 1).weaken.eq
      ((first M 0).weaken.weaken.pair (first M 2) s.ambient)
  obtain ⟨B,hb,bound⟩ := s.witnesses ha hr
  apply s.subsets hb hf
  intro z hz
  obtain ⟨a,ha',b,hb',rfl⟩ := he _ hz
  have e : ZFSet.pair a b ∈ ZFSet.sUnion d :=
    ordered_mem s.transitiveZF (s.transitive ha ha') hb'
  obtain ⟨y,hy,hy',c,_,rfl⟩ := bound _ ha' ⟨_,e,hz,b,hb',rfl⟩
  rwa [hu hz hy']

end LimitStage

theorem StrongLimit.core (e : StrongLimit M K) (h : TransitiveZF M)
    (hd : Hierarchy.Layer M d) (hi : layerIndex d = K)
    (hs : ∀ T ∈ d, Hierarchy.Layer M T → BelowSize M K T) :
    InaccessibleCut M {x | x ∈ ZFSet.sUnion d} K := by
  have s : LimitStage M K d := ⟨e,h,hd,hi,hs⟩
  exact ⟨s.transitiveZF,fun _ hx => s.part hx,⟨_,s.inside,fun _ => Iff.rfl⟩,
    e.mem,e.ordinal,s.ordinals,fun _ ha _ hf hu he => s.closed ha hf hu he⟩

end Idempotent_Ultrafilters.Universe
