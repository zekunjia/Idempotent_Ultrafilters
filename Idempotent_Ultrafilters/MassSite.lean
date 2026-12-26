module

public import Idempotent_Ultrafilters.MassOrder
public import Idempotent_Ultrafilters.MassStreamOps
public import Idempotent_Ultrafilters.MassVolumeCode
public import Idempotent_Ultrafilters.RawSite

/-! # The forcing site of positive events modulo null difference -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Set

variable {M N : Set V}

open Filter
open scoped Topology

variable {X C s t : V} {w : V → ℝ}

theorem below_iff (h : TransitiveZF M) (alg : Algebra M X C) (hw : Charge M X w)
    (a : Stream C w s) (b : Stream C w t) :
    Below w s t ↔ ¬ 0 < mass C w (diff s t) := by
  have d := a.diff b h alg hw
  have e := d.tendsto h alg hw
  simp only [readAt_diff] at e
  rw [d.mass_eq,not_lt]
  exact ⟨fun z => (tendsto_nhds_unique e z).le,
    fun le => by rw [le_antisymm le (d.bounds h alg hw).1] at e; exact e⟩

structure Space (M : Set V) where
  X : V
  C : V
  w : V → ℝ
  model : TransitiveZF M
  alg : Algebra M X C
  charge : Charge M X w

namespace Space

variable (d : Space M)

structure Pos where
  val : V
  mem : val ∈ M
  stream : Stream d.C d.w val
  pos : 0 < volume d.w val

instance : Preorder d.Pos where
  le a b := Below d.w a.val b.val
  le_refl a := Below.refl d.model d.charge a.val
  le_trans a b c ab bc :=
    Below.trans ab bc d.model d.alg d.charge a.stream b.stream c.stream

theorem positive : ∃ P ∈ M, ∀ a, a ∈ P ↔ ∃ p : d.Pos, p.val = a := by
  obtain ⟨S,mS,eS⟩ := streams d.model d.alg.family d.charge.coded
  obtain ⟨P,mP,eP⟩ := (positive_def d.model d.alg d.charge (first M 0)).separate d.model mS
  refine ⟨P,mP,fun a => ?_⟩
  rw [eP,eS]
  constructor
  · rintro ⟨⟨ma,s⟩,p⟩
    rw [s.mass_eq] at p
    exact ⟨⟨a,ma,s,p⟩,rfl⟩
  · rintro ⟨p,rfl⟩
    exact ⟨⟨p.mem,p.stream⟩,by rw [p.stream.mass_eq]; exact p.pos⟩

theorem Pos.inj : Function.Injective (Pos.val (d := d)) := by
  rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ e
  cases e
  rfl

instance : Small.{0} d.Pos := by
  let f : d.Pos → ↥(d.positive.choose) :=
    fun p => ⟨p.val,(d.positive.choose_spec.2 _).mpr ⟨p,rfl⟩⟩
  exact small_of_injective (f := f) fun _ _ e => Pos.inj d (congrArg Subtype.val e)

def P : Type := Shrink.{0} d.Pos

noncomputable def unpack : d.P ≃ d.Pos := (equivShrink.{0} _).symm

noncomputable instance : Preorder d.P := Preorder.lift d.unpack

noncomputable def site : Site M d.P where
  carrier := d.positive.choose
  code p := (d.unpack p).val
  inj := (Pos.inj d).comp d.unpack.injective
  inside := d.positive.choose_spec.1
  elements z := by
    rw [d.positive.choose_spec.2]
    exact ⟨fun ⟨p,e⟩ => ⟨d.unpack.symm p,by simpa using e⟩,fun ⟨p,e⟩ => ⟨d.unpack p,e⟩⟩
  refines a b := ¬ 0 < mass d.C d.w (diff a b)
  law a b := (below_iff d.model d.alg d.charge (d.unpack a).stream (d.unpack b).stream).symm
  test := fun a b => (positive_def d.model d.alg d.charge (diff_term d.model a b)).neg

end Space

end Idempotent_Ultrafilters.Universe.Mass
