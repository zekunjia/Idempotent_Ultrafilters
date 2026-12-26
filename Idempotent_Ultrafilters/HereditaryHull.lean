module

public import Idempotent_Ultrafilters.ParameterHull
public import Idempotent_Ultrafilters.UniverseCollection

/-! # Hereditarily definable sets -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

open Set

variable {S : Set V} {k : ℕ} {x y : V}

def Visible (M S : Set V) :=
  Named M S (fun v : Env 1 => v 0 ∈ hullOf M S)

def inner (M S : Set V) : Set V :=
  {a | ∃ T ∈ M, a ∈ T ∧ ∀ b ∈ T, b ∈ hullOf M S ∧ ∀ z ∈ b, z ∈ T}

theorem inner_hull : inner M S ⊆ hullOf M S := by
  rintro x ⟨_,_,hx,ht⟩
  exact (ht _ hx).1

theorem inner_sub : inner M S ⊆ M := fun _ hx => (inner_hull hx).1

theorem inner_down (hx : x ∈ inner M S) (hy : y ∈ x) : y ∈ inner M S := by
  obtain ⟨T,hm,hx,ht⟩ := hx
  exact ⟨T,hm,(ht _ hx).2 _ hy,ht⟩

theorem Expr.allIn (h : TransitiveZF M) {a : Env k → V} (ha : Expr M S a)
    (P : Env k → V → Prop)
    (hp : Named M S (fun v : Env (k+1) => P (drop v) (v 0))) :
    Named M S (fun v => ∀ x ∈ a v, P v x) := by
  apply (Named.allValue (fun v x => x ∈ a v → P v x)
    (((top M S k).mem ha.weaken).imp hp)).congr
  exact fun v hv => ⟨fun hp _ hx => hp _ (h.transitive (ha.closed v hv) hx) hx,fun hp x _ => hp x⟩

theorem Expr.someIn (h : TransitiveZF M) {a : Env k → V} (ha : Expr M S a)
    (P : Env k → V → Prop)
    (hp : Named M S (fun v : Env (k+1) => P (drop v) (v 0))) :
    Named M S (fun v => ∃ x ∈ a v, P v x) := by
  apply (Named.someValue (fun v x => x ∈ a v ∧ P v x)
    (((top M S k).mem ha.weaken).and hp)).congr
  intro v hv
  exact ⟨fun ⟨x,_,hx,e⟩ => ⟨x,hx,e⟩,fun ⟨x,hx,e⟩ => ⟨x,h.transitive (ha.closed v hv) hx,hx,e⟩⟩

theorem Visible.test (hv : Visible M S) (h : TransitiveZF M)
    {f : Env k → V} (hf : Expr M S f) : Named M S (fun v => f v ∈ inner M S) := by
  change Named M S (fun v => ∃ T ∈ M, f v ∈ T ∧
    ∀ b ∈ T, b ∈ hullOf M S ∧ ∀ z ∈ b, z ∈ T)
  apply Named.someValue
  have T := top M S k
  apply (hf.weaken.mem T).and
  apply T.allIn h
  have b := top M S (k+1)
  apply (Named.bind hv b).and
  apply b.allIn h
  exact (top M S (k+2)).mem T.weaken.weaken

theorem Visible.close (hv : Visible M S) (h : TransitiveZF M)
    (hx : x ∈ hullOf M S) (hc : ∀ t ∈ x, t ∈ inner M S) : x ∈ inner M S := by
  obtain ⟨T,ht,hx',_,htr⟩ := transitive_container h hx.1 hx.1
  have test : Named M S (fun v : Env 1 => v 0 = x ∨ v 0 ∈ inner M S) :=
    hx.2.or (hv.test h (top M S 0))
  obtain ⟨U,hu,he⟩ := test.forget.separate h ht
  refine ⟨U,hu,(he _).mpr ⟨hx',Or.inl rfl⟩,?_⟩
  intro b hb
  obtain ⟨hb',rfl|hi⟩ := (he _).mp hb
  · exact ⟨hx,fun _ hz => (he _).mpr ⟨htr _ hb' _ hz,Or.inr (hc _ hz)⟩⟩
  · exact ⟨inner_hull hi,fun _ hz => (he _).mpr ⟨htr _ hb' _ hz,Or.inr (inner_down hi hz)⟩⟩

theorem Visible.by_mem (hv : Visible M S) (h : TransitiveZF M)
    (hx : x ∈ M) (hp : Named M S (fun v : Env 1 => v 0 ∈ x))
    (hc : ∀ t ∈ x, t ∈ inner M S) : x ∈ inner M S :=
  hv.close h (hull_by_membership h hx hp) hc

theorem Visible.relativize (hv : Visible M S) (h : TransitiveZF M)
    {n : ℕ} (φ : Formula n) {e : Env k → Env n} (he : ∀ i, Expr M S (fun v => e v i)) :
    Named M S (fun v => φ.sat (inner M S) (e v)) :=
  Named.instantiate inner_sub (hv.test h) φ he

end Idempotent_Ultrafilters.Universe
