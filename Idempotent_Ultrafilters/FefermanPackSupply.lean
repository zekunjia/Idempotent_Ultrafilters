module

public import Idempotent_Ultrafilters.FefermanPackTransport
public import Idempotent_Ultrafilters.FefermanPackReverse

/-! # Covering finite rows by a fixed fragment and allowed source bits -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman.Pack

open ForcingName Collapse
open scoped Classical

variable {M : Set V}

set_option synthInstance.maxSize 512

variable {G J : Set (P rows)} {c a : V} {k n d l : ℕ} {h : TransitiveZF M}

theorem left (kd : k < d) :
    Function.LeftInverse (route c k n d l) (inverse c k n d l) := by
  intro x
  simp only [route,inverse,Function.comp_apply,place_twice _,fetch_twice kd _]

theorem right (kd : k < d) :
    Function.LeftInverse (inverse c k n d l) (route c k n d l) := by
  intro x
  simp only [route,inverse,Function.comp_apply,fetch_twice kd _,place_twice _]

theorem clause (kd : k < d) (z p : V) (r : Row rows z) :
    Chart.send (inverse c k n d l) p z ↔ Chart.move (route c k n d l) z ∈ p :=
  send_inverse (left kd) (right kd) z p r

theorem supply (g : IsFilter G) (mc : alphabet k ∉ c) (dc : alphabet d ∉ c)
    (kd : k < d) (da : ∀ i, alphabet i ∈ a → i < d)
    (r : ∀ z, Row rows z → (Seen J z ↔ Seen G (Chart.move (route c k n d l) z)))
    {f : P rows}
    (e : ∀ i < d, ∀ j < l, ∀ u, Seen J (bit i j u) → bit i j u ∈ (Collapse.decode rows f).val)
    {q : P rows} (hq : q ∈ J) (s : ∀ z ∈ (Collapse.decode rows q).val, Row a z) :
    ∃ p ∈ G, Allowed c k (n+1) (Collapse.decode rows p).val ∧
      ∀ z ∈ (Collapse.decode rows q).val, z ∈ (Collapse.decode rows f).val ∨
        Chart.send (inverse c k n d l) (Collapse.decode rows p).val z := by
  let Z := {z : V | z ∈ (Collapse.decode rows q).val ∧ z ∉ (Collapse.decode rows f).val}
  let π := Chart.move (route c k n d l)
  have finite : Z.Finite := (Collapse.decode rows q).fin.subset fun _ m => m.1
  have seen (z : V) (m : z ∈ Z) : Seen G (π z) :=
    (r z ((Collapse.decode rows q).row _ m.1)).mp ⟨q,hq,m.1⟩
  obtain ⟨p,hp,t⟩ := pattern g (finite.image π) (by
    rintro _ ⟨z,m,rfl⟩
    exact seen z m)
  refine ⟨p,hp,?_,?_⟩
  · intro w mw
    obtain ⟨z,m,rfl⟩ := (t w).mp mw
    obtain ⟨i,j,u,rfl⟩ := (row_iff _).mp ((Collapse.decode rows q).row _ m.1)
    have b := da i (Chart.row_bit.mp (s _ m.1))
    have lj : l ≤ j := le_of_not_gt fun h => m.2 (e i b j h u ⟨q,hq,m.1⟩)
    exact late kd mc dc b lj u
  · intro z hz
    by_cases m : z ∈ (Collapse.decode rows f).val
    · exact .inl m
    exact .inr ((clause kd _ _ ((Collapse.decode rows q).row z hz)).mpr
      ((t _).mpr ⟨z,⟨hz,m⟩,rfl⟩))

end Idempotent_Ultrafilters.Universe.Feferman.Pack
