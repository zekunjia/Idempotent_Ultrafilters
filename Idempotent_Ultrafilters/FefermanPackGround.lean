module

public import Idempotent_Ultrafilters.FefermanPackAction

/-! # The coordinate automorphism belongs to the ground model -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman

open ForcingName Collapse
open scoped Classical

variable {M : Set V} {G : Set (P rows)} {K : V} {h : TransitiveZF M}
  {π : ℕ × ℕ → ℕ × ℕ} {b : ℕ}

namespace Chart

variable (inv : Function.Involutive π) (fix : ∀ i j, b ≤ i → π (i,j) = (i,j)) (s : Large b K)

theorem bit_term (h : TransitiveZF M) {k : ℕ} {i j : Env k → ℕ}
    (a : Number M i) (d : Number M j) (u : Bool) : Term M fun v => bit (i v) (j v) u := by
  have e := (a.unordered (Term.param h.infinity) h).pair d h
  cases u
  · exact e.pair a h
  · exact e.pair (Term.param h.infinity) h

def send (π : ℕ × ℕ → ℕ × ℕ) (x z : V) : Prop :=
  ∃ i j u, bit i j u ∈ x ∧ bit (π (i,j)).1 (π (i,j)).2 u = z

theorem send_def (h : TransitiveZF M) (int : Chart M π)
    {k : ℕ} {x z : Env k → V} (hx : Term M x) (hz : Term M z) :
    Definable M fun v => send π (x v) (z v) := by
  unfold send
  apply exNat h
  apply exNat h
  have i := ((first M k).num h).lift
  have j := (first M (k+1)).num h
  have a := int i j
  have f (u : Bool) := ((bit_term h i j u).mem hx.weaken.weaken).and
    ((bit_term h a.1 a.2 u).eq hz.weaken.weaken)
  apply ((f false).or (f true)).congr
  intro v _
  exact ⟨fun e => e.elim (fun y => ⟨false,y⟩) (fun y => ⟨true,y⟩),
    by rintro ⟨(_|_),r⟩; exact .inl r; exact .inr r⟩

theorem ground (h : TransitiveZF M) (mK : K ∈ M) (int : Chart M π) :
    (site h mK).GroundMap (change inv fix s) := by
  intro k x y hx hy
  have d : Definable M fun v => ∀ z ∈ M, z ∈ y v ↔ send π (x v) z := by
    apply Hierarchy.allValue
    apply ((first M k).mem hy.weaken).iff
    exact send_def h int hx.weaken (first M k)
  apply ((hx.mem (Term.param (site h mK).inside)).and d).congr
  intro v hv
  let S := site h mK
  have eq (p : P K) (z : V) :
      z ∈ S.code (change inv fix s p) ↔ send π (S.code p) z := by
    change z ∈ (Collapse.decode K _).val ↔ _
    rw [read,image]
    constructor
    · rintro ⟨x,mx,rfl⟩
      obtain ⟨i,j,u,rfl⟩ := as_bit s.1 ((Collapse.decode K p).row x mx)
      exact ⟨i,j,u,mx,(move_bit _ _ _ _).symm⟩
    · rintro ⟨i,j,u,m,e⟩
      exact ⟨_,m,(move_bit _ _ _ _).trans e⟩
  constructor
  · rintro ⟨m,e⟩
    obtain ⟨p,ep⟩ := (S.elements _).mp m
    rw [← ep] at e
    exact ⟨p,ep,h.extensionality (S.internal h _) (hy.closed v hv) fun z mz =>
      (eq p z).trans (e z mz).symm⟩
  · rintro ⟨p,ep,eq'⟩
    rw [← ep,← eq']
    exact ⟨S.point _,fun z _ => eq p z⟩

theorem code {p : P K} {L : V} (t : Large b L) {q : P L}
    (eq : (Collapse.decode K p).val = (Collapse.decode L q).val) :
    (Collapse.decode K (change inv fix s p)).val =
      (Collapse.decode L (change inv fix t q)).val := by
  rw [read,read]
  apply ZFSet.ext
  intro z
  rw [image,image,eq]

theorem restrict {a : V} (t : Large b a) (G : Set (P K)) :
    trace a (change inv fix s '' G) = change inv fix t '' trace a G := by
  ext p
  constructor
  · rintro ⟨_,⟨q,hq,rfl⟩,eq⟩
    refine ⟨_,⟨q,hq,?_⟩,(change inv fix t).apply_symm_apply p⟩
    have e := code inv fix t s eq
    rw [read,read,read,self] at e
    change (Collapse.decode a (change inv fix t p)).val = _
    rwa [read]
  · rintro ⟨r,⟨q,hq,eq⟩,rfl⟩
    exact ⟨_,Set.mem_image_of_mem _ hq,code inv fix t s eq⟩


end Chart

end Idempotent_Ultrafilters.Universe.Feferman
