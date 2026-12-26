module

public import Idempotent_Ultrafilters.UniverseFresh

/-! # Dense decision of a coded name for a real -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

namespace Bits

variable {M : Set V} {k : ℕ} {t : V} {a : Env k → Set ℕ} {i : Env k → ℕ}

/-- An occurrence is enough; the code need not be closed under strengthening. -/
def Says (M : Set V) (t : V) (n : ℕ) (A : Set ℕ) :=
  ∃ B ∈ reals M, B.Infinite ∧ (A \ B).Finite ∧ ZFSet.pair (nat n) (real B) ∈ t

def Settled (M : Set V) (t : V) (n : ℕ) (A : Set ℕ) :=
  Says M t n A ∨ ∀ B ∈ reals M, B.Infinite → (B \ A).Finite → ¬ Says M t n B

theorem says_def (h : TransitiveZF M) (ht : t ∈ M) (hi : Number M i) (ha : RealTerm M a) :
    Definable M fun v => Says M t (i v) (a v) := by
  unfold Says
  apply exReal h
  have b := (first M k).toReal h
  exact (infinite_def h b).and ((almost_def h ha.weaken b).and
    ((hi.lift.pair b h).mem (Term.param ht)))

theorem settled_def (h : TransitiveZF M) (ht : t ∈ M) (hi : Number M i) (ha : RealTerm M a) :
    Definable M fun v => Settled M t (i v) (a v) := by
  apply (says_def h ht hi ha).or
  apply FilterTest.forallReal h
  have b := (first M k).toReal h
  exact (infinite_def h b).imp ((almost_def h b ha.weaken).imp
    (says_def h ht hi.lift b).neg)

theorem finite_trans {A B C : Set ℕ} (e : (A \ B).Finite) (f : (B \ C).Finite) :
    (A \ C).Finite := by
  apply (e.union f).subset
  rintro n ⟨hn,hh⟩
  by_cases he : n ∈ B
  · exact Or.inr ⟨he,hh⟩
  exact Or.inl ⟨hn,he⟩

theorem settled_mono {A B : Set ℕ} {n : ℕ} (e : (B \ A).Finite)
    (hs : Settled M t n A) : Settled M t n B := by
  rcases hs with ⟨C,hc,hi,hf,hh⟩ | h
  · exact Or.inl ⟨C,hc,hi,finite_trans e hf,hh⟩
  exact Or.inr fun C hc hi hf => h C hc hi (finite_trans hf e)

theorem dense_one (M : Set V) (t : V) (n : ℕ) (A : Set ℕ) (ha : A ∈ reals M)
    (hi : A.Infinite) :
    ∃ B ∈ reals M, B.Infinite ∧ (B \ A).Finite ∧ Settled M t n B := by
  by_cases e : ∃ B ∈ reals M, B.Infinite ∧ (B \ A).Finite ∧ Says M t n B
  · obtain ⟨B,hb,hj,hf,he⟩ := e
    exact ⟨B,hb,hj,hf,Or.inl he⟩
  exact ⟨A,ha,hi,by simp,Or.inr (fun B hb hj hf he => e ⟨B,hb,hj,hf,he⟩)⟩

theorem dense_all (h : TransitiveZF M) (hc : DependentChoice M) (ht : t ∈ M)
    (p : Reservoir M) : ∃ q ≤ p, ∀ n, Settled M t n q.val := by
  have hp := settled_def h ht ((first M 1).num h) ((Term.var M (1 : Fin 2)).toReal h)
  obtain ⟨s,hs,he,hi,hd,hp'⟩ :=
    fusion h hc (P := Settled M t) hp (dense_one M t) p.mem p.inf
  obtain ⟨B,hb,hj,hf⟩ := diagonal h hs hi hd
  exact ⟨⟨B,hb,hj⟩,by have v := hf 0; rw [he] at v; exact v,fun n => settled_mono (hf _) (hp' n)⟩

def value (t : V) (G : Set (Reservoir M)) : Set ℕ :=
  {n | ∃ p ∈ G, ZFSet.pair (nat n) (real p.val) ∈ t}

theorem settled_value {G : Set (Reservoir M)} (hg : Generic G) {p} (hp : p ∈ G)
    (e : ∀ n, Settled M t n p.val) :
    value t G = {n | Says M t n p.val} := by
  ext n
  constructor
  · rintro ⟨q,hq,he⟩
    obtain ⟨r,_,h1,h2⟩ := hg.1.common hp hq
    exact (e n).resolve_right (fun h =>
      h _ r.mem r.inf h1 ⟨_,q.mem,q.inf,h2,he⟩)
  · rintro ⟨B,hb,hi,hf,he⟩
    exact ⟨⟨B,hb,hi⟩,hg.1.upward hp hf,he⟩

theorem no_new (h : TransitiveZF M) (hc : DependentChoice M)
    {G : Set (Reservoir M)} (hg : Generic G) (ht : t ∈ M) : value t G ∈ reals M := by
  have hs : Definable M fun v : Env 1 => ∀ n, Settled M t n (asReal (v 0)) :=
    allNat h _ (settled_def h ht ((first M 1).num h) ((first M 0).toReal h).weaken)
  obtain ⟨p,hp,e⟩ := hg.hit h (fun A => ∀ n, Settled M t n A) hs (dense_all h hc ht)
  rw [settled_value hg hp e]
  have ha : RealTerm M (fun _ : Env 1 => p.val) := Term.param p.mem
  exact (realAbstraction h (fun _ : Env 0 => fun n => Says M t n p.val)
    (says_def h ht ((first M 0).num h) ha)).closed Fin.elim0 (fun i => Fin.elim0 i)

end Bits

end Idempotent_Ultrafilters.Universe
