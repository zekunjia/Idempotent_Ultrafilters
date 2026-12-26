module

public import Idempotent_Ultrafilters.RawClosed

/-! # Coded descending sequences meeting countably many requirements -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)
  {R : ℕ → V → Prop}

/-- Each state records both the stage and the current condition. -/
def Transition (R : ℕ → V → Prop) (x y : V) :=
  ∃ n : ℕ, ∃ p ∈ S.carrier, ∃ q ∈ S.carrier,
    x = ZFSet.pair (nat n) p ∧ y = ZFSet.pair (nat (n+1)) q ∧
      S.refines q p ∧ R n q

theorem transition_def (h : TransitiveZF M)
    (hr : Definable M (fun v : Env 2 => R (num (v 0)) (v 1))) :
    Definable M (fun v : Env 2 => S.Transition R (v 0) (v 1)) := by
  unfold Transition
  apply exNat h
  apply Tower.bex h (Term.param S.inside)
  apply Tower.bex h (Term.param S.inside)
  have hn := ((first M 2).num h).lift.lift
  have hp := (first M 3).weaken
  have hq := first M 4
  have hx := (first M 1).weaken.weaken.weaken
  have hy := (Term.var M (1 : Fin 2)).weaken.weaken.weaken
  exact (hx.eq (hn.pair hp h)).and ((hy.eq ((Number.succ hn h).pair hq h)).and
    ((S.test hq hp).and (hr.reindex (Fin.cons (2 : Fin 5) (fun _ : Fin 1 => 0)))))

/-- Pointed dependent choice constructs a chain *in* the model. No
external enumeration of its dense sets enters this construction. -/
theorem descending_sequence (h : TransitiveZF M) (hc : DependentChoice M)
    (hr : Definable M (fun v : Env 2 => R (num (v 0)) (v 1)))
    (hd : ∀ n (p : P), ∃ q ≤ p, R n (S.code q)) (p : P) :
    ∃ s : ℕ → P, omegaGraph (fun i => S.code (s i)) ∈ M ∧ s 0 = p ∧
      ∀ i, s (i+1) ≤ s i ∧ R i (S.code (s (i+1))) := by
  obtain ⟨A,ha,hA⟩ := cross_mem h h.infinity S.inside
  have state (z : V) : z ∈ A ↔ ∃ n : ℕ, ∃ q : P, z = ZFSet.pair (nat n) (S.code q) := by
    rw [hA]
    constructor
    · rintro ⟨x,hx,y,hy,rfl⟩
      obtain ⟨n,rfl⟩ := mem_omega.mp hx
      obtain ⟨q,rfl⟩ := (S.elements _).mp hy
      exact ⟨n,q,rfl⟩
    · rintro ⟨n,q,rfl⟩
      exact ⟨_,nat_mem_omega n,_,S.point q,rfl⟩
  obtain ⟨D,hD,hpair⟩ := relation_set h ha ha (R := S.Transition R) (S.transition_def h hr)
  have ht : Serial A D := by
    intro x hx
    obtain ⟨n,q,rfl⟩ := (state _).mp hx
    obtain ⟨r,hle,he⟩ := hd n q
    have hy := (state _).mpr ⟨n+1,r,rfl⟩
    exact ⟨_,hy,(hpair _).mpr ⟨_,hx,_,hy,
      ⟨n,_,S.point q,_,S.point r,rfl,rfl,(S.law _ _).mpr hle,he⟩,rfl⟩⟩
  obtain ⟨u,hu,h0,hm,hstep⟩ := hc A ha D hD ht _ ((state _).mpr ⟨0,p,rfl⟩)
  choose k s he using fun i => (state _).mp (hm i)
  have hz := ZFSet.pair_inj.mp ((he 0).symm.trans h0)
  have next (i : ℕ) : k (i+1) = k i + 1 ∧ s (i+1) ≤ s i ∧ R (k i) (S.code (s (i+1))) := by
    obtain ⟨x,_,y,_,⟨n,a,_,b,_,hx,hy,hle,hr'⟩,e⟩ := (hpair _).mp (hstep i)
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    rw [he,ZFSet.pair_inj,nat_inj.eq_iff] at hx hy
    obtain ⟨rfl,rfl⟩ := hx
    obtain ⟨hk,rfl⟩ := hy
    exact ⟨hk,(S.law _ _).mp hle,hr'⟩
  have index (i) : k i = i := by
    induction i with
    | zero => exact nat_inj hz.1
    | succ i ih => rw [(next i).1,ih]
  have hu' := Fusion.range_mem h hu
  have eq : u = fun i => ZFSet.pair (nat i) (S.code (s i)) := funext fun i => by rw [he,index]
  rw [eq] at hu'
  exact ⟨s,hu',S.inj hz.2,fun i => by simpa only [index] using (next i).2⟩

theorem closed_dense (h : TransitiveZF M) (hc : DependentChoice M) (hcl : S.Closed)
    (hr : Definable M (fun v : Env 2 => R (num (v 0)) (v 1)))
    (hd : ∀ n (p : P), ∃ q ≤ p, R n (S.code q))
    (hm : ∀ n (p q : P), q ≤ p → R n (S.code p) → R n (S.code q)) :
    Dense {p : P | ∀ n, R n (S.code p)} := by
  intro p
  obtain ⟨s,hs,h0,hstep⟩ := S.descending_sequence h hc hr hd p
  obtain ⟨q,hq⟩ := hcl s hs (fun i => (hstep i).1)
  exact ⟨q,fun n => hm n _ q (hq _) (hstep n).2,h0 ▸ hq 0⟩

theorem meet_sequence (h : TransitiveZF M) (hc : DependentChoice M) (hcl : S.Closed)
    {G : Set P} (hg : S.GroundGeneric G)
    (hr : Definable M (fun v : Env 2 => R (num (v 0)) (v 1)))
    (hd : ∀ n (p : P), ∃ q ≤ p, R n (S.code q))
    (hm : ∀ n (p q : P), q ≤ p → R n (S.code p) → R n (S.code q)) :
    ∃ p ∈ G, ∀ n, R n (S.code p) := by
  have hall : Definable M (fun v : Env 1 => ∀ n, R n (v 0)) := allNat h _ hr
  obtain ⟨t,ht,he⟩ := hall.separate h S.inside
  have hd' := S.closed_dense h hc hcl hr hd hm
  have eq (p : P) : S.code p ∈ t ↔ ∀ n, R n (S.code p) :=
    (he _).trans (and_iff_right (S.point p))
  obtain ⟨p,hp,hp'⟩ := hg.2 t ht (by
    intro q
    obtain ⟨r,hr',hle⟩ := hd' q
    exact ⟨r,(eq r).mpr hr',hle⟩)
  exact ⟨p,hp,(eq p).mp hp'⟩

end Idempotent_Ultrafilters.Universe.Site
