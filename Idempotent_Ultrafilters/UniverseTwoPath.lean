module

public import Idempotent_Ultrafilters.UniverseTwoCode

/-! # Choosing the path internally and extracting its two unions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Two

open ForcingName Set Words

variable {M : Set V} {Z : Set ℕ} {t : Table}

theorem good_set (h : TransitiveZF M) (hz : Z ∈ reals M)
    (ht : family (Active M t) ∈ M) :
    ∃ A ∈ M, ∀ x, x ∈ A ↔ ∃ p, Good Z (Active M t) p ∧ p.code = x := by
  obtain ⟨B,hb,eb⟩ := cross_mem h (reals_mem h) (reals_mem h)
  obtain ⟨C,hc,ec⟩ := cross_mem h h.infinity hb
  have d : Definable M (fun v : Env 1 =>
      ∃ p, Inside M p ∧ Good Z (Active M t) p ∧ p.code = v 0) := by
    apply exFrame h
    intro P hp
    exact (good_def h hz ht hp).and ((hp.code h).eq (Term.var M (3 : Fin 4)))
  obtain ⟨A,ha,ea⟩ := d.separate h hc
  refine ⟨A,ha,?_⟩
  intro x
  rw [ea]
  constructor
  · exact fun ⟨_,p,_,hp,e⟩ => ⟨p,hp,e⟩
  · rintro ⟨p,hp,rfl⟩
    have hi : Inside M p := ⟨(hp.2.1 false).2.2.1,(hp.2.1 true).2.2.1⟩
    exact ⟨(ec _).mpr ⟨_,nat_mem_omega _,_,(eb _).mpr
      ⟨_,mem_family.mpr hi.1,_,mem_family.mpr hi.2,rfl⟩,rfl⟩,p,hi,hp,rfl⟩

theorem edge_set (h : TransitiveZF M) {A : V} (ha : A ∈ M)
    (ea : ∀ x, x ∈ A ↔ ∃ p, Good Z (Active M t) p ∧ p.code = x) :
    ∃ R ∈ M, ∀ p q, Good Z (Active M t) p → Good Z (Active M t) q →
      (ZFSet.pair p.code q.code ∈ R ↔ Next p q) := by
  let E (x y : V) := ∃ p, Inside M p ∧ ∃ q, Inside M q ∧
    p.code = x ∧ q.code = y ∧ Next p q
  have hd : Definable M (fun v : Env 2 => E (v 0) (v 1)) := by
    unfold E
    apply exFrame h
    intro P hp
    apply exFrame h
    intro Q hq
    exact ((hp.up.code h).eq (Term.var M (6 : Fin 8))).and
      (((hq.code h).eq (Term.var M (7 : Fin 8))).and (next_def h hp.up hq))
  obtain ⟨R,hr,er⟩ := relation_set h ha ha (R := E) hd
  refine ⟨R,hr,?_⟩
  intro p q hp hq
  rw [er]
  constructor
  · rintro ⟨x,_,y,_,⟨p',_,q',_,rfl,rfl,he⟩,e⟩
    obtain ⟨e₁,e₂⟩ := ZFSet.pair_inj.mp e
    rwa [Frame.inj e₁,Frame.inj e₂] at he
  · have ip : Inside M p := ⟨(hp.2.1 false).2.2.1,(hp.2.1 true).2.2.1⟩
    have iq : Inside M q := ⟨(hq.2.1 false).2.2.1,(hq.2.1 true).2.2.1⟩
    exact fun he => ⟨_,(ea _).mpr ⟨_,hp,rfl⟩,_,(ea _).mpr ⟨_,hq,rfl⟩,
      ⟨p,ip,q,iq,rfl,rfl,he⟩,rfl⟩

theorem union_mem (h : TransitiveZF M) {D : ℕ → Set ℕ}
    (hd : omegaGraph (fun i => real (D i)) ∈ M) :
    (⋃ i, D i) ∈ reals M := by
  have e : real (⋃ i, D i) = ZFSet.sUnion (ZFSet.range (fun i => real (D i))) := by
    ext x
    simp only [mem_real_iff,mem_iUnion,ZFSet.mem_sUnion,ZFSet.mem_range]
    constructor
    · exact fun ⟨n,⟨i,hn⟩,e⟩ => ⟨_,⟨i,rfl⟩,mem_real_iff.mpr ⟨n,hn,e⟩⟩
    · rintro ⟨_,⟨i,rfl⟩,hx⟩
      obtain ⟨n,hn,e⟩ := mem_real_iff.mp hx
      exact ⟨n,⟨i,hn⟩,e⟩
  rw [mem_reals,e]
  exact h.unions _ (Fusion.range_mem h hd)

theorem path (h : TransitiveZF M) (hc : DependentChoice M)
    (hz : Z ∈ reals M) (hi : Z.Infinite) (ht : family (Active M t) ∈ M)
    (hs : Works M t Z) : ∃ P : ℕ → Frame, (∀ n, Good Z (Active M t) (P n)) ∧
      (∀ n, Next (P n) (P (n+1))) ∧ ∀ i, (⋃ n, (P n).part i) ∈ reals M := by
  obtain ⟨A,ha,ea⟩ := good_set h hz ht
  obtain ⟨R,hr,er⟩ := edge_set h ha ea
  have serial : Serial A R := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := (ea x).mp hx
    obtain ⟨q,hq,he⟩ := advance h hz hi hs p hp
    exact ⟨_,(ea _).mpr ⟨q,hq,rfl⟩,(er p q hp hq).mpr he⟩
  obtain ⟨p,hp⟩ := initial h hz hi hs
  obtain ⟨s,hs',_,hm,he⟩ := hc _ ha _ hr serial _ ((ea _).mpr ⟨p,hp,rfl⟩)
  choose P hg eq using fun n => (ea _).mp (hm n)
  have hgraph : omegaGraph (fun n => (P n).code) ∈ M := by rwa [funext eq]
  have hv := (Site.Path.projections h hgraph).2
  obtain ⟨hl,hr'⟩ := Site.Path.projections h hv
  refine ⟨P,hg,fun n => (er _ _ (hg n) (hg (n+1))).mp ?_,?_⟩
  · rw [eq,eq]
    exact he n
  · rintro (_|_)
    · exact union_mem h hl
    · exact union_mem h hr'

end Idempotent_Ultrafilters.Universe.Two
