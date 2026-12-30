module

public import Idempotent_Ultrafilters.FefermanToggle

/-! # No free ultrafilter in the finite-stage real model -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman

open ForcingName Collapse
open Collapse.Block (entry)

variable {M : Set V} {G H : Set (P rows)} {K D a : V} {h : TransitiveZF M}

theorem Toggle.fixes (i : ℕ) (D : V) (p : P K)
    (hs : ∀ n y, entry (alphabet i) n y ∈ (Collapse.decode K p).val → nat n ∉ D) :
    Toggle.change i D K p = p := by
  apply (Collapse.decode K).injective
  rw [Toggle.read]
  have e (z : V) (hz : z ∈ (Collapse.decode K p).val) : Toggle.move i D z = z := by
    obtain ⟨X,_,j,hj,y,_,rfl⟩ := (Collapse.decode K p).row z hz
    obtain ⟨n,rfl⟩ := mem_omega.mp hj
    have ne : ¬ (X = alphabet i ∧ nat n ∈ D) := by
      rintro ⟨rfl,hn⟩
      exact hs n y hz hn
    rw [Toggle.move_pair,Toggle.swap,ite_eq_right]
    simpa only [leftPart_pair,rightPart_pair] using ne
  apply Condition.inj
  apply ZFSet.ext
  intro z
  rw [Toggle.image]
  exact ⟨fun ⟨t,ht,eq⟩ => eq ▸ (e t ht).symm ▸ ht,fun hz => ⟨z,hz,e z hz⟩⟩

theorem Toggle.avoids {i : ℕ} (hi : alphabet i ∉ a) (D : V) (G : Set (P rows)) :
    trace a (Toggle.change i D rows '' G) = trace a G := by
  rw [Toggle.restrict]
  have f (p : P a) : Toggle.change i D a p = p := by
    apply Toggle.fixes
    intro n y e
    obtain ⟨X,hx,_,_,_,_,eq⟩ := (Collapse.decode a p).row _ e
    exact (hi ((ZFSet.pair_inj.mp (ZFSet.pair_inj.mp eq).1).1 ▸ hx)).elim
  ext p
  exact ⟨fun ⟨q,hq,e⟩ => ((f q).symm.trans e) ▸ hq,fun hp => ⟨p,hp,f p⟩⟩

def realAt (i : ℕ) {K : V} (G : Set (P K)) : Set ℕ :=
  {n | Coin.Seen (alphabet i) G n ZFSet.omega}

theorem realAt_name (h : TransitiveZF M) (mk : K ∈ M) (i : ℕ) :
    ∃ u ∈ M, ∀ G, (site h mk).GroundGeneric G →
      (site h mk).value G u = real (realAt i G) := by
  let S := site h mk
  have mx : alphabet i ∈ M := h.pairing _ (nat_mem_model h i) _ h.infinity
  let Q (p n : V) := ZFSet.pair (ZFSet.pair (alphabet i) n) ZFSet.omega ∈ p
  have d : Definable M fun v : Env 2 => Q (v 0) (v 1) :=
    (((Term.param mx).pair (first M 0).weaken h).pair (Term.param h.infinity) h).mem (first M 1)
  obtain ⟨t,mt,et⟩ := relation_set h S.inside h.infinity d
  obtain ⟨u,mu,eu⟩ := read_name h mk mk mt
  refine ⟨u,mu,fun G hg => ZFSet.ext fun z => ?_⟩
  rw [eu G hg.1.inhabited,mem_real_iff]
  constructor
  · rintro ⟨p,hp,_,hz,he⟩
    obtain ⟨n,rfl⟩ := mem_omega.mp hz
    obtain ⟨_,_,_,_,q,eq⟩ := (et _).mp he
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    exact ⟨n,⟨p,hp,q⟩,rfl⟩
  · rintro ⟨n,⟨p,hp,q⟩,rfl⟩
    exact ⟨p,hp,(Collapse.decode K p).row,nat_mem_omega n,
      (et _).mpr ⟨_,S.point p,_,nat_mem_omega n,q,rfl⟩⟩

theorem realAt_mem (hg : (cohen h).GroundGeneric G) (i : ℕ) :
    realAt i G ∈ reals (model h G) := by
  let a : V := {alphabet i}
  have fa : FiniteV a := FiniteV.empty.insert _
  have sa : a ⊆ rows := by
    intro z hz
    obtain rfl := ZFSet.mem_singleton.mp hz
    exact ZFSet.mem_range.mpr ⟨i,rfl⟩
  have mg := stage_generic h hg fa sa
  obtain ⟨u,mu,eu⟩ := realAt_name h (stage_mem h fa sa) i
  have eq : realAt i G = realAt i (trace a G) := by
    ext n
    constructor
    · rintro ⟨p,hp,e⟩
      let r := (Collapse.decode rows p).restrict a
      let q := (Collapse.decode a).symm r
      have dq : Collapse.decode a q = r := Equiv.apply_symm_apply _ _
      refine ⟨q,(mem_trace sa hg.1 _).mpr ⟨p,hp,?_⟩,?_⟩
      · rw [dq]
        exact fun _ m => (ZFSet.mem_sep.mp m).1
      · rw [dq]
        exact ZFSet.mem_sep.mpr ⟨e,_,ZFSet.mem_singleton.mpr rfl,_,nat_mem_omega n,_,
          ZFSet.mem_pair.mpr (.inr rfl),rfl⟩
    · rintro ⟨q,⟨p,hp,eq⟩,e⟩
      exact ⟨p,hp,by rwa [← eq]⟩
  rw [eq]
  exact finite_real h hg fa sa (((site h (stage_mem h fa sa)).mem_ext _ _).mpr ⟨u,mu,eu _ mg⟩)

theorem toggle_opposite (hg : (cohen h).GroundGeneric G) (i n : ℕ) (md : D ∈ M) (hn : nat n ∈ D) :
    n ∈ realAt i (Toggle.change i D rows '' G) ↔ n ∉ realAt i G := by
  let f := Toggle.change i D rows
  have toggled (p : P rows) (y : V)
      (he : entry (alphabet i) n y ∈ (Collapse.decode rows p).val) :
      entry (alphabet i) n (Toggle.swap i D (ZFSet.pair (alphabet i) (nat n)) y) ∈
        (Collapse.decode rows (f p)).val := by
    rw [Toggle.read,Toggle.image]
    exact ⟨_,he,Toggle.move_pair _ _ _ _⟩
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,e⟩ m
    obtain ⟨q,hq,hq'⟩ := m
    have hq'' := toggled q ZFSet.omega hq'
    have flip := (Toggle.view hg i md).generic
    have e' := Coin.single flip.1 (X := alphabet i) (i := n)
      ⟨_,Set.mem_image_of_mem _ hp,e⟩ ⟨_,Set.mem_image_of_mem _ hq,hq''⟩
    simp [Toggle.swap,hn,(omega_ne i).symm] at e'
  · intro ne
    obtain ⟨p,hp,y,hy,e⟩ := Coin.total h (rows_mem h) (ZFSet.mem_range.mpr ⟨i,rfl⟩)
      (ZFSet.mem_pair.mpr (.inr rfl)) hg n
    rcases ZFSet.mem_pair.mp hy with rfl|rfl
    · refine ⟨_,Set.mem_image_of_mem _ hp,?_⟩
      simpa [Toggle.swap,hn] using toggled p (nat i) e
    · exact (ne ⟨p,hp,e⟩).elim

theorem spare (ha : block a) : ∃ i, alphabet i ∉ a := by
  by_contra! he
  exact (Set.infinite_range_of_injective alphabet_inj)
    (Set.Finite.subset ha.1 (by rintro _ ⟨n,rfl⟩; exact he n))

theorem unseen_tail (hg : (cohen h).GroundGeneric G) {U : Mixed.Family}
    (mu : family U ∈ model h G) :
    ∃ i b J, View h G J ∧ (realAt i J ∈ U ↔ realAt i G ∈ U) ∧
      ∀ n : ℕ, b ≤ n → (n ∈ realAt i J ↔ n ∉ realAt i G) := by
  let S := cohen h
  obtain ⟨a,ha,v,mv,fv,ev⟩ := supported_name hg (View.start hg) mu
  obtain ⟨i,hi⟩ := spare ha
  obtain ⟨u,mU,eu⟩ := realAt_name h (rows_mem h) i
  obtain ⟨p,hp,keep⟩ := force_neighborhood S h hg (.mem 0 1 : Formula 2)
    (a := args v u) (Definable.cons_mem mU (fun _ => mv))
  obtain ⟨b,hb⟩ := Block.bound (Collapse.decode rows p)
  let D := ZFSet.omega \ nat b
  have md := internal_diff h h.infinity (nat_mem_model h b)
  let J := Toggle.change i D rows '' G
  have j : View h G J := Toggle.view hg i md
  have jp : p ∈ J := by
    refine ⟨p,hp,Toggle.fixes i D p ?_⟩
    intro n y e
    simp [D,hb _ _ _ e]
  have eq := keep J j.generic jp
  change S.value J u ∈ S.value J v ↔ S.value G u ∈ S.value G v at eq
  rw [eu _ j.generic,eu _ hg,fv j (View.start hg) (Toggle.avoids hi D G),ev,
    mem_family,mem_family] at eq
  exact ⟨i,b,J,j,eq,fun n hn => toggle_opposite hg i n md (by simp [D,hn])⟩

theorem no_free (hg : (cohen h).GroundGeneric G) : ¬ HasFree (model h G) := by
  rintro ⟨U,mu,free⟩
  obtain ⟨i,_,J,j,eq,flip⟩ := unseen_tail hg mu
  have inJ := realAt_mem j.generic i
  rw [j.same] at inJ
  exact opposite (zf h hg) free inJ (realAt_mem hg i) eq flip

end Idempotent_Ultrafilters.Universe.Feferman
