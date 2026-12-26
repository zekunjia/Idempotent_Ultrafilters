module

public import Mathlib.SetTheory.Cardinal.Regular

/-! # A regular-cardinal bound for incompatible finite partial assignments -/

@[expose] public section

namespace Idempotent_Ultrafilters

open Set Cardinal
open scoped Classical

namespace Assignments

variable {Q I V : Type} {c : Cardinal.{0}}

theorem large_piece (hc : c.IsRegular) (hi : #I < c)
    {A : Set Q} (ha : c ≤ #A) (T : I → Set Q) (h : ∀ p ∈ A, ∃ i, p ∈ T i) :
    ∃ i, c ≤ #(T i) := by
  by_contra! hn
  have hsub : A ⊆ ⋃ i, T i := fun p hp => mem_iUnion.mpr (h p hp)
  exact (card_iUnion_lt_iff_forall_of_isRegular hc hi |>.mpr hn).not_ge
    (ha.trans (mk_le_mk_of_subset hsub))

variable {graph : Q → Finset (I × V)} {B : I → Set V}

/-- Two different conditions in a large antichain assign different
values at some common coordinate. A shared finite set of assignments
therefore misses at least one coordinate of each condition. -/
def Conflict (graph : Q → Finset (I × V)) (A : Set Q) :=
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
    ∃ i a b, (i,a) ∈ graph p ∧ (i,b) ∈ graph q ∧ a ≠ b

theorem new_pair {A : Set Q} (h : Conflict graph A)
    (hs : ∀ p i a b, (i,a) ∈ graph p → (i,b) ∈ graph p → a = b)
    (ha : A.Infinite) (s : Finset (I × V)) (he : ∀ q ∈ A, s ⊆ graph q)
    (p : Q) (hp : p ∈ A) :
    ∀ q ∈ A, ∃ t : ↥(graph p), ∃ b, (t.val.1,b) ∈ graph q ∧ (t.val.1,b) ∉ s := by
  intro q hq
  by_cases e : p = q
  · subst q
    obtain ⟨r,hr,hrp⟩ := (ha.sdiff (finite_singleton p)).nonempty
    obtain ⟨i,a,b,hu,hv,hn⟩ := h p hp r hr (Ne.symm hrp)
    exact ⟨⟨(i,a),hu⟩,a,hu,fun hm => hn (hs r i a b (he r hr hm) hv)⟩
  obtain ⟨i,a,b,hu,hv,hn⟩ := h p hp q hq e
  exact ⟨⟨(i,a),hu⟩,b,hv,fun hm => hn (hs p i a b hu (he p hp hm))⟩

theorem increase (hc : c.IsRegular) (hb : ∀ i, #(B i) < c)
    (ht : ∀ p i a, (i,a) ∈ graph p → a ∈ B i)
    (hs : ∀ p i a b, (i,a) ∈ graph p → (i,b) ∈ graph p → a = b)
    {A : Set Q} (h : Conflict graph A) (ha : c ≤ #A)
    (s : Finset (I × V)) (he : ∀ q ∈ A, s ⊆ graph q) :
    ∃ t ∉ s, c ≤ #({q ∈ A | t ∈ graph q} : Set Q) := by
  have hin : A.Infinite := fun hf =>
    (mk_lt_aleph0_iff.mpr hf).not_ge (hc.aleph0_le.trans ha)
  obtain ⟨p,hp⟩ := hin.nonempty
  let T (u : ↥(graph p)) := {q ∈ A | ∃ b, (u.val.1,b) ∈ graph q ∧ (u.val.1,b) ∉ s}
  obtain ⟨u,hu⟩ := large_piece hc (mk_lt_aleph0.trans_le hc.aleph0_le) ha T
    fun q hq => by
      obtain ⟨t,ht⟩ := new_pair h hs hin s he p hp q hq
      exact ⟨t,hq,ht⟩
  let U (a : B u.val.1) := {q ∈ A | (u.val.1,a.val) ∈ graph q ∧ (u.val.1,a.val) ∉ s}
  obtain ⟨a,ha'⟩ := large_piece hc (hb u.val.1) hu U fun q ⟨hq,b,hb',hn⟩ =>
    ⟨⟨b,ht q _ _ hb'⟩,hq,hb',hn⟩
  obtain ⟨q,hq⟩ := mk_ne_zero_iff.mp (hc.pos.trans_le ha').ne'
  exact ⟨_,hq.2.2,ha'.trans (mk_le_mk_of_subset fun _ e => ⟨e.1,e.2.1⟩)⟩

theorem chain_condition (hc : c.IsRegular) (hu : ℵ₀ < c) (hb : ∀ i, #(B i) < c)
    (ht : ∀ p i a, (i,a) ∈ graph p → a ∈ B i)
    (hs : ∀ p i a b, (i,a) ∈ graph p → (i,b) ∈ graph p → a = b)
    {A : Set Q} (h : Conflict graph A) : #A < c := by
  by_contra! hA
  let T (n : ℕ) := {p ∈ A | (graph p).card = n}
  obtain ⟨n,hn⟩ := large_piece hc (mk_nat.trans_lt hu) hA T
    (fun p hp => ⟨_,hp,rfl⟩)
  have aux (m : ℕ) : ∃ s : Finset (I × V), s.card = m ∧
      ∃ D ⊆ T n, c ≤ #D ∧ ∀ p ∈ D, s ⊆ graph p := by
    induction m with
    | zero => exact ⟨∅,rfl,T n,Subset.rfl,hn,fun _ _ => Finset.empty_subset _⟩
    | succ m ih =>
      obtain ⟨s,hcard,D,hd,hD,hsub⟩ := ih
      have h' : Conflict graph D := fun p hp q hq => h p (hd hp).1 q (hd hq).1
      obtain ⟨t,hn',he⟩ := increase hc hb ht hs h' hD s hsub
      exact ⟨insert t s,by rw [Finset.card_insert_of_notMem hn',hcard],
        {q ∈ D | t ∈ graph q},fun _ e => hd e.1,he,
        fun q e => Finset.insert_subset e.2 (hsub q e.1)⟩
  obtain ⟨s,hcard,D,hd,hD,hsub⟩ := aux (n+1)
  obtain ⟨p,hp⟩ := mk_ne_zero_iff.mp (hc.pos.trans_le hD).ne'
  have e := Finset.card_le_card (hsub p hp)
  rw [hcard,(hd hp).2] at e
  exact Nat.not_succ_le_self _ e

end Assignments

end Idempotent_Ultrafilters
