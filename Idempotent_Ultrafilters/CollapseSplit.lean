module

public import Idempotent_Ultrafilters.CollapseSplitOrder

/-! # Ground definability of the product decomposition of the collapse -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName

variable {M : Set V} {K a b : V} {k : ℕ}

namespace Split

def Slice (M : Set V) (a p q : V) :=
  ∀ z ∈ M, z ∈ q ↔ z ∈ p ∧ Row a z

theorem slice_def (h : TransitiveZF M) (ha : a ∈ M)
    {x y : Env k → V} (hx : Term M x) (hy : Term M y) :
    Definable M (fun v => Slice M a (x v) (y v)) := by
  unfold Slice
  apply Hierarchy.allValue
  have z := first M k
  exact (z.mem hy.weaken).iff ((z.mem hx.weaken).and (row_def h ha z))

theorem slice_iff (h : TransitiveZF M) (ha : a ∈ M) {p : Condition K} {q : V} (hq : q ∈ M) :
    Slice M a p.val q ↔ (p.restrict a).val = q := by
  constructor
  · exact fun hs => h.extensionality ((p.restrict a).mem h ha) hq fun z hz =>
      (p.mem_restrict z).trans (hs z hz).symm
  · rintro rfl z _
    exact p.mem_restrict z

theorem graph (h : TransitiveZF M) (hk : K ∈ M) (ha : a ∈ M) (hb : b ∈ M)
    (e : K = a ∪ b) (hd : ∀ X ∈ a, X ∉ b)
    {x y : Env k → V} (hx : Term M x) (hy : Term M y) :
    Definable M (fun v => ∃ p : P K, (decode K p).val = x v ∧
      ZFSet.pair (decode a (splitIso e hd p).1).val (decode b (splitIso e hd p).2).val = y v) := by
  have ht : Definable M (fun v => ∃ u ∈ M, ∃ t ∈ M, Slice M a (x v) u ∧
      Slice M b (x v) t ∧ ZFSet.pair u t = y v) := by
    apply Hierarchy.exValue
    apply Hierarchy.exValue
    have u := (first M k).weaken
    have t := first M (k+1)
    exact (slice_def h ha hx.weaken.weaken u).and
      ((slice_def h hb hx.weaken.weaken t).and ((u.pair t h).eq hy.weaken.weaken))
  apply ((condition_def h hk hx).and ht).congr
  intro v _
  simp only [left,right]
  constructor
  · rintro ⟨⟨p,ep⟩,u,hu,t,ht,hs,hw,eq⟩
    rw [← ep] at hs hw
    obtain rfl := (slice_iff h ha hu).mp hs
    obtain rfl := (slice_iff h hb ht).mp hw
    exact ⟨(decode K).symm p,by rwa [Equiv.apply_symm_apply],by rwa [Equiv.apply_symm_apply]⟩
  · rintro ⟨p,ep,eq⟩
    rw [← ep]
    exact ⟨⟨_,rfl⟩,_,((decode K p).restrict a).mem h ha,_,((decode K p).restrict b).mem h hb,
      fun z _ => Condition.mem_restrict _ _,fun z _ => Condition.mem_restrict _ _,eq⟩

theorem traces (e : K = a ∪ b) (hd : ∀ X ∈ a, X ∉ b)
    (G : Set (P K)) (hg : IsFilter G) :
    Prod.fst '' (splitIso e hd '' G) = trace a G ∧
    Prod.snd '' (splitIso e hd '' G) = trace b G := by
  have sa : a ⊆ K := by rw [e]; exact fun _ ha => ZFSet.mem_union.mpr (.inl ha)
  have sb : b ⊆ K := by rw [e]; exact fun _ hb => ZFSet.mem_union.mpr (.inr hb)
  rw [Set.image_image,Set.image_image]
  exact ⟨project sa _ (left e hd) hg,project sb _ (right e hd) hg⟩

end Split

theorem split (h : TransitiveZF M) (hk : K ∈ M) (ha : a ∈ M) (hb : b ∈ M)
    (eu : K = a ∪ b) (hd : ∀ X ∈ a, X ∉ b) :
    ∃ e : P K ≃o P a × P b,
      (∀ {k : ℕ} {x y : Env k → V}, Term M x → Term M y →
        Definable M (fun v => ∃ p : P K, (decode K p).val = x v ∧
          ZFSet.pair (decode a (e p).1).val (decode b (e p).2).val = y v)) ∧
      ∀ G : Set (P K), IsFilter G → Prod.fst '' (e '' G) = trace a G ∧
        Prod.snd '' (e '' G) = trace b G :=
  ⟨Split.splitIso eu hd,fun hx hy => Split.graph h hk ha hb eu hd hx hy,Split.traces eu hd⟩

end Idempotent_Ultrafilters.Universe.Collapse
