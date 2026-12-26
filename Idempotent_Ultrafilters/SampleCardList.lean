module

public import Idempotent_Ultrafilters.SampleCard
public import Idempotent_Ultrafilters.UniverseTrackDiagonal

/-! # Enumerated options and a common bound for packed cards -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Card

open ForcingName

variable {B : Set V} {I : Type} [Preorder I] {S : Site B I}

def Offered (S : Site B I) (r : V) : Prop :=
  (∀ i, option r i ∈ S.carrier) ∧ ∀ x ∈ S.carrier, ∃ i, S.Overlap x (option r i)

theorem option_term (h : TransitiveZF B) {k : ℕ} {r : Env k → V} {i : Env k → ℕ}
    (hr : Term B r) (hi : Number B i) : Term B fun v => option (r v) (i v) :=
  ((hr.rightPart h).rightPart h).readAt hi h

theorem offered_def (h : TransitiveZF B) (S : Site B I)
    {k : ℕ} {r : Env k → V} (hr : Term B r) : Definable B fun v => Offered S (r v) := by
  unfold Offered
  apply Definable.and
  · apply allNat h
    exact (option_term h hr.weaken ((first B k).num h)).mem (Term.param S.inside)
  · apply Tower.ball h (Term.param S.inside)
    apply exNat h
    exact S.overlap_def h (first B k).weaken
      (option_term h hr.weaken.weaken ((first B (k+1)).num h))

/-- Ground coding of the card makes its decoded sequence available
to every generic filter, even if the graph field was not normalized. -/
theorem Offered.choices {r : V} (a : Offered S r) (h : TransitiveZF B) (hr : r ∈ B) :
    ∃ p : ℕ → I, (∀ i, S.code (p i) = option r i) ∧
      ∀ H, S.GroundGeneric H → ∃ i, p i ∈ H := by
  choose p ep using fun i => (S.elements _).mp (a.1 i)
  have mp : omegaGraph (fun i => S.code (p i)) ∈ B := by
    rw [show (fun i => S.code (p i)) = option r from funext ep]
    exact omegaGraph_of_term h (option_term h (Term.param hr) ((first B 0).num h))
  refine ⟨p,ep,fun _ hg => S.hit_options h hg mp ?_⟩
  intro q
  obtain ⟨i,e⟩ := a.2 _ (S.point q)
  exact ⟨i,(S.overlap_iff q (p i)).mp (by rwa [ep])⟩

/-- The options are coded by internal subsets of omega times the
carrier, so bounding all packed cards requires no enumeration of them. -/
theorem pack_bound (h : TransitiveZF B) (S : Site B I) {A : V} (ha : A ∈ B) :
    ∃ P ∈ B, ∀ a ∈ A, ∀ i : ℕ, ∀ b ∈ A, ∀ m : ℕ, ∀ p : ℕ → I,
      omegaGraph (fun k => S.code (p k)) ∈ B →
      pack a i b m (omegaGraph (fun k => S.code (p k))) ∈ P := by
  obtain ⟨C,hc,ec⟩ := Fusion.bound h h.infinity S.inside
  obtain ⟨U,hu,eu⟩ := h.power C hc
  obtain ⟨D,hd,ed⟩ := Fusion.bound h ha h.infinity
  obtain ⟨E,he,ee⟩ := Fusion.bound h hd hu
  obtain ⟨P,hp,ep⟩ := Fusion.bound h hd he
  refine ⟨P,hp,?_⟩
  intro a ma i b mb m p mp
  refine ep _ (ed _ ma _ (nat_mem_omega i)) _
    (ee _ (ed _ mb _ (nat_mem_omega m)) _ ((eu _).mpr ⟨mp,?_⟩))
  intro x hx
  obtain ⟨k,rfl⟩ := mem_omegaGraph.mp hx
  exact ec _ (nat_mem_omega k) _ (S.point (p k))

end Idempotent_Ultrafilters.Universe.Sample.Card
