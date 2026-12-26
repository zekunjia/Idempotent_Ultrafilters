module

public import Idempotent_Ultrafilters.SampleCardEvents
public import Idempotent_Ultrafilters.SampleCardCodes
public import Idempotent_Ultrafilters.SampleCardList

/-! # Admissibility of a request and the outer listing -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Card

open ForcingName Set

variable {B W : Set V} {I : Type} [Preorder I] {S : Site B I} {N : SampleNames S} {z L U r : V}

def Ready (N : SampleNames S) (z L r p : V) :=
  S.Settled (mask N z r) p ∧ S.Settled L p ∧ S.Settled (answer N r) p ∧ S.Settled (digit N r) p

def Good (N : SampleNames S) (z L r : V) :=
  label r ∈ N.labels ∧ name r ∈ N.labels ∧ Offered S r ∧ ∀ k, Ready N z L r (option r k)

structure Full (N : SampleNames S) (s : ℕ → V) : Prop where
  labels : ∀ a ∈ N.labels, ∃ i, label (s i) = a
  dense : ∀ t ∈ B, Dense {p | S.code p ∈ t} → ∃ i, ∀ k, option (s i) k ∈ t

def Supply (N : SampleNames S) (U : V) :=
  ∀ a ∈ N.labels, ∀ i : ℕ, ∀ b ∈ N.labels, ∀ m : ℕ, ∀ t ∈ B,
  Dense {p | S.code p ∈ t} → ∃ r ∈ U, label r = a ∧ pos r = i ∧
    name r = b ∧ col r = m ∧ ∀ k, option r k ∈ t

theorem ready_dense (N : SampleNames S) (z L r : V) :
    Dense {p | Ready N z L r (S.code p)} := by
  intro p
  obtain ⟨a,ha,ap⟩ := S.settled_dense (mask N z r) p
  obtain ⟨b,hb,ba⟩ := S.settled_dense L a
  obtain ⟨c,hc,cb⟩ := S.settled_dense (answer N r) b
  obtain ⟨d,hd,dc⟩ := S.settled_dense (digit N r) c
  have da := (dc.trans cb).trans ba
  exact ⟨d,⟨S.settled_mono da ha,S.settled_mono (dc.trans cb) hb,
    S.settled_mono dc hc,hd⟩,da.trans ap⟩

end Idempotent_Ultrafilters.Universe.Sample.Card
