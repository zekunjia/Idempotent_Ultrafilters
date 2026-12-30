module

public import Idempotent_Ultrafilters.FefermanPackCharts
public import Idempotent_Ultrafilters.FefermanPackGround

/-! # Reversing a chart in a transported reading table -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman.Pack

open ForcingName Collapse

variable {M : Set V} {π ρ : ℕ × ℕ → ℕ × ℕ}

theorem send_inverse (left : Function.LeftInverse π ρ) (right : Function.LeftInverse ρ π)
    (z p : V) (row : Row rows z) : Chart.send ρ p z ↔ Chart.move π z ∈ p := by
  constructor
  · rintro ⟨i,j,u,m,rfl⟩
    rwa [Chart.move_bit,Prod.mk.eta,left _]
  · obtain ⟨i,j,u,rfl⟩ := (row_iff z).mp row
    rw [Chart.move_bit]
    intro m
    exact ⟨_,_,u,m,by rw [Prod.mk.eta,right _]⟩

theorem compose_chart (x : Chart M π) (y : Chart M ρ) : Chart M (π ∘ ρ) := by
  intro k i j hi hj
  obtain ⟨u,v⟩ := y hi hj
  exact x u v

end Idempotent_Ultrafilters.Universe.Feferman.Pack
