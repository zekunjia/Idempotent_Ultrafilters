module

public import Idempotent_Ultrafilters.LambdaPrefix
public import Idempotent_Ultrafilters.LambdaRegister

/-! # Open tests on the internal binary sequences -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

variable (C : Frame indexed)

def Along (p : C.Num) (X : C.Real) :=
  ∀ i, C.LT i (C.len p) → C.read X i = C.bit p i

def Bits (X : C.Real) := ∀ i, C.LE (C.read X i) (C.succ C.zero)

def Hits (X : C.Real) (P : C.Num → Prop) := ∃ p, C.Along p X ∧ P p

def Up (P : C.Num → Prop) := ∀ ⦃p q⦄, C.Prefix p q → P p → P q

def Dense (P : C.Num → Prop) := ∀ p, ∃ q, C.Prefix p q ∧ P q

variable {C} {p q : C.Num} {P Q : C.Num → Prop} {X : C.Real}

theorem Along.shorten (a : C.Along q X) (d : C.Prefix p q) : C.Along p X := by
  obtain ⟨l,h⟩ := (C.prefix_iff _ _).mp d
  exact fun i e => (a i (e.of_le l)).trans (h i e).symm

theorem Along.compare (a : C.Along p X) (b : C.Along q X) (l : C.LE (C.len p) (C.len q)) :
    C.Prefix p q :=
  (C.prefix_iff _ _).mpr ⟨l,fun i e => (a i e).symm.trans (b i (e.of_le l))⟩

theorem Hits.inter (a : C.Hits X P) (b : C.Hits X Q) (u : C.Up P) (v : C.Up Q) :
    C.Hits X fun p => P p ∧ Q p := by
  obtain ⟨p,hp,a⟩ := a
  obtain ⟨q,hq,b⟩ := b
  rcases C.le_total (C.len p) (C.len q) with e|e
  · exact ⟨q,hq,u (hp.compare hq e) a,b⟩
  · exact ⟨p,hp,a,v (hq.compare hp e) b⟩

theorem Dense.inter (d : C.Dense P) (e : C.Dense Q) (u : C.Up P) :
    C.Dense fun p => P p ∧ Q p := by
  intro p
  obtain ⟨q,hq,a⟩ := d p
  obtain ⟨r,hr,b⟩ := e q
  exact ⟨r,hq.trans hr,u hr a,b⟩

theorem Up.inter (u : C.Up P) (v : C.Up Q) : C.Up fun p => P p ∧ Q p :=
  fun _ _ e h => ⟨u e h.1,v e h.2⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
