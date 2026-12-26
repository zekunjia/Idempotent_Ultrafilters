module

public import Idempotent_Ultrafilters.RelAnalyticTree

/-!
# Pointwise finite tests on two sets and a numerical witness

A bound for the coordinates inspected by a test may depend on the triple being
tested. This permits nested lookups, including lookups at indices read from
the witness itself. Universal conjunction preserves closedness, not locality.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Analytic

open ForcingName

variable {M : Set V}

abbrev Reading (α : Type*) := Set ℕ → Set ℕ → (ℕ → ℕ) → α

/-- Each input admits a finite prefix fixing the output of the reading. -/
def Locally {α : Type*} (f : Reading α) : Prop :=
  ∀ X Y z, ∃ n : ℕ, ∀ B C w,
    (∀ i < n, (i ∈ B ↔ i ∈ X) ∧ (i ∈ C ↔ i ∈ Y) ∧ w i = z i) →
      f B C w = f X Y z

namespace Locally

variable {α β γ : Type*} {f : Reading α} {g : Reading β}

theorem const (a : α) : Locally fun _ _ _ => a :=
  fun _ _ _ => ⟨0,fun _ _ _ _ => rfl⟩

/-- A first reading can be used to decide which second reading to make. -/
theorem bind (hf : Locally f) {t : α → Reading β} (ht : ∀ i, Locally (t i)) :
    Locally fun X Y z => t (f X Y z) X Y z := by
  intro X Y z
  obtain ⟨m,hm⟩ := hf X Y z
  obtain ⟨n,hn⟩ := ht (f X Y z) X Y z
  refine ⟨max m n,?_⟩
  intro B C w h
  change t (f B C w) B C w = t (f X Y z) X Y z
  rw [hm B C w (fun i hi => h i (hi.trans_le (le_max_left _ _)))]
  exact hn B C w fun i hi => h i (hi.trans_le (le_max_right _ _))

theorem map (hf : Locally f) (t : α → β) : Locally fun X Y z => t (f X Y z) :=
  hf.bind (t := fun i _ _ _ => t i) (fun i => const (t i))

theorem map₂ (hf : Locally f) (hg : Locally g) (t : α → β → γ) :
    Locally fun X Y z => t (f X Y z) (g X Y z) :=
  hf.bind (t := fun i X Y z => t i (g X Y z)) (fun i => hg.map (t i))

theorem read {i : Reading ℕ} (hi : Locally i) :
    Locally fun X Y z => z (i X Y z) := by
  apply hi.bind (t := fun n _ _ z => z n)
  exact fun n _ _ _ => ⟨n+1,fun _ _ _ e => (e n (Nat.lt_succ_self n)).2.2⟩

theorem left {i : Reading ℕ} (hi : Locally i) :
    Locally fun X Y z => i X Y z ∈ X := by
  apply hi.bind (t := fun n X _ _ => n ∈ X)
  exact fun n _ _ _ => ⟨n+1,fun _ _ _ e => propext (e n (Nat.lt_succ_self n)).1⟩

theorem right {i : Reading ℕ} (hi : Locally i) :
    Locally fun X Y z => i X Y z ∈ Y := by
  apply hi.bind (t := fun n _ Y _ => n ∈ Y)
  exact fun n _ _ _ => ⟨n+1,fun _ _ _ e => propext (e n (Nat.lt_succ_self n)).2.1⟩

theorem closed {P : Predicate} (hp : Locally P) (M : Set V) : PrefixClosed M P := by
  intro X _ Y _ z _ ap
  obtain ⟨n,hn⟩ := hp X Y z
  obtain ⟨B,_,C,_,w,_,e,eq⟩ := ap n
  exact (hn B C w eq).mp e

end Locally

theorem PrefixClosed.all {ι : Type*} {P : ι → Predicate} (hp : ∀ n, PrefixClosed M (P n)) :
    PrefixClosed M (fun X Y z => ∀ n, P n X Y z) := by
  intro X hx Y hy z hz ap n
  apply hp n X hx Y hy z hz
  intro k
  obtain ⟨B,hb,C,hc,w,hw,e,eq⟩ := ap k
  exact ⟨B,hb,C,hc,w,hw,e n,eq⟩

/-- A direct interface for checks expressed with the total graph decoder.
The graph validation needed for internality is supplied separately from
the local bounds, which need not be internally coded. -/
theorem forall_checks (h : TransitiveZF M) {Check : ℕ → Predicate}
    (hd : ∀ {k : ℕ} {i : Env k → ℕ} {x y r : Env k → Set ℕ},
      Number M i → RealTerm M x → RealTerm M y → RealTerm M r →
      Definable M fun v => Check (i v) (x v) (y v) (Recovery.decode (r v)))
    (hl : ∀ n, Locally (Check n)) :
    Internal M (fun X Y z => ∀ n, Check n X Y z) ∧
    PrefixClosed M (fun X Y z => ∀ n, Check n X Y z) := by
  refine ⟨?_,PrefixClosed.all (P := Check) fun n => (hl n).closed M⟩
  apply internal_of_decode h
  intro k x y r hx hy hr
  apply allNat h
  exact hd ((first M k).num h) hx.weaken hy.weaken hr.weaken

end Idempotent_Ultrafilters.Universe.Rel.Analytic
