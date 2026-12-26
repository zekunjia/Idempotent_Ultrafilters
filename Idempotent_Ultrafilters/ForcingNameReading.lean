module

public import Idempotent_Ultrafilters.ForcingNameLevy
public import Idempotent_Ultrafilters.LevySupport

/-! # Bounded reading of arbitrary names for subsets of a countable set -/

@[expose] public section

namespace Idempotent_Ultrafilters.Levy

open Set ForcingName Cardinal

variable {κ : Type} [LinearOrder κ]

/-- A nice name indexed by a countable sequence of families of conditions. -/
noncomputable def nice (e : ℕ → ZFSet.{0}) (A : ℕ → Set (Cond κ)) :
    Name (Cond κ) :=
  ⟨Σ n, A n,fun i => i.2.val,fun i => Name.check (e i.1)⟩

theorem nice_supported {A : ℕ → Set (Cond κ)} {β : κ} (e : ℕ → ZFSet.{0})
    (h : ∀ n, ∀ p ∈ A n, Below β p) : Supported β (nice e A) := by
  intro f _ hf
  exact Name.Moves.node (Equiv.refl (Σ n, A n))
    (fun i => fixed_below hf (h i.1 i.2.val i.2.property))
    (fun i => Name.moves_check _ (e i.1))

theorem nice_val {A : ℕ → Set (Cond κ)} {G : Set (Cond κ)}
    (e : ℕ → ZFSet.{0}) (hg : ForcingName.IsFilter G) :
    ((nice e A).val G : Set ZFSet.{0}) = e '' value A G := by
  ext z
  change z ∈ (nice e A).val G ↔ _
  rw [Name.mem_val]
  constructor
  · rintro ⟨⟨n,⟨p,hp⟩⟩,hn,he⟩
    exact ⟨n,⟨p,hn,hp⟩,(Name.val_check hg.inhabited (e n)).symm.trans he⟩
  · rintro ⟨n,⟨p,hp,hn⟩,rfl⟩
    exact ⟨⟨n,⟨p,hn⟩⟩,hp,Name.val_check hg.inhabited (e n)⟩

theorem value_lower {A : ℕ → Set (Cond κ)} {β : κ}
    (h : ∀ n, ∀ p ∈ A n, Below β p) {G : Set (Cond κ)} (hg : ForcingName.IsFilter G) :
    value A (lower β '' G) = value A G := by
  ext n
  constructor
  · rintro ⟨_,⟨q,hq,rfl⟩,hn⟩
    exact ⟨_,hg.upward hq (le_lower q β),hn⟩
  · rintro ⟨q,hq,hn⟩
    exact ⟨q,⟨q,hq,(h n q hn).eq_lower⟩,hn⟩

/-- The nice name agrees with the given name on the specified countable
set. Its support is bounded independently of the filter. Extra requirements
beyond atomic truth for the original name comprise one dense set per bit. -/
theorem read_name [NoMaxOrder κ] [Nonempty κ]
    (hc : (#κ).IsRegular) (hu : ℵ₀ < #κ) (hs : ∀ ξ : κ, #(Iio ξ) < #κ)
    (x : Name (Cond κ)) (e : ℕ → ZFSet.{0}) :
    ∃ (β : κ) (A : ℕ → Set (Cond κ)) (R : ℕ → Set (Cond κ)),
      (∀ n, Antichain (A n)) ∧ Supported β (nice e A) ∧ (∀ n, Dense (R n)) ∧
      ∀ G, ForcingName.IsFilter G → (∀ n, Meets G (R n)) →
        (∀ n, ForcingName.Meets G ((Name.check (e n)).membership x).demands) →
        ((nice e A).val G : Set ZFSet.{0}) = (x.val G : Set ZFSet.{0}) ∩ range e ∧
        ((nice e A).val G : Set ZFSet.{0}) = e '' value A (lower β '' G) := by
  let D (n : ℕ) := {p | ((Name.check (e n)).membership x).forces p}
  obtain ⟨β,A,ha,hb,hd,he⟩ := real_support hc hu hs D
  refine ⟨β,A,_,ha,nice_supported e hb,hd,?_⟩
  intro G hg hm ht
  have hG : properFilter G :=
    ⟨fun _ h _ k => hg.common h k,fun _ h _ he => hg.upward h he⟩
  rw [nice_val e hg,← value_lower hb hg,← he G hG hm]
  refine ⟨?_,rfl⟩
  have hmem (n : ℕ) : e n ∈ x.val G ↔ n ∈ value D G := by
    have h := Name.membership_truth hg (ht n)
    rwa [Name.val_check hg.inhabited] at h
  ext z
  constructor
  · rintro ⟨n,hn,rfl⟩
    exact ⟨(hmem n).mpr hn,mem_range_self _⟩
  · rintro ⟨hz,⟨n,rfl⟩⟩
    exact ⟨n,(hmem n).mp hz,rfl⟩

end Idempotent_Ultrafilters.Levy
