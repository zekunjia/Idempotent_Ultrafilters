module

public import Idempotent_Ultrafilters.LambdaStrictLogic

/-! # Conversion and weakening of strict derivation contexts -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Strict

variable {Γ : Ctx} {H K : List (Form Γ)} {p q : Form Γ}

def Sends (H K : List (Form Γ)) :=
  ∀ p ∈ H, p ∈ K ∨ ∃ q ∈ K, EqForm p q

theorem Sends.cons (h : Sends H K) (p : Form Γ) : Sends (p::H) (p::K) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|b
  · exact .inl (List.mem_cons_self ..)
  rcases h _ b with d|⟨q,d,e⟩
  · exact .inl (List.mem_cons_of_mem _ d)
  exact .inr ⟨q,List.mem_cons_of_mem _ d,e⟩

theorem Sends.up (h : Sends H K) (σ : Ty) : Sends (Lambda.up H σ) (Lambda.up K σ) := by
  intro a ha
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  rcases h _ hp with b|⟨q,b,e⟩
  · exact .inl (List.mem_map.mpr ⟨_,b,rfl⟩)
  exact .inr ⟨_,List.mem_map.mpr ⟨_,b,rfl⟩,e.wk⟩

namespace Derive

theorem transport (d : Derive H p) (h : Sends H K) : Derive K p := by
  induction d with
  | hyp a f =>
    rcases h _ a with b|⟨q,b,e⟩
    · exact .hyp b f
    exact .convert (.hyp b e.right) e.symm
  | intro f _ ih => exact .intro f (ih (h.cons _))
  | mp _ _ ih jh => exact .mp (ih h) (jh h)
  | classical f _ ih => exact .classical f (ih (h.cons _))
  | conj _ _ ih jh => exact .conj (ih h) (jh h)
  | left _ ih => exact .left (ih h)
  | right _ ih => exact .right (ih h)
  | gen s _ ih => exact .gen s (ih (h.up _))
  | spec s x a _ ih => exact .spec s x a (ih h)
  | witness s x a f _ ih => exact .witness s x a f (ih h)
  | obtain s _ _ ih jh => exact .obtain s (ih h) (jh ((h.up _).cons _))
  | refl x a => exact .refl x a
  | replace s r a b c _ _ ih jh => exact .replace s r a b c (ih h) (jh h)
  | conv e => exact .conv e
  | convert _ e ih => exact .convert (ih h) e
  | nonzero x a => exact .nonzero x a
  | injective x y a b => exact .injective x y a b
  | induction r a b _ _ ih jh => exact .induction r a b (ih h) (jh ((h.up _).cons _))
  | ac r a b => exact .ac r a b

theorem context (d : Derive H p) (h : List.Forall₂ EqForm H K) : Derive K p := by
  apply d.transport
  clear d
  intro r hr
  right
  induction h with
  | nil => cases hr
  | cons a _ ih =>
    rcases List.mem_cons.mp hr with rfl|b
    · exact ⟨_,List.mem_cons_self ..,a⟩
    obtain ⟨q,hq,e⟩ := ih b
    exact ⟨q,List.mem_cons_of_mem _ hq,e⟩

theorem head {r : Form Γ} (d : Derive (p::H) r) (e : EqForm p q) : Derive (q::H) r := by
  apply d.transport
  intro a ha
  rcases List.mem_cons.mp ha with rfl|b
  · exact .inr ⟨_,List.mem_cons_self ..,e⟩
  exact .inl (List.mem_cons_of_mem _ b)

theorem mono (d : Derive H p) (h : H ⊆ K) : Derive K p :=
  d.transport fun _ a => .inl (h a)

theorem add (d : Derive H p) : Derive (q::H) p :=
  d.mono (List.subset_cons_of_subset _ (List.Subset.refl _))

theorem first (f : Legal p) : Derive (p::H) p := .hyp (List.mem_cons_self ..) f

end Derive
end Idempotent_Ultrafilters.Higher.Lambda.Strict
