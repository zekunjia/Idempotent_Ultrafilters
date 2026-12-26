module

public import Idempotent_Ultrafilters.SecondGround
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.AtTopBot.Finset

/-! # Propositional compactness for the ground instances -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second

open Lambda.Henkin

open Filter

namespace Ground

variable {H : List Form} {p : Form}

def Admissible (H : List Form) (d : Atom → Prop) :=
  ∀ {c : Clause}, Rule H c → c.Sat d

theorem compact (k : ∀ d, Admissible H d → (expand [] [] p).Sat d) : Proof H p := by
  classical
  by_contra bad
  let I := {c : Clause // Rule H c}
  have finite (s : Finset I) :
      ∃ d : Atom → Prop, (∀ c ∈ s, c.val.Sat d) ∧ ¬(expand [] [] p).Sat d := by
    by_contra! h
    refine bad ⟨s.toList.map Subtype.val,?_,fun d v => h d (fun c a => v _ ?_)⟩
    · intro t ht
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp ht
      exact c.property
    · exact List.mem_map.mpr ⟨c,Finset.mem_toList.mpr a,rfl⟩
  choose f hf hn using finite
  let U := Ultrafilter.of (atTop : Filter (Finset I))
  let d := fun a => ∀ᶠ s in U, f s a
  have tr (c : Clause) : c.Sat d ↔ ∀ᶠ s in U, c.Sat (f s) := by
    induction c with
    | atom => rfl
    | neg c ih => simp only [Clause.Sat,Ultrafilter.eventually_not,ih]
    | both a b ih jh => simp only [Clause.Sat,eventually_and,ih,jh]
  have ok : Admissible H d := by
    intro c h
    apply (tr c).mpr
    let i : I := ⟨c,h⟩
    have tail : ∀ᶠ s : Finset I in U.toFilter, i ∈ s := Ultrafilter.of_le _ (eventually_finset_mem_atTop i)
    exact tail.mono fun s m => hf s i m
  obtain ⟨s,t⟩ := ((tr _).mp (k d ok)).exists
  exact hn s t

end Ground

end Idempotent_Ultrafilters.Higher.Second
