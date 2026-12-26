module

public import Idempotent_Ultrafilters.SecondComplete

/-! # Compactness in the closed hypotheses of a ground proof

The clauses of the rules are unchanged. A limit of counterassignments
for finite pieces of a background scheme would provide a model of all
its sentences falsifying the proposed consequence.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Ground

open Filter

theorem Rule.add_inputs {c : Clause} (h : Rule [] c) (J : List Form) : Rule J c := by
  cases h with
  | input e => exact (List.not_mem_nil e).elim
  | scheme a v w => exact .scheme a v w
  | refl a => exact .refl a
  | symm a b => exact .symm a b
  | trans a b c => exact .trans a b c
  | succ a b => exact .succ a b
  | un p a b => exact .un p a b
  | bin p a b c d => exact .bin p a b c d
  | mem a b x => exact .mem a b x
  | empty a => exact .empty a
  | introN p v w a => exact .introN p v w a
  | chooseN p v w => exact .chooseN p v w
  | introS p v w x => exact .introS p v w x
  | chooseS p v w => exact .chooseS p v w

theorem finite_inputs {T : Form → Prop} {p : Form}
    (k : ∀ S : System, S.Base → (∀ q, T q → q.holds S [] []) → p.holds S [] []) :
    ∃ H : List Form, (∀ q ∈ H, T q) ∧ Proof H p := by
  classical
  by_contra bad
  let I := {q : Form // T q}
  let inputs := fun s : Finset I => s.toList.map Subtype.val
  have finite (s : Finset I) :
      ∃ d : Atom → Prop, Admissible (inputs s) d ∧ ¬ (expand [] [] p).Sat d := by
    by_contra! h
    refine bad ⟨inputs s,?_,compact h⟩
    intro q hq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    exact i.property
  choose f hf hn using finite
  let U := Ultrafilter.of (atTop : Filter (Finset I))
  let d := fun a => ∀ᶠ s in U, f s a
  have tr (c : Clause) : c.Sat d ↔ ∀ᶠ s in U, c.Sat (f s) := by
    induction c with
    | atom => rfl
    | neg c ih => simp only [Clause.Sat,Ultrafilter.eventually_not,ih]
    | both a b ih jh => simp only [Clause.Sat,eventually_and,ih,jh]
  have ok : Admissible [] d :=
    fun r => (tr _).mpr (Eventually.of_forall fun s => hf s (r.add_inputs _))
  have b : ok.system.Base := ok.system.base_iff.mpr fun a v w => ok.schemes a v w
  have holds : ∀ q, T q → q.holds ok.system [] [] := by
    intro q e
    apply (ok.realization [] [] q).mpr
    apply (tr _).mpr
    let i : I := ⟨q,e⟩
    have tail : ∀ᶠ s : Finset I in U.toFilter, i ∈ s :=
      Ultrafilter.of_le _ (eventually_finset_mem_atTop i)
    exact tail.mono fun s m => hf s (.input (List.mem_map.mpr
      ⟨i,Finset.mem_toList.mpr m,rfl⟩))
  obtain ⟨s,t⟩ := ((tr _).mp ((ok.realization [] [] p).mp (k ok.system b holds))).exists
  exact hn s t

end Idempotent_Ultrafilters.Higher.Second.Ground
