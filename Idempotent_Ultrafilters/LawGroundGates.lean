module

public import Idempotent_Ultrafilters.LawGroundTags

/-! # Internal gate computations on path-labelled trees -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Ground

open ForcingName Set Words External
open scoped Classical

variable {N : Set V} {k : ℕ} {i j : Env k → ℕ} {f : Env k → External.Family}

set_option synthInstance.maxSize 512

theorem gate_op (h : TransitiveZF N) (m : Term N fun u => labels (f u)) (a : Number N i) :
    Number N fun u => op (f u) (.gate (i u)) := by
  have t := (tag_parts h m a).1
  have e (F : External.Family) (x : ℕ) : op F (.gate x) = if (symbol (nodeAt F x)).unpair.1 = 3 then 0
      else (symbol (nodeAt F x)).unpair.1 := by
    rw [op]
    cases nodeAt F x <;> simp [symbol]
  simp only [e]
  exact branch (eq_term h t 3) (constant h 0) t

theorem gate_wire (h : TransitiveZF N) (m : Term N fun u => labels (f u)) (a : Number N i) (b : Number N j) :
    Number N fun u => wire (f u) (.gate (i u)) (j u) := by
  obtain ⟨t,p⟩ := tag_parts h m a
  obtain ⟨x,y⟩ := split_term h a
  have e (F : External.Family) (r n : ℕ) : wire F (.gate r) n =
      if (symbol (nodeAt F r)).unpair.1 = 1 then (symbol (nodeAt F r)).unpair.2
      else if (symbol (nodeAt F r)).unpair.1 = 2 then address (location F (next r n))
      else 2 := by
    rw [wire]
    cases nodeAt F r <;> simp [symbol,address]
  simp only [e]
  exact branch (eq_term h t 1) p (branch (eq_term h t 2)
    (loc h m (pair_term h x (extend_term h y b))) (constant h 2))

theorem address_cases (x : ℕ) : ∃ p, address p = x := by
  by_cases h : x = 0
  · exact ⟨.header,h.symm⟩
  by_cases s : x = 2
  · exact ⟨.sink,s.symm⟩
  by_cases odd : x = 2*(x/2)+1
  · exact ⟨.ask (x/2),odd.symm⟩
  by_cases e : x = 4*(x/4)+2
  · exact ⟨.gate (x/4-1),by simp only [address]; omega⟩
  exact ⟨.label (x/4-1),by simp only [address]; omega⟩

theorem tests_eq (f : External.Family) (x y : ℕ) :
    testsMatrix f x y =
      let z := x / 2 / 2 - 1
      if x = 4*z+6 then
        if y = 0 then op f (.gate z) else wire f (.gate z) (y-1)
      else if x = 4*z+4 then
        if y = 0 then 0 else address (location f (start z (y-1)))
      else if y = 0 then (if x = 2 then 0 else 3) else 2 := by
  obtain ⟨p,rfl⟩ := address_cases x
  have a (n : ℕ) : (4*n+4)/2/2-1 = n := by omega
  have b (n : ℕ) : (4*n+6)/2/2-1 = n := by omega
  cases p <;> cases y <;> simp only [testsMatrix,decode_address]
  all_goals simp [address,a,b,op,wire]
  all_goals split_ifs <;> omega

theorem matrix_num (h : TransitiveZF N) (m : Term N fun u => labels (f u))
    (a : Number N i) (b : Number N j) :
    Number N fun u => testsMatrix (f u) (i u) (j u) := by
  have z := back_term h (half_term h (half_term h a))
  have c (n : ℕ) := (a.eq (four h z n)).congr fun _ _ => nat_inj.eq_iff
  have y := eq_term h b 0
  have t := back_term h b
  simp only [tests_eq]
  exact branch (c 6) (branch y (gate_op h m z) (gate_wire h m z t))
    (branch (c 4) (branch y (constant h 0) (loc h m (pair_term h (pair_term h z t) (constant h 0))))
      (branch y (branch (eq_term h a 2) (constant h 0) (constant h 3)) (constant h 2)))

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Ground
