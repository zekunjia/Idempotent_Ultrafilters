module

public import Idempotent_Ultrafilters.ArithmeticScopeBasisJump
public import Idempotent_Ultrafilters.LambdaScan

/-!
# Computing indices of the descending recursive basis

The next index is calculated by a primitive recursive state update
using two non-adaptive questions to the second jump. If the next
test may diverge the old total program is kept unchanged.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Basis

open Encodable Denumerable Nat.Partrec Internal.Jump

def ComputesSet (c : Code) (S : Set ℕ) :=
  ∀ n, ∃ x, c.eval n = Part.some x ∧ (x = 0 ↔ n ∈ S)

variable {c : Code} {S T : Set ℕ}

theorem ComputesSet.found_eq (h : ComputesSet c S) :
    {n | found (Encodable.encode c) n} = S := by
  ext n
  obtain ⟨x,e,hx⟩ := h n
  change (∃ t, 0 ∈ Code.evaln t (ofNat Code (Encodable.encode c)) n) ↔ _
  rw [← Code.evaln_complete,ofNat_encode,e,Part.mem_some_iff]
  exact eq_comm.trans hx

theorem total_computes {i : ℕ} (hi : Total i) :
    ComputesSet (ofNat Code i) (tests i) := by
  intro n
  obtain ⟨t,x,e⟩ := hi n
  have a := Code.evaln_sound e
  have h := Part.eq_some_iff.mpr a
  refine ⟨x,h,?_⟩
  change x = 0 ↔ Total i ∧ found i n
  unfold found
  rw [← Code.evaln_complete,h,Part.mem_some_iff,and_iff_right hi,eq_comm]

theorem ComputesSet.inter {d : Code} (a : ComputesSet c S) (b : ComputesSet d T) :
    ComputesSet (.pair c d) (S ∩ T) := by
  intro n
  obtain ⟨x,e,u⟩ := a n
  obtain ⟨y,f,v⟩ := b n
  refine ⟨Nat.pair x y,?_,?_⟩
  · rw [Code.eval]
    change (Nat.pair <$> c.eval n <*> d.eval n) = _
    rw [e,f]
    change (Nat.pair <$> (pure x : Part ℕ) <*> pure y) = pure (Nat.pair x y)
    simp only [map_pure,pure_seq]
  · rw [Set.mem_inter_iff,← u,← v]
    constructor
    · intro h
      have e := congrArg Nat.unpair h
      rw [Nat.unpair_pair] at e
      exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩
    · rintro ⟨rfl,rfl⟩
      rfl

open Lambda.Search (minusPrim)

theorem ComputesSet.negate (a : ComputesSet c S) :
    ComputesSet (.comp (program minusPrim) c) Sᶜ := by
  intro n
  obtain ⟨x,e,u⟩ := a n
  refine ⟨1-x,?_,?_⟩
  · rw [Code.eval]
    change (c.eval n >>= (program minusPrim).eval) = _
    rw [e]
    exact (Part.bind_some x (fun m => (program minusPrim).eval m)).trans (program_eval minusPrim x)
  · rw [Set.mem_compl_iff,← u]
    omega

def intersectIndex (p i : ℕ) :=
  Encodable.encode (Code.pair (ofNat Code p) (ofNat Code i))

theorem intersect_pr : Primrec₂ intersectIndex :=
  (Primrec.encode.comp (Code.primrec₂_pair.comp ((Primrec.ofNat Code).comp Primrec.fst)
    ((Primrec.ofNat Code).comp Primrec.snd))).to₂

/-- Both answers are negative tests: zero means total, respectively
an unbounded intersection of the two zero sets. -/
noncomputable def changeIndex (t : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  let p := t.1
  let i := t.2.1
  if t.2.2.1 = 0 then
    if t.2.2.2 = 0 then intersectIndex p i
    else Encodable.encode (Code.pair (ofNat Code p)
      (.comp (program minusPrim) (ofNat Code i)))
  else p

theorem changeIndex_pr : Primrec changeIndex := by
  have i := Primrec.fst.comp (Primrec.snd (α := ℕ) (β := ℕ × ℕ × ℕ))
  have t := Primrec.snd.comp (Primrec.snd (α := ℕ) (β := ℕ × ℕ × ℕ))
  exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp t) (Primrec.const 0))
    (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp t) (Primrec.const 0))
      (intersect_pr.comp Primrec.fst i)
      (Primrec.encode.comp (Code.primrec₂_pair.comp ((Primrec.ofNat Code).comp Primrec.fst)
        (Code.primrec₂_comp.comp (Primrec.const (program minusPrim)) ((Primrec.ofNat Code).comp i)))))
    Primrec.fst

open scoped Classical in
noncomputable def answer (j : ℕ) := if twice j then 1 else 0

theorem answer_zero (j : ℕ) : answer j = 0 ↔ ¬ twice j := by simp [answer]

/-- The state is precisely one ordinary program index. The questions
at each step depend only on the current state and the stage. -/
noncomputable def indices (u v : ℕ → ℕ) : ℕ → ℕ
  | 0 => Encodable.encode Code.zero
  | i+1 =>
    let p := indices u v i
    changeIndex (p,i,answer (u i),answer (v (intersectIndex p i)))

theorem next_computes {p i : ℕ} {X : Set ℕ} (x : ComputesSet (ofNat Code p) X)
    {u v : ℕ → ℕ} (a : ∀ k, ¬ twice (u k) ↔ Total k)
    (b : ∀ k, ¬ twice (v k) ↔ Unbounded {n | found k n}) :
    ComputesSet (ofNat Code (changeIndex
      (p,i,answer (u i),answer (v (intersectIndex p i))))) (next X (tests i)) := by
  have e := (answer_zero (u i)).trans (a i)
  by_cases total : Total i
  · have y := total_computes total
    have g := (answer_zero (v (intersectIndex p i))).trans (b _)
    rw [intersectIndex,(x.inter y).found_eq] at g
    change answer (v (intersectIndex p i)) = 0 ↔ Unbounded (X ∩ tests i) at g
    by_cases yes : Unbounded (X ∩ tests i)
    · have eq : next X (tests i) = X ∩ tests i := by ext; simp [next,yes]
      simp only [changeIndex,e,total,ite_true,g,yes,eq]
      rw [intersectIndex,ofNat_encode]
      exact x.inter y
    · have eq : next X (tests i) = X ∩ (tests i)ᶜ := by ext; simp [next,yes]
      simp only [changeIndex,e,total,ite_true,g,yes,ite_false,ofNat_encode,eq]
      exact x.inter y.negate
  · have t : tests i = ∅ := by
      ext n
      change Total i ∧ found i n ↔ False
      simp [total]
    have eq : next X (tests i) = X := by
      have ne : ¬ Unbounded (X ∩ tests i) := by
        intro h
        obtain ⟨_,_,_,k⟩ := h 0
        rw [t] at k
        exact k
      ext
      simp only [next,Set.mem_ofPred,ne]
      simp [t]
    simp only [changeIndex,e,total,ite_false,eq]
    exact x

theorem stage_indices :
    ∃ u v : ℕ → ℕ, Primrec u ∧ Primrec v ∧
      ∀ i, ComputesSet (ofNat Code (indices u v i)) (stage tests i) := by
  obtain ⟨u,a,e⟩ := total_test
  obtain ⟨v,b,g⟩ := infinite_test
  refine ⟨u,v,a,b,fun i => ?_⟩
  induction i with
  | zero =>
    rw [indices,ofNat_encode,stage]
    exact fun _ => ⟨0,rfl,iff_of_true rfl (Set.mem_univ _)⟩
  | succ i ih =>
    rw [indices,stage]
    exact next_computes ih e g

end Idempotent_Ultrafilters.Higher.Basis
