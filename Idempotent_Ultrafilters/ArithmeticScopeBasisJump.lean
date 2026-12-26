module

public import Idempotent_Ultrafilters.JumpCompile
public import Idempotent_Ultrafilters.RecursiveBasis

/-!
# Two second-jump decisions used in finite stage construction

Both tests use the same diagonal convention for the oracle machine.
The two nested numerical quantifiers are compiled to explicit query
generators without first obtaining general arithmetic truth.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Basis

open Encodable Denumerable Nat.Partrec Internal.Jump

def twice := jump (jump (fun _ => False))

open scoped Classical in
theorem pi_two {P : ℕ → Prop} (d : PrimrecPred P) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ a,
      ¬ twice (f a) ↔ ∀ n, ∃ w, P (Nat.pair (Nat.pair a n) w) := by
  let gen := fun z => if P z then ([] : Trace) else Compiler.reject
  have g : Primrec fun z => Encodable.encode (gen z) :=
    Primrec.encode.comp (Primrec.ite d (Primrec.const _) (Primrec.const _))
  let u := program g
  have first (a) : jump (fun _ => False) (index u a) ↔ ∃ w, P (Nat.pair a w) := by
    apply (jump_generated (f := fun w => gen (Nat.pair a w))
      (fun _ => program_eval g _)).trans
    apply exists_congr
    intro w
    by_cases h : P (Nat.pair a w) <;> simp [gen,h,Compiler.never,matches_nil]
  have q : Primrec fun z => Encodable.encode ([(index u z,0)] : Trace) :=
    Primrec.encode.comp (Compiler.push_pr
      (index_primrec.comp (Primrec.const u) Primrec.id) 0 (Primrec.const []))
  refine ⟨index (program q),index_primrec.comp (Primrec.const _) Primrec.id,fun a => ?_⟩
  have e : twice (index (program q) a) ↔
      ∃ n, Matches (jump (fun _ => False)) [(index u (Nat.pair a n),0)] :=
    jump_generated fun _ => program_eval q _
  apply (not_congr e).trans
  simp [matches_cons,matches_nil,first]

def Total (e : ℕ) := ∀ m, ∃ t y, y ∈ Code.evaln t (ofNat Code e) m

def found (e n : ℕ) := ∃ t, 0 ∈ Code.evaln t (ofNat Code e) n

theorem total_test : ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e, ¬ twice (f e) ↔ Total e := by
  have l := Primrec.fst.comp Primrec.unpair
  have r := Primrec.snd.comp Primrec.unpair
  have d := Primrec.eq.comp
    (Code.primrec_evaln.comp (((l.comp r).pair ((Primrec.ofNat Code).comp (l.comp l))).pair
      (r.comp l))) (Primrec.option_some.comp (r.comp r))
  obtain ⟨f,h,k⟩ := pi_two d
  refine ⟨f,h,fun e => (k e).trans ?_⟩
  simp only [Nat.unpair_pair,Total,Option.mem_def]
  constructor
  · intro a n
    obtain ⟨w,b⟩ := a n
    exact ⟨_,_,b⟩
  · intro a n
    obtain ⟨t,y,b⟩ := a n
    exact ⟨Nat.pair t y,by simpa only [Nat.unpair_pair]⟩

theorem infinite_test : ∃ f : ℕ → ℕ, Primrec f ∧
    ∀ e, ¬ twice (f e) ↔ Unbounded {n | found e n} := by
  have l := Primrec.fst.comp Primrec.unpair
  have r := Primrec.snd.comp Primrec.unpair
  have n := Primrec.nat_add.comp (Primrec.succ.comp (r.comp l)) (r.comp r)
  have d := Primrec.eq.comp
    (Code.primrec_evaln.comp (((l.comp r).pair ((Primrec.ofNat Code).comp (l.comp l))).pair n))
    (Primrec.const (some 0))
  obtain ⟨f,h,k⟩ := pi_two d
  refine ⟨f,h,fun e => (k e).trans ?_⟩
  simp only [Nat.unpair_pair,Unbounded,Set.mem_ofPred_eq,found,Option.mem_def]
  constructor
  · intro a i
    obtain ⟨w,b⟩ := a i
    exact ⟨_,Nat.lt_add_right _ (Nat.lt_succ_self i),_,b⟩
  · intro a i
    obtain ⟨n,u,t,b⟩ := a i
    exact ⟨Nat.pair t (n-(i+1)),by simpa only [Nat.unpair_pair,Nat.add_sub_of_le u]⟩

end Idempotent_Ultrafilters.Higher.Basis
