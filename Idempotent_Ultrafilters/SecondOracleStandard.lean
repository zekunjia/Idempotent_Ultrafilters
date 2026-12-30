module

public import Idempotent_Ultrafilters.SecondOracleSyntax
public import Idempotent_Ultrafilters.JumpTranslationLists
public import Idempotent_Ultrafilters.ProgramMachineStandard

/-! # Exact interpretation of the two jump sentences over the natural numbers -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Oracle

open Lambda.Henkin Internal.Jump Internal.Jump.Verification Second.System
open Nat.Partrec Denumerable Encodable

theorem inline_standard {p : Lambda.Pure} (g : Frame.Compiler p)
    (B : Internal.Truth.Rel) (x : ℕ) :
    (∃ w, traceTest.eval B (p.val (fun _ => Nat.pair x w))) ↔ Halts B g.code x := by
  let i := Frame.indexNat g.code x
  have hw (w : ℕ) : p.val (fun _ => Nat.pair x w) ∈ (ofNat Code i).eval (Nat.pair i w) := by
    apply Code.evaln_sound (k := g.program.fuel (Nat.pair x w))
    simpa only [run,Nat.unpair_pair,Option.mem_def] using PRCode.generator_run g x w
  rw [← halts_specialize B g.code x i]
  simp only [traceTest_eval]
  constructor
  · rintro ⟨w,h⟩
    exact ⟨w,_,by rw [encode_ofNat]; exact hw w,h⟩
  · rintro ⟨w,t,u,v⟩
    exact ⟨w,by rw [Part.mem_unique (hw w) u,ofNat_encode]; exact v⟩

variable (D : Set (Set ℕ))

theorem oracle_standard (B : Set ℕ) (p : Internal.Jump.Formula) (n : ℕ) :
    (onNaturals D).oracle B p n ↔ p.eval (fun i => i ∈ B) n := by
  induction p generalizing n with
  | zero | read => rfl
  | neg _ ih => exact not_congr (ih n)
  | both _ _ ih jh => exact and_congr (ih n) (jh n)
  | ex _ ih => exact exists_congr fun m => ih (Nat.pair n m)
  | pre f _ _ ih => exact ih (f n)

theorem fixed_standard (B : Set ℕ) (e : ℕ) :
    fixed (onNaturals D) B e ↔ fixedJump (fun i => i ∈ B) e := by
  rw [fixed_dispatch]
  have e₀ (x : ℕ) := (oracle_standard D B step x).trans (step_eval _ _)
  exact and_congr (imp_congr Iff.rfl (e₀ e)) (imp_congr Iff.rfl (e₀ (Frame.indexNat e 0)))

theorem paired_standard (B : Set ℕ) (z : ℕ) :
    paired (onNaturals D) B z ↔ pairJump (fun i => i ∈ B) z := by
  have n (k : ℕ) : (onNaturals D).num k = k := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ ih
  simp only [paired,n]
  have hcall (x : ℕ) : (onNaturals D).oracle B traceTest
      ((onNaturals D).carrier.calc (fun _ => x) Frame.pairedTerm) ↔
      traceTest.eval (fun i => i ∈ B) (Frame.pairedTerm.val (fun _ => x)) := by
    rw [nat_calc]; exact oracle_standard D B traceTest _
  refine Iff.trans (and_congr (imp_congr Iff.rfl (exists_congr fun w =>
    hcall (Nat.pair z.unpair.1 w))) (imp_congr Iff.rfl
      ((oracle_standard D B step (Frame.indexNat z.unpair.2 z.unpair.1)).trans
        (step_eval _ _)))) ?_
  change ((z.unpair.2 = Frame.pairedMachine.code → ∃ w, traceTest.eval (fun i => i ∈ B)
    (Frame.pairedTerm.val (fun _ => Nat.pair z.unpair.1 w))) ∧
    (z.unpair.2 ≠ Frame.pairedMachine.code → jump (fun i => i ∈ B)
      (Frame.indexNat z.unpair.2 z.unpair.1))) ↔ Halts _ z.unpair.2 z.unpair.1
  by_cases h : z.unpair.2 = Frame.pairedMachine.code
  · simp only [h,true_implies,ne_eq,not_true_eq_false,false_implies,and_true]
    exact inline_standard Frame.pairedMachine _ _
  · simp only [h,ne_eq,not_false_eq_true,true_implies,false_implies,true_and]
    exact halts_specialize _ _ _ _

/-- Programs for the separate-list search machine can be called from both
tower steps; conversely the same translator implements both steps using
that machine, for all oracles and every set domain. -/
theorem lists_interface :
    ∃ f g : ℕ → ℕ, Primrec f ∧ Primrec g ∧ ∀ (B : Set ℕ) (e x : ℕ),
      (fixed (onNaturals D) B e ↔ Lists.stops (· ∈ B) (f e) 0) ∧
      (paired (onNaturals D) B (Nat.pair x e) ↔ Lists.stops (· ∈ B) (f e) x) ∧
      (fixed (onNaturals D) B (g e) ↔ Lists.stops (· ∈ B) e 0) ∧
      (paired (onNaturals D) B (Nat.pair x (g e)) ↔ Lists.stops (· ∈ B) e x) := by
  obtain ⟨f,g,a,b,t⟩ := Lists.translates
  refine ⟨f,g,a,b,fun B e x => ?_⟩
  simp only [fixed_standard,paired_standard,fixedJump,pairJump,Nat.unpair_pair]
  exact ⟨(t _ _ _).1.symm,(t _ _ _).1.symm,(t _ _ _).2,(t _ _ _).2⟩

theorem holds_fixed_nat :
    fixedOmega.holds (onNaturals D) [] [] ↔
      ∀ B ∈ D, ∃ T ∈ D, (∀ z, Nat.pair 0 z ∈ T ↔ z ∈ B) ∧
        ∀ r z, Nat.pair (r+1) z ∈ T ↔ fixedJump (fun i => Nat.pair r i ∈ T) z := by
  simp only [fixedOmega,Form.holds_setAll,Form.holds,holds_columns _ (fixed_step _),
    Columns]
  exact forall_congr' fun B => imp_congr Iff.rfl (exists_congr fun T =>
    and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun r => forall_congr' fun z =>
      iff_congr Iff.rfl (fixed_standard D {i | Nat.pair r i ∈ T} z))))

theorem holds_paired_nat :
    pairedOmega.holds (onNaturals D) [] [] ↔
      ∀ B ∈ D, ∃ T ∈ D, (∀ z, Nat.pair 0 z ∈ T ↔ z ∈ B) ∧
        ∀ r z, Nat.pair (r+1) z ∈ T ↔ pairJump (fun i => Nat.pair r i ∈ T) z := by
  simp only [pairedOmega,Form.holds_setAll,Form.holds,holds_columns _ (paired_step _),
    Columns]
  exact forall_congr' fun B => imp_congr Iff.rfl (exists_congr fun T =>
    and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun r => forall_congr' fun z =>
      iff_congr Iff.rfl (paired_standard D {i | Nat.pair r i ∈ T} z))))

end Idempotent_Ultrafilters.Higher.Second.Oracle
