module

public import Idempotent_Ultrafilters.SecondTables
public import Idempotent_Ultrafilters.NumericalTableSat
public import Idempotent_Ultrafilters.NumericalTableDomain

/-! # Set tables and numerical graphs are interchangeable -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second

open Lambda.Henkin

namespace System

variable {S : System} (h : S.Base) (l : Tables.Base S.carrier)

def zeroSet (x : S.FunctionGraph) : Set S.Num := {i | x.val i = S.zero}

theorem zeroSet_bit {X : Set S.Num} (a : X ∈ S.sets) :
    zeroSet (S := S) ⟨bit X,graph_bit h a⟩ = X := Set.ext (bit_zero h)

theorem table_iff (b t : S.FunctionGraph) :
    S.Table (zeroSet b) (zeroSet t) ↔
      (h.model l).Clauses (fun i => b.val i = S.zero) t :=
  ⟨fun a => ⟨a.eqn,a.less,a.pred,a.neg,a.both,a.quant⟩,
    fun a => ⟨a.eqn,a.less,a.pred,a.neg,a.both,a.quant⟩⟩

theorem oracle_iff (X : Set S.Num) (p : Internal.Jump.Formula) (n : S.Num) :
    S.oracle X p n ↔ (h.model l).jump (fun i => i ∈ X) p n := by
  induction p generalizing n with
  | zero | read => rfl
  | neg _ ih => exact not_congr (ih n)
  | both _ _ ih jh => exact and_congr (ih n) (jh n)
  | ex _ ih => exact exists_congr fun m => ih (S.pair n m)
  | pre _ u _ ih => exact ih (S.un u n)

theorem tower_iff (b t : S.FunctionGraph) :
    S.Tower (zeroSet b) (zeroSet t) ↔
      (h.model l).TowerJump (fun i => b.val i = S.zero) t :=
  and_congr Iff.rfl (forall_congr' fun r => forall_congr' fun z =>
    iff_congr Iff.rfl (oracle_iff h l {i | S.pair r i ∈ zeroSet t} _ z))

theorem truth_iff : S.Truth ↔ (h.model l).SatAll := by
  constructor
  · intro a b
    obtain ⟨T,m,t⟩ := a (zeroSet b) (zeros h l b)
    refine ⟨⟨bit T,graph_bit h m⟩,bit_bound h l m,(table_iff h l b _).mp ?_⟩
    rwa [zeroSet_bit]
  · intro a B m
    obtain ⟨t,_,d⟩ := a ⟨bit B,graph_bit h m⟩
    refine ⟨zeroSet t,zeros h l t,?_⟩
    have v := (table_iff h l ⟨bit B,graph_bit h m⟩ t).mpr d
    rwa [zeroSet_bit] at v

theorem oj_iff : S.OJ ↔ (h.model l).OmegaJumps := by
  constructor
  · intro a b
    obtain ⟨T,m,t⟩ := a (zeroSet b) (zeros h l b)
    refine ⟨⟨bit T,graph_bit h m⟩,(tower_iff h l b _).mp ?_⟩
    rwa [zeroSet_bit]
  · intro a B m
    obtain ⟨t,d⟩ := a ⟨bit B,graph_bit h m⟩
    refine ⟨zeroSet t,zeros h l t,?_⟩
    have v := (tower_iff h l ⟨bit B,graph_bit h m⟩ t).mpr d
    rwa [zeroSet_bit] at v

noncomputable def tests := Tables.tests ++ Tables.syntaxTests ++ Tables.domainTests ++
  Frame.traceTests ++ Frame.jumpTests

theorem standard_tests : ∀ p ∈ tests, FiniteTest.Standard p := by
  simp only [tests,List.forall_mem_append]
  exact ⟨⟨⟨⟨Tables.standard_tests,Tables.standard_syntaxTests⟩,Tables.standard_domainTests⟩,
    Frame.standard_traceTests⟩,Frame.standard_jumpTests⟩

include h in
theorem truth_iff_oj (e : ∀ p ∈ tests, FiniteTest.Valid S.carrier p) : S.Truth ↔ S.OJ := by
  simp only [tests,List.forall_mem_append] at e
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,f⟩ := e
  let v := (Tables.valid_tests S.carrier).mp a
  let D := h.model v
  have : D.SyntaxLaws := ⟨fun _ => (Tables.valid_syntaxTests S.carrier).mp b⟩
  have : D.DomainLaws := ⟨fun _ => (Tables.valid_domainTests S.carrier).mp c⟩
  have : D.ShortTraces := D.shortTraces_of_tests d
  have : D.JumpLaws := D.jumpLaws_of_tests f
  exact (truth_iff h v).trans (D.sat_iff_omega.trans (oj_iff h v).symm)

end System

end Idempotent_Ultrafilters.Higher.Second
