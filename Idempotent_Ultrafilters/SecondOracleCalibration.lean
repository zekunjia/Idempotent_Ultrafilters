module

public import Idempotent_Ultrafilters.SecondOracleStandard
public import Idempotent_Ultrafilters.SecondComplete

/-! # A finite two-sorted derivation comparing the three tower conventions

No assumption that the number structure is standard is made in this derivation.
The tower is rebuilt from a satisfaction table; pointwise reductions alone
do not identify columns over different oracles.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Oracle

open Lambda.Henkin Second.System

section

variable {S : System} (h : S.Base) (l : Tables.Base S.carrier)

theorem tower_bridge {p : Form} {F : Rule S}
    (e : ∀ r z B T, p.holds S [z,r] [T,B] ↔ F {i | S.pair r i ∈ T} z)
    (G : (h.model l).Transition) (d : ∀ X z, F X z ↔ G (fun i => i ∈ X) z) :
    (towerWith p).setEx.setAll.holds S [] [] ↔ (h.model l).Towers G := by
  have cp (b t : S.FunctionGraph) : Columns S F (zeroSet b) (zeroSet t) ↔
      (∀ z, (h.model l).column t S.zero z ↔ b.val z = S.zero) ∧
        ∀ r z, (h.model l).column t (S.succ r) z ↔ G ((h.model l).column t r) z :=
    and_congr Iff.rfl (forall_congr' fun r => forall_congr' fun z =>
      iff_congr Iff.rfl (d {i | S.pair r i ∈ zeroSet t} z))
  simp only [Form.holds_setAll,Form.holds,holds_columns S e]
  constructor
  · intro a b
    obtain ⟨T,m,t⟩ := a (zeroSet b) (System.zeros h l b)
    refine ⟨⟨bit T,graph_bit h m⟩,(cp b _).mp ?_⟩
    rwa [zeroSet_bit]
  · intro a B m
    obtain ⟨t,d⟩ := a ⟨bit B,graph_bit h m⟩
    refine ⟨zeroSet t,System.zeros h l t,?_⟩
    have v := (cp ⟨bit B,graph_bit h m⟩ t).mpr d
    rwa [zeroSet_bit] at v

theorem fixed_bridge :
    fixedOmega.holds S [] [] ↔ (h.model l).Towers (h.model l).fixedTransition := by
  apply tower_bridge h l (fixed_step S)
  intro X z
  exact and_congr (imp_congr Iff.rfl (oracle_iff h l X _ z))
    (imp_congr Iff.rfl (oracle_iff h l X _ _))

theorem paired_bridge :
    pairedOmega.holds S [] [] ↔ (h.model l).Towers (h.model l).pairedTransition := by
  apply tower_bridge h l (paired_step S)
  intro X z
  have n (k : ℕ) : S.num k = (h.model l).numeral k := by
    induction k with
    | zero => rfl
    | succ _ ih => exact congrArg S.succ ih
  simp only [paired,n]
  exact and_congr (imp_congr Iff.rfl (exists_congr fun _ => oracle_iff h l X _ _))
    (imp_congr Iff.rfl (oracle_iff h l X _ _))

end

noncomputable def comparison : Form :=
  (truth.iff omega).both ((omega.iff fixedOmega).both (omega.iff pairedOmega))

theorem compare_towers : Ground.Proof Second.tests comparison := by
  apply Ground.complete
  intro S h m
  have e := (tests_iff S).mp m
  have o := System.truth_iff_oj h e
  simp only [System.tests,List.forall_mem_append] at e
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,f⟩ := e
  let v := (Tables.valid_tests S.carrier).mp a
  let D := h.model v
  have : D.SyntaxLaws := ⟨fun _ => (Tables.valid_syntaxTests S.carrier).mp b⟩
  have : D.DomainLaws := ⟨fun _ => (Tables.valid_domainTests S.carrier).mp c⟩
  have : D.ShortTraces := D.shortTraces_of_tests d
  have : D.JumpLaws := D.jumpLaws_of_tests f
  have sat : S.OJ ↔ D.SatAll := o.symm.trans (truth_iff h v)
  simp only [comparison,Form.holds,Form.holds_iff,holds_truth,holds_omega]
  exact ⟨o,sat.trans (Iff.trans ⟨D.fixed_generate,D.fixedAccess.sat⟩ (fixed_bridge h v).symm),
    sat.trans (Iff.trans ⟨D.paired_generate,D.pairedAccess.sat⟩ (paired_bridge h v).symm)⟩

end Idempotent_Ultrafilters.Higher.Second.Oracle
