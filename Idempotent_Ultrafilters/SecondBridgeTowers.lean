module

public import Idempotent_Ultrafilters.SecondBridgePair

/-! # Successive jumps with zero-input and input/index addresses -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Bridge

open Lambda.Henkin Oracle
open PRCode (Model)

noncomputable def zeroRule := accepts (some (.var 1)) (.var 0) .zero
noncomputable def pairedRule := accepts (some (.var 1))
  (.un (Primrec.snd.comp Primrec.unpair) (.var 0))
  (.un (Primrec.fst.comp Primrec.unpair) (.var 0))

noncomputable def atZeroOmega := (towerWith zeroRule).setEx.setAll
noncomputable def atPairOmega := (towerWith pairedRule).setEx.setAll

variable {S : System} {M : Model S.Num} (h : Sound S M)

include h

theorem zero_step (r z : S.Num) (B T : Set S.Num) :
    zeroRule.holds S [z,r] [T,B] ↔ transition S M atZero {i | S.pair r i ∈ T} z := by
  rw [zeroRule,h.holds_accepts,h.reverse,transition,zero_route]
  have e : Term.zero.eval S [z,r] = M.zero := h.zero
  rw [e]
  rfl

theorem pair_step (r z : S.Num) (B T : Set S.Num) :
    pairedRule.holds S [z,r] [T,B] ↔ transition S M atPair {i | S.pair r i ∈ T} z := by
  rw [pairedRule,h.holds_accepts,h.reverse,transition,pair_route,← h.left,← h.right]
  rfl

variable (s : S.Base) (b : Tables.Base S.carrier)
  [(s.model b).SyntaxLaws] [(s.model b).DomainLaws] [(s.model b).ShortTraces]

include s b

theorem zero_equivalence [(s.model b).JumpLaws] :
    S.Truth ↔ atZeroOmega.holds S [] [] := by
  have a := zeroAccess s b h
  exact (System.truth_iff s b).trans <| Iff.trans
    ⟨fun t => generate s b h t atZero,a.sat⟩ (tower_bridge s b (zero_step h)
      (route s b M atZero) (fun X z => System.oracle_iff s b X _ _)).symm

theorem pair_equivalence (q : ∀ t ∈ Frame.pairedMachine.program.tests, FiniteTest.Valid S.carrier t) :
    S.Truth ↔ atPairOmega.holds S [] [] := by
  have a := pairAccess s b h q
  exact (System.truth_iff s b).trans <| Iff.trans
    ⟨fun t => generate s b h t atPair,a.sat⟩ (tower_bridge s b (pair_step h)
      (route s b M atPair) (fun X z => System.oracle_iff s b X _ _)).symm

end Idempotent_Ultrafilters.Higher.Second.Bridge
