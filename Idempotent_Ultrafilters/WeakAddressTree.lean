module

public import Idempotent_Ultrafilters.WeakAddressFamily
public import Idempotent_Ultrafilters.WeakTree

/-! # Uniform evaluation and real matrices with recoded addresses -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak

variable {C : Frame false} {d : Weak C}

namespace Address

variable (a : Address d)

theorem matrices (P : (C.Num → C.Num → C.Num) → Prop) :
    (∃ Y, C.Bits Y ∧ P (fun i j => C.read Y (a.pair i j))) ↔
      ∃ T, C.Bits T ∧ P (fun i j => C.read T (C.pair i j)) := by
  constructor
  · rintro ⟨Y,b,p⟩
    obtain ⟨T,e⟩ := a.backward Y
    exact ⟨T,e.bits.mpr b,by unfold Correspond at e; simpa only [e] using p⟩
  rintro ⟨T,b,p⟩
  obtain ⟨Y,e⟩ := a.forward T
  exact ⟨Y,e.bits.mp b,by unfold Correspond at e; simpa only [e] using p⟩

theorem at_valid (B X : C.Real) {i : C.Num} (v : a.Valid i) :
    a.asserts B i X ↔
      ∃ T, (C.Bits T ∧ a.Clauses (C.mixed B X) T) ∧ C.read T i = C.zero := by
  unfold Valid at v
  simp only [asserts,satAt,v,join_split,and_assoc]

theorem tree_compiles [C.SyntaxLaws] [C.DomainLaws] [VarTree.Laws C]
    (v : d.V.QueryOps) (h : a.SatAll) :
    ∃ u : PRCode 1, (∀ i, a.Valid (d.M.unary u i)) ∧
      ∀ c : C.Real, ∃ B, C.Bits B ∧
        ∀ (i : C.Num) (X : C.Real), C.Bits X →
          ((∃ V, VarTree.AtHeight i c X V ∧ C.read V C.zero = C.zero) ↔
            a.asserts B (d.M.unary u i) X) := by
  obtain ⟨u,valid,ok⟩ := d.tree_compiles v (a.truth.mp h)
  have undo (i) : d.M.unary a.decode (d.M.unary (a.encode.at1 u) i) = d.M.unary u i := by
    have e : d.M.unary (a.encode.at1 u) i = d.M.unary a.encode (d.M.unary u i) :=
      d.M.run_at1 _ _ _
    rw [e,a.encode_eq,a.decode_eq,split₁,split₂,C.pair_left_right]
  refine ⟨a.encode.at1 u,fun i => by rw [a.valid,undo]; exact valid _,fun c => ?_⟩
  obtain ⟨B,b,_,f⟩ := ok c
  exact ⟨B,b,fun i X x => by rw [a.query,undo]; exact f i X x⟩

end Address

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak
