module

public import Idempotent_Ultrafilters.SecondBridgeDispatch

/-! # Agreement with the original separate-list numbering at every index -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Bridge

open Lambda.Henkin Internal.Jump PRCode Nat.Partrec Encodable Denumerable
open Internal.Truth (Rel)

theorem split_correct (B : Rel) (e x : ℕ) :
    Lists.stops B (asList e) x ↔ Halts B e x := by
  simp only [asList,Lists.stops_iff,Lists.convert_spec,Halts]
  constructor
  · rintro ⟨w,_,⟨n,h,rfl⟩,t⟩
    rw [splitFn,ofNat_encode,Lists.split_spec] at t
    exact ⟨w,_,by rw [encode_ofNat]; exact h,t⟩
  · rintro ⟨w,l,h,t⟩
    exact ⟨w,_,⟨_,h,rfl⟩,by rw [splitFn,ofNat_encode,ofNat_encode,Lists.split_spec]; exact t⟩

theorem join_correct (B : Rel) (e x : ℕ) :
    Halts B (standard.codeNode 6 joinCode e) x ↔ Lists.stops B e x := by
  have k : standard.codeNode 6 joinCode e = Lists.convert joinPr e := by
    rw [Lists.convert,← std_codeComp,encode_ofNat]
    rfl
  simp only [k,Lists.stops_iff,Halts,Lists.convert_spec]
  constructor
  · rintro ⟨w,l,⟨n,h,r⟩,t⟩
    obtain rfl := encode_injective r
    exact ⟨w,n,h,(Lists.join_spec _ _).mp t⟩
  · rintro ⟨w,n,h,t⟩
    exact ⟨w,_,⟨n,h,rfl⟩,(Lists.join_spec _ _).mpr t⟩

theorem specialized (B : Rel) (c a x : ℕ) :
    Lists.stops B (Frame.indexNat c a) x ↔ Lists.stops B c a := by
  have d (w) : (ofNat Code (Frame.indexNat c a)).eval (Nat.pair x w) =
      (ofNat Code c).eval (Nat.pair a w) := by
    rw [show ofNat Code (Frame.indexNat c a) = Code.comp ((ofNat Code c).curry a) .right
      from ofNat_encode _,Code.eval]
    change (Part.some (Nat.pair x w).unpair.2).bind ((ofNat Code c).curry a).eval = _
    rw [Nat.unpair_pair]
    exact (Part.bind_some w (fun i => ((ofNat Code c).curry a).eval i)).trans
      (Code.eval_curry _ _ _)
  simp only [Lists.stops_iff,d]

theorem eval_copy (x : ℕ) : copy.eval x = Part.some x := Code.eval_id x

theorem eval_again (x : ℕ) : againCopy.eval x = Part.some x := by
  change (copy.eval x).bind copy.eval = _
  rw [eval_copy]
  exact (Part.bind_some x (fun i => copy.eval i)).trans (eval_copy x)

theorem identity (B : Rel) {c : Code} (hc : ∀ x, c.eval x = Part.some x) (e x : ℕ) :
    Lists.stops B (standard.codeNode 6 e (encode c)) x ↔ Lists.stops B e x := by
  have m : standard.codeNode 6 e (encode c) = encode (Code.comp (ofNat Code e) c) := by
    rw [← std_codeComp,encode_ofNat]
  have q (i) : (Code.comp (ofNat Code e) c).eval i = (ofNat Code e).eval i := by
    change (c.eval i).bind _ = _
    rw [hc]
    exact Part.bind_some i (fun j => (ofNat Code e).eval j)
  simp only [m,Lists.stops_iff,ofNat_encode,q]

end Idempotent_Ultrafilters.Higher.Second.Bridge
