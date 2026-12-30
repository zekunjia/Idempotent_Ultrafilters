module

public import Idempotent_Ultrafilters.WeakNumbers
public import Idempotent_Ultrafilters.WeakGraphProgram
public import Idempotent_Ultrafilters.ArithmeticScopeTree
public import Idempotent_Ultrafilters.ProgramMix

/-! # Uniform tree queries using only a finite vocabulary -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak

open Internal Scope

variable {C : Frame false} (d : Weak C)


include d in
theorem symbols (v : d.V.QueryOps) : Scope.Symbols C where
  successor := d.graphs.successor
  unary := d.graphs.unary
  binary := by
    let _ := d.graphs
    intro f g u a b r
    exact Weak.binary a b r
  even := by
    intro B X x
    have m : C.unary mixPr = d.M.mix := d.implements.use1 _ v.joint (funext PRCode.std_mix)
    have a : C.unary mixPr (C.binary Primrec.nat_add x x) = C.pair C.zero x := by
      obtain ⟨u,t⟩ := d.arith.double x
      unfold Frame.pair
      rw [m,d.implements.as_add d.core,d.M.mix_eq,u,t,d.implements.as_pair d.core,d.implements.zero]
    simp [mixed,a,joined]

noncomputable def query (p q : Truth.Expr) : PRCode 1 :=
  let a := d.numbers p q
  d.join a ((d.V.twoCode SatLang.clip_pr).at2 a
    ((d.V.twoCode writePr).at2 (d.join .zero .zero) .zero))

theorem query_eq (p q : Truth.Expr) (x : C.Num) :
    d.M.unary (d.query p q) x =
      let a := d.M.unary (d.numbers p q) x
      C.pair a (C.trim a (C.single C.zero)) := by
  simp only [query,join_eval]
  unfold PRCode.Model.unary Frame.trim Frame.single Frame.put join
  rw [d.M.run_at2,d.M.run_at2,d.M.run_at2,d.M.run_zero,← d.implements.binary,
    ← d.implements.binary,← d.implements.binary,← d.implements.zero]
  rfl

theorem query_valid [C.DomainLaws] (p q : Truth.Expr) (x : C.Num) :
    C.Valid (d.M.unary (d.query p q) x) := by
  simp only [query_eq,Valid,left_pair,right_pair,trim_self]

variable [C.SyntaxLaws] [C.DomainLaws]

theorem query_iff (h : C.SatAll) (B X : C.Real) (p q : Truth.Expr)
    {Y : C.Num → C.Num → Prop} (y : Binary C Y)
    (a : ∀ z, Y C.zero z ↔ C.run (C.mixed B X) (C.mixed B X) q z)
    (b : ∀ i z, Y (C.succ i) z ↔ C.run (C.mixed B X) (Y i) p z)
    (i : C.Num) : asserts B (d.M.unary (d.query p q) i) X ↔ Y i C.zero := by
  have e {T} (t : C.Clauses (C.mixed B X) T) :
      C.satAt T (C.left (d.M.unary (d.query p q) i))
        (C.right (d.M.unary (d.query p q) i)) ↔ Y i C.zero := by
    simp only [query_eq,left_pair,right_pair,satAt,trim_self]
    exact (d.numbers_correct t p q y a b i).named_iff C.zero
  constructor
  · rintro ⟨_,_,t,u⟩
    exact (e t).mp u
  · intro r
    obtain ⟨T,bt,t⟩ := h.iterations.satisfaction d.projects
      (A := C.mixed B X) (C.mixed_numeric B X)
    exact ⟨T,bt,t,(e t).mpr r⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak
