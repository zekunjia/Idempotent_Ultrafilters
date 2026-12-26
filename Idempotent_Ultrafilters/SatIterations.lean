module

public import Idempotent_Ultrafilters.SatTranslate
public import Idempotent_Ultrafilters.SatNames
public import Idempotent_Ultrafilters.SatExpand
public import Idempotent_Ultrafilters.NumericalRuns
public import Idempotent_Ultrafilters.SatAll
public import Idempotent_Ultrafilters.LambdaOpRows

/-! # Iteration from one compositional satisfaction table -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

open Internal

variable {C : Frame indexed} {A : C.Num → Prop} {T : C.Real}

variable {f : ℕ → ℕ}

theorem expand_start (C : Frame) (h : Primrec f) (seed : ℕ) :
    C.unary (SatLang.expand_pr h seed) C.zero = C.numeral seed :=
  C.unary_numeral (SatLang.expand_pr h seed) 0

theorem expand_next (C : Frame) (h : Primrec f) (seed : ℕ) (i : C.Num) :
    C.unary (SatLang.expand_pr h seed) (C.succ i) =
      C.unary h (C.unary (SatLang.expand_pr h seed) i) := by
  have a := Computes.var C (fun _ => i) 0
  have p := SatLang.expand_pr h seed
  exact ((a.succ.unary p).eq ((a.unary p).unary h)).valid fun _ => rfl

theorem Binary.through {Γ : Ctx} {k : C.Num → C.Num} {i : Args C Γ → C.Num}
    (b : Binary C (fun j v => k j = v)) (hu : C.Projects) (a : Poly C Γ i)
    (P : Args C Γ → C.Num → Prop) (v : Numeric C (N::Γ) fun e => P e.1 e.2) :
    Numeric C Γ fun e => P e (k (i e)) := by
  apply (Numeric.ex hu (fun e z => k (i e) = z ∧ P e z) ((b.on a.wk Poly.last).and v)).congr
  intro e
  exact ⟨fun ⟨_,h,w⟩ => h.symm ▸ w,fun t => ⟨_,rfl,t⟩⟩

theorem Clauses.iterate_named [C.SyntaxLaws] {D : C.Num → Prop} {j : C.Num}
    (h : C.Clauses D T) (e : names T j A) (hu : C.Projects) (p q : Internal.Truth.Expr) :
    ∃ Y : C.Num → C.Num → Prop, Binary C Y ∧ (∀ z, Y C.zero z ↔ C.run A A q z) ∧
      ∀ i z, Y (C.succ i) z ↔ C.run A (Y i) p z := by
  have base : Build T fun _ s => A (C.slot 0 s) :=
    ⟨fun _ => j, .const _, fun _ _ _ => e⟩
  obtain ⟨f,r,d⟩ := h.translate base p
  obtain ⟨g,_,dg⟩ := h.translate base q
  have step : Ternary C fun _ x y => f x = y := by
    obtain ⟨u,U⟩ := Poly.to_function (f := f) r
    exact Numeric.eq ((Poly.read u Poly.last.wk).congr (fun e => U e.1.2)) Poly.last
  obtain ⟨k,b,z,w⟩ := iterate_graph hu (g j) step (fun _ _ => ⟨_,rfl⟩)
  have first : names T (k C.zero) (C.run A A q) := by
    rw [z]
    exact dg _ _ e
  have next (i) (Y) (v : names T (k i) Y) : names T (k (C.succ i)) (C.run A Y p) := by
    rw [← w i]
    exact d _ _ v
  have canon : ∀ i, names T (k i) (named T (k i)) := by
    apply Numeric.induct (P := fun i => names T (k i) (named T (k i)))
      (b.through hu Poly.last (fun _ t => names T t (named T t))
        (canonical_test T hu Poly.last)) first.canonical
    intro i ih
    exact (next i _ ih).canonical
  refine ⟨fun i => named T (k i),?_,first.named_iff,fun i => (next i _ (canon i)).named_iff⟩
  exact b.through hu Poly.last.wk (fun e t => named T t e.2)
    (sat_test T Poly.last ((Poly.const C.zero).put (.const C.zero) Poly.last.wk))

theorem Clauses.iterate [C.SyntaxLaws] (h : C.Clauses A T) (hu : C.Projects) (p q : Internal.Truth.Expr) :
    ∃ Y : C.Num → C.Num → Prop, Binary C Y ∧ (∀ z, Y C.zero z ↔ C.run A A q z) ∧
      ∀ i z, Y (C.succ i) z ↔ C.run A (Y i) p z :=
  h.iterate_named h.initial hu p q

/-- Purely compositional truth suffices to iterate every fixed template.
Only the graph of the sequence of formula codes has to be internal. -/
theorem NamedOracles.iterations [C.SyntaxLaws] (h : C.NamedOracles) : C.Iterations := by
  refine ⟨fun hu B a p => ?_⟩
  obtain ⟨b,hb⟩ := a.abstract
  obtain ⟨_,T,_,t,v⟩ := h b
  have e : (fun i => C.read b i = C.zero) = B := funext fun i => propext (hb i)
  rw [e] at v
  obtain ⟨Y,d,g,r⟩ := t.iterate_named v hu p (.probe .arg)
  exact ⟨Y,d,fun z => by simpa only [run,value_arg] using g z,r⟩

theorem SatAll.iterations [C.SyntaxLaws] (h : C.SatAll) : C.Iterations := by
  apply NamedOracles.iterations
  intro b
  obtain ⟨_,_,t⟩ := h b
  exact ⟨_,_,_,t,t.initial⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
