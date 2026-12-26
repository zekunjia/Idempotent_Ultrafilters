module

public import Idempotent_Ultrafilters.NumericalLeast
public import Idempotent_Ultrafilters.NumericalHistory

/-! # Functional graphs of finite runs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {C : Frame indexed} {Γ Δ Θ : Ctx} {σ τ : Ty}

variable {a : C.Num} {Q : C.Num → C.Num → C.Num → Prop}

def Run (a : C.Num) (Q : C.Num → C.Num → C.Num → Prop) (n x : C.Num) :=
  ∃ s, C.historyAt s C.zero = a ∧ C.historyAt s n = x ∧
    ∀ i, C.LT i n → Q i (C.historyAt s i) (C.historyAt s (C.succ i))

theorem runs (hu : C.Projects) (a : C.Num) (d : Ternary C Q) : Binary C (Run a Q) := by
  unfold Binary Run
  apply Numeric.ex hu
  let s : Args C [N,N,N] → C.Num := fun e => e.2
  have hs : Poly C [N,N,N] s := Poly.last
  have n : Poly C [N,N,N] fun e => e.1.1.2 := Poly.last.wk.wk
  apply (Numeric.eq (hs.binary History.entry_pr (.const C.zero)) (.const a)).and
  apply (Numeric.eq (hs.binary History.entry_pr n) Poly.last.wk).and
  apply Numeric.all hu
  apply (Poly.last.lt n.wk).imp
  exact d.on Poly.last (hs.wk.binary History.entry_pr Poly.last)
    (hs.wk.binary History.entry_pr Poly.last.succ)

theorem run_zero (x : C.Num) : Run a Q C.zero x ↔ x = a := by
  constructor
  · rintro ⟨s,p,q,_⟩
    exact q.symm.trans p
  · rintro rfl
    exact ⟨C.historyPut C.zero C.zero _,C.historyAt_put _ _ _,C.historyAt_put _ _ _,
      fun i l => (l (C.zero_le i)).elim⟩

theorem run_succ (n y : C.Num) :
    Run a Q (C.succ n) y ↔ ∃ x, Run a Q n x ∧ Q n x y := by
  constructor
  · rintro ⟨s,p,rfl,h⟩
    exact ⟨_,⟨s,p,rfl,fun i l => h i (l.of_le (C.lt_succ n).le)⟩,h n (C.lt_succ n)⟩
  · rintro ⟨_,⟨s,p,rfl,h⟩,q⟩
    have keep (i) (l : C.LE i n) :
        C.historyAt (C.historyPut s (C.succ n) y) i = C.historyAt s i :=
      C.historyAt_put_ne _ _ _ _ (fun e => C.lt_succ n (e ▸ l))
    refine ⟨_,(keep _ (C.zero_le n)).trans p,C.historyAt_put _ _ _,fun i l => ?_⟩
    have t : C.LE i n := by
      by_contra bad
      exact l ((C.succ_le n i).mpr bad)
    rw [keep _ t]
    by_cases e : i = n
    · subst i
      rwa [C.historyAt_put]
    have b : C.LT i n := fun b => e (t.antisymm b)
    rw [keep _ ((C.succ_le i n).mpr b)]
    exact h i b

theorem Binary.unique_test {P : C.Num → C.Num → Prop} (d : Binary C P) (hu : C.Projects) :
    Numeric C [N] (fun v => ∃! x, P v.2 x) := by
  unfold ExistsUnique
  apply Numeric.ex hu
  apply (d.on Poly.last.wk Poly.last).and
  apply Numeric.all hu
  exact (d.on Poly.last.wk.wk Poly.last).imp (Numeric.eq Poly.last Poly.last.wk)

theorem functional_run (hu : C.Projects) (a : C.Num) (d : Ternary C Q)
    (t : ∀ i x, ∃! y, Q i x y) : ∀ i, ∃! y, Run a Q i y := by
  apply Numeric.induct (P := fun i => ∃! y, Run a Q i y) ((runs hu a d).unique_test hu)
  · exact ⟨a,(run_zero _).mpr rfl,fun _ h => (run_zero _).mp h⟩
  · rintro i ⟨x,p,e⟩
    obtain ⟨y,q,f⟩ := t i x
    refine ⟨y,(run_succ i y).mpr ⟨x,p,q⟩,fun z g => ?_⟩
    obtain ⟨w,m,b⟩ := (run_succ i z).mp g
    exact f z (e w m ▸ b)

/-- The external function denotes the graph; only the graph is
required to be represented internally. -/
theorem iterate_graph (hu : C.Projects) (a : C.Num) (d : Ternary C Q)
    (t : ∀ i x, ∃ y, Q i x y) :
    ∃ f : C.Num → C.Num, Binary C (fun i x => f i = x) ∧ f C.zero = a ∧
      ∀ i, Q i (f i) (f (C.succ i)) := by
  obtain ⟨P,p,uniq,sub⟩ := Ternary.refine_total hu d t
  have ok := functional_run hu a p uniq
  unfold ExistsUnique at ok
  choose f e g using ok
  refine ⟨f,?_,(run_zero _).mp (e _),fun i => ?_⟩
  · apply (runs hu a p).congr
    intro v
    exact ⟨fun h => (g _ _ h).symm,fun h => h ▸ e _⟩
  · obtain ⟨w,b,r⟩ := (run_succ i _).mp (e _)
    exact sub _ _ _ (g i w b ▸ r)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
