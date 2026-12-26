module

public import Idempotent_Ultrafilters.FragmentNumbers
public import Idempotent_Ultrafilters.RelativeLTables

/-!
# Iterating an absolute definable-subset operation

The existence of a table for every input transfers by a single sentence.
Membership induction rather than the transfer principle certifies that
the resulting table still computes the external hierarchy.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Fragment

open ForcingName RelativeL Filter

variable {k : ℕ} {r t a y : Env k → V}

section

variable (s : ∀ {l : ℕ} {f : Env l → V}, Expr f → Expr fun v => step (f v))

include s

theorem level_row (hr : Expr r) (ht : Expr t) (ha : Expr a) (hy : Expr y) :
    Test fun M v => Row M (r v) (t v) (a v) (y v) := by
  unfold Row
  apply Test.and
  · apply ball ha
    apply exValue
    exact ht.weaken.weaken.relation (top k).weaken (top (k+1))
  apply allValue
  have x := top k
  apply (x.mem hy.weaken).iff
  apply (x.mem hr.weaken).or
  apply bex ha.weaken
  apply exValue
  have b := top (k+1)
  have B := top (k+2)
  exact (ht.weaken.weaken.weaken.relation b.weaken B).and (x.weaken.weaken.mem (s B))

theorem level_table (hr : Expr r) (ht : Expr t) :
    Test fun M v => Table M (r v) (t v) := by
  unfold Table
  apply allValue
  apply allValue
  have x := (top k).weaken
  have y := top (k+1)
  exact (ht.weaken.weaken.relation x y).imp
    (level_row s hr.weaken.weaken ht.weaken.weaken x y)

theorem level_key (hr : Expr r) (ha : Expr a) (ht : Expr t) :
    Test fun M v => HasKey M (r v) (a v) (t v) := by
  unfold HasKey
  apply (level_table s hr ht).and
  apply exValue
  exact ht.weaken.relation ha.weaken (top k)

theorem level_tables :
    ∀ᶠ M in fragments, ∀ R ∈ M, ∀ z ∈ M, ∃ T ∈ M, HasKey M R z T := by
  have h : Test fun M (_ : Env 0) => ∀ R ∈ M, ∀ z ∈ M, ∃ T ∈ M, HasKey M R z T := by
    apply allValue
    apply allValue
    apply exValue
    exact level_key s (top 0).weaken.weaken (top 1).weaken (top 2)
  exact (h.transfer (fun _ m _ _ _ mr _ mz => table_exists m mr mz)).mono
    fun _ e => e Fin.elim0 (fun i => Fin.elim0 i)

/-- The base and the stage index may both vary. -/
theorem level_of_step (hr : Expr r) (ha : Expr a) :
    Expr fun v => level (r v) (a v) := by
  apply Expr.of_graph _ (fun _ h v hv =>
    level_mem h (at_zf hr.closed h v hv) (at_zf ha.closed h v hv))
  have test : Test fun M (v : Env (k+1)) =>
      ∃ T ∈ M, Table M (r (drop v)) T ∧ ZFSet.pair (a (drop v)) (v 0) ∈ T := by
    apply exValue
    exact (level_table s hr.weaken.weaken (top (k+1))).and
      ((top (k+1)).relation ha.weaken.weaken (top k).weaken)
  apply test.congr'
  filter_upwards [down,level_tables s,(s (top 0)).closed,hr.weaken.closed,ha.weaken.closed]
    with M tr tables stepIn rIn aIn v hv
  have closed (z : V) (mz : z ∈ M) : step z ∈ M :=
    stepIn (fun _ => z) (fun _ => mz)
  have mr := rIn v hv
  have ma := aIn v hv
  constructor
  · rintro ⟨T,_,p,e⟩
    exact (p.accurate_of_closed tr closed mr _ ma _ (hv 0) e).1
  · intro eq
    obtain ⟨T,mt,p,Y,my,e⟩ := tables _ mr _ ma
    have ey := (p.accurate_of_closed tr closed mr _ ma Y my e).1
    exact ⟨T,mt,p,by rw [eq.trans ey.symm]; exact e⟩

end

end Idempotent_Ultrafilters.Universe.Fragment
