module

public import Idempotent_Ultrafilters.FragmentOrderTrace
public import Idempotent_Ultrafilters.FragmentNumbers

/-!
# A uniform order test over finite fragments

The defining formula quantifies over a full trace of the finite orders.
One additional valid sentence ensures existence of traces. Their correctness
is external and does not require the domain to satisfy a recursion scheme.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Fragment

open ForcingName SeedOrder Filter

variable {n : ℕ} {t r x y : Env n → V}

private theorem initial_test (ht : Expr t) (hx : Expr x) (hy : Expr y) :
    Test fun _ v => Initial (t v) (x v) (y v) :=
  (hx.mem ht).and ((hy.mem ht).and (hx.ordinal.and
    (hy.ordinal.and ((hx.eq hy).or (hx.mem hy)))))

private theorem fresh_test (ht : Expr t) (hr : Expr r) (hx : Expr x) :
    Test fun _ v => Fresh (t v) (Encoded (r v)) (x v) := by
  unfold Fresh
  apply (hx.mem ht).and
  apply (hr.relation hx hx).neg.and
  apply bex ht
  apply bex ht.weaken
  let a := (top n).weaken
  let b := top (n+1)
  exact (hx.weaken.weaken.eq (a.pair b)).and
    ((hr.weaken.weaken.relation a a).and (hr.weaken.weaken.relation b b))

private theorem lex_test (ht : Expr t) (hr : Expr r) (hx : Expr x) (hy : Expr y) :
    Test fun _ v => SeedOrder.Lex (t v) (Encoded (r v)) (x v) (y v) := by
  unfold SeedOrder.Lex
  apply bex ht
  apply bex ht.weaken
  apply bex ht.weaken.weaken
  apply bex ht.weaken.weaken.weaken
  let a := (top n).weaken.weaken.weaken
  let b := (top (n+1)).weaken.weaken
  let c := (top (n+2)).weaken
  let d := top (n+3)
  let w := hr.weaken.weaken.weaken.weaken
  exact (hx.weaken.weaken.weaken.weaken.eq (a.pair b)).and
    ((hy.weaken.weaken.weaken.weaken.eq (c.pair d)).and
      ((w.relation a c).and ((a.eq c).imp (w.relation b d))))

private theorem next_test (ht : Expr t) (hr : Expr r) (hx : Expr x) (hy : Expr y) :
    Test fun _ v => Next (t v) (Encoded (r v)) (x v) (y v) :=
  (hr.relation hx hy).or ((fresh_test ht hr hy).and
    ((hr.relation hx hx).or ((fresh_test ht hr hx).and (lex_test ht hr hx hy))))

theorem trace_test (ht : Expr t) (hr : Expr r) : Test fun M v => SeedOrder.Trace M (t v) (r v) := by
  unfold SeedOrder.Trace
  apply Test.and
  · apply ball Expr.omega
    apply exValue
    exact hr.weaken.weaken.relation (top n).weaken (top (n+1))
  apply Test.and
  · apply allValue
    apply (hr.weaken.relation (Expr.nat 0) (top n)).imp
    unfold Matches
    apply ball ht.weaken
    apply ball ht.weaken.weaken
    let x := (top (n+1)).weaken
    let y := top (n+2)
    exact ((top n).weaken.weaken.relation x y).iff
      (initial_test ht.weaken.weaken.weaken x y)
  · apply ball Expr.omega
    apply allValue
    apply (hr.weaken.weaken.relation (top n).weaken (top (n+1))).imp
    apply allValue
    apply (hr.weaken.weaken.weaken.relation (top n).weaken.weaken.succ (top (n+2))).imp
    unfold Matches
    apply ball ht.weaken.weaken.weaken
    apply ball ht.weaken.weaken.weaken.weaken
    let x := (top (n+3)).weaken
    let y := top (n+4)
    exact ((top (n+2)).weaken.weaken.relation x y).iff
      (next_test ht.weaken.weaken.weaken.weaken.weaken
        (top (n+1)).weaken.weaken.weaken x y)

private theorem read_test (ht : Expr t) (hr : Expr r) (hx : Expr x) (hy : Expr y) :
    Test fun M v => SeedOrder.Reads M (t v) (r v) (x v) (y v) := by
  unfold SeedOrder.Reads
  apply (hx.mem ht).and
  apply (hy.mem ht).and
  apply bex Expr.omega
  apply exValue
  exact (hr.weaken.weaken.relation (top n).weaken (top (n+1))).and
    ((top (n+1)).relation hx.weaken.weaken hy.weaken.weaken)

theorem Expr.whole (ht : Expr t) (hx : Expr x) (hy : Expr y) :
    Test fun _ v => SeedOrder.Whole (t v) (x v) (y v) := by
  have has : Test fun M v => ∃ A ∈ M, SeedOrder.Trace M (t v) A :=
    exValue (fun M v A => SeedOrder.Trace M (t v) A) (trace_test ht.weaken (top n))
  have ev := has.transfer fun _ h v hv => trace_exists h (at_zf ht.closed h v hv)
  apply (exValue (fun M v A => SeedOrder.Trace M (t v) A ∧ SeedOrder.Reads M (t v) A (x v) (y v))
    ((trace_test ht.weaken (top n)).and (read_test ht.weaken (top n) hx.weaken hy.weaken))).congr'
  filter_upwards [ev] with M e v hv
  obtain ⟨A,ma,a⟩ := e v hv
  exact ⟨fun ⟨_,_,p,q⟩ => p.reads.mp q,fun d => ⟨A,ma,a,a.reads.mpr d⟩⟩

theorem Expr.transitive_whole (ht : Expr t) (hx : Expr x) (hy : Expr y) :
    Test fun _ v => (t v).IsTransitive ∧ SeedOrder.Whole (t v) (x v) (y v) :=
  ht.transitive.and (ht.whole hx hy)

end Idempotent_Ultrafilters.Universe.Fragment
