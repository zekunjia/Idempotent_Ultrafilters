module

public import Idempotent_Ultrafilters.LawReindexGates

/-! # Simultaneous lookups of term equations in the full catalog

A ground program has an address in the observation list. At that address
the row codes are literally those of the program. Input listings need
not be injective, and no listing of all terms is required in the ground.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.ListAll

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}
  {d : System N W v R} (l : d.ListAll)

set_option synthInstance.maxSize 512

noncomputable def number (P : Program N) : ℕ :=
  Nat.find (l.onto (origin d.model,P.tag d))

theorem entry_number (P : Program N) :
    l.entry (l.number P) = (origin d.model,P.tag d) :=
  Nat.find_spec (l.onto _)

theorem row_number (P : Program N) (m : ℕ) :
    row N (coords N d.H) (l.pos (l.number P)).val m =
      row N (coords N d.H) (P.tag d).val m := by
  rw [pos,l.entry_number]
  exact d.origin_eq _ _

theorem number_mem (hw : TransitiveZF W) (sub : N ⊆ W) {f : ℕ → Program N}
    (mf : omegaGraph (fun i => (f i).raw) ∈ W) : MapCode W (l.number ∘ f) := by
  let P (i j : ℕ) := l.entry j = (origin d.model,(f i).tag d)
  have tst : Diagonal.BinaryTest W P := by
    intro k i j hi hj
    apply ((Diagonal.term hw l.available hj).eq
      ((Term.param hw.empty).pair (Diagonal.term hw (Program.tags_mem d hw sub f mf) hi) hw)).congr
    intro a _
    rw [ZFSet.pair_inj]
    unfold P
    rw [Prod.ext_iff]
    simp only [origin,Subtype.ext_iff]
  have ex : ∀ i, ∃ j, P i j := fun i => l.onto _
  have eq : l.number ∘ f = Diagonal.pick ex := by
    funext i
    rw [Function.comp_apply]
    apply le_antisymm
    · exact Nat.find_min' (l.onto _) (Diagonal.pick_spec ex i)
    · unfold Diagonal.pick
      exact @Nat.find_min' (P i) (fun x => Classical.propDecidable (P i x)) (ex i) _
        (l.entry_number (f i))
  rw [eq]
  have g : Unary W (Diagonal.pick ex) := Diagonal.least hw tst ex
  exact g.graph_mem hw

noncomputable def reply (E : Encoding) (z : Law.Sample) (u : Law.Term) : Bool :=
  if m : E.raw numbers.toEmbedding u ∈ N then
    z.2 (l.number (E.program numbers.toEmbedding u m)) else false

/-- All individually coded terms with coded immediate subterms,
evaluated simultaneously. The quantifier over codes is inside the
pointwise property, not outside the almost-everywhere quantifier. -/
def Renders (T : Law.Tests) (z : Law.Sample) :=
  ∀ E : Encoding, ∀ t : Law.Term, ∀ mt : E.raw numbers.toEmbedding t ∈ N,
    E.Children numbers.toEmbedding N t → ∀ m,
    t.test ((z.1,fun n => ((t.child n).map (l.reply E z)).getD false),m) =
      T (l.number (E.program numbers.toEmbedding t mt)) z m

variable {T : Law.Tests}

theorem renders (hm : N.Countable) (hv : univ ∈ v)
    (a : Interprets d.law numbers.toEmbedding l.pos T) :
    ∀ᵐ y ∂d.law.toMeasure, l.Renders T (sample numbers.toEmbedding l.pos y) := by
  filter_upwards [d.chart_hits hm,d.profile hm hv,Program.all_evaluate d hm,a]
    with y hit prof all eval
  have rows (P : Program N) :
      d.data y (l.pos (l.number P)) = d.data y (P.tag d) := by
    rw [(hit.2 _).2,(hit.2 _).2]
    exact Set.ext fun m => by simp only [filterRow,mem_ofPred_eq,l.row_number]
  have same (P : Program N) : y (.inr (l.pos (l.number P),none)) = y (.inr (P.tag d,none)) :=
    Bool.eq_iff_iff.mpr (by rw [← prof.1.answer,← prof.1.answer,rows])
  intro E t mt kids m
  have eq : l.reply E (sample numbers.toEmbedding l.pos y) = E.responses numbers.toEmbedding d y := by
    funext u
    unfold reply Encoding.responses
    split
    · exact same _
    rfl
  rw [eq,eval]
  apply (E.evaluated _ d t mt kids (all _) m).trans
  exact Bool.eq_iff_iff.mpr (Set.ext_iff.mp (rows _).symm m)

variable {l} {z : Law.Sample}

theorem Renders.test (u : l.Renders T z) (E : Encoding) (C : Listing)
    (small : ∀ i, E.raw numbers.toEmbedding (C.term i) ∈ N) (i m : ℕ) :
    let f := fun j => l.number (E.program numbers.toEmbedding (C.term j) (small j))
    C.tests i (Reindex.pull f z) m = T (f i) z m := by
  intro f
  have a (j) : l.reply E z (C.term j) = z.2 (f j) := by
    rw [reply,dite_eq_left (small j)]
  have children : E.Children numbers.toEmbedding N (C.term i) := by
    intro n s hs
    rw [Circuit.child] at hs
    cases q : C.index i n with
    | none => simp [q] at hs
    | some j =>
      simp only [q,Option.map_some,Option.some.injEq] at hs
      exact hs ▸ small j
  have ans : C.answers i (Reindex.pull f z) =
      (fun n => (((C.term i).child n).map (l.reply E z)).getD false) := by
    funext n
    rw [Circuit.child,Listing.answers]
    cases C.index i n <;> simp [a,Reindex.pull]
  rw [Listing.tests,ans]
  exact u E _ (small i) children m

theorem Renders.realizer (u : l.Renders T z) (E : Encoding) (C : Listing)
    (small : ∀ i, E.raw numbers.toEmbedding (C.term i) ∈ N)
    {Y : Set ℕ} (a : Law.Realizes T z Y) :
    Law.Realizes C.tests (Reindex.pull
      (fun i => l.number (E.program numbers.toEmbedding (C.term i) (small i))) z) Y := by
  refine ⟨a.1,fun i => ?_⟩
  obtain ⟨k,hk⟩ := a.2 (l.number (E.program numbers.toEmbedding (C.term i) (small i)))
  exact ⟨k,fun m my km => (u.test E C small i m).trans (hk m my km)⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.ListAll
