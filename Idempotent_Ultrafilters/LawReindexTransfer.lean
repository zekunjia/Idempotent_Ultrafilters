module

public import Idempotent_Ultrafilters.LawReindex

/-! # Completeness does not depend on the chosen interpretation of terms

On a sheet that realizes every row, two occurrences of the same term
agree even when their internal codes and their label selectors are
different.  Induction on subterms compares the entire tests, not just
the limiting answers.  The sheet probabilities then give both inclusions
of the corresponding events modulo null sets.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Filter Words Law.Orbit
open Law (Sample)

set_option synthInstance.maxSize 512

variable {N W : Set V} {v : Mixed.Family} {R X Y : Set ℕ}
  {d : System N W v R} {s t : ℕ → Member d.B} {c : Word ↪ ℕ} {C L : Listing}

namespace Reindex

theorem term_eq {z w : Sample} (a : Law.Realizes C.tests z Y)
    (b : Law.Realizes L.tests w Y) (mask : z.1 = w.1) {i j : ℕ}
    (e : C.term i = L.term j) :
    z.2 i = w.2 j ∧ ∀ m, C.tests i z m = L.tests j w m := by
  induction i using (InvImage.wf C.term wellFounded_lt).induction generalizing j with
  | h i ih =>
    have ans : C.answers i z = L.answers j w := by
      funext k
      have q := congrArg (fun u : Law.Term => u.child k) e
      change (C.term i).child k = (L.term j).child k at q
      rw [Circuit.child,Circuit.child] at q
      unfold Listing.answers
      cases u : C.index i k <;> cases u' : L.index j k <;>
        simp only [u,u',Option.map_none,Option.map_some,Option.some.injEq,
          Option.getD_some,Option.getD_none] at q ⊢
      · contradiction
      · contradiction
      exact (ih _ (Law.Term.child_lt (n := k) (by rw [Circuit.child,u]; rfl)) q).1
    have tests (m : ℕ) : C.tests i z m = L.tests j w m := by
      rw [Listing.tests,Listing.tests,e,ans,mask]
    obtain ⟨k,hk⟩ := a.2 i
    obtain ⟨l,hl⟩ := b.2 j
    obtain ⟨m,hm,my⟩ := Diagonal.high a.1 (max k l)
    exact ⟨(hk m my (le_max_left _ _ |>.trans hm)).symm.trans
      ((tests m).trans (hl m my (le_max_right _ _ |>.trans hm))),tests⟩

theorem given_agreement {y : Sheet d.B} (a : d.Agrees y Y)
    (h : ∀ i m, C.tests i (sample c s y) m = y (.inr (s i,some m))) :
    Law.Realizes C.tests (sample c s y) Y := by
  refine ⟨a.1,fun i => ?_⟩
  obtain ⟨b,hb⟩ := a.2 (s i)
  exact ⟨b,fun m my bm => (h i m).trans (hb m my bm)⟩

theorem equal_rows (hm : N.Countable) (hx : X ∈ v)
    (a : Interprets d.law c s C.tests) (b : Interprets d.law c t L.tests)
    {i j : ℕ} (e : C.term i = L.term j) (m : ℕ) :
    ∀ᵐ y ∂d.law.toMeasure, y (.inr (s i,some m)) = y (.inr (t j,some m)) := by
  filter_upwards [d.agreement hm hx,a,b] with y hy ha hb
  obtain ⟨Y,_,r⟩ := hy
  have q := term_eq (given_agreement r ha) (given_agreement r hb) rfl e
  exact (ha i m).symm.trans ((q.2 m).trans (hb j m))

end Reindex

theorem System.Meaning.of_ae_subset {u w : V} {A B : Set (Sheet d.B)}
    (a : d.Meaning u A) (b : d.Meaning w B) (e : A ≤ᵐ[d.law.toMeasure] B) :
    Below d.w u w := by
  have p := a.diff b
  have z := p.event.2.tendsto d.model d.stage.alg d.charge
  have q : volume d.stage.w (Mass.diff u w) = 0 :=
    p.volume_eq.symm.trans ((measureReal_eq_zero_iff
      (measure_ne_top d.law.toMeasure _)).mpr (ae_subset.mp e))
  simp only [q,readAt_diff] at z
  exact z

/-- The new list may *extend* the old one. No matching of programs,
index maps, child pointers or row codes needs to be assumed. -/
theorem System.Complete.transfer (q : d.Complete s) (hm : N.Countable) (hx : X ∈ v)
    (a : Interprets d.law c s C.tests) (b : Interprets d.law c t L.tests)
    (sub : range C.term ⊆ range L.term) : d.Complete t := by
  intro u
  obtain ⟨i,hi⟩ := q u
  obtain ⟨j,hj⟩ := sub (mem_range_self i)
  refine ⟨j,fun m => ?_⟩
  have x := (Visible.row d u m).meaning
  have y := (Visible.row d (s i) m).meaning
  have z := (Visible.row d (t j) m).meaning
  have same : d.Meaning (row N (coords N d.H) (t j).val m)
      {w | w (.inr (s i,some m)) = true} := by
    apply z.congr
    filter_upwards [Reindex.equal_rows hm hx a b hj.symm m] with w hw
    exact iff_of_eq (congrArg (· = true) hw.symm)
  exact ⟨x.of_ae_subset same (x.below y (hi m).1),
    same.of_ae_subset x (y.below x (hi m).2)⟩

namespace System.ListAll

variable (l : d.ListAll)

/-- A family of test trees sufficing for *all* interpretations of
arbitrary enumerations containing these trees. The witnessing family
is fixed before the enumeration and before its interpreter. -/
theorem complete_family (hm : N.Countable) (hv : univ ∈ v) (c : Word ≃ ℕ) :
    ∃ A : Law.Catalog, Interprets d.law c.toEmbedding l.pos (Listing.ofCatalog A).tests ∧
      ∀ L : Listing, range A.term ⊆ range L.term → ∀ t : ℕ → Member d.B,
        Interprets d.law c.toEmbedding t L.tests → d.Complete t := by
  obtain ⟨A,a⟩ := l.catalog c hv
  exact ⟨A,a,fun _ sub _ b => l.complete.transfer hm hv a b sub⟩

end System.ListAll

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
