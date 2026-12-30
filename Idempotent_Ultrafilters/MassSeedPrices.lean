module

public import Idempotent_Ultrafilters.MassActive
public import Idempotent_Ultrafilters.MassPull
public import Idempotent_Ultrafilters.MassStreamOps

/-! # Extending prescribed prices on the active cylinder algebra

Each finite list of events can be priced by a charge supported on
representatives of its nonempty atoms. The representatives may be chosen
independently for each list. Compactness then gives a single internal
charge with all the prescribed prices.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Set
open scoped Classical

/-- Only events in the algebra are subject to the probability laws.
The function used to encode the prices may be zero elsewhere. -/
structure Prices (M : Set V) (X C : V) (w : V → ℝ) : Prop where
  coded : Internal M w
  bounded : ∀ A ∈ C, w A ∈ Icc (0 : ℝ) 1
  total : w X = 1
  add : ∀ A ∈ C, ∀ B ∈ C, (∀ z ∈ A, z ∉ B) → w (A ∪ B) = w A + w B

variable {M : Set V} {X C D : V} {w : V → ℝ}

namespace Prices

/-- Split a region along the tests in S. Within each final cell, send
all points to one representative. It suffices to code inverse images. -/
private theorem representatives (h : TransitiveZF M) (alg : Algebra M X C)
    {S : Set V} (fin : S.Finite) (sub : ∀ A ∈ S, A ∈ C) (hd : D ∈ C) :
    ∃ f : V → V, Endomap M (inverse D f) ∧ (∀ A, inverse D f A ∈ C) ∧
      ∀ x ∈ D, f x ∈ D ∧ ∀ A ∈ S, (f x ∈ A ↔ x ∈ A) := by
  induction S, fin using Set.Finite.induction_on generalizing D with
  | empty =>
    have md := h.transitive alg.family hd
    have pick : ∃ y ∈ M, ∀ x ∈ D, y ∈ D := by
      by_cases ne : ∃ x, x ∈ D
      · obtain ⟨y,hy⟩ := ne
        exact ⟨y,h.transitive md hy,fun _ _ => hy⟩
      · exact ⟨∅,h.empty,fun x hx => False.elim (ne ⟨x,hx⟩)⟩
    obtain ⟨y,my,hy⟩ := pick
    refine ⟨fun _ => y,inverse_internal h md (fun _ => Term.param my),?_,
      fun x hx => ⟨hy x hx,by simp⟩⟩
    intro A
    by_cases e : y ∈ A
    · have eq : inverse D (fun _ => y) A = D := by ext; simp [e]
      rwa [eq]
    · have eq : inverse D (fun _ => y) A = D \ D := by ext; simp [e]
      rw [eq]
      exact alg.diff _ hd _ hd
  | @insert B S _ _ ih =>
    have hb := sub B (mem_insert B S)
    have ss : ∀ A ∈ S, A ∈ C := fun A ha => sub A (mem_insert_of_mem B ha)
    obtain ⟨f,tf,cf,rf⟩ := ih ss (alg.inter _ hd _ hb)
    obtain ⟨g,tg,cg,rg⟩ := ih ss (alg.diff _ hd _ hb)
    let r (x : V) := if x ∈ B then f x else g x
    have eq : inverse D r = fun A => inverse (D ∩ B) f A ∪ inverse (D \ B) g A := by
      funext A
      ext x
      by_cases e : x ∈ B <;> simp [r,e]
    refine ⟨r,?_,?_,?_⟩
    · rw [eq]
      exact fun ta => (tf ta).join (tg ta) h
    · rw [eq]
      exact fun A => alg.join _ (cf A) _ (cg A)
    · intro x hx
      by_cases e : x ∈ B
      · obtain ⟨m,t⟩ := rf x (ZFSet.mem_inter.mpr ⟨hx,e⟩)
        obtain ⟨d,b⟩ := ZFSet.mem_inter.mp m
        unfold r
        rw [ite_eq_left e,Set.forall_mem_insert]
        exact ⟨d,iff_of_true b e,t⟩
      · obtain ⟨m,t⟩ := rg x (ZFSet.mem_sdiff.mpr ⟨hx,e⟩)
        obtain ⟨d,b⟩ := ZFSet.mem_sdiff.mp m
        unfold r
        rw [ite_eq_right e,Set.forall_mem_insert]
        exact ⟨d,iff_of_false b e,t⟩

private theorem finite_extension (p : Prices M X C w) (h : TransitiveZF M)
    (alg : Algebra M X C) (F : V) (sub : F ⊆ C) (fin : FiniteV F) :
    ∃ v, Charge M X v ∧ ∀ A ∈ F, v A = w A := by
  obtain ⟨f,tf,cf,rf⟩ := representatives h alg (S := {A | A ∈ F}) fin
    (fun _ ha => sub ha) alg.univ
  have full : inverse X f X = X := ZFSet.ext fun x =>
    mem_inverse.trans (and_iff_left_of_imp fun hx => (rf x hx).1)
  refine ⟨fun A => w (inverse X f A),
    ⟨fun ta => p.coded (tf ta),fun A _ => p.bounded _ (cf A),?_,?_,?_⟩,?_⟩
  · rw [full,p.total]
  · intro A _
    rw [inverse_inter,full,ZFSet.inter_eq_left_of_subset
      (alg.sub _ (cf A))]
  · intro A _ B _ dis
    rw [inverse_union]
    exact p.add _ (cf A) _ (cf B) fun x a b =>
      dis (f x) (mem_inverse.mp a).2 (mem_inverse.mp b).2
  · intro A ha
    apply congrArg w
    ext x
    rw [mem_inverse]
    exact ⟨fun e => ((rf x e.1).2 A ha).mp e.2,fun e =>
      ⟨alg.sub A (sub ha) e,((rf x (alg.sub A (sub ha) e)).2 A ha).mpr e⟩⟩

/-- Simultaneously preserve every price. In particular, taking
`alg := active_alg h mh mb` gives a charge on the full world without
any input prices on non-cylinder sets. -/
theorem extend (p : Prices M X C w) (h : TransitiveZF M) (hc : InternalChoice M)
    (alg : Algebra M X C) : ∃ v, Charge M X v ∧ ∀ A ∈ C, v A = w A :=
  compact (P := fun A v => v A = w A) h hc alg.family alg.space
    (fun A ha => Closed.eq_const (h.transitive alg.family ha) (w A))
    (fun ta tc => (tableWeight_cut h (Term.param alg.space) tc ta).eq (p.coded ta) h)
    (p.finite_extension h alg)

/-- The code need only give correct rational comparisons on C. The
values of w outside C need not be internal, bounded, or nonnegative. -/
theorem extend_of_code (h : TransitiveZF M) (hc : InternalChoice M)
    (alg : Algebra M X C) {L : V} (ml : L ∈ M)
    (code : ∀ A ∈ C, ∀ i j : ℕ,
      ZFSet.pair A (ZFSet.pair (nat i) (nat j)) ∈ L ↔ frac i j < w A)
    (bd : ∀ A ∈ C, w A ∈ Icc (0 : ℝ) 1) (total : w X = 1)
    (add : ∀ A ∈ C, ∀ B ∈ C, (∀ z ∈ A, z ∉ B) → w (A ∪ B) = w A + w B) :
    ∃ v, Charge M X v ∧ ∀ A ∈ C, v A = w A := by
  have eq (A) (ha : A ∈ C) : readWeight L A = w A :=
    readWeight_eq (bd A ha) (code A ha)
  have p : Prices M X C (readWeight L) := by
    refine ⟨readWeight_internal h ml,fun A _ => readWeight_bounds L A,
      (eq X alg.univ).trans total,?_⟩
    intro A ha B hb dis
    rw [eq _ (alg.join _ ha _ hb),eq _ ha,eq _ hb,add _ ha _ hb dis]
  obtain ⟨v,hv,agree⟩ := p.extend h hc alg
  exact ⟨v,hv,fun A ha => (agree A ha).trans (eq A ha)⟩

end Prices

end Idempotent_Ultrafilters.Universe.Mass
