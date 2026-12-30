module

public import Idempotent_Ultrafilters.LawLiteralChargeAgreement

/-! # The joint law descends from addresses to the terms that they denote -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.LiteralCharge

open ForcingName Set MeasureTheory Filter Words Law.Orbit Collapse RelativeL
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512

abbrev Denotation (N : Set V) := ↥(Set.range (Position.term (N := N)))
abbrev Coordinate (N : Set V) := ℕ ⊕ Member (masks N) × Denotation N

noncomputable def denote : Index N → Coordinate N
  | .inl i => .inl i
  | .inr (g,p) => .inr (g,⟨p.term,p,rfl⟩)

noncomputable def represent : Coordinate N → Index N
  | .inl i => .inl i
  | .inr (g,t) => .inr (g,t.property.choose)

theorem represent_spec (i : Coordinate N) : denote (represent i) = i := by
  rcases i with i|⟨g,t⟩
  · rfl
  · exact congrArg Sum.inr (Prod.ext rfl (Subtype.ext t.property.choose_spec))

def cylinder (P Q : Finset (Coordinate N)) : Set (Coordinate N → Bool) :=
  {b | (∀ i ∈ P, b i = true) ∧ ∀ i ∈ Q, b i = false}

theorem cylinder_measurable (P Q : Finset (Coordinate N)) : MeasurableSet (cylinder P Q) := by
  have m (F : Finset (Coordinate N)) (t : Bool) :
      MeasurableSet {b : Coordinate N → Bool | ∀ i ∈ F, b i = t} := by
    simp only [ofPred_forall]
    exact MeasurableSet.biInter F.finite_toSet.countable fun i _ =>
      (show Measurable (fun b : Coordinate N → Bool => b i) from measurable_pi_apply i)
        (measurableSet_singleton t)
  exact (m P true).inter (m Q false)

variable (d : System N W v R)

noncomputable def evaluate (b : Board N d.B) (i : Coordinate N) :=
  bit d (represent i) b

theorem evaluate_measurable : Measurable (evaluate d) := by
  apply Measurable.of_eval
  intro i
  rcases i with n|⟨g,t⟩
  · exact measurable_pi_apply (origin d.model,(.inl n : Coord d.B))
  · exact measurable_pi_apply (g,(.inr (Position.label d t.property.choose,none) : Coord d.B))

noncomputable def law := d.table.map (evaluate d)

/-- On a common full-measure set, reading a term has the same value
at every address presenting it, simultaneously for all masks. -/
theorem evaluate_eq (hm : N.Countable) (hv : univ ∈ v) :
    ∀ᵐ b ∂d.table.toMeasure, ∀ i, evaluate d b (denote i) = bit d i b := by
  filter_upwards [coherent d hm hv] with b hb
  rintro (n|⟨g,p⟩)
  · rfl
  · let t : Denotation N := ⟨p.term,p,rfl⟩
    exact hb g _ p t.property.choose_spec

theorem mass (hm : N.Countable) (hv : univ ∈ v) (P Q : Finset (Index N)) :
    (law d).toMeasure.real (cylinder (P.image denote) (Q.image denote)) =
      d.table.toMeasure.real (event d P Q) := by
  change (d.table.toMeasure.map (evaluate d)).real _ = _
  rw [measureReal_def,Measure.map_apply (evaluate_measurable d) (cylinder_measurable _ _),
    measureReal_def]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [evaluate_eq d hm hv] with b hb
  simp only [Set.mem_preimage,cylinder,event,mem_ofPred_eq,Finset.forall_mem_image,hb]

/-- An arbitrary finite choice of presenting addresses. One term can
occur at multiple gates; no equality test on external trees is needed
inside the ground model. -/
def Presents (P : Finset (Coordinate N)) (p : V) :=
  ∃ S : Finset (Index N), S.image denote = P ∧ Supports S p

theorem present (h : TransitiveZF N) (P : Finset (Coordinate N)) :
    ∃ p ∈ N, Presents P p := by
  obtain ⟨p,mp,hp⟩ := support h (P.image represent)
  refine ⟨p,h.transitive (world_mem h (keys_mem h)) mp,_,?_,hp⟩
  rw [Finset.image_image,show denote ∘ represent = (id : Coordinate N → Coordinate N) from
    funext represent_spec,Finset.image_id]

theorem term_cuts (hm : N.Countable) (hv : univ ∈ v) {L : V} (h : Cuts d L)
    {P Q : Finset (Coordinate N)} {p q : V} (a : Presents P p) (b : Presents Q q)
    (i j : ℕ) :
    ZFSet.pair (ZFSet.pair p q) (ZFSet.pair (nat i) (nat j)) ∈ L ↔
      frac i j < (law d).toMeasure.real (cylinder P Q) := by
  obtain ⟨S,rfl,s⟩ := a
  obtain ⟨T,rfl,t⟩ := b
  obtain ⟨x,_,y,_,u,w,c⟩ := h S T
  have px : p = x := by ext z; exact (s z).trans (u z).symm
  have qy : q = y := by ext z; exact (t z).trans (w z).symm
  rw [px,qy,mass d hm hv]
  exact c i j

/-- A single ground-model set of rational cuts gives the probabilities
for every finite cylinder of the joint seed/translated-term law. All
presentations of a finite pattern give the same answer. -/
theorem ground_law (hm : N.Countable) (hv : univ ∈ v) :
    ∃ L ∈ N, Cuts d L ∧
      (∀ P : Finset (Coordinate N), ∃ p ∈ N, Presents P p) ∧
      ∀ (P Q : Finset (Coordinate N)) (p q : V), Presents P p → Presents Q q →
        ∀ i j : ℕ, ZFSet.pair (ZFSet.pair p q) (ZFSet.pair (nat i) (nat j)) ∈ L ↔
          frac i j < (law d).toMeasure.real (cylinder P Q) := by
  obtain ⟨L,m,h⟩ := coded d
  exact ⟨L,m,h,present d.model,fun _ _ _ _ => term_cuts d hm hv h⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.LiteralCharge
