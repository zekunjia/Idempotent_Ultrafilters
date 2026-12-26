module

public import Idempotent_Ultrafilters.MassCharge

/-! # Pushforwards of internal charges and their limits -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Filter

variable {M : Set V} {X Y : V} {w : V → ℝ} {F : V → V}

/-- Restrict inverse images to the support; the map need only send
points of this set into the target. -/
noncomputable def push (X : V) (w : V → ℝ) (F : V → V) (A : V) :=
  w (ZFSet.sep (fun x => F x ∈ A) X)

theorem Charge.push (hw : Charge M X w) (h : TransitiveZF M) (mx : X ∈ M)
    (hf : Endomap M F) (into : ∀ x ∈ X, F x ∈ Y) :
    Charge M Y (Mass.push X w F) := by
  let pre (A : V) := ZFSet.sep (fun x => F x ∈ A) X
  have term : Endomap M pre := by
    intro k a ha
    exact (Term.param mx).comprehend h (fun v x => F x ∈ a v)
      ((hf (first M k)).mem ha.weaken)
  change Charge M Y (fun A => w (pre A))
  refine ⟨fun ha => hw.coded (term ha),fun _ ma => hw.bounded _ (term.closed ma),?_,?_,?_⟩
  · have eq : pre Y = X := ZFSet.ext fun x =>
      ZFSet.mem_sep.trans (and_iff_left_of_imp (into x))
    rw [eq,hw.total]
  · intro A _
    apply congrArg w
    apply ZFSet.ext
    intro x
    simp only [pre,ZFSet.mem_sep,ZFSet.mem_inter]
    exact and_congr_right fun hx => (and_iff_left (into x hx)).symm
  · intro A ma B mb dis
    have e : pre (A ∪ B) = pre A ∪ pre B := by
      apply ZFSet.ext
      intro x
      simp only [pre,ZFSet.mem_sep,ZFSet.mem_union,and_or_left]
    rw [e]
    exact hw.add _ (term.closed ma) _ (term.closed mb) fun x a b =>
      dis (F x) (ZFSet.mem_sep.mp a).2 (ZFSet.mem_sep.mp b).2

variable {G : V → V → V} {u : Ultrafilter V}

/-- Uniformly definable transformations give a uniformly coded family,
not just individual internal pushforwards. -/
theorem Charge.push_family (hw : Charge M X w) (h : TransitiveZF M) (mx : X ∈ M)
    (hg : ∀ {k} {i x : Env k → V}, Term M i → Term M x →
      Term M (fun v => G (i v) (x v))) :
    Family M (fun i => Mass.push X w (G i)) := by
  intro k i a hi ha
  exact hw.coded ((Term.param mx).comprehend h (fun v x => G (i v) x ∈ a v)
    ((hg hi.weaken (first M k)).mem ha.weaken))

/-- The target condition need hold only at almost all indices. -/
theorem Charge.push_limit (hw : Charge M X w) (h : TransitiveZF M) (mx : X ∈ M)
    (hg : ∀ {k} {i x : Env k → V}, Term M i → Term M x →
      Term M (fun v => G (i v) (x v)))
    (tr : Trace M u.toFilter) (into : ∀ᶠ i in u, ∀ x ∈ X, G i x ∈ Y) :
    Charge M Y (Mass.limit u (fun i => Mass.push X w (G i))) := by
  apply Charge.limit h tr (hw.push_family h mx hg)
  obtain ⟨D,md,_,_,ev,_⟩ := tr.coded
  filter_upwards [ev,into] with i hi gi
  exact hw.push h mx (fun x => hg (Term.param (h.transitive md hi)) x) gi

end Idempotent_Ultrafilters.Universe.Mass
