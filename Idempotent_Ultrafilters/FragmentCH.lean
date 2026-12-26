module

public import Idempotent_Ultrafilters.OrderContinuum
public import Idempotent_Ultrafilters.FragmentChoiceSentences

/-!
# A parameter-free continuum hypothesis sentence

The order ranges over exactly the internal subsets of the natural
numbers. Both least elements and enumeration of initial segments
are tested with quantifiers in the same domain.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Fragment

open ForcingName Filter

variable {n : ℕ} {w l : Env n → V}

theorem indexOrder (a : Expr w) (b : Expr l) :
    Test fun M v => IndexOrder M (w v) (l v) := by
  have anti : Test fun _ v => ∀ x ∈ w v, ∀ y ∈ w v,
      ZFSet.pair x y ∈ l v → ZFSet.pair y x ∈ l v → x = y := by
    apply ball a
    apply ball a.weaken
    have x := (top n).weaken
    have y := top (n+1)
    have t := b.weaken.weaken
    exact (t.relation x y).imp ((t.relation y x).imp (x.eq y))
  have trans : Test fun _ v => ∀ x ∈ w v, ∀ y ∈ w v, ∀ z ∈ w v,
      ZFSet.pair x y ∈ l v → ZFSet.pair y z ∈ l v → ZFSet.pair x z ∈ l v := by
    apply ball a
    apply ball a.weaken
    apply ball a.weaken.weaken
    have x := (top n).weaken.weaken
    have y := (top (n+1)).weaken
    have z := top (n+2)
    have t := b.weaken.weaken.weaken
    exact (t.relation x y).imp ((t.relation y z).imp (t.relation x z))
  have least : Test fun M v => ∀ B ∈ M, B ⊆ w v → (∃ x, x ∈ B) →
      ∃ x ∈ B, ∀ y ∈ B, ZFSet.pair x y ∈ l v := by
    apply allValue
    have t := top n
    apply (t.sub a.weaken).imp
    have nonempty : Test fun _ (v : Env (n+1)) => ∃ x, x ∈ v 0 :=
      (bex t (fun _ _ z => z = z) ((top (n+1)).eq (top (n+1)))).congr fun _ _ _ => by simp
    apply nonempty.imp
    apply bex t
    apply ball t.weaken
    exact b.weaken.weaken.weaken.relation (top (n+1)).weaken (top (n+2))
  exact (anti.and (trans.and least)).congr fun _ _ _ =>
    ⟨fun e => ⟨e.1,e.2.1,e.2.2⟩,fun e => ⟨e.antisymm,e.trans,e.least⟩⟩

theorem shortOrder (a : Expr w) (b : Expr l) :
    Test fun M v => ShortOrder M (w v) (l v) := by
  unfold ShortOrder
  apply (indexOrder a b).and
  apply ball a
  apply exValue
  apply (functional (top (n+1))).and
  apply ball a.weaken.weaken
  have x := top (n+2)
  have y := (top n).weaken.weaken
  apply (b.weaken.weaken.weaken.relation x y).imp
  apply Fragment.exNat
  exact (top (n+1)).weaken.weaken.relation (top (n+3)).num x.weaken

theorem realDomain (a : Expr w) : Test fun M v => w v = family (reals M) := by
  have d := allValue (fun _ v x => x ∈ w v ↔ x ⊆ ZFSet.omega)
    (((top n).mem a.weaken).iff ((top n).sub Expr.omega))
  apply d.congr'
  filter_upwards [down, a.closed] with M tr inside v hv
  constructor
  · intro e
    apply ZFSet.ext
    intro x
    rw [mem_internal_power]
    exact ⟨fun hx => by
      have mx := tr (inside v hv) hx
      exact ⟨mx,(e x mx).mp hx⟩, fun hx => (e x hx.1).mpr hx.2⟩
  · intro e x hx
    rw [e, mem_internal_power, and_iff_right hx]

theorem ch_sentence :
    ∃ φ : Formula 0, ∀ M, TransitiveZF M → (ContinuumHypothesis M ↔ φ.sat M Fin.elim0) := by
  have t : Test fun M (_ : Env 0) => ∃ W ∈ M, W = family (reals M) ∧
      ∃ L ∈ M, ShortOrder M W L := by
    apply exValue
    apply (realDomain (top 0)).and
    apply exValue
    exact shortOrder (top 0).weaken (top 1)
  obtain ⟨φ,e⟩ := t.sentence
  refine ⟨φ, fun M h => Iff.trans ?_ (e M h)⟩
  constructor
  · exact fun c => ⟨_,reals_mem h,rfl,c.2⟩
  · rintro ⟨_,_,rfl,c⟩
    exact ⟨uncountable_reals h,c⟩

end Idempotent_Ultrafilters.Universe.Fragment
