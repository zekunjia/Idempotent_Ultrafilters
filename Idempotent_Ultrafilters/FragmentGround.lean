module

public import Idempotent_Ultrafilters.FragmentChoiceSentences
public import Idempotent_Ultrafilters.FragmentStep
public import Idempotent_Ultrafilters.RelativeLTower
public import Idempotent_Ultrafilters.StrongBound

/-! # Parameter-free sentences for strong inaccessibility and constructibility -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Fragment

open ForcingName Filter RelativeL

variable {n : ℕ} {k x : Env n → V}

theorem belowSize (hk : Expr k) (hx : Expr x) :
    Test fun M v => BelowSize M (k v) (x v) := by
  unfold BelowSize
  apply bex hk
  apply exValue
  have f := top (n+1)
  apply (functional f).and
  apply ball hx.weaken.weaken
  apply bex (top n).weaken.weaken
  exact f.weaken.weaken.relation (top (n+3)) (top (n+2)).weaken

private theorem internal_power (hx : Expr x) (ha : Expr k) :
    Test fun M v => ∀ y, y ∈ x v ↔ y ∈ M ∧ y ⊆ k v := by
  have t : Test fun M v => ∀ y ∈ M, y ∈ x v ↔ y ⊆ k v := by
    apply allValue
    exact ((top n).mem hx.weaken).iff ((top n).sub ha.weaken)
  apply t.congr'
  filter_upwards [down,hx.closed] with M tr inside v hv
  exact ⟨fun e y => ⟨fun hy => ⟨tr (inside v hv) hy,(e _ (tr (inside v hv) hy)).mp hy⟩,
    fun z => (e y z.1).mpr z.2⟩,fun e y my => (e y).trans (and_iff_right my)⟩

theorem strongLimit (hk : Expr k) : Test fun M v => StrongLimit M (k v) := by
  have regular : Test fun M v => ∀ a ∈ k v, ∀ f ∈ M, Functional f →
      ∃ b ∈ k v, ∀ i ∈ a, ∀ j ∈ k v, ZFSet.pair i j ∈ f → j ∈ b := by
    apply ball hk
    apply allValue
    have f := top (n+1)
    apply (functional f).imp
    apply bex hk.weaken.weaken
    apply ball (top n).weaken.weaken
    apply ball hk.weaken.weaken.weaken.weaken
    have j := top (n+4)
    exact (f.weaken.weaken.weaken.relation (top (n+3)).weaken j).imp
      (j.mem (top (n+2)).weaken.weaken)
  have strong : Test fun M v => ∀ a ∈ k v, ∀ X ∈ M,
      (∀ x, x ∈ X ↔ x ∈ M ∧ x ⊆ a) → BelowSize M (k v) X := by
    apply ball hk
    apply allValue
    have X := top (n+1)
    exact (internal_power X (top n).weaken).imp (belowSize hk.weaken.weaken X)
  apply (hk.ordinal.and ((Expr.omega.mem hk).and (regular.and strong))).congr'
  filter_upwards [hk.closed] with M c v hv
  exact ⟨fun t => ⟨c v hv,t.1,t.2.1,t.2.2.1,t.2.2.2⟩,
    fun e => ⟨e.ordinal,e.infinite,e.regular,e.strong⟩⟩

theorem inaccessible_sentence :
    ∃ φ : Formula 0, ∀ M, TransitiveZF M → ((∃ k, StrongLimit M k) ↔ φ.sat M Fin.elim0) := by
  apply Test.sentence
  exact (exValue (fun M (_ : Env 0) x => StrongLimit M x) (strongLimit (top 0))).congr
    fun _ _ _ => ⟨fun ⟨x,_,a⟩ => ⟨x,a⟩,fun ⟨x,a⟩ => ⟨x,a.mem,a⟩⟩

theorem constructible_sentence :
    ∃ φ : Formula 0, ∀ M, TransitiveZF M → (build M ∅ = M ↔ φ.sat M Fin.elim0) := by
  have test : Test fun M (_ : Env 0) => ∀ x ∈ M, x ∈ build M ∅ := by
    apply allValue
    change Test fun M (v : Env 1) => ∃ a ∈ M, a.IsOrdinal ∧ v 0 ∈ level ∅ a
    apply exValue
    exact (top 1).ordinal.and ((top 0).weaken.mem (top 1).level)
  obtain ⟨φ,e⟩ := test.sentence
  refine ⟨φ,fun M h => Iff.trans ?_ (e M h)⟩
  exact ⟨fun eq x mx => show x ∈ build M ∅ by rwa [eq],
    fun inc => Set.Subset.antisymm (build_sub h h.empty) (fun _ mx => inc _ mx)⟩

end Idempotent_Ultrafilters.Universe.Fragment
