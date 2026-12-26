module

public import Idempotent_Ultrafilters.CollapseMenuTransfer
public import Idempotent_Ultrafilters.SampleMenuObstruction

/-! # An obstruction from internal, rather than external, paired readings -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName Set

variable {M N D : Set V} {K a b : V} {G : Set (P K)}

open Track Sample Sample.MenuTable
open scoped Classical

/-- It suffices to solve paired problems for requests coded in the
smaller model and reservoirs in the reflecting family. Soundness, on
the other hand, is only needed for one complete outer listing. -/
theorem menu_bound (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    {J : Mixed.Family} (hj : EndpointIdeal ((site h e.height).ext G) J)
    {w : Mixed.Family} {R : Set ℕ} (r : BranchReflection N w R)
    (hn : TransitiveZF N) (hk : K ∈ N) (sub : N ⊆ (site h e.height).ext G)
    (mr : R ∈ reals ((site h e.height).ext G)) (ri : R.Infinite)
    {U : V} (hu : U ∈ N) {Q : Rule} (d : Track.Internal N Q) (l : Local Q)
    {T : MenuTable} (ht : T.Internal N)
    (solve : ∀ Y ∈ w, ∀ t, omegaGraph t ∈ N → (∀ i, t i ∈ U) → (∀ n, Q n Y t) →
      ∀ B ∈ reals N, ∃ f g, Solution (T.menu t) B Y f g)
    {s : ℕ → V} (ms : omegaGraph s ∈ (site h e.height).ext G)
    (hs : ∀ i, s i ∈ U)
    (q : ∀ X ∈ reals ((site h e.height).ext G), X ⊆ R → X.Infinite → ∀ n, Q n X s)
    (sound : let W := (site h e.height).ext G
             let m := T.menu s
             ∀ f, MapCode W f → m.Valid f → ∀ Y ∈ reals W, Y.Infinite →
               m.Tail f Y → SignedCylinder J (m.maskSet f) Y (Decidable.decide (m.sign f))) :
    False := by
  let W := (site h e.height).ext G
  have hw := (site h e.height).generic_extension h hg
  have count : W.Countable := ((site h e.height).names_countable hm).image _
  have wt : T.Internal W := ⟨sub ht.compat,sub ht.mask,sub ht.bit,sub ht.row⟩
  have ix := indexed hw wt ms
  apply Menu.obstruction _ hw ((site h e.height).full_choice h hg.1 hw hc) count ix hj mr ri sound
  intro A ha X hx sx xi
  obtain ⟨f,g,mf,mg,vf,vg,eq,hits⟩ :=
    menu_transfer e h hc hg r hn hk sub hu d l ht solve ms hs ha hx sx xi (q X hx sx xi)
  obtain ⟨Y,my,sy,yi,tf,tg⟩ := hits.thin hw ix hx mf mg
  exact ⟨Y,my,sy,yi,_,_,mf,mg,vf,vg,eq,tf,tg⟩

end Idempotent_Ultrafilters.Universe.Collapse
