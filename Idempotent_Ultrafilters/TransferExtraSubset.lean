module

public import Idempotent_Ultrafilters.TransferExtraGenerator
public import Idempotent_Ultrafilters.RelativeLReals

/-! # The least transitive inner model over a bounded set of ordinals -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.RelativeL

open ForcingName

variable {W N : Set V} {a c b : V}

/-- For `b ⊆ a`, `a` an ordinal, this is the constructible hierarchy with
transitive seed containing precisely the parameter and the ordinals below
the bound. Its minimality shows independence of that bound. -/
noncomputable def overSubset (W : Set V) (a b : V) : Set V := build W (insert b a)

theorem subset_seed_transitive (oa : a.IsOrdinal) (sb : b ⊆ a) :
    (insert b a : V).IsTransitive := by
  intro x hx y hy
  apply ZFSet.mem_insert_of_mem
  rcases ZFSet.mem_insert_iff.mp hx with rfl | hx
  · exact sb hy
  · exact oa.subset_of_mem hx hy

theorem overSubset_zf (h : TransitiveZF W) (ma : a ∈ W) (oa : a.IsOrdinal)
    (mb : b ∈ W) (sb : b ⊆ a) : TransitiveZF (overSubset W a b) :=
  build_zf h (insert_mem h mb ma) (subset_seed_transitive oa sb)

theorem subset_parameter (h : TransitiveZF W) (oa : a.IsOrdinal) (sb : b ⊆ a) : b ∈ overSubset W a b :=
  build_down (M := W) (R := insert b a)
    (subset_seed_transitive oa sb) (seed_inside h _) (ZFSet.mem_insert _ _)

theorem overSubset_minimal (ma : a ∈ W) (oa : a.IsOrdinal) (hn : TransitiveZF N)
    (mb : b ∈ N) (ord : ∀ x ∈ W, x.IsOrdinal → x ∈ N) :
    overSubset W a b ⊆ N :=
  minimal hn (insert_mem hn mb (ord a ma oa)) ord

theorem overSubset_absolute (h : TransitiveZF W) (hn : TransitiveZF N)
    (ma : a ∈ W) (oa : a.IsOrdinal) (mc : c ∈ N) (oc : c.IsOrdinal)
    (wb : b ∈ W) (nb : b ∈ N) (sa : b ⊆ a) (sc : b ⊆ c)
    (ord : ∀ x, x.IsOrdinal → (x ∈ W ↔ x ∈ N)) :
    overSubset W a b = overSubset N c b := by
  apply Set.Subset.antisymm
  · apply overSubset_minimal ma oa (overSubset_zf hn mc oc nb sc)
      (subset_parameter hn oc sc)
    exact fun x mx ox => ordinals hn (subset_seed_transitive oc sc) ((ord x ox).mp mx) ox
  · apply overSubset_minimal mc oc (overSubset_zf h ma oa wb sa)
      (subset_parameter h oa sa)
    exact fun x mx ox => ordinals h (subset_seed_transitive oa sa) ((ord x ox).mpr mx) ox

/-- A bounded subset added by set forcing over the constructible universe
generates a forcing extension in its own right, on a suborder of the
power set of the original carrier. -/
theorem overSubset_presentation {M : Set V} {P : Type} [Preorder P]
    (S : Site M P) (h : TransitiveZF M) (hl : build M ∅ = M)
    {G : Set P} (hg : S.GroundGeneric G)
    (hw : TransitiveZF W) (ord : ∀ x, x.IsOrdinal → (x ∈ W ↔ x ∈ M))
    (ma : a ∈ M) (oa : a.IsOrdinal) (wm : b ∈ W) (mb : b ∈ S.ext G) (sb : b ⊆ a) :
    ∃ Q : Type, ∃ _ : Preorder Q, ∃ T : Site M Q, ∃ F,
      T.carrier ⊆ internalPower M S.carrier ∧ T.GroundGeneric F ∧
      T.ext F = overSubset W a b := by
  obtain ⟨Q,i,T,F,small,hf,bf,least⟩ := S.generate_subset h hg ma mb sb
  let Z := S.ext G
  let N := overSubset Z a b
  have zf : TransitiveZF Z := S.generic_extension h hg
  have za : a ∈ Z := S.includes h hg.1 ma
  have hn : TransitiveZF N := overSubset_zf zf za oa mb sb
  have ordN (x) (mx : x ∈ M) (ox : x.IsOrdinal) : x ∈ N :=
    ordinals zf (subset_seed_transitive oa sb) (S.includes h hg.1 mx) ox
  have sub : M ⊆ N :=
    Set.Subset.trans (Set.Subset.refl M) (show M ⊆ N from by
      conv_lhs => rw [← hl]
      exact minimal hn hn.empty ordN)
  refine ⟨_,_,T,F,small,hf,?_⟩
  apply Set.Subset.antisymm
  · have ew : N = overSubset W a b := overSubset_absolute zf hw za oa
      ((ord a oa).mpr ma) oa mb wm sb sb
      (fun x ox => (S.ordinals h hg.1 x ox).trans (ord x ox).symm)
    exact ew ▸ least N hn sub (subset_parameter zf oa sb)
  · exact overSubset_minimal ((ord a oa).mpr ma) oa (T.generic_extension h hf) bf
      (fun x hx ox => T.includes h hf.1 ((ord x ox).mp hx))

end Idempotent_Ultrafilters.Universe.RelativeL
