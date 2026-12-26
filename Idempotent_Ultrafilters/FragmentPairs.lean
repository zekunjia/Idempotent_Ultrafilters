module

public import Idempotent_Ultrafilters.FragmentTerms
public import Idempotent_Ultrafilters.RawOrdinals

/-! # Bounded quantification, ordinals and pairing -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Fragment

open ForcingName Set Filter

variable {M N : Set V}

variable {n : ℕ} {f g r : Env n → V}

theorem bex (a : Expr f) (P : Set V → Env n → V → Prop)
    (t : Test fun M (v : Env (n+1)) => P M (drop v) (v 0)) :
    Test fun M v => ∃ x ∈ f v, P M v x := by
  apply (exValue (fun M v x => x ∈ f v ∧ P M v x) (((top n).mem a.weaken).and t)).congr'
  filter_upwards [down,a.closed] with M d e v hv
  exact ⟨fun ⟨x,_,hx⟩ => ⟨x,hx⟩,fun ⟨x,hx,hp⟩ => ⟨x,d (e v hv) hx,hx,hp⟩⟩

theorem ball (a : Expr f) (P : Set V → Env n → V → Prop)
    (t : Test fun M (v : Env (n+1)) => P M (drop v) (v 0)) :
    Test fun M v => ∀ x ∈ f v, P M v x :=
  (bex a (fun M v x => ¬ P M v x) t.neg).neg.congr fun _ _ _ => by simp

namespace Expr

theorem sub (a : Expr f) (b : Expr g) : Test fun _ v => f v ⊆ g v :=
  ball a (fun _ v x => x ∈ g v) ((top n).mem b.weaken)

theorem transitive (a : Expr f) : Test fun _ v => (f v).IsTransitive :=
  ball a (fun _ v x => x ⊆ f v) ((top n).sub a.weaken)

theorem ordinal (a : Expr f) : Test fun _ v => (f v).IsOrdinal := by
  simp only [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  apply a.transitive.and
  apply ball a
  exact (top n).transitive

theorem unordered (a : Expr f) (b : Expr g) : Expr fun v => ({f v,g v} : V) := by
  apply of_membership
  · exact fun M h v hv => h.pairing _ (at_zf a.closed h v hv) _ (at_zf b.closed h v hv)
  · exact (((top n).eq a.weaken).or ((top n).eq b.weaken)).congr fun _ _ _ => ZFSet.mem_pair.symm
  · filter_upwards [a.closed,b.closed] with M u w v hv x hx
    rcases ZFSet.mem_pair.mp hx with rfl|rfl
    · exact u v hv
    · exact w v hv

theorem pair (a : Expr f) (b : Expr g) : Expr fun v => ZFSet.pair (f v) (g v) := by
  have s : Expr fun v => ({f v} : V) := by simpa using a.unordered a
  exact s.unordered (a.unordered b)

theorem relation (c : Expr r) (a : Expr f) (b : Expr g) :
    Test fun _ v => ZFSet.pair (f v) (g v) ∈ r v := (a.pair b).mem c

end Expr

end Idempotent_Ultrafilters.Universe.Fragment
