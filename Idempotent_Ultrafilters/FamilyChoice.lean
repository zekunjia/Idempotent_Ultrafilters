module

public import Idempotent_Ultrafilters.OrderedIdempotent
public import Idempotent_Ultrafilters.LeastFamilyModel
public import Idempotent_Ultrafilters.RelNoIdempotent
public import Idempotent_Ultrafilters.UniverseEncoding

/-! # Choice and non-generation in the least model containing a family -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.LeastFamilyModel

open ForcingName

variable {W M : Set V} {p : Mixed.Family}

theorem choice (n : LeastFamilyModel W M p) (ho : OrdersReals M) : InternalChoice M := by
  obtain ⟨N,t,w,ac⟩ := ho.choice_submodel n.zf n.added
  have eq : M = N := Set.Subset.antisymm (n.least _ (n.trans t) w) t.sub
  exact eq.symm ▸ ac

/-- Selectivity alone does not imply generation in a well-orderable instance.
The idempotent is in the least model, not just in the outer universe. -/
theorem nongenerated (n : LeastFamilyModel W M p) (h : TransitiveZF W)
    (hp : SelectiveOn W p) (ho : OrdersReals M) :
    ∃ q, Rel.IsUF M q ∧ Mixed.FreeOn (reals M) q ∧ Mixed.IdempotentOn (reals M) q ∧
      ¬ Rel.Generated M p q := by
  have ac := n.choice ho
  obtain ⟨q,wq,fq,iq⟩ := ac.idempotent n.zf
  have sp := (selective_iff n.zf h n.same _).mpr hp
  exact ⟨q,Rel.of_free wq fq,fq,iq,fun e => e.not_idempotent n.zf ac sp n.added fq iq⟩

end Idempotent_Ultrafilters.Universe.LeastFamilyModel
