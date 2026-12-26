module

public import Idempotent_Ultrafilters.MassDecode
public import Idempotent_Ultrafilters.UniverseHeredGraph
public import Idempotent_Ultrafilters.UniverseGraphBy

/-! # A hereditarily countable code for a sequence of cylinder streams -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName

variable {M : Set V} {J : V} {k : ℕ} {j t : Env k → V} {m : Env k → ℕ}

noncomputable def decodeLine (M : Set V) (J c : V) :=
  omegaGraph fun i => decode M J (readAt c i)

theorem decodeLine_term (h : TransitiveZF M) (hj : Term M j) (ht : Term M t) :
    Term M fun v => decodeLine M (j v) (t v) := by
  unfold decodeLine
  apply Term.graph_by h
  exact decode_term h hj.weaken (ht.weaken.readAt ((first M k).num h) h)

noncomputable def row (M : Set V) (J t : V) (m : ℕ) :=
  decodeLine M J (readAt t m)

theorem row_term (h : TransitiveZF M) (hj : Term M j) (ht : Term M t) (hm : Number M m) :
    Term M fun v => row M (j v) (t v) (m v) :=
  decodeLine_term h hj (ht.readAt hm h)

theorem exists_row (h : TransitiveZF M) (hc : InternalChoice M) (mj : J ∈ M)
    (her : ∀ j ∈ J, HeredSmall M j) {f : ℕ → V} (mf : omegaGraph f ∈ M)
    (ok : ∀ m, f m = omegaGraph (readAt (f m)) ∧ ∀ i, readAt (f m) i ∈ cylinder M J) :
    ∃ t, HeredSmall M t ∧ ∀ m, row M J t m = f m := by
  have dec : Endomap M (decode M J) := fun c => decode_term h (Term.param mj) c
  have line : Endomap M (decodeLine M J) := fun c => decodeLine_term h (Term.param mj) c
  have cover (n : ℕ) : ∃ c, HeredSmall M c ∧ decodeLine M J c = f n := by
    have mn : f n ∈ M := (descend_pair h mf (pair_mem_omegaGraph.mpr rfl)).2
    have graph : omegaGraph (readAt (f n)) ∈ M := (ok n).1 ▸ mn
    obtain ⟨c,sm,eq⟩ := choose_hered h hc dec graph
      (fun i => cylinder_code h hc mj her ((ok n).2 i))
    refine ⟨omegaGraph c,sm,Eq.trans (congrArg omegaGraph ?_) (ok n).1.symm⟩
    funext i
    rw [readAt_graph,eq]
  obtain ⟨c,sm,eq⟩ := choose_hered h hc line mf cover
  exact ⟨omegaGraph c,sm,fun n => by rw [row,readAt_graph,eq]⟩

end Idempotent_Ultrafilters.Universe.Mass
