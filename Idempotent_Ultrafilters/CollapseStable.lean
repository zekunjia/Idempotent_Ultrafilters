module

public import Idempotent_Ultrafilters.CollapseSite
public import Idempotent_Ultrafilters.InaccessibleCut
public import Idempotent_Ultrafilters.SeedParams
public import Idempotent_Ultrafilters.RawValuation

/-!
# Parameters stabilized by an initial segment of the collapse

A single internal name must work on the original filter and every
translate by an order automorphism fixing the prescribed segment.
Constant and pair names need only a nonempty evaluating set, so this
closure argument does not require the translate itself to be generic.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName

variable {M D : Set V} {K : V}

def FixedBelow {K : V} (a : V) (f : P K ≃o P K) :=
  ∀ q : P K, (∀ z ∈ (decode K q).val, Row a z) → f q = q

def Stable (S : Site M (P K)) (G : Set (P K)) (x : V) :=
  ∃ a ∈ K, ∃ z ∈ M, S.value G z = x ∧
    ∀ f : P K ≃o P K, FixedBelow a f → S.value (f '' G) z = x

theorem FixedBelow.mono {a b : V} {f : P K ≃o P K} (hf : FixedBelow b f) (e : a ⊆ b) :
    FixedBelow a f := by
  intro q hq
  apply hf q
  intro z hz
  obtain ⟨X,hX,hrow⟩ := hq z hz
  exact ⟨X,e hX,hrow⟩

theorem common_bound (e : InaccessibleCut M D K) {a b : V} (ha : a ∈ K) (hb : b ∈ K) :
    ∃ c ∈ K, a ⊆ c ∧ b ⊆ c := by
  rcases (e.ordinal.mem ha).subset_total (e.ordinal.mem hb) with hab|hba
  · exact ⟨b,hb,hab,fun _ h => h⟩
  · exact ⟨a,ha,fun _ h => h,hba⟩

theorem two_row (e : InaccessibleCut M D K) {a : V} (ha : a ∈ K) :
    ∃ X ∈ K, X ∉ a ∧ nat 0 ∈ X ∧ nat 1 ∈ X := by
  have two : nat 2 ∈ K := (e.ordinals _).mpr ⟨nat_mem_model e.core _,
    ZFSet.isOrdinal_succ (ZFSet.isOrdinal_succ ZFSet.isOrdinal_empty)⟩
  obtain ⟨X,hX,ax,tx⟩ := common_bound e ha two
  exact ⟨X,hX,fun he => ZFSet.mem_irrefl _ (ax he),
    tx (nat_mem.mpr (by decide)),tx (nat_mem.mpr (by decide))⟩

variable {G : Set (P K)} {S : Site M (P K)} {x y : V}

theorem stable_ground (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hg : G.Nonempty) (hx : x ∈ M) : Stable S G x :=
  ⟨∅,(e.ordinals _).mpr ⟨e.core.empty,ZFSet.isOrdinal_empty⟩,_,S.standard_mem h hx,
    S.standard_value hg x,fun f _ => S.standard_value (hg.image f) x⟩

theorem Stable.pair (hx : Stable S G x) (hy : Stable S G y)
    (e : InaccessibleCut M D K) (h : TransitiveZF M) (hg : G.Nonempty) :
    Stable S G (ZFSet.pair x y) := by
  obtain ⟨a,ha,u,hu,ex,sx⟩ := hx
  obtain ⟨b,hb,v,hv,ey,sy⟩ := hy
  obtain ⟨c,hc,ac,bc⟩ := common_bound e ha hb
  have hm : S.orderedName u v ∈ M :=
    (S.orderedName_term h (Term.param (n := 0) hu) (Term.param hv)).closed
      Fin.elim0 (fun i => Fin.elim0 i)
  refine ⟨c,hc,_,hm,?_,?_⟩
  · rw [S.orderedName_value hg,ex,ey]
  · intro f hf
    rw [S.orderedName_value (hg.image f),sx f (hf.mono ac),sy f (hf.mono bc)]

theorem stable_parameter (e : InaccessibleCut M D K) (h : TransitiveZF M)
    {G : Set (P K)} (hg : (site h e.height).GroundGeneric G)
    (hr : ∀ X ∈ reals ((site h e.height).ext G), Stable (site h e.height) G (real X))
    {x : V} (hx : x ∈ (site h e.height).ext G ∩ seedParams ((site h e.height).ext G)) :
    Stable (site h e.height) G x := by
  let T := site h e.height
  apply seedParams.least (T := {y | Stable T G y}) (T.generic_extension h hg) _ hr _ hx
  · intro y hy ho
    exact stable_ground e h hg.1.inhabited ((T.ordinals h hg.1 y ho).mp hy)
  · intro u hu v hv
    exact Stable.pair hu hv e h hg.1.inhabited

end Idempotent_Ultrafilters.Universe.Collapse
