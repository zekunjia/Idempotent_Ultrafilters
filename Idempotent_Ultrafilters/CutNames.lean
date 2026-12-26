module

public import Idempotent_Ultrafilters.CutBooks
public import Idempotent_Ultrafilters.RawValuation

/-!
# Names from a small forcing over an inaccessible core

When the carrier is small, ground parameters in the core have their
constant names in the core. An internal collection of potential child
names bounds the names for every represented subset: take just the
edges forcing membership. Reapplying this construction to the whole
collection of such names handles the ambient extension's power set.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M D : Set V} {K : V} {P : Type} [Preorder P] (S : Site M P)
  {G : Set P} {A B X x : V}

def CoreValue (D : Set V) (G : Set P) (x : V) : Prop :=
  ∃ p ∈ D, S.value G p = x

theorem core_table (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hs : S.carrier ∈ D) (hx : X ∈ D) : S.table X ∈ D := by
  obtain ⟨t,ht,he⟩ := e.cross h hs hx
  have eq : S.table X = t := by
    ext z
    rw [table,ZFSet.mem_prod,he]
    exact exists_congr fun _ => and_congr_right fun _ =>
      exists_congr fun _ => and_congr_right fun _ => eq_comm
  rwa [eq]

/-- The graph on the immediate children is small by closure. Its
double union bounds their names, including all possible repetitions. -/
theorem core_standard (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hs : S.carrier ∈ D) (hx : x ∈ D) : S.standard x ∈ D := by
  induction x using ZFSet.inductionOn with
  | h x ih =>
    obtain ⟨g,hg,eg⟩ := (S.standard_term h (first M 0)).graph_mem h (e.part hx)
    have graph (a b : V) : ZFSet.pair a b ∈ g ↔ a ∈ x ∧ S.standard a = b := by
      rw [eg]
      constructor
      · rintro ⟨u,hu,eq⟩
        obtain ⟨rfl,eb⟩ := ZFSet.pair_inj.mp eq
        exact ⟨hu,eb⟩
      · exact fun hh => ⟨_,hh.1,ZFSet.pair_inj.mpr ⟨rfl,hh.2⟩⟩
    have funG : Functional g :=
      fun _ _ _ hy hz => ((graph _ _).mp hy).2.symm.trans ((graph _ _).mp hz).2
    have small : g ∈ D := by
      apply e.closed _ hx _ hg funG
      intro z hz
      obtain ⟨u,hu,rfl⟩ := (eg z).mp hz
      exact ⟨u,hu,_,ih u hu (e.core.transitive hx hu),rfl⟩
    have hu : subs g ∈ D := e.core.unions _ (e.core.unions _ small)
    apply e.subsets h (S.core_table e h hs hu) (S.standard_mem h (e.part hx))
    intro z hz
    obtain ⟨p,y,hy,rfl⟩ := (S.mem_standard x z).mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨S.point p,child ((graph y _).mpr ⟨hy,rfl⟩)⟩

theorem core_ground (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hs : S.carrier ∈ D) (hg : S.GroundGeneric G) (hx : x ∈ D) :
    S.CoreValue D G x :=
  ⟨_,S.core_standard e h hs hx,S.standard_value hg.1.inhabited x⟩

theorem core_bound (e : InaccessibleCut M D K) (ha : S.CoreValue D G A) :
    ∃ X ∈ D, ∀ x ∈ A, ∃ p ∈ X, S.value G p = x := by
  obtain ⟨a,ha,rfl⟩ := ha
  refine ⟨subs a,e.core.unions _ (e.core.unions _ ha),fun x hx => ?_⟩
  obtain ⟨_,_,p,hp,ex⟩ := (S.mem_value G a x).mp hx
  exact ⟨p,child hp,ex⟩

theorem name_below_table (h : TransitiveZF M) (hg : S.GroundGeneric G)
    (hx : X ∈ M) (hB : B ∈ S.ext G) (cover : ∀ z ∈ B, ∃ u ∈ X, S.value G u = z) :
    ∃ C ∈ M, C ⊆ S.table X ∧ S.value G C = B := by
  obtain ⟨b,hb,rfl⟩ := (S.mem_ext G B).mp hB
  obtain ⟨C,hc,ec⟩ := relation_set h S.inside hx (R := fun p z => S.memberAt p z b)
    (S.memberAt_def h (first M 1) (first M 0).weaken (Term.param hb))
  refine ⟨C,hc,?_,ZFSet.ext fun z => ?_⟩
  · intro t ht
    obtain ⟨p,hp,u,hu,_,rfl⟩ := (ec t).mp ht
    exact ZFSet.pair_mem_prod.mpr ⟨hp,hu⟩
  · rw [S.mem_value G C]
    constructor
    · rintro ⟨p,hp,u,hu,rfl⟩
      obtain ⟨_,_,_,hux,he,eq⟩ := (ec _).mp hu
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
      have hm := h.transitive hx hux
      exact (S.atomic_mem_truth hg.1 (S.meets h hg) hm hb).mpr
        ⟨p,hp,(S.member_iff h hm hb p).mp he⟩
    · intro hz
      obtain ⟨u,hu,rfl⟩ := cover z hz
      have hm := h.transitive hx hu
      obtain ⟨p,hp,force⟩ := (S.atomic_mem_truth hg.1 (S.meets h hg) hm hb).mp hz
      exact ⟨p,hp,u,(ec _).mpr ⟨_,S.point p,u,hu,(S.member_iff h hm hb p).mpr force,rfl⟩,rfl⟩

theorem core_of_bound (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hs : S.carrier ∈ D) (hg : S.GroundGeneric G) (hx : X ∈ D)
    (hb : B ∈ S.ext G) (cover : ∀ z ∈ B, ∃ u ∈ X, S.value G u = z) :
    S.CoreValue D G B := by
  obtain ⟨C,hc,sub,eq⟩ := S.name_below_table h hg (e.part hx) hb cover
  exact ⟨C,e.subsets h (S.core_table e h hs hx) hc sub,eq⟩

theorem core_subset (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hs : S.carrier ∈ D) (hg : S.GroundGeneric G) (ha : S.CoreValue D G A)
    (hb : B ∈ S.ext G) (sub : B ⊆ A) : S.CoreValue D G B := by
  obtain ⟨X,hx,cover⟩ := S.core_bound e ha
  exact S.core_of_bound e h hs hg hx hb fun z hz => cover z (sub hz)

theorem core_power (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hs : S.carrier ∈ D) (hg : S.GroundGeneric G) (ha : S.CoreValue D G A)
    (hb : B ∈ S.ext G) (he : ∀ z, z ∈ B ↔ z ∈ S.ext G ∧ z ⊆ A) :
    S.CoreValue D G B := by
  obtain ⟨X,hx,cover⟩ := S.core_bound e ha
  obtain ⟨Y,hy,pow⟩ := e.power h (S.core_table e h hs hx)
  apply S.core_of_bound e h hs hg hy hb
  intro z hz
  obtain ⟨hm,sub⟩ := (he z).mp hz
  obtain ⟨C,hc,hcx,eq⟩ := S.name_below_table h hg (e.part hx) hm (fun u hu => cover u (sub hu))
  exact ⟨C,(pow C).mpr ⟨hc,hcx⟩,eq⟩

end Idempotent_Ultrafilters.Universe.Site
