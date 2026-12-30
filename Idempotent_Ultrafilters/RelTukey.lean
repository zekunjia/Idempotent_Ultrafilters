module

public import Idempotent_Ultrafilters.LeastUltrafilter
public import Idempotent_Ultrafilters.RelUniqueChoice
public import Idempotent_Ultrafilters.UniverseEnlarge

/-!
# Tukey maps on the reals of a transitive model

A map is coded by a single set of pairs (input real, output digit). Its
entire code must belong to the model, not just its individual values.
The two families are ordered by reverse inclusion.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M N : Set V} {p q : Mixed.Family}

namespace Rel

namespace Tukey

def value (g : V) (X : Set ℕ) : Set ℕ := {i | ZFSet.pair (real X) (nat i) ∈ g}

def Map (g : V) (q p : Mixed.Family) :=
  (∀ X ∈ p, value g X ∈ q) ∧
  (∀ X ∈ p, ∀ Y ∈ p, X ⊆ Y → value g X ⊆ value g Y) ∧
  ∀ A ∈ q, ∃ X ∈ p, value g X ⊆ A

variable {k : ℕ}

theorem value_term (h : TransitiveZF M) {g : Env k → V} {x : Env k → Set ℕ}
    (hg : Term M g) (hx : RealTerm M x) : RealTerm M (fun v => value (g v) (x v)) :=
  realAbstraction h (fun v i => ZFSet.pair (real (x v)) (nat i) ∈ g v)
    (hg.weaken.relation hx.weaken ((first M k).num h) h)

theorem value_mem (h : TransitiveZF M) {g : V} {X : Set ℕ}
    (hg : g ∈ M) (hx : X ∈ reals M) : value g X ∈ reals M :=
  (value_term h (g := fun _ : Env 0 => g) (x := fun _ => X)
    (Term.param hg) (Term.param hx)).closed Fin.elim0 (fun i => Fin.elim0 i)

theorem allMembers (h : TransitiveZF M) {u : Env k → Mixed.Family}
    (hu : Term M (fun v => family (u v))) (P : Env k → Set ℕ → Prop)
    (hp : Definable M (fun v : Env (k+1) => P (drop v) (asReal (v 0)))) :
    Definable M fun v => ∀ X ∈ u v, P v X := by
  apply (Tower.ball h hu (fun v z => P v (asReal z)) hp).congr
  intro v _
  constructor
  · intro e X hx
    simpa only [asReal_real] using e (real X) (mem_family.mpr hx)
  · intro e z hz
    obtain ⟨X,hx,rfl⟩ := mem_family_iff.mp hz
    simpa only [asReal_real] using e X hx

theorem someMember (h : TransitiveZF M) {u : Env k → Mixed.Family}
    (hu : Term M (fun v => family (u v))) (P : Env k → Set ℕ → Prop)
    (hp : Definable M (fun v : Env (k+1) => P (drop v) (asReal (v 0)))) :
    Definable M fun v => ∃ X ∈ u v, P v X :=
  (allMembers h hu (fun v X => ¬ P v X) hp.neg).neg.congr fun _ _ => by simp

theorem map_def (h : TransitiveZF M) {g : Env k → V} {a b : Env k → Mixed.Family}
    (hg : Term M g) (ha : Term M (fun v => family (a v))) (hb : Term M (fun v => family (b v))) :
    Definable M fun v => Map (g v) (a v) (b v) := by
  unfold Map
  have x := (first M k).toReal h
  have y := (first M (k+1)).toReal h
  have fx := value_term h hg.weaken x
  have fy := value_term h hg.weaken.weaken y
  apply Definable.and
  · apply allMembers h hb
    exact (fx.mem ha.weaken).congr fun _ _ => mem_family
  apply Definable.and
  · apply allMembers h hb
    apply allMembers h hb.weaken
    exact (subsetReal h x.weaken y).imp (subsetReal h fx.weaken fy)
  · apply allMembers h ha
    apply someMember h hb.weaken
    exact subsetReal h fy x.weaken

end Tukey

def TukeyBelow (M : Set V) (q p : Mixed.Family) : Prop := ∃ g ∈ M, Tukey.Map g q p

theorem TukeyBelow.enlarge (t : TukeyBelow M q p) (sub : M ⊆ N) : TukeyBelow N q p :=
  let ⟨g,hg,e⟩ := t
  ⟨g,sub hg,e⟩

theorem tukey_def (h : TransitiveZF M) {k : ℕ} {a b : Env k → Mixed.Family}
    (ha : Term M (fun v => family (a v))) (hb : Term M (fun v => family (b v))) :
    Definable M fun v => TukeyBelow M (a v) (b v) := by
  unfold TukeyBelow
  apply Hierarchy.exValue
  exact Tukey.map_def h (first M k) ha.weaken hb.weaken

theorem TukeyBelow.of_rule (h : TransitiveZF M) (inside : p ⊆ reals M)
    (f : Set ℕ → Set ℕ)
    (d : RealTerm M (fun v : Env 1 => f (asReal (v 0))))
    (maps : ∀ X ∈ p, f X ∈ q) (mono : ∀ X ∈ p, ∀ Y ∈ p, X ⊆ Y → f X ⊆ f Y)
    (cof : ∀ A ∈ q, ∃ X ∈ p, f X ⊆ A) : TukeyBelow M q p := by
  have defn : Definable M fun v : Env 2 => num (v 1) ∈ f (asReal (v 0)) :=
    FilterTest.digit ((Term.var M (1 : Fin 2)).num h)
      (d.reindex (fun _ => (0 : Fin 2)))
  obtain ⟨g,mg,eg⟩ := relation_set h (reals_mem h) h.infinity
    (R := fun x i => num i ∈ f (asReal x)) defn
  have eq (X : Set ℕ) (hx : X ∈ p) : Tukey.value g X = f X := by
    ext n
    change ZFSet.pair (real X) (nat n) ∈ g ↔ n ∈ f X
    rw [eg]
    constructor
    · rintro ⟨x,_,i,_,hi,e⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
      simpa only [num_nat,asReal_real] using hi
    · intro e
      exact ⟨_,mem_family.mpr (inside hx),_,nat_mem_omega n,
        by simpa only [num_nat,asReal_real] using e,rfl⟩
  refine ⟨g,mg,fun X hx => ?_,fun X hx Y hy s => ?_,fun A ha => ?_⟩
  · rw [eq X hx]; exact maps X hx
  · rw [eq X hx,eq Y hy]; exact mono X hx Y hy s
  · obtain ⟨X,hx,s⟩ := cof A ha
    exact ⟨X,hx,by rw [eq X hx]; exact s⟩

end Rel

/-- A Rudin–Keisler projection gives an internal monotone cofinal map by direct image. -/
theorem Projection.tukeyBelow {f : ℕ → ℕ} (proj : Projection M p q f)
    (h : TransitiveZF M) (hf : MapCode M f) (hp : Mixed.FreeOn (reals M) p)
    (inside : q ⊆ reals M) : Rel.TukeyBelow M q p := by
  apply Rel.TukeyBelow.of_rule h hp.subset (fun X => f '' X)
  · apply realAbstraction h (fun v n => ∃ i ∈ asReal (v 0), f i = n)
    apply exNat h
    have i := (first M 2).num h
    exact (FilterTest.digit i ((first M 0).toReal h).weaken.weaken).and
      (eqNat (apply_number h hf i) ((first M 1).num h).lift)
  · intro X hx
    have a := image_real h hf (hp.subset hx)
    exact (proj _ a).mp (hp.upward hx (preimage_real h hf a) (subset_preimage_image f X))
  · exact fun _ _ _ _ s => image_mono s
  · exact fun A ha => ⟨_,(proj _ (inside ha)).mpr ha,image_preimage_subset f A⟩

namespace Collapse

open RelativeL

/-- The generic ultrafilter is Tukey below every free ultrafilter in the extension. -/
theorem least_tukey_over_reals {D : Set V} {K : V} {G : Set (P K)}
    (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let N := overReals ((site h e.height).ext G)
    let n := least_reals (models e h hc hg).outer
    ∀ F : Set (Reservoir N), Generic F → ∀ U : Mixed.Family,
      family U ∈ (reservoirSite n.zf).ext F → Mixed.FreeOn (reals N) U →
      Rel.TukeyBelow ((reservoirSite n.zf).ext F) (genericFamily F) U := by
  intro N n F hf U mu fu
  obtain ⟨g,mg,_,_,proj⟩ := least_over_reals e h hm hc hg F hf U mu fu
  exact (proj.tukeyBelow n.zf mg fu (hf.free n.zf).subset).enlarge
    ((reservoirSite n.zf).includes n.zf hf.1)

end Collapse

end Idempotent_Ultrafilters.Universe
