module

public import Idempotent_Ultrafilters.IdealIdempotent
public import Idempotent_Ultrafilters.RawAdjoin

/-!
# Reading an endpoint ideal by paired witnesses in a transitive domain

The two sets of ordered pairs are ground objects. For each input, their
sections need only be dense inside a fixed cone. Membership is read from
the positive section, and nonmembership from the negative section, using
the same selective family on the unchanged domain of reals.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open Binary Set ForcingName

def RelWitness (Γ : Bool → V) (e : Bool) (A Y : Set ℕ) : Prop :=
  ZFSet.pair (real A) (real Y) ∈ Γ e

structure WitnessRule (M : Set V) (J : Mixed.Family) (D : Set ℕ) (Γ : Bool → V) : Prop where
  internal : ∀ e, Γ e ∈ M
  infinite : ∀ e, ∀ A ∈ reals M, ∀ Y ∈ reals M, RelWitness Γ e A Y → Y.Infinite
  positive : ∀ A ∈ reals M, ∀ Y ∈ reals M, RelWitness Γ true A Y → (high ⁻¹' Y) \ A ∈ J
  negative : ∀ A ∈ reals M, ∀ Y ∈ reals M, RelWitness Γ false A Y → (high ⁻¹' Y) ∩ A ∈ J
  dense : ∀ A ∈ reals M, ∀ X ∈ reals M, X ⊆ D → X.Infinite →
    ∃ Y ∈ reals M, Y ⊆ X ∧ (RelWitness Γ true A Y ∨ RelWitness Γ false A Y)

variable {M N : Set V} {J : Mixed.Family} {A D : Set ℕ} {Γ : Bool → V}
    {G : Set (Reservoir M)}

theorem WitnessRule.upward (r : WitnessRule M J D Γ) (hs : M ⊆ N)
    (he : reals M = reals N) : WitnessRule N J D Γ := by
  refine ⟨fun e => hs (r.internal e),?_,?_,?_,?_⟩ <;> rw [← he]
  · exact r.infinite
  · exact r.positive
  · exact r.negative
  · exact r.dense

theorem WitnessRule.test (r : WitnessRule M J D Γ) (h : TransitiveZF M)
    {k : ℕ} {a b : Env k → Set ℕ} (ha : RealTerm M a) (hb : RealTerm M b) (e : Bool) :
    Definable M (fun v => RelWitness Γ e (a v) (b v)) :=
  (ha.pair hb h).mem (Term.param (r.internal e))

theorem WitnessRule.hit (r : WitnessRule M J D Γ) (h : TransitiveZF M)
    (hg : Generic G) (hd : D ∈ genericFamily G) (ha : A ∈ reals M) :
    (∃ Y ∈ genericFamily G, RelWitness Γ true A Y) ∨
    (∃ Y ∈ genericFamily G, RelWitness Γ false A Y) := by
  have hf := hg.free h
  have hm := hf.subset hd
  let P (Y : Set ℕ) := Y ⊆ Dᶜ ∨ RelWitness Γ true A Y ∨ RelWitness Γ false A Y
  have hp : Definable M (fun v : Env 1 => P (asReal (v 0))) := by
    have x := (first M 0).toReal h
    have y : RealTerm M (fun _ : Env 1 => Dᶜ) := Term.param (compl_mem_reals h hm)
    have a : RealTerm M (fun _ : Env 1 => A) := Term.param ha
    exact (subsetReal h x y).or ((r.test h a x true).or (r.test h a x false))
  have dense (p : Reservoir M) : ∃ q ≤ p, P q.val := by
    by_cases hi : (p.val ∩ D).Infinite
    · obtain ⟨Y,hy,hs,he⟩ :=
        r.dense A ha _ (inter_mem_reals h p.mem hm) inter_subset_right hi
      have yi := he.elim (r.infinite true A ha Y hy) (r.infinite false A ha Y hy)
      exact ⟨⟨Y,hy,yi⟩,Reservoir.of_subset (hs.trans inter_subset_left),Or.inr he⟩
    · have yi : (p.val \ D).Infinite := by
        apply (p.inf.sdiff (not_not.mp hi : (p.val ∩ D).Finite)).mono
        exact fun _ hn => ⟨hn.1,fun h' => hn.2 ⟨hn.1,h'⟩⟩
      exact ⟨⟨_,diff_real h p.mem hm,yi⟩,Reservoir.of_subset sdiff_subset,
        Or.inl fun _ hn => hn.2⟩
  obtain ⟨p,pg,pe⟩ := hg.hit h P hp dense
  have pm : p.val ∈ genericFamily G := ⟨p,pg,rfl⟩
  have hn : ¬ p.val ⊆ Dᶜ :=
    fun ps => (hf.compl_iff hm).mpr hd (hf.upward pm (compl_mem_reals h hm) ps)
  exact (pe.resolve_left hn).imp (fun ht => ⟨_,pm,ht⟩) (fun ht => ⟨_,pm,ht⟩)

theorem WitnessRule.decides (r : WitnessRule M J D Γ) (h : TransitiveZF M)
    (hj : EndpointIdeal M J) (hg : Generic G) (hd : D ∈ genericFamily G)
    (ha : A ∈ reals M) :
    (A ∈ idealRead M J G ↔ ∃ Y ∈ genericFamily G, RelWitness Γ true A Y) ∧
    (A ∉ idealRead M J G ↔ ∃ Y ∈ genericFamily G, RelWitness Γ false A Y) := by
  have hs := (hg.free h).subset
  have pos : (∃ Y ∈ genericFamily G, RelWitness Γ true A Y) → A ∈ idealRead M J G := by
    rintro ⟨Y,hy,he⟩
    exact ⟨ha,Y,hy,r.positive A ha Y (hs hy) he⟩
  have neg : (∃ Y ∈ genericFamily G, RelWitness Γ false A Y) → A ∉ idealRead M J G := by
    rintro ⟨Y,hy,he⟩ hm
    apply hj.read_disjoint h hg (r.negative A ha Y (hs hy) he)
    exact (hj.read_free h hg).inter ((hj.read_high h hg (hs hy)).mpr hy) hm
  have split := r.hit h hg hd ha
  exact ⟨⟨fun ht => split.resolve_right fun hn => neg hn ht,pos⟩,
    ⟨fun hn => split.resolve_left fun ht => hn (pos ht),neg⟩⟩

/-- The witness relations stay internal. The two equivalences hold for
every real of the extension, with no newly added real witnesses. -/
theorem WitnessRule.extension (r : WitnessRule M J D Γ) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hj : EndpointIdeal M J)
    (hd : D ∈ reals M) (hi : D.Infinite) :
    ∃ N : Set V, N.Countable ∧ InternalChoice N ∧ WitnessRule N J D Γ ∧
      ∃ p q : Mixed.Family, Adjoins M N p ∧ D ∈ p ∧ p ⊆ reals M ∧
        family q ∈ N ∧ Mixed.FreeOn (reals N) q ∧ Mixed.IdempotentOn (reals N) q ∧
        Projection N q p low ∧ Projection N q p high ∧
        ∀ A ∈ reals N, (A ∈ q ↔ ∃ Y ∈ p, RelWitness Γ true A Y) ∧
          (A ∉ q ↔ ∃ Y ∈ p, RelWitness Γ false A Y) := by
  have dc := hc.dependentChoice h
  obtain ⟨G,hg,hp,hn,hu⟩ := adjoin h hm dc ⟨D,hd,hi⟩
  have dp : D ∈ genericFamily G := ⟨_,hp,rfl⟩
  have ac := (reservoirSite h).full_choice h hg.1 hu.zf hc
  obtain ⟨x,hx,he⟩ := hj.read_value h
  have hq : family (idealRead M J G) ∈ (reservoirSite h).ext G :=
    ((reservoirSite h).mem_ext G _).mpr ⟨x,hx,he G hg⟩
  refine ⟨_,hn,ac,r.upward hu.includes hu.same,_,_,hu,dp,(hg.free h).subset,hq,?_⟩
  unfold Projection
  rw [← hu.same]
  exact ⟨hj.read_free h hg,hj.read_idem h dc hg,fun _ => hj.read_low h hg,
    fun _ => hj.read_high h hg,fun _ => r.decides h hj hg dp⟩

end Idempotent_Ultrafilters.Universe
