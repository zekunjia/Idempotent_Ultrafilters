module

public import Idempotent_Ultrafilters.RawOpen
public import Idempotent_Ultrafilters.UniverseEndpoints

/-! # Transporting generic filters along internal injections -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open Set ForcingName

def pushed {M : Set V} (f : ℕ → ℕ) (G : Set (Reservoir M)) :=
  {p : Reservoir M | f ⁻¹' p.val ∈ genericFamily G}

variable {M : Set V} {f : ℕ → ℕ} {G : Set (Reservoir M)}

theorem preimage_term (h : TransitiveZF M)
    (hf : omegaGraph (fun i => nat (f i)) ∈ M)
    {k : ℕ} {a : Env k → Set ℕ} (ha : RealTerm M a) :
    RealTerm M (fun v => f ⁻¹' a v) :=
  realAbstraction h (fun v i => f i ∈ a v)
    (FilterTest.digit (apply_number h hf ((first M k).num h)) ha.weaken)

theorem image_real (h : TransitiveZF M)
    (hf : omegaGraph (fun i => nat (f i)) ∈ M) {A : Set ℕ} (ha : A ∈ reals M) :
    f '' A ∈ reals M := by
  have test : Definable M (fun v : Env 1 => ∃ i ∈ A, f i = num (v 0)) := by
    apply exNat h
    have i := (first M 1).num h
    have a : RealTerm M (fun _ : Env 2 => A) := Term.param ha
    exact (FilterTest.digit i a).and
      (((apply_number h hf i).eq ((first M 0).num h).lift).congr fun _ _ => nat_inj.eq_iff)
  exact (realAbstraction h (fun _ : Env 0 => fun n => n ∈ f '' A) test).closed
    Fin.elim0 (fun i => Fin.elim0 i)

private theorem infinite_of_pull (hi : Function.Injective f) {A : Set ℕ}
    (ha : f ⁻¹' A ∈ genericFamily G) : A.Infinite := by
  obtain ⟨p,_,he⟩ := ha
  intro e
  apply p.inf
  rw [he]
  exact e.preimage hi.injOn

private theorem pushed_filter (h : TransitiveZF M)
    (hf : omegaGraph (fun i => nat (f i)) ∈ M)
    (hi : Function.Injective f) (hg : Generic G) : IsFilter (pushed f G) := by
  have base := hg.base h
  constructor
  · have pu : f ⁻¹' (univ : Set ℕ) ∈ genericFamily G := base.univ
    exact ⟨⟨_,base.subset base.univ,infinite_of_pull hi pu⟩,pu⟩
  · intro p q hp hpq
    change f ⁻¹' p.val ∈ genericFamily G at hp
    obtain ⟨r,hr,he⟩ := hp
    apply hg.contains (A := f ⁻¹' q.val) hr (preimage_real h hf q.mem)
    rw [he]
    exact (Reservoir.finite hpq).preimage hi.injOn
  · intro p q hp hq
    have hmem : f ⁻¹' (p.val ∩ q.val) ∈ genericFamily G :=
      base.inter (X := f ⁻¹' p.val) (Y := f ⁻¹' q.val) hp hq
    exact ⟨⟨_,inter_mem_reals h p.mem q.mem,infinite_of_pull hi hmem⟩,hmem,
      Reservoir.of_subset inter_subset_left,Reservoir.of_subset inter_subset_right⟩

/-- Pull back a dense requirement below each image reservoir. Restrict
to the original reservoir before pulling back, since the injection need
not be surjective. -/
theorem push_generic (h : TransitiveZF M) (hf : omegaGraph (fun i => nat (f i)) ∈ M)
    (hi : Function.Injective f) (hg : Generic G) : Generic (pushed f G) := by
  refine ⟨pushed_filter h hf hi hg,?_⟩
  rintro D ⟨hd,t,ht,rfl⟩
  let P (X : Set ℕ) := ∃ Y ∈ reals M, Y.Infinite ∧ real Y ∈ t ∧ (X \ f ⁻¹' Y).Finite
  have hp : Definable M (fun v : Env 1 => P (asReal (v 0))) := by
    unfold P
    apply exReal h
    have y := (first M 1).toReal h
    have x := ((first M 0).toReal h).weaken
    exact (infinite_def h y).and ((y.mem (Term.param ht)).and
      (almost_def h x (preimage_term h hf y)))
  have dense (p : Reservoir M) : ∃ q ≤ p, P q.val := by
    let w : Reservoir M := ⟨f '' p.val,image_real h hf p.mem,p.inf.image hi.injOn⟩
    obtain ⟨q,hq,hqw⟩ := hd w
    let X := p.val ∩ (f ⁻¹' q.val)
    have hx : X ∈ reals M := inter_mem_reals h p.mem (preimage_real h hf q.mem)
    have hinf : X.Infinite := by
      apply Infinite.of_image f
      apply (q.inf.sdiff (Reservoir.finite hqw)).mono
      rintro y ⟨hy,hn⟩
      have hw : y ∈ f '' p.val := by_contra fun he => hn ⟨hy,he⟩
      obtain ⟨i,hip,rfl⟩ := hw
      exact ⟨i,⟨hip,hy⟩,rfl⟩
    exact ⟨⟨X,hx,hinf⟩,Reservoir.of_subset inter_subset_left,
      q.val,q.mem,q.inf,hq,(sdiff_eq_empty.mpr inter_subset_right).symm ▸ finite_empty⟩
  obtain ⟨p,hp',Y,hy,hyi,hyt,he⟩ := hg.hit h P hp dense
  exact ⟨⟨Y,hy,hyi⟩,hg.contains hp' (preimage_real h hf hy) he,hyt⟩

theorem mem_push (h : TransitiveZF M) (hf : omegaGraph (fun i => nat (f i)) ∈ M)
    (hi : Function.Injective f) (hg : Generic G) {A : Set ℕ} (ha : A ∈ reals M) :
    A ∈ genericFamily (pushed f G) ↔ f ⁻¹' A ∈ genericFamily G := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact hp
  · intro hp
    let p : Reservoir M := ⟨A,ha,infinite_of_pull hi hp⟩
    have hm : p ∈ pushed f G := hp
    exact (push_generic h hf hi hg).contains hm ha (by simp [p])

end Idempotent_Ultrafilters.Universe
