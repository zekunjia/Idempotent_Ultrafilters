module

public import Idempotent_Ultrafilters.CompareRestrict
public import Idempotent_Ultrafilters.CompareReader

/-! # Canonical idempotent readings on earlier real domains -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

open Binary Set

/-- All pseudo-intersections, including those outside the earlier model,
supply the same information on the earlier real domain. -/
structure Pinned (W B : Set V) (J w q : Mixed.Family) : Prop where
  internal : family q ∈ B
  free : Mixed.FreeOn (reals B) q
  idem : Mixed.IdempotentOn (reals B) q
  first : ∀ A ∈ reals B, low ⁻¹' A ∈ q ↔ A ∈ w
  last : ∀ A ∈ reals B, high ⁻¹' A ∈ q ↔ A ∈ w
  decides : ∀ A ∈ reals B, ∀ X ∈ reals W, Pseudo w X → (A ∈ q ↔ Cylinder J A X)
  realizes : ∀ G : Set (Reservoir W), Generic G →
    (∃ X ∈ genericFamily G, Pseudo w X) →
    ∀ A ∈ reals B, (A ∈ q ↔ A ∈ idealRead W J G)

theorem pin (h : TransitiveZF M) (hn : TransitiveZF N) (sub : M ⊆ N) (hc : N.Countable)
    (hd : DependentChoice N) {J w q : Mixed.Family} (hj : EndpointIdeal N J)
    (hw : Mixed.FreeOn (reals M) w) (hp : ∃ X ∈ reals N, Pseudo w X)
    (hq : family q ∈ M) (qs : q ⊆ reals M)
    (dec : ∀ A ∈ reals M, ∀ X ∈ reals N, Pseudo w X → (A ∈ q ↔ Cylinder J A X)) :
    Pinned N M J w q := by
  have reading (G : Set (Reservoir N)) (hg : Generic G)
      (hX : ∃ X ∈ genericFamily G, Pseudo w X) (A : Set ℕ) (ha : A ∈ reals M) :
      A ∈ q ↔ A ∈ idealRead N J G := by
    obtain ⟨X,hx,px⟩ := hX
    have eq := dec A ha X ((hg.free hn).subset hx) px
    refine ⟨fun e => ⟨sub ha,X,hx,eq.mp e⟩,fun a => eq.mpr ?_⟩
    obtain ⟨_,C,cm,he⟩ := a
    have fx := (hg.free hn).inter hx cm
    have fm := (hg.free hn).subset fx
    have pc : Pseudo w (X ∩ C) := by
      obtain ⟨r,_,er⟩ := fx
      exact ⟨er ▸ r.inf,fun B hb => (px.2 B hb).subset fun _ z => ⟨z.1.1,z.2⟩⟩
    apply eq.mp
    apply (dec _ ha _ fm pc).mpr
    exact hj.downward _ (diff_real hn (preimage_real hn (high_mem hn) fm) (sub ha)) _ he
      fun _ e => ⟨e.1.2,e.2⟩
  obtain ⟨X,hx,px⟩ := hp
  let p : Reservoir N := ⟨X,hx,px.1⟩
  obtain ⟨G,hg,gp⟩ := exists_generic hc p
  have eq := reading G hg ⟨X,⟨p,gp,rfl⟩,px⟩
  have e (A : Set ℕ) (a : A ∈ reals M) : A ∈ genericFamily G ↔ A ∈ w := by
    refine ⟨fun m => (hw.either _ a).resolve_right fun c => ?_,
      fun m => hg.contains gp (sub a) (px.2 A m)⟩
    exact ((hg.free hn).compl_iff (sub a)).mpr m
      (hg.contains gp (sub (compl_mem_reals h a)) (px.2 _ c))
  obtain ⟨free,idem⟩ := restrict_idempotent h sub hq qs (hj.read_free hn hg)
    (hj.read_idem hn hd hg) eq
  exact ⟨hq,free,idem,
    fun A a => (eq _ (preimage_real h (low_mem h) a)).trans
      ((hj.read_low hn hg (sub a)).trans (e A a)),
    fun A a => (eq _ (preimage_real h (high_mem h) a)).trans
      ((hj.read_high hn hg (sub a)).trans (e A a)),dec,reading⟩

end Idempotent_Ultrafilters.Universe
