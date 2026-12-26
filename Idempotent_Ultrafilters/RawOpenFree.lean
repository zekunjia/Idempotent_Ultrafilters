module

public import Idempotent_Ultrafilters.RawOpenQuant
public import Idempotent_Ultrafilters.RawOpenLogic

/-!
# A ground test for a name to read as a free ultrafilter

The numerical subsets read from the name are ground reals by
preservation of reals. All remaining tests quantify over that fixed
real domain and the natural numbers.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V} {x : V} {k : ℕ}

theorem readFamily_subset (h : TransitiveZF M) (hc : DependentChoice M)
    (hx : x ∈ M) {G : Set (Reservoir M)} (hg : Generic G) :
    readFamily h x G ⊆ reals M := by
  have ha := hg.adjoins h hc
  have hm : (reservoirSite h).value G x ∈ (reservoirSite h).ext G :=
    ((reservoirSite h).mem_ext _ _).mpr ⟨x,hx,rfl⟩
  rw [ha.same]
  exact FilterTest.subset ha.zf hm

private theorem read_complement (h : TransitiveZF M) {a : Env k → Set ℕ}
    (ha : RealTerm M a) : RealTerm M (fun v => (a v)ᶜ) :=
  realAbstraction h (fun v i => i ∉ a v)
    (FilterTest.digit ((first M k).num h) ha.weaken).neg

private theorem read_singleton (h : TransitiveZF M) {n : Env k → ℕ}
    (hn : Number M n) : RealTerm M (fun v => {n v}) :=
  realAbstraction h (fun v i => i = n v)
    ((((first M k).num h).eq hn.lift).congr fun _ _ => nat_inj.eq_iff)

private theorem free_clauses {S U : Mixed.Family} (hs : U ⊆ S) :
    (Set.univ ∈ U ∧ ∅ ∉ U ∧
      (∀ A ∈ S, ∀ B ∈ S, A ∈ U → A ⊆ B → B ∈ U) ∧
      (∀ A ∈ S, ∀ B ∈ S, A ∈ U → B ∈ U → A ∩ B ∈ U) ∧
      (∀ A ∈ S, A ∈ U ∨ Aᶜ ∈ U) ∧ ∀ n : ℕ, {n} ∉ U) ↔ Mixed.FreeOn S U := by
  constructor
  · rintro ⟨hu,hp,hup,hi,hd,hf⟩
    exact ⟨hs,hu,hp,fun a b e => hup _ (hs a) _ b a e,
      fun a b => hi _ (hs a) _ (hs b) a b,hd,hf⟩
  · intro hw
    exact ⟨hw.univ,hw.empty,fun _ _ _ b e => hw.upward e b,
      fun _ _ _ _ => hw.inter,hw.either,hw.free⟩

theorem test_free (h : TransitiveZF M) (hc : DependentChoice M) {x : V}
    (hx : x ∈ M) {k : ℕ} :
    OpenTest M (fun (_ : Env k) G => Mixed.FreeOn (reals M) (readFamily h x G)) := by
  have u : RealTerm M (fun _ : Env k => Set.univ) := Term.param (univ_real h)
  have e : RealTerm M (fun _ : Env k => ∅) := Term.param (empty_real h)
  have hu := OpenTest.read h hx u
  have hp := (OpenTest.read h hx e).neg h
  have hup : OpenTest M (fun (_ : Env k) G => ∀ A ∈ reals M, ∀ B ∈ reals M,
      A ∈ readFamily h x G → A ⊆ B → B ∈ readFamily h x G) := by
    apply OpenTest.allReal h
    apply OpenTest.allReal h
    let a := ((first M k).toReal h).weaken
    let b := (first M (k+1)).toReal h
    have hs := OpenTest.const (subsetReal h a b)
    exact (OpenTest.read h hx a).imp (hs.imp (OpenTest.read h hx b) h) h
  have hi : OpenTest M (fun (_ : Env k) G => ∀ A ∈ reals M, ∀ B ∈ reals M,
      A ∈ readFamily h x G → B ∈ readFamily h x G → A ∩ B ∈ readFamily h x G) := by
    apply OpenTest.allReal h
    apply OpenTest.allReal h
    let a := ((first M k).toReal h).weaken
    let b := (first M (k+1)).toReal h
    have hab := OpenTest.read h hx (interReal h a b)
    exact (OpenTest.read h hx a).imp ((OpenTest.read h hx b).imp hab h) h
  have hd : OpenTest M (fun (_ : Env k) G => ∀ A ∈ reals M,
      A ∈ readFamily h x G ∨ Aᶜ ∈ readFamily h x G) := by
    apply OpenTest.allReal h
    let a := (first M k).toReal h
    exact (OpenTest.read h hx a).or (OpenTest.read h hx (read_complement h a)) h
  have hf : OpenTest M (fun (_ : Env k) G => ∀ n : ℕ, {n} ∉ readFamily h x G) := by
    apply OpenTest.allNat h
    exact (OpenTest.read h hx (read_singleton h ((first M k).num h))).neg h
  exact (hu.and (hp.and (hup.and (hi.and (hd.and hf h) h) h) h) h).congr
    fun _ _ _ hg => free_clauses (readFamily_subset h hc hx hg)

end Idempotent_Ultrafilters.Universe
