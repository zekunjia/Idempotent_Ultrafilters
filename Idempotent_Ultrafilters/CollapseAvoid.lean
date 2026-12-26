module

public import Idempotent_Ultrafilters.CollapseSupport
public import Idempotent_Ultrafilters.CollapseCoin
public import Idempotent_Ultrafilters.InnerCover
public import Idempotent_Ultrafilters.UniverseMarginals
public import Idempotent_Ultrafilters.UniverseTwoStep

/-! # A fresh-coordinate obstruction to definable ultrafilters -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Collapse

variable {K : V} {G : Set (P K)} {D : Set V}

theorem indiscernible_pair (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) {x : V}
    (hx : x ∈ (site h e.height).ext G ∩ seedParams ((site h e.height).ext G))
    (φ : Formula 2) :
    let W := (site h e.height).ext G
    ∃ A ∈ reals W, ∃ B ∈ reals W,
      (φ.sat W (args x (real A)) ↔ φ.sat W (args x (real B))) ∧
        ∃ b : ℕ, ∀ n : ℕ, b ≤ n → (n ∈ A ↔ n ∉ B) := by
  let S := site h e.height
  obtain ⟨a,ha,z,hz,ez,hf⟩ := stable_seed e h hc hg hx
  obtain ⟨X,hX,ax,h0,h1⟩ := two_row e ha
  obtain ⟨c,hm,he⟩ := coin_name h e.height hX
  have hs : ∀ i, args z c i ∈ M := Definable.cons_mem hm (fun _ => hz)
  obtain ⟨p,hp,ht⟩ := force_neighborhood S h hg φ hs
  obtain ⟨b,f,hd,fp,fixq,switch⟩ := flip h e.height hX h0 h1 p
  have ff : FixedBelow a f := by
    intro q hq
    apply fixq
    rintro t hu i y rfl
    obtain ⟨Y,hy,_,_,_,_,eq⟩ := hq _ hu
    exact ax ((ZFSet.pair_inj.mp (ZFSet.pair_inj.mp eq).1).1 ▸ hy)
  have hj := S.transport_generic h hd hg
  have ee := S.transport_ext h hd hg
  have read (H : Set (P K)) (hg' : S.GroundGeneric H) (e' : S.value H z = x) :
      (fun i => S.value H (args z c i)) = args x (real (coin X H)) := by
    funext i
    cases i using Fin.cases with
    | zero => exact he H hg'
    | succ i => simpa only [args,Fin.cons_succ] using e'
  have eq := ht _ hj ⟨p,hp,fp⟩
  rw [read _ hj (hf _ ff),read G hg ez,ee] at eq
  have mem (H : Set (P K)) (hh : S.GroundGeneric H) : coin X H ∈ reals (S.ext H) :=
    (S.mem_ext H _).mpr ⟨c,hm,he H hh⟩
  exact ⟨coin X (f '' G),ee ▸ mem _ hj,_,mem G hg,eq,b,coin_flip h e.height hX h0 h1 hg b f switch⟩

theorem opposite {U : Mixed.Family} (h : TransitiveZF M) (hf : Mixed.FreeOn (reals M) U)
    {A B : Set ℕ} (ha : A ∈ reals M) (hb : B ∈ reals M)
    (he : A ∈ U ↔ B ∈ U) {b : ℕ} (hflip : ∀ n : ℕ, b ≤ n → (n ∈ A ↔ n ∉ B)) :
    False := by
  obtain ⟨C,hc,hw⟩ := free_avoid hf (fun i => {i}) b
    (fun i _ => Two.finite_real h (Set.finite_singleton i))
    (fun i _ => hf.free i)
  have tail (i) (hi : i ∈ C) : b ≤ i := Nat.le_of_not_lt (fun e => hw i hi i e rfl)
  by_cases hu : A ∈ U
  · obtain ⟨i,hic,ha',hb'⟩ := free_disjoint hf hc (hf.inter hu (he.mp hu))
    exact (hflip i (tail i hic)).mp ha' hb'
  · have x := (hf.either _ ha).resolve_left hu
    have y := (hf.either _ hb).resolve_left (fun hb' => hu (he.mpr hb'))
    obtain ⟨i,hic,ha',hb'⟩ := free_disjoint hf hc (hf.inter x y)
    exact ha' ((hflip i (tail i hic)).mpr hb')

/-- The obstruction holds already for definitions in the outer
extension, without assuming a Ramsey regularity theorem. -/
theorem no_named_free (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let W := (site h e.height).ext G
    ∀ U, family U ∈ hullOf W (seedParams W) → ¬ Mixed.FreeOn (reals W) U := by
  let W := (site h e.height).ext G
  intro _ U hu hf
  have hp := (top W (seedParams W) 0).mem (hull_expr hu)
  obtain ⟨x,hx,φ,hφ⟩ := pack_named ((site h e.height).generic_extension h hg)
    seedParams.empty seedParams.pair hp
  obtain ⟨A,ha,B,hb,he,b,hb'⟩ := indiscernible_pair e h hc hg hx φ
  have eq (C) (hC : C ∈ reals W) : C ∈ U ↔ φ.sat W (args x (real C)) :=
    mem_family.symm.trans (hφ _ hC)
  exact opposite ((site h e.height).generic_extension h hg) hf ha hb
    ((eq _ ha).trans (he.trans (eq _ hb).symm)) hb'

theorem no_inner_free (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    ¬ HasFree (realInner ((site h e.height).ext G)) := by
  rintro ⟨U,hu,hf⟩
  rw [realInner.same_reals ((site h e.height).generic_extension h hg)] at hf
  exact no_named_free e h hc hg U (inner_hull hu) hf

end Collapse

end Idempotent_Ultrafilters.Universe
