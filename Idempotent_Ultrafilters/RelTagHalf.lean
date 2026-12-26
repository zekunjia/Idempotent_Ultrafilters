module

public import Idempotent_Ultrafilters.RelTagTrace
public import Idempotent_Ultrafilters.RelTagSound

/-! # A sharp bound for closed sign classes of whole samples -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile.Tag

open ForcingName Set

open Words Law MeasureTheory Filter
open scoped Classical
variable {M : Set V} {A R Y : Set ℕ} {s t : Sample} (f : ℕ → ℕ)

variable {f} {J : Bool → Mixed.Family} {K : Bool → V}

variable {ν : Measure Sample} {T : Tests} {D : Set ℕ} {F : Words.Family}

theorem transfer_coupling (tr : ∀ᵐ z ∂ν, ∀ i m, T i z m = reading f i z m)
    (pa : Coupled ν (Law.Paired T (Arrays.mask A) Y)) :
    Coupled ν (Law.Paired (tagged f) (Arrays.mask A) Y) := by
  obtain ⟨π,hπ,l,r,p⟩ := pa
  have u := ae_of_ae_map measurable_fst.aemeasurable (l.symm ▸ tr :
    ∀ᵐ z ∂π.map Prod.fst, ∀ i m, T i z m = reading f i z m)
  have v := ae_of_ae_map measurable_snd.aemeasurable (r.symm ▸ tr :
    ∀ᵐ z ∂π.map Prod.snd, ∀ i m, T i z m = reading f i z m)
  refine ⟨π,hπ,l,r,?_⟩
  filter_upwards [p,u,v] with z hz a b
  obtain ⟨X,hx,s,t⟩ := simultaneous_iff.mpr hz.2
  exact ⟨hz.1,simultaneous_iff.mp ⟨X,hx,(realizes_iff f).mpr (agrees (fun i m _ => a i m) s),
    (realizes_iff f).mpr (agrees (fun i m _ => b i m) t)⟩⟩

def combined (J : Bool → Mixed.Family) :=
  Dyadic.samples (Dyadic.weave numbers) (J false) ∪ Dyadic.samples (Dyadic.weave numbers) (J true)

theorem Correct.half (ok : Correct M f J F) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (mf : MapCode M f)
    (int : Arrays.Internal M F) (tot : Arrays.Total M F) (co : Coherent F)
    (md : D ∈ reals M) (di : D.Infinite) (cj : ∀ b, Dyadic.Closed M (J b))
    [IsProbabilityMeasure ν] (tr : ∀ᵐ z ∂ν, ∀ i m, T i z m = reading f i z m)
    (paired : ∀ A ∈ reals M, ∀ X ∈ reals M, X ⊆ D → X.Infinite →
      Coupled ν (Law.Paired T (Arrays.mask A) X)) :
    ν.real (combined J) ≤ 1 / 2 := by
  obtain ⟨K,mk,e⟩ := represents h mf (fun b => (cj b).1)
  apply (e.sound ok).half h hm hc int tot co md di mk (e.closed h cj)
    (fun A ma X mx d xi => transfer_coupling tr (paired A ma X mx d xi))
  · exact ((Dyadic.samples_compact _ _).union (Dyadic.samples_compact _ _)).measurableSet
  · intro z a
    exact a.elim (e.trace h mf cj (b := false)) (e.trace h mf cj (b := true))

end Idempotent_Ultrafilters.Universe.Rel.Profile.Tag
