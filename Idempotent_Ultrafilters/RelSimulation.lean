module

public import Idempotent_Ultrafilters.RelSimulationCode
public import Idempotent_Ultrafilters.RelDisjoint
public import Idempotent_Ultrafilters.RelGenLarge
public import Idempotent_Ultrafilters.RelNoIdempotent

/-! # Repeated disjoint decomposition is incompatible with a computed ultrafilter -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {p r u v q : Mixed.Family} {f g : ℕ → Mixed.Family}

variable {K : Set Mixed.Family}

def Splits (M : Set V) (p : Mixed.Family) (K : Set Mixed.Family) (r : Mixed.Family) :=
  ∃ f : ℕ → Mixed.Family, Seq M f ∧ (∀ i, IsUF M (f i)) ∧ Limits M p r f ∧
    ∃ D : ℕ → Set ℕ, ∃ H ∈ p, omegaGraph (fun i => real (D i)) ∈ M ∧
      (∀ i ∈ H, f i ∈ K ∧ D i ∈ f i) ∧ H.Pairwise (fun i j => Disjoint (D i) (D j))

theorem IsUF.agree (hp : IsUF M p) {A B H : Set ℕ} (hh : H ∈ p)
    (ha : A ∈ reals M) (hb : B ∈ reals M) (e : ∀ i ∈ H, i ∈ A ↔ i ∈ B) :
    A ∈ p ↔ B ∈ p :=
  ⟨fun a => hp.upward (hp.inter hh a) hb (fun i hi => (e i hi.1).mp hi.2),
   fun b => hp.upward (hp.inter hh b) ha (fun i hi => (e i hi.1).mpr hi.2)⟩

theorem simulate (h : TransitiveZF M) (hc : DependentChoice M)
    (ip : IsUF M p) (free : ∀ v ∈ K, Mixed.FreeOn (reals M) v)
    (split : ∀ v ∈ K, Splits M p K v) (hu : Computed M p u) (hr : r ∈ K) :
    ∃ t, ContinuousRows M t ∧ Simulates M u r t := by
  induction hu generalizing r with
  | leaf w fin _ =>
    exact ⟨_,flip_rows h w fin,flip_simulates h w fin (free r hr)⟩
  | @node u f _ hf e _ ih =>
    obtain ⟨g,hg,ug,eg,D,H,hh,hd,hs,pair⟩ := split r hr
    obtain ⟨F,hF,wF,sim⟩ := choose_simulations h hc hf hg (ip.subset hh)
      (fun i hi => ih i (hs i hi).1)
    obtain ⟨t,ht,et⟩ := patch h (ip.subset hh) ug hd (fun i hi => (hs i hi).2) pair hF wF
    refine ⟨t,ht,?_⟩
    intro x hx
    have um := universal_mem h hx
    have mt := ht.1.test_mem h hx
    rw [e _ um,eg _ mt,← ip.compl_iff (hf.test_mem h um)]
    exact ip.agree hh (compl_mem_reals h (hf.test_mem h um)) (hg.test_mem h mt)
      fun i hi => (sim i hi _ hx).trans (et i hi _ hx).symm

theorem no_simulation (h : TransitiveZF M) (hc : DependentChoice M)
    (ip : IsUF M p) (free : ∀ v ∈ K, Mixed.FreeOn (reals M) v)
    (split : ∀ v ∈ K, Splits M p K v) (hu : Computed M p u) (hk : u ∈ K) : False := by
  obtain ⟨t,ht,ht'⟩ := simulate h hc ip free split hu hk
  obtain ⟨x,hx,ex⟩ := universal_diagonal h ht.1 ht.2
  have he := ht' x hx
  rw [ex] at he
  exact iff_not_self he.symm

end Idempotent_Ultrafilters.Universe.Rel
