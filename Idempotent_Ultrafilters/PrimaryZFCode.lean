module

public import Idempotent_Ultrafilters.PrimaryZF

/-!
# Finite-fibre recovery through an internal bijection

The only coding assumption is membership of the graph of the bijection
in the transitive domain. Internal sets of pairs correspond exactly to
internal sets of their codes.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.BinarySplit

open ForcingName
open Idempotent_Ultrafilters.Binary

variable {M : Set V} {q : Mixed.Family} {e : ℕ ≃ ℕ × ℕ} {A : Set ℕ} {R : Set (ℕ × ℕ)}

noncomputable def entry (e : ℕ ≃ ℕ × ℕ) (i : ℕ) := ZFSet.pair (nat (e i).1) (nat (e i).2)

def Pairing (M : Set V) (e : ℕ ≃ ℕ × ℕ) := omegaGraph (entry e) ∈ M

theorem Pairing.inverse (he : Pairing M e) (h : TransitiveZF M) :
    Binary M (fun i j => e.symm (i,j)) := by
  intro k a b ha hb
  apply Term.of_graph (fun _ _ => nat_mem_model h _)
  apply ((Term.param he).relation (first M k) (ha.lift.pair hb.lift h) h).congr
  intro v _
  change ZFSet.pair (v 0) (ZFSet.pair (nat (a (drop v))) (nat (b (drop v)))) ∈
    omegaGraph (entry e) ↔ v 0 = nat (e.symm (a (drop v),b (drop v)))
  rw [mem_omegaGraph]
  constructor
  · rintro ⟨i,t⟩
    obtain ⟨eq,g⟩ := ZFSet.pair_inj.mp t
    have m : e i = (a (drop v),b (drop v)) := by
      rw [entry,ZFSet.pair_inj,nat_inj.eq_iff,nat_inj.eq_iff] at g
      exact Prod.ext g.1 g.2
    rw [← m,e.symm_apply_apply,eq]
  · intro eq
    refine ⟨e.symm (a (drop v),b (drop v)),?_⟩
    rw [entry,e.apply_symm_apply,eq]

theorem Pairing.image (he : Pairing M e) (h : TransitiveZF M) (ha : A ∈ reals M) :
    grid (e '' A) ∈ M := by
  obtain ⟨r,mr,desc⟩ := (Diagonal.term h he ((first M 0).num h)).image h ha
  convert mr using 1
  ext z
  rw [grid,ZFSet.mem_range,desc]
  constructor
  · rintro ⟨⟨p,⟨n,hn,rfl⟩⟩,rfl⟩
    exact ⟨_,mem_real.mpr hn,by rw [num_nat]; rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨n,hn,rfl⟩ := mem_real_iff.mp hx
    exact ⟨⟨e n,n,hn,rfl⟩,by rw [num_nat]; rfl⟩

theorem Pairing.preimage (he : Pairing M e) (h : TransitiveZF M) (hr : grid R ∈ M) :
    e ⁻¹' R ∈ reals M := by
  have d := (Diagonal.term h he ((first M 0).num h)).mem (Term.param hr)
  exact (realAbstraction h (fun _ : Env 0 => fun i => e i ∈ R)
    (d.congr fun v _ => mem_grid _ _)).closed Fin.elim0 (fun i => Fin.elim0 i)

theorem Pairing.image_iff (he : Pairing M e) (h : TransitiveZF M) :
    grid (e '' A) ∈ M ↔ A ∈ reals M := by
  refine ⟨fun t => ?_,he.image h⟩
  simpa only [Set.preimage_image_eq _ e.injective] using he.preimage h t

theorem Pairing.preimage_iff (he : Pairing M e) (h : TransitiveZF M) :
    e ⁻¹' R ∈ reals M ↔ grid R ∈ M := by
  refine ⟨fun t => ?_,he.preimage h⟩
  simpa only [Set.image_preimage_eq _ e.surjective] using he.image h t

theorem Pairing.code_mem (he : Pairing M e) (h : TransitiveZF M) :
    MapCode M (code e) :=
  Unary.graph_mem (fun i => he.inverse h (low_number h i) (high_number h i)) h

/-- Internal membership of the represented product. -/
theorem recover (h : TransitiveZF M) (hq : family q ∈ M)
    (hf : Mixed.FreeOn (reals M) q) (hi : Mixed.IdempotentOn (reals M) q)
    (he : Pairing M e) (ha : A ∈ reals M) :
    code e ⁻¹' A ∈ q ↔ ordered (pushFamily M low q) (pushFamily M high q) (e '' A) := by
  rw [split h hq hf hi (he.image h ha)]
  have eq : code e ⁻¹' A = {m | (low m,high m) ∈ e '' A} := by
    ext m
    change e.symm (low m,high m) ∈ A ↔ (low m,high m) ∈ e '' A
    rw [Equiv.image_eq_preimage_symm e A]
    rfl
  rw [eq]

/-- With the outer domain made explicit, the whole coded family agrees,
including on external sets of numbers. -/
theorem coded_product (h : TransitiveZF M) (hq : family q ∈ M)
    (hf : Mixed.FreeOn (reals M) q) (hi : Mixed.IdempotentOn (reals M) q)
    (he : Pairing M e) :
    pushFamily M (code e) q = {A ∈ reals M |
      ordered (pushFamily M low q) (pushFamily M high q) (e '' A)} := by
  ext A
  exact and_congr_right fun ha => recover h hq hf hi he ha

theorem code_free (h : TransitiveZF M) (hf : Mixed.FreeOn (reals M) q)
    (he : Pairing M e) : Mixed.FreeOn (reals M) (pushFamily M (code e) q) := by
  apply push_free h hf (he.code_mem h)
  intro n hn
  apply (high_free h hf).free (e n).2
  have s := Two.finite_real h (Set.finite_singleton (e n).2)
  refine ⟨s,hf.upward hn (preimage_real h (high_mem h) s) ?_⟩
  intro m hm
  have t : (low m,high m) = e n := e.symm_apply_eq.mp hm
  change high m = (e n).2
  rw [← t]

/-- A single pair of internal free marginals works simultaneously for
every internal relation and for every bijection coded in the domain. -/
theorem binary_product (h : TransitiveZF M) (hq : family q ∈ M)
    (hf : Mixed.FreeOn (reals M) q) (hi : Mixed.IdempotentOn (reals M) q) :
    ∃ u v : Mixed.Family, family u ∈ M ∧ family v ∈ M ∧
      Mixed.FreeOn (reals M) u ∧ Mixed.FreeOn (reals M) v ∧
      u = pushFamily M low q ∧ v = pushFamily M high q ∧
      (∀ R, grid R ∈ M → (ordered u v R ↔ {m | (low m,high m) ∈ R} ∈ q)) ∧
      ∀ e : ℕ ≃ ℕ × ℕ, Pairing M e →
        MapCode M (code e) ∧ (∀ n, {m | code e m = n}.Finite) ∧
        family (pushFamily M (code e) q) ∈ M ∧
        Mixed.FreeOn (reals M) (pushFamily M (code e) q) ∧
        pushFamily M (code e) q = {A ∈ reals M | ordered u v (e '' A)} := by
  refine ⟨_,_,push_mem h hq (low_mem h),push_mem h hq (high_mem h),
    low_free h hf hi,high_free h hf,rfl,rfl,fun _ => split h hq hf hi,?_⟩
  exact fun e he => ⟨he.code_mem h,code_finite e,push_mem h hq (he.code_mem h),
    code_free h hf he,coded_product h hq hf hi he⟩

end Idempotent_Ultrafilters.Universe.BinarySplit
