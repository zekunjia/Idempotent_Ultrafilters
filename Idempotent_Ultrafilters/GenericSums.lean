module

public import Idempotent_Ultrafilters.RelNoIdempotent
public import Idempotent_Ultrafilters.RelFamily
public import Idempotent_Ultrafilters.RawAlignment
public import Idempotent_Ultrafilters.RawAdjoin
public import Idempotent_Ultrafilters.UniverseMaps

/-!
# Finite sums and Rudin–Keisler images of a selective ultrafilter

The class generated using internal sequences is closed under addition and
under all internally coded pushforwards. Thus in a model of dependent choice
none of these operations yields a free idempotent from a selective ultrafilter.
The qualification “free” matters for images, since a constant map can yield
the principal ultrafilter at zero.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V} {p q u : Mixed.Family} {f : ℕ → ℕ}

namespace Rel

theorem IsUF.generated (hp : IsUF M p) (h : TransitiveZF M) : Generated M p p := by
  refine .limit (f := point M) hp ?_ ?_ (fun i => .principal i)
  · apply asSeq h
    apply familyAbstraction h (fun v A => num (v 0) ∈ A)
    exact FilterTest.digit ((first M 0).num h).lift ((first M 1).toReal h)
  · intro A ha
    simp only [point,mem_ofPred_eq,ha,true_and,ofPred_mem_eq]

theorem Generated.add (hu : Generated M p u) (h : TransitiveZF M) (hq : Generated M p q) :
    Generated M p (product (reals M) u q) := by
  induction hu with
  | principal n => exact hq.translate h n
  | limit hr hs e _ ih =>
    have iq := hq.uf h
    exact .limit (hr.product_right h iq) (hs.product_right h iq) (e.product_right h iq) ih

theorem push_term (h : TransitiveZF M) (hf : MapCode M f)
    {k : ℕ} {g : Env k → Mixed.Family} (hg : Term M fun v => family (g v)) :
    Term M fun v => family (pushFamily M f (g v)) := by
  apply familyAbstraction h (fun v A => f ⁻¹' A ∈ g v)
  have pre := preimage_term h hf ((first M k).toReal h)
  exact (pre.mem hg.weaken).congr fun _ _ => mem_family

theorem IsUF.push (hu : IsUF M u) (h : TransitiveZF M) (hf : MapCode M f) :
    IsUF M (pushFamily M f u) where
  internal := (push_term h hf (g := fun _ : Env 0 => u) (Term.param hu.internal)).closed
    Fin.elim0 (fun i => Fin.elim0 i)
  subset := fun _ e => e.1
  univ := ⟨hu.subset hu.univ,hu.univ⟩
  empty := fun e => hu.empty e.2
  upward := fun ha hb sub => ⟨hb,hu.upward ha.2 (preimage_real h hf hb) (preimage_mono sub)⟩
  inter := fun ha hb => ⟨inter_mem_reals h ha.1 hb.1,hu.inter ha.2 hb.2⟩
  either := by
    intro A ha
    exact (hu.either _ (preimage_real h hf ha)).imp (fun e => ⟨ha,e⟩)
      (fun e => ⟨compl_mem_reals h ha,e⟩)

theorem Generated.push (hu : Generated M p u) (h : TransitiveZF M) (hf : MapCode M f) :
    Generated M p (pushFamily M f u) := by
  induction hu with
  | principal n =>
    have e : pushFamily M f (point M n) = point M (f n) := by
      ext A
      exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,preimage_real h hf a.1,a.2⟩⟩
    rw [e]
    exact .principal _
  | @limit r g hr hs e _ ih =>
    refine .limit (f := fun i => pushFamily M f (g i)) (hr.push h hf) ?_ ?_ ih
    · apply asSeq h
      exact push_term h hf (hs.term h ((first M 0).num h))
    · intro A ha
      change (A ∈ reals M ∧ f ⁻¹' A ∈ r) ↔ {i | A ∈ reals M ∧ f ⁻¹' A ∈ g i} ∈ p
      simpa only [ha,true_and] using e _ (preimage_real h hf ha)

end Rel

/-- Iterated ultrafilter addition on a fixed real domain; the empty sum is
the principal ultrafilter at zero. -/
def finiteSum (S p : Mixed.Family) : ℕ → Mixed.Family
  | 0 => {A ∈ S | 0 ∈ A}
  | n+1 => product S p (finiteSum S p n)

theorem Rel.IsUF.generated_finiteSum (hp : Rel.IsUF M p) (h : TransitiveZF M) (n : ℕ) :
    Rel.Generated M p (finiteSum (reals M) p n) := by
  induction n with
  | zero => exact .principal 0
  | succ _ ih => exact (hp.generated h).add h ih

theorem finiteSum_one (h : TransitiveZF M) (hp : p ⊆ reals M) :
    finiteSum (reals M) p 1 = p := by
  have e {A : Set ℕ} (ha : A ∈ reals M) : traceOf (Rel.point M 0) A = A := by
    ext i
    change (shift A i ∈ reals M ∧ 0 + i ∈ A) ↔ i ∈ A
    rw [and_iff_right (shift_mem h ha i),zero_add]
  ext A
  change (A ∈ reals M ∧ traceOf (Rel.point M 0) A ∈ p) ↔ A ∈ p
  exact ⟨fun a => (e a.1) ▸ a.2,fun a => ⟨hp a,(e (hp a)).symm ▸ a⟩⟩

theorem SelectiveOn.free_finiteSum (hp : SelectiveOn M p) (h : TransitiveZF M)
    (wp : family p ∈ M) {n : ℕ} (hn : 0 < n) :
    Mixed.FreeOn (reals M) (finiteSum (reals M) p n) := by
  have ip := Rel.of_free wp hp.1
  induction n, hn using Nat.le_induction with
  | base => rw [finiteSum_one h hp.1.subset]; exact hp.1
  | succ n _ ih => exact Rel.product_free h ip ih ((ip.generated_finiteSum h n).uf h).internal

theorem SelectiveOn.finiteSum_not_idempotent (hp : SelectiveOn M p) (h : TransitiveZF M)
    (dc : DependentChoice M) (wp : family p ∈ M) {n : ℕ} (hn : 0 < n) :
    ¬ Mixed.IdempotentOn (reals M) (finiteSum (reals M) p n) :=
  ((Rel.of_free wp hp.1).generated_finiteSum h n).not_idempotent_dc h dc hp wp
    (hp.free_finiteSum h wp hn)

theorem SelectiveOn.no_projection_finiteSum (hp : SelectiveOn M p) (h : TransitiveZF M)
    (dc : DependentChoice M) (wp : family p ∈ M) (hq : Mixed.FreeOn (reals M) q)
    (hi : Mixed.IdempotentOn (reals M) q) (n : ℕ) (hf : MapCode M f) :
    ¬ Projection M (finiteSum (reals M) p n) q f := by
  intro proj
  have e : pushFamily M f (finiteSum (reals M) p n) = q := by
    ext A
    exact ⟨fun a => (proj A a.1).mp a.2,fun a => ⟨hq.subset a,(proj A (hq.subset a)).mpr a⟩⟩
  have g := ((Rel.of_free wp hp.1).generated_finiteSum h n).push h hf
  rw [e] at g
  exact g.not_idempotent_dc h dc hp wp hq hi

variable {G : Set (Reservoir M)}

theorem Generic.finiteSum_not_idempotent (hg : Generic G) (h : TransitiveZF M)
    (dc : DependentChoice M) {n : ℕ} (hn : 0 < n) :
    let N := (reservoirSite h).ext G
    ¬ Mixed.IdempotentOn (reals N) (finiteSum (reals N) (genericFamily G) n) := by
  have a := hg.adjoins h dc
  exact a.selective.finiteSum_not_idempotent a.zf (hg.dc h dc) a.added hn

theorem Generic.no_projection_finiteSum (hg : Generic G) (h : TransitiveZF M)
    (dc : DependentChoice M) (n : ℕ) :
    let N := (reservoirSite h).ext G
    Mixed.FreeOn (reals N) q → Mixed.IdempotentOn (reals N) q → MapCode N f →
      ¬ Projection N (finiteSum (reals N) (genericFamily G) n) q f := by
  have a := hg.adjoins h dc
  exact fun hq hi => a.selective.no_projection_finiteSum a.zf (hg.dc h dc) a.added hq hi n

end Idempotent_Ultrafilters.Universe
