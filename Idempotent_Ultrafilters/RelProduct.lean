module

public import Idempotent_Ultrafilters.RelProductSeq
public import Idempotent_Ultrafilters.UniverseMarginals

/-!
# Products of ultrafilters on the internal sets of natural numbers

The second factor determines the trace of a set. Its internality is
needed for tests in the first factor. For the injectivity of translates
of an idempotent it suffices to compute traces of residue classes.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {u v q : Mixed.Family}

theorem IsUF.product_right (hu : IsUF M u) (h : TransitiveZF M) (hq : IsUF M q) :
    IsUF M (product (reals M) u q) where
  internal := product_mem h hu.internal hq.internal
  subset := fun _ e => e.1
  univ := by
    have e : traceOf q Set.univ = Set.univ := Set.eq_univ_of_forall fun _ => hq.univ
    exact ⟨hu.subset hu.univ,e.symm ▸ hu.univ⟩
  empty := by
    intro e
    obtain ⟨_,hz⟩ := hu.nonempty e.2
    exact hq.empty hz
  upward := by
    rintro X Y ⟨_,hx⟩ hy sub
    refine ⟨hy,hu.upward hx (trace_mem h hq.internal hy) ?_⟩
    intro n hn
    exact hq.upward hn (shift_mem h hy n) fun _ hm => sub hm
  inter := by
    rintro X Y ⟨hx,x⟩ ⟨hy,y⟩
    have hm := inter_mem_reals h hx hy
    refine ⟨hm,hu.upward (hu.inter x y) (trace_mem h hq.internal hm) ?_⟩
    intro n hn
    exact hq.inter hn.1 hn.2
  either := by
    intro X hx
    rcases hu.either _ (trace_mem h hq.internal hx) with hp | hp
    · exact Or.inl ⟨hx,hp⟩
    · have hy := compl_mem_reals h hx
      refine Or.inr ⟨hy,hu.upward hp (trace_mem h hq.internal hy) ?_⟩
      intro n hn
      exact (hq.compl_iff (shift_mem h hx n)).mpr hn

theorem product_free (h : TransitiveZF M) (hu : IsUF M u) (hq : Mixed.FreeOn (reals M) q)
    (wq : family q ∈ M) : Mixed.FreeOn (reals M) (product (reals M) u q) := by
  have hf := hu.product_right h (of_free wq hq)
  refine ⟨hf.subset,hf.univ,hf.empty,hf.upward,hf.inter,hf.either,?_⟩
  intro n hn
  obtain ⟨i,hi⟩ := hu.nonempty hn.2
  have hx : shift {n} i ∈ q := hi
  obtain ⟨m,hm⟩ := (of_free wq hq).nonempty hx
  have e : shift {n} i = {m} := by
    ext k
    change k+i = n ↔ k = m
    change m+i = n at hm
    omega
  exact hq.free m (e ▸ hx)

theorem product_assoc (h : TransitiveZF M) (_hu : IsUF M u) (_hv : IsUF M v)
    (hq : IsUF M q) :
    product (reals M) (product (reals M) u v) q =
      product (reals M) u (product (reals M) v q) := by
  ext A
  change (A ∈ reals M ∧ traceOf q A ∈ reals M ∧ traceOf v (traceOf q A) ∈ u) ↔
    (A ∈ reals M ∧ traceOf (product (reals M) v q) A ∈ u)
  apply and_congr_right
  intro ha
  have e : traceOf v (traceOf q A) = traceOf (product (reals M) v q) A := by
    ext n
    change shift (traceOf q A) n ∈ v ↔ shift A n ∈ reals M ∧ traceOf q (shift A n) ∈ v
    rw [shift_trace,and_iff_right (shift_mem h ha n)]
  rw [e,and_iff_right (trace_mem h hq.internal ha)]

theorem residue_trace (h : TransitiveZF M) (hq : Mixed.FreeOn (reals M) q)
    (hi : Mixed.IdempotentOn (reals M) q) {a d : ℕ} (ha : a < d) :
    traceOf q {k | k % d = a} = {k | k % d = a} := by
  have hm := multiple_mem h hq hi (show 0 < d by omega)
  have eq (n m : ℕ) (hd : d ∣ m) : (m+n) % d = n % d := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,zero_add,Nat.mod_mod]
  ext n
  change shift {k | k % d = a} n ∈ q ↔ n % d = a
  constructor
  · intro hn
    obtain ⟨m,hd,e⟩ := free_disjoint hq hm hn
    exact (eq n m hd).symm.trans e
  · intro hn
    apply hq.upward hm (shift_mem h (residue_real h ha) n)
    intro m hd
    exact (eq n m hd).trans hn

theorem point_inj (h : TransitiveZF M) (hq : Mixed.FreeOn (reals M) q)
    (hi : Mixed.IdempotentOn (reals M) q) {a b : ℕ}
    (e : product (reals M) (point M a) q = product (reals M) (point M b) q) : a = b := by
  let d := a+b+1
  let A := {k | k % d = a}
  have ha : a < d := by unfold d; omega
  have hb : b < d := by unfold d; omega
  have ht : traceOf q A = A := residue_trace h hq hi ha
  have hr : A ∈ reals M := residue_real h ha
  have he : A ∈ product (reals M) (point M a) q :=
    ⟨hr,by rw [ht]; exact ⟨hr,Nat.mod_eq_of_lt ha⟩⟩
  rw [e] at he
  have hm : b ∈ traceOf q A := he.2.2
  rw [ht] at hm
  exact (Eq.symm hm).trans (Nat.mod_eq_of_lt hb)

end Idempotent_Ultrafilters.Universe.Rel
