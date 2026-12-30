module

public import Idempotent_Ultrafilters.StageBook
public import Idempotent_Ultrafilters.UniverseSetTerms
public import Idempotent_Ultrafilters.UniverseChoice

/-! # Moving real-valued maps by their bits on reading tables

Encode each output bit against every table for its input. In a smaller
transitive model a trace on a sufficient collection of tables then
recovers the restriction of the original map. No choice of a preferred
table for each real is needed. -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.MahloBook

open ForcingName

variable {W N : Set V} {d U R B d' U' B' A : V}

def Admissible (A t : V) : Prop :=
  ∀ z ∈ t, ∃ p ∈ A, ∃ i ∈ ZFSet.omega, ZFSet.pair p i = z

def Codes (W : Set V) (d U R B : V) : Prop :=
  ∀ t ∈ d, ∀ X ∈ reals W, TableReads U t (real X) →
    ∀ n ∈ ZFSet.omega, ZFSet.pair t n ∈ B ↔ n ∈ applyGraph R (real X)

theorem encode (h : TransitiveZF W) (md : d ∈ W) (mu : U ∈ W) (mr : R ∈ W)
    (fn : Functional R) : ∃ B ∈ W, Codes W d U R B := by
  let P (t n : V) := ∃ x ∈ family (reals W), TableReads U t x ∧ n ∈ applyGraph R x
  have defn : Definable W (fun v : Env 2 => P (v 0) (v 1)) := by
    unfold P
    apply Tower.bex h (Term.param (reals_mem h))
    have x := first W 2
    exact (table_reads_def h mu (first W 1).weaken x).and
      ((first W 0).weaken.weaken.mem ((Term.param mr).app x h (fun _ _ => fn)))
  obtain ⟨B,mb,e⟩ := relation_set h md h.infinity (R := P) defn
  refine ⟨B,mb,fun t ht X hx read n hn => ?_⟩
  rw [e]
  constructor
  · rintro ⟨s,_,i,_,⟨x,mx,r,a⟩,eq⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    have sub := (mem_internal_power.mp mx).2
    have ex : x = real X := by
      apply ZFSet.ext
      intro j
      exact ⟨fun b => (read j (sub b)).mpr ((r j (sub b)).mp b),
        fun b => (r j (real_subset_omega _ b)).mpr ((read j (real_subset_omega _ b)).mp b)⟩
    rwa [← ex]
  · exact fun a => ⟨t,ht,n,hn,⟨real X,mem_family.mpr hx,read,a⟩,rfl⟩

theorem admissible_def (h : TransitiveZF N) (ma : A ∈ N)
    {k : ℕ} {t : Env k → V} (ht : Term N t) :
    Definable N (fun v => Admissible A (t v)) := by
  unfold Admissible
  apply Tower.ball h ht
  apply Tower.bex h (Term.param ma)
  apply Tower.bex h (Term.param h.infinity)
  exact ((first N (k+1)).weaken.pair (first N (k+2)) h).eq (first N k).weaken.weaken

noncomputable def recover (A d U B x : V) : V :=
  ZFSet.sep (fun i => ∃ t ∈ d, Admissible A t ∧ TableReads U t x ∧ ZFSet.pair t i ∈ B)
    ZFSet.omega

theorem recover_term (h : TransitiveZF N) (ma : A ∈ N) (md : d ∈ N) (mu : U ∈ N)
    (mb : B ∈ N) : Endomap N (recover A d U B) := by
  intro k x hx
  apply (Term.param (n := k) h.infinity).comprehend h
    (fun v i => ∃ t ∈ d, Admissible A t ∧ TableReads U t (x v) ∧ ZFSet.pair t i ∈ B)
  apply Tower.bex h (Term.param md)
  have t := first N (k+1)
  exact (admissible_def h ma t).and ((table_reads_def h mu t hx.weaken.weaken).and
    ((Term.param mb).relation t (first N k).weaken h))

theorem reconstruct (h : TransitiveZF N) (sub : N ⊆ W) (ma : A ∈ N)
    (md : d' ∈ N) (sd : d' ⊆ d) (mu : U' ∈ N) (mb : B' ∈ N)
    (code : Codes W d U R B)
    (bound : ∀ X ∈ reals W, applyGraph R (real X) ⊆ ZFSet.omega)
    (trace : ∀ t ∈ d', ∀ n ∈ ZFSet.omega, ZFSet.pair t n ∈ B' ↔ ZFSet.pair t n ∈ B)
    (cover : ∀ X ∈ reals N, ∃ t ∈ d', Admissible A t ∧ TableReads U' t (real X))
    (agree : ∀ t ∈ d', Admissible A t → ∀ X ∈ reals N,
      TableReads U' t (real X) → TableReads U t (real X)) :
    ∃ R' ∈ N, Functional R' ∧
      ∀ X ∈ reals N, applyGraph R' (real X) = applyGraph R (real X) := by
  obtain ⟨R',mr,fn,r⟩ := Endomap.graph (recover_term h ma md mu mb) h (reals_mem h)
  refine ⟨R',mr,fn,fun X hx => ?_⟩
  have xw : X ∈ reals W := sub hx
  rw [fn.apply_eq (r _ (mem_family.mpr hx))]
  apply ZFSet.ext
  intro i
  rw [recover,ZFSet.mem_sep]
  constructor
  · rintro ⟨hi,t,ht,q,read,a⟩
    exact (code t (sd ht) X xw (agree t ht q X hx read) i hi).mp ((trace t ht i hi).mp a)
  · intro a
    have hi := bound _ xw a
    obtain ⟨t,ht,q,read⟩ := cover _ hx
    exact ⟨hi,t,ht,q,read,(trace t ht i hi).mpr
      ((code t (sd ht) X xw (agree t ht q X hx read) i hi).mpr a)⟩

end Idempotent_Ultrafilters.Universe.MahloBook
