module

public import Idempotent_Ultrafilters.InternalIdealJoint

/-! # Decision bits and the return masks of an enumerated section algebra -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Arrays

open ForcingName Set Binary
open scoped Classical

variable {M : Set V} {J : Mixed.Family} {C A B : Set ℕ}
    {f : ℕ → Set ℕ} {I : Words.Instance}

theorem sign_mask (A : Set ℕ) (e : Bool) :
    mask (sign A (e = true)) = Words.signed (mask A) e := by
  ext s
  cases e <;> simp [Words.signed,mask,sign]

theorem sign_congr {e : Prop} (eq : mask A = mask B) :
    mask (sign A e) = mask (sign B e) := by
  ext s
  exact iff_congr (Set.ext_iff.mp eq s) Iff.rfl

theorem decided_mask (nc : 0 ∉ C) (e : mask A = mask B) :
    Decided J C A ↔ Decided J C B := by
  have c := accept_mask (J := J) nc (show mask Aᶜ = mask Bᶜ by
    ext s
    exact not_congr (Set.ext_iff.mp e s))
  rw [Accept,Accept,sdiff_eq,sdiff_eq,compl_compl,compl_compl] at c
  exact or_congr (accept_mask nc e) c

theorem mask_section_at (A : Set ℕ) {s : ℕ} (ns : s ≠ 0) :
    mask (blockSection A s) = Words.sec (mask A) (Words.decode s) := by
  rw [section_mask,Words.encode_decode ns]

/-- A common reservoir for all the decisions. -/
structure Menu (M : Set V) (J : Mixed.Family) (C : Set ℕ) (I : Words.Instance)
    (f : ℕ → Set ℕ) : Prop where
  code : omegaGraph (fun i => real (f i)) ∈ M
  rows : ∀ i, mask (f i) = I.test i
  mem : C ∈ reals M
  sub : C ⊆ I.X
  inf : C.Infinite
  nz : 0 ∉ C
  all : ∀ i, Decided J C (f i)

def tasks (J : Mixed.Family) (C : Set ℕ) (f : ℕ → Set ℕ) (i : ℕ) :=
  sign (f i) (Accept J C (f i)) ∩ high ⁻¹' C

namespace Menu

variable (a : Menu M J C I f)
include a

theorem row (h : TransitiveZF M) (i) : f i ∈ reals M :=
  pair_value_mem h a.code (pair_mem_omegaGraph.mpr rfl)

theorem coded (h : TransitiveZF M) (hj : EndpointIdeal M J) :
    omegaGraph (fun i => real (tasks J C f i)) ∈ M := by
  have c : RealTerm M (fun _ : Env 1 => C) := Term.param a.mem
  have t := omegaReal h a.code ((first M 0).num h)
  apply omegaGraph_of_term h
  exact interReal h (sign_term h t (accept_def h hj.internal c t)) (preimage_term h (high_mem h) c)

theorem bit_mem (h : TransitiveZF M) (hj : EndpointIdeal M J) :
    {i | Accept J C (f i)} ∈ reals M := by
  have c : RealTerm M (fun _ : Env 1 => C) := Term.param a.mem
  have t := omegaReal h a.code ((first M 0).num h)
  exact (realAbstraction h (fun _ : Env 0 => fun i => Accept J C (f i))
    (accept_def h hj.internal c t)).closed Fin.elim0 (fun i => Fin.elim0 i)

theorem sign_active (h : TransitiveZF M) (hj : EndpointIdeal M J) (i) :
    Active M J C (sign (f i) (Accept J C (f i))) := by
  have m := sign_mem h (a.row h i) (Accept J C (f i))
  have y := (a.all i).sign
  refine ⟨m,y,fun s => ?_⟩
  by_cases ns : s = 0
  · subst s
    exact Or.inl (y.at_zero h hj a.mem m)
  have ex : ∃ j, mask (sign (f i) (Accept J C (f i))) = I.test j := by
    by_cases e : Accept J C (f i)
    · exact ⟨i,by rw [sign_true e,a.rows]⟩
    obtain ⟨j,hj'⟩ := I.comp i
    refine ⟨j,?_⟩
    rw [sign_false e,hj',← a.rows]
    rfl
  obtain ⟨j,hj'⟩ := ex
  obtain ⟨k,hk⟩ := I.sect j (Words.decode s)
  apply (decided_mask a.nz _).mpr (a.all k)
  rw [mask_section_at _ ns,hj',a.rows,hk]

theorem active (h : TransitiveZF M) (hj : EndpointIdeal M J) (i) :
    Active M J C (tasks J C f i) :=
  (a.sign_active h hj i).inter (active_max h hj a.mem) h hj a.mem

theorem return_sign (h : TransitiveZF M) (hj : EndpointIdeal M J) (i) :
    Accept J C (sign (hits J C (f i)) (Accept J C (f i))) := by
  have d := (a.sign_active h hj i).hit h hj a.mem
  by_cases e : Accept J C (f i)
  · rw [sign_true e] at d ⊢
    exact d
  rw [sign_false e] at d ⊢
  apply d.enlarge h hj a.mem (compl_mem_reals h (hits_mem h hj a.mem (a.row h i)))
  intro s hs bad
  have mb := block_real h (a.row h i) s
  have neg : Accept J C (blockSection (f i) s)ᶜ :=
    (show Accept J C (blockSection (f i)ᶜ s) from hs).enlarge h hj a.mem
      (compl_mem_reals h mb) fun _ x z => x.2 z.2
  exact a.inf (by simpa using accept_sep h hj a.mem a.mem bad neg)

theorem sharp (S : Words.Solution I) (e : ∀ i, S.bit i = true ↔ Accept J C (f i)) (i) :
    S.sharp i = mask (hits J C (f i)) := by
  ext s
  have eq := section_mask (f i) s
  rw [a.rows] at eq
  constructor
  · rintro ⟨j,hj',v⟩
    exact (accept_mask a.nz ((a.rows j).trans (hj'.trans eq))).mp ((e j).mp v)
  · intro v
    obtain ⟨j,hj'⟩ := I.sect i s
    exact ⟨j,hj',(e j).mpr ((accept_mask a.nz ((a.rows j).trans (hj'.trans eq))).mpr v)⟩

end Menu

end Idempotent_Ultrafilters.Universe.Arrays
