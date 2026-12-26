module

public import Idempotent_Ultrafilters.RelativeLTower
public import Idempotent_Ultrafilters.RelativeLNext
public import Idempotent_Ultrafilters.RelativeLSchemes

/-! # Reflection along the absolute hierarchy -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.RelativeL

open ForcingName Set

variable {M N : Set V}

open Reflection

variable {R a : V} {n : ℕ}

def Advances (M : Set V) (R : V) (φ : Formula n) (a b : V) :=
  level R a ⊆ level R b ∧ Ready (build M R) (level R a) (level R b) φ

theorem advances_def (h : TransitiveZF M) (mr : R ∈ M) (φ : Formula n)
    {k} {x y : Env k → V} (tx : Term M x) (ty : Term M y) :
    Definable M fun v => Advances M R φ (x v) (y v) := by
  have d : Endomap M (level R) := level_map h mr
  exact (Tower.sub h (d tx) (d ty)).and
    (relative_ready_def h (build_sub h mr) (fun z => tower_def h d z) (d tx) (d ty) φ)

theorem orbit (h : TransitiveZF M) (mr : R ∈ M) (tr : R.IsTransitive)
    (φ : Formula n) (ma : a ∈ M) (oa : a.IsOrdinal) :
    ∃ s : ℕ → V, s 0 = a ∧ limit s ∈ M ∧
      (∀ i, s i ∈ M ∧ (s i).IsOrdinal) ∧ ∀ i, Advances M R φ (s i) (s (i+1)) := by
  obtain ⟨f,df,ok⟩ := ordinal_map (P := Advances M R φ) h
    (fun tx ty => advances_def h mr φ tx ty) (fun _ => ready_level h mr tr φ)
  let s : ℕ → V := Nat.rec a (fun _ x => f x)
  have mem (i) : s i ∈ M ∧ (s i).IsOrdinal := by
    induction i with
    | zero => exact ⟨ma,oa⟩
    | succ i ih => exact ⟨df.closed ih.1,(ok _ ih.1 ih.2).1⟩
  have ms : omegaGraph s ∈ M := orbit_mem h df ma rfl (fun _ => rfl)
  exact ⟨s,rfl,h.unions _ (Fusion.range_mem h ms),mem,
    fun i => (ok _ (mem i).1 (mem i).2).2⟩

/-- Keep the ordinal index of the reflecting domain, so that it can
itself be used as a parameter. -/
theorem reflect_level (h : TransitiveZF M) (mr : R ∈ M) (tr : R.IsTransitive)
    (φ : Formula n) (X : V) (mx : X ∈ M) (sx : ∀ x ∈ X, x ∈ build M R) :
    ∃ a ∈ M, a.IsOrdinal ∧ X ⊆ level R a ∧ ∀ v : Env n, (∀ i, v i ∈ level R a) →
      (φ.sat {z | z ∈ level R a} v ↔ φ.sat (build M R) v) := by
  have d : Endomap M (level R) := level_map h mr
  obtain ⟨a,ma,oa,xa⟩ := bound h d (level_mono R) X mx sx
  obtain ⟨s,st,ml,os,go⟩ := orbit h mr tr φ ma oa
  have ol := limit_ordinal (fun i => (os i).2)
  refine ⟨_,ml,ol,?_,?_⟩
  · rw [level_limit]
    exact fun _ hx => mem_limit.mpr ⟨0,by simpa only [st] using xa hx⟩
  · have mono : Monotone (fun i => level R (s i)) :=
      monotone_nat_of_le_succ fun i => (go i).1
    rw [level_limit]
    exact reflect_limit mono (fun i => (go i).2)
      (fun i _ hx => ⟨_,(os i).1,(os i).2,hx⟩)

theorem reflecting (h : TransitiveZF M) (mr : R ∈ M) (tr : R.IsTransitive) :
    Reflecting M (build M R) := by
  have d : Endomap M (level R) := level_map h mr
  refine ⟨h,build_sub h mr,build_down tr,fun tx => tower_def h d tx,?_⟩
  intro n φ X mx sx
  obtain ⟨a,ma,oa,xa,r⟩ := reflect_level h mr tr φ X mx sx
  exact ⟨_,level_inside h R ma oa,xa,step_subset h R ma oa,r⟩

end Idempotent_Ultrafilters.Universe.RelativeL
