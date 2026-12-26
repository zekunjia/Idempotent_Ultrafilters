module

public import Idempotent_Ultrafilters.LevyGeneric

/-!
# Finite-coordinate symmetries of the collapse

At a level ξ, permute only the natural-number positions. Two finite graphs
can be made compatible by interchanging finite blocks on the levels of
one graph. If their initial parts already agree, no permutation of those
initial levels is required.
-/

@[expose] public section

open Set

namespace Idempotent_Ultrafilters.Levy

variable {κ : Type*} [LinearOrder κ] {p q : Cond κ} {ξ η β : κ} {n : ℕ}

def rename (f : κ → Equiv.Perm ℕ) (p : Cond κ) : Cond κ where
  graph := {t | (t.1,(f t.1).symm t.2.1,t.2.2) ∈ p.graph}
  finite := by
    apply (p.finite.image (fun t => (t.1,f t.1 t.2.1,t.2.2))).subset
    rintro ⟨x,m,y⟩ e
    exact ⟨(x,(f x).symm m,y),e,by simp⟩
  bound := fun e => p.bound e
  single := fun e h => p.single e h

@[simp] theorem mem_rename {f : κ → Equiv.Perm ℕ} :
    (ξ,n,η) ∈ (rename f p).graph ↔ (ξ,(f ξ).symm n,η) ∈ p.graph := Iff.rfl

theorem rename_inverse (f : κ → Equiv.Perm ℕ) (p : Cond κ) :
    rename (fun x => (f x).symm) (rename f p) = p := by
  apply Cond.ext
  ext ⟨ξ,n,η⟩
  simp

theorem rename_mono (f : κ → Equiv.Perm ℕ) : Monotone (rename f) :=
  fun _ _ h _ e => h e

def reindex (f : κ → Equiv.Perm ℕ) : Cond κ ≃o Cond κ where
  toFun := rename f
  invFun := rename (fun x => (f x).symm)
  left_inv := rename_inverse f
  right_inv p := by
    apply Cond.ext
    ext ⟨ξ,n,η⟩
    simp
  map_rel_iff' := by
    intro p q
    change rename f p ≤ rename f q ↔ p ≤ q
    constructor
    · intro e
      have h := rename_mono (fun x => (f x).symm) e
      rwa [rename_inverse,rename_inverse] at h
    · exact fun h => rename_mono f h

@[simp] theorem reindex_apply (f : κ → Equiv.Perm ℕ) (p : Cond κ) :
    reindex f p = rename f p := rfl

theorem reindex_lower (f : κ → Equiv.Perm ℕ) (β : κ) (p : Cond κ) :
    reindex f (lower β p) = lower β (reindex f p) := rfl

def FiniteSupport (f : κ → Equiv.Perm ℕ) : Prop :=
  {a : κ × ℕ | f a.1 a.2 ≠ a.2}.Finite

def swapBlocks (N n : ℕ) : ℕ :=
  if n < N then n + N else if n < N + N then n - N else n

theorem swapBlocks_involutive (N : ℕ) : Function.Involutive (swapBlocks N) := by
  intro n
  unfold swapBlocks
  split_ifs <;> omega

def blockPerm (N : ℕ) : Equiv.Perm ℕ :=
  ⟨swapBlocks N,swapBlocks N,swapBlocks_involutive N,swapBlocks_involutive N⟩

open scoped Classical in
noncomputable def shift (S : Set κ) (N : ℕ) (x : κ) : Equiv.Perm ℕ :=
  if x ∈ S then blockPerm N else Equiv.refl _

omit [LinearOrder κ] in
theorem shift_out {S : Set κ} (e : ξ ∉ S) (N : ℕ) : shift S N ξ = Equiv.refl _ := by
  simp [shift,e]

omit [LinearOrder κ] in
theorem shift_in {S : Set κ} (e : ξ ∈ S) {N : ℕ} (h : n < N) :
    shift S N ξ n = n + N := by
  rw [show shift S N ξ = blockPerm N by simp [shift,e]]
  exact ite_eq_left h

omit [LinearOrder κ] in
theorem shift_finite {S : Set κ} (hs : S.Finite) (N : ℕ) :
    FiniteSupport (shift S N) := by
  apply (hs.biUnion fun x _ => (finite_Iio (N + N)).image (Prod.mk x)).subset
  rintro ⟨x,m⟩ e
  change shift S N x m ≠ m at e
  have hx : x ∈ S := by
    by_contra hn
    rw [shift_out hn] at e
    exact e rfl
  refine mem_biUnion hx (mem_image_of_mem (Prod.mk x) ?_)
  change m < N + N
  by_contra hn
  rw [show shift S N x = blockPerm N by simp [shift,hx]] at e
  apply e
  change swapBlocks N m = m
  unfold swapBlocks
  split_ifs <;> omega

/-- The allowed coordinates can be moved while all rows in F are fixed. -/
theorem move_outside (p q : Cond κ) (F : Set κ)
    (hf : ∀ ⦃ξ n η θ⦄, ξ ∈ F → (ξ,n,η) ∈ p.graph → (ξ,n,θ) ∈ q.graph → η = θ) :
    ∃ f : κ → Equiv.Perm ℕ, FiniteSupport f ∧ (∀ ξ ∈ F, f ξ = Equiv.refl _) ∧
      Compatible (reindex f p) q := by
  let S := Prod.fst '' p.graph \ F
  obtain ⟨b,hb⟩ := finite_bound p
  obtain ⟨c,hc⟩ := finite_bound q
  let N := max b c
  let f := shift S N
  have hs : S.Finite := (p.finite.image _).subset sdiff_subset
  have fixed (ξ : κ) (h : ξ ∈ F) : f ξ = Equiv.refl _ :=
    shift_out (fun e : ξ ∈ S => e.2 h) N
  refine ⟨f,shift_finite hs N,fixed,compatible_iff.mpr ?_⟩
  intro ξ n η θ a d
  change (ξ,(f ξ).symm n,η) ∈ p.graph at a
  by_cases e : ξ ∈ F
  · rw [fixed ξ e] at a
    exact hf e a d
  have hx : ξ ∈ S := ⟨mem_image_of_mem Prod.fst a,e⟩
  have hl : (f ξ).symm n < N := (hb a).trans_le (le_max_left _ _)
  have he : n = (f ξ).symm n + N := ((f ξ).apply_symm_apply n).symm.trans (shift_in hx hl)
  have hq : n < N := (hc d).trans_le (le_max_right _ _)
  omega

theorem finite_homogeneous (p q : Cond κ) :
    ∃ f : κ → Equiv.Perm ℕ, FiniteSupport f ∧ Compatible (reindex f p) q := by
  obtain ⟨f,hf,_,he⟩ := move_outside p q ∅ (fun _ _ _ _ e => False.elim e)
  exact ⟨f,hf,he⟩

theorem weak_homogeneous (p q : Cond κ) :
    ∃ e : Cond κ ≃o Cond κ, Compatible (e p) q := by
  obtain ⟨f,_,he⟩ := finite_homogeneous p q
  exact ⟨reindex f,he⟩

theorem fixed_below {f : κ → Equiv.Perm ℕ} (hf : ∀ ξ < β, f ξ = Equiv.refl _)
    {r : Cond κ} (hr : Below β r) : reindex f r = r := by
  apply Cond.ext
  ext ⟨x,m,y⟩
  rw [reindex_apply,mem_rename]
  constructor
  · intro e
    rw [hf x (hr e)] at e
    exact e
  · intro e
    rw [hf x (hr e)]
    exact e

/-- Relative homogeneity over a fixed initial segment. -/
theorem tail_homogeneous (h : Compatible (lower β p) (lower β q)) :
    ∃ f : κ → Equiv.Perm ℕ, FiniteSupport f ∧
      (∀ r, Below β r → reindex f r = r) ∧ Compatible (reindex f p) q := by
  obtain ⟨f,hf,he,hc⟩ := move_outside p q (Iio β)
    (fun _ _ _ _ e a b => h.agrees ⟨a,e⟩ ⟨b,e⟩)
  exact ⟨f,hf,fun _ => fixed_below he,hc⟩

end Idempotent_Ultrafilters.Levy
