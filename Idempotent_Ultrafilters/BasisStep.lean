module

public import Idempotent_Ultrafilters.BasisLookup
public import Idempotent_Ultrafilters.BasisReflect

/-! # One step of the least additive-basis recursion -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.BasisOrder

open ForcingName Bases
open scoped Classical

variable {M : Set V} {R : OrderRel} {A d t X S Y : Set ℕ}

def Least (M : Set V) (R : OrderRel) (A S : Set ℕ) :=
  Eligible R (lookup M R) A S ∧ ∀ T, Eligible R (lookup M R) A T → ¬ R T S

structure Stage (M : Set V) (R : OrderRel) (A : Set ℕ) : Prop where
  inside : lookup M R A ∈ reals M
  report : Reports M R A (lookup M R A)
  least : Least M R A (lookup M R A)
  unique : ∀ ⦃d t X S⦄, d ∈ reals M → t ∈ reals M → Record R d t X →
    Entry d t A S → S = lookup M R A

/-- The neutral row family deals also with an empty predecessor set. -/
private def neutral := pack (fun _ => {n | 1 ≤ n})

private theorem neutral_mem (h : TransitiveZF M) : neutral ∈ reals M :=
  array_pack h (s := fun _ => {n | 1 ≤ n})
    (omegaGraph_of_term h (Term.param (mem_reals.mp (tail_mem_reals h 1))))

private theorem neutral_basis : Basis neutral := by
  simp only [Basis,neutral,row_pack,Set.mem_ofPred_eq]
  exact ⟨fun i => ⟨1,le_rfl⟩,fun _ => by decide,fun _ _ _ _ e => e,
    fun _ a ha => ⟨0,fun _ _ => ha.trans (Nat.le_add_right a _)⟩⟩

private theorem below_neutral (hb : Basis S) : Below S neutral := by
  intro i
  rw [neutral,row_pack]
  exact ⟨0,fun a ha => Nat.pos_of_ne_zero fun e => hb.2.1 0 (e ▸ ha)⟩

def Listed (R : OrderRel) (d A : Set ℕ) :=
  ∀ X, (R X A ∨ X = A) ↔ ∃ i, row d i = X

theorem Scheme.irrefl (r : Scheme M R) (A : Set ℕ) : ¬ R A A :=
  r.wf.irrefl.irrefl A

theorem Scheme.lower (r : Scheme M R) (e : R Y X) (f : R X A ∨ X = A) : R Y A :=
  f.elim (r.trans e) (fun a => a ▸ e)

theorem Scheme.step (r : Scheme M R) (h : TransitiveZF M) (ma : A ∈ reals M)
    (md : d ∈ reals M) (list : Listed R d A) (prev : ∀ X, R X A → Stage M R X) :
    ∃ S ∈ reals M, Least M R A S := by
  let f := fun i => update M R A neutral (row d i)
  have mf : pack f ∈ reals M := update_mem h r ma md (neutral_mem h)
  have info (i : ℕ) : f i = neutral ∨
      (R (row d i) A ∧ f i = lookup M R (row d i)) := by
    rcases (list (row d i)).mpr ⟨i,rfl⟩ with e|e
    · exact Or.inr ⟨e,ite_eq_right (fun eq : row d i = A => r.irrefl A (eq ▸ e))⟩
    · exact Or.inl (ite_eq_left e)
  have hb (i : ℕ) : Basis (f i) := by
    rcases info i with e|⟨m,e⟩
    · rw [e]; exact neutral_basis
    · rw [e]; exact (prev _ m).least.1.1
  have hd (i j : ℕ) : ∃ k, Below (f k) (f i) ∧ Below (f k) (f j) := by
    rcases info i with e|⟨p,e⟩
    · rw [e]; exact ⟨j,below_neutral (hb j),.refl _⟩
    rcases info j with u|⟨q,u⟩
    · rw [u]; exact ⟨i,.refl _,below_neutral (hb i)⟩
    rcases r.tri (r.restricted p).1 (r.restricted q).1 with lt|eq|gt
    · refine ⟨j,?_,.refl _⟩
      rw [u,e]
      exact (prev _ q).least.1.2.2 _ lt
    · refine ⟨i,.refl _,?_⟩
      rw [u,e,eq]
      exact .refl _
    · refine ⟨i,.refl _,?_⟩
      rw [e,u]
      exact (prev _ p).least.1.2.2 _ gt
  obtain ⟨U,mu,bu,du,refine⟩ := BasisNode.extend_internal h ma mf
    (by simpa only [row_pack] using hb) (by simpa only [row_pack] using hd)
  have ok : Eligible R (lookup M R) A U := by
    refine ⟨bu,du,fun X e => ?_⟩
    obtain ⟨i,rfl⟩ := (list X).mp (Or.inl e)
    have hi : row d i ≠ A := fun eq => r.irrefl A (eq ▸ e)
    simpa only [row_pack,f,update,ite_eq_right hi] using refine i
  let candidates := {S ∈ reals M | Eligible R (lookup M R) A S}
  obtain ⟨S,⟨ms,es⟩,least⟩ := r.wf.has_min candidates ⟨U,mu,ok⟩
  exact ⟨S,ms,es,fun T et p => least T ⟨(r.restricted p).1,et⟩ p⟩

/-- Entry comparison needs only agreement below the stage being checked. -/
theorem eligible_iff (r : Scheme M R) (cover : Covers R d t A) (ex : R X A ∨ X = A)
    (agree : ∀ Y, R Y X → ∀ T, Entry d t Y T → T = lookup M R Y) (S : Set ℕ) :
    Checks R d t X S ↔ Eligible R (lookup M R) X S := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · intro check Y e
    obtain ⟨T,et⟩ := (cover Y).mp (Or.inl (r.lower e ex))
    rw [← agree Y e T et]
    exact check Y T et e
  · intro valid Y T et e
    rw [agree Y e T et]
    exact valid Y e

end Idempotent_Ultrafilters.Universe.BasisOrder
