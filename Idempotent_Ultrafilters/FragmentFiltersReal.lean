module

public import Idempotent_Ultrafilters.FragmentNumbers
public import Idempotent_Ultrafilters.UniverseProduct

/-! # Uniform real terms and quantification over the reals of a transitive domain -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Fragment

open ForcingName Filter

variable {n : ℕ} {f : Env n → V} {a : Env n → ℕ} {X : Env n → Set ℕ}

theorem Expr.toReal (t : Expr f) : Expr fun v => real (asReal (f v)) := by
  apply of_graph
  · have d := t.weaken.sub omega
    apply ((d.and ((top n).eq t.weaken)).or (d.neg.and ((top n).eq empty))).congr
    intro _ v _
    by_cases e : f (drop v) ⊆ ZFSet.omega
    · simp [e,asReal,real_decode e]
    · simp [e,asReal]
  · intro M h v hv
    change real (asReal (f v)) ∈ M
    by_cases e : f v ⊆ ZFSet.omega
    · rw [asReal,ite_eq_left e,real_decode e]
      exact at_zf t.closed h v hv
    · simpa [asReal,e] using h.empty

theorem exReal (P : Set V → Env n → Set ℕ → Prop)
    (t : Test fun M (v : Env (n+1)) => P M (drop v) (asReal (v 0))) :
    Test fun M v => ∃ X ∈ reals M, P M v X := by
  apply (exValue (fun M v x => x ⊆ ZFSet.omega ∧ P M v (asReal x))
    (((top n).sub Expr.omega).and t)).congr
  intro M v _
  constructor
  · rintro ⟨x,hx,sub,he⟩
    obtain ⟨X,rfl⟩ := subset_omega_iff.mp sub
    exact ⟨X,hx,by rwa [asReal_real] at he⟩
  · rintro ⟨X,hx,he⟩
    exact ⟨_,hx,real_subset_omega X,by rwa [asReal_real]⟩

theorem allReal (P : Set V → Env n → Set ℕ → Prop)
    (t : Test fun M (v : Env (n+1)) => P M (drop v) (asReal (v 0))) :
    Test fun M v => ∀ X ∈ reals M, P M v X :=
  (exReal (fun M v X => ¬P M v X) t.neg).neg.congr fun _ _ _ => by simp

theorem digit (i : Expr fun v => nat (a v)) (x : Expr fun v => real (X v)) :
    Test fun _ v => a v ∈ X v := (i.mem x).congr fun _ _ _ => mem_real

/-- A uniform digit test supplies its own separation instance. -/
theorem by_digits (P : Env n → ℕ → Prop)
    (t : Test fun _ (v : Env (n+1)) => P (drop v) (num (v 0))) :
    Expr fun v => real {i | P v i} := by
  have d := ((top n).mem Expr.omega).and t
  have e : Test fun _ (v : Env (n+1)) => v 0 ∈ real {i | P (drop v) i} := by
    apply d.congr
    intro _ v _
    rw [mem_omega,mem_real_iff]
    constructor
    · rintro ⟨⟨i,h⟩,a⟩
      rw [← h,num_nat] at a
      exact ⟨i,a,h⟩
    · rintro ⟨i,a,h⟩
      exact ⟨⟨i,h⟩,by rwa [← h,num_nat]⟩
  apply Expr.of_membership _ e
  · filter_upwards [down,(Expr.omega (n := n)).closed] with M u w v hv x hx
    exact u (w v hv) (real_subset_omega _ hx)
  · intro M h v hv
    obtain ⟨φ,tφ⟩ := e
    obtain ⟨y,hy,he⟩ := h.separates n φ v hv _ h.infinity
    suffices y = real {i | P v i} by exact this ▸ hy
    apply ZFSet.ext
    intro z
    rw [he]
    have rel (hz : z ∈ ZFSet.omega) := at_zf tφ h _ (Definable.cons_mem
      (h.transitive h.infinity hz) hv)
    simp only [Fin.cons_zero,drop_cons] at rel
    exact ⟨fun ⟨h₁,h₂⟩ => (rel h₁).mpr h₂,fun hx =>
      ⟨real_subset_omega _ hx,(rel (real_subset_omega _ hx)).mp hx⟩⟩

end Idempotent_Ultrafilters.Universe.Fragment
