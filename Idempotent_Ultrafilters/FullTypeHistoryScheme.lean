module

public import Idempotent_Ultrafilters.FullTypeHistory
public import Idempotent_Ultrafilters.FullTypeZeros

/-! # Finite-history dependent choice as a typed formula -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.FullType

open ForcingName Higher.Lambda
open scoped Classical

noncomputable section

variable {M : Set V} {k : ℕ} {Γ Δ : Ctx} {σ τ : Ty}


/-- The leading variables denote a candidate full sequence, a proposed
next value, a sequence supplying the past, and the length of the past.
Only agreement of the two sequences below that length is tested. -/
def beforeForm (σ : Ty) : Form ((N ⇒ₜ σ)::σ::(N ⇒ₜ σ)::N::Γ) :=
  .all N (.imp
    (.ex N (.eq (CoreSearch.add (.succ (.var (.succ .zero))) (.var .zero))
      (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (Equal σ (.app (.var (.succ .zero)) (.var .zero))
      (.app (.var (.succ (.succ (.succ .zero)))) (.var .zero))))

def consSub (x : Expr Δ σ) (s : Subst Γ Δ) : Subst (σ::Γ) Δ
  | _, .zero => x
  | _, .succ i => s i

def usePast (σ : Ty) :
    Subst (σ::(N ⇒ₜ σ)::N::Γ) ((N ⇒ₜ σ)::σ::(N ⇒ₜ σ)::N::Γ) :=
  consSub (.var (.succ .zero)) (consSub (.var .zero)
    (fun i => .var (.succ (.succ (.succ i)))))

def usePath (σ : Ty) : Subst (σ::(N ⇒ₜ σ)::N::Γ) (N::(N ⇒ₜ σ)::Γ) :=
  consSub (.app (.var (.succ .zero)) (.var .zero))
    (consSub (.var (.succ .zero)) (consSub (.var .zero)
      (fun i => .var (.succ (.succ i)))))

/-- At stage n and for any supplied past g, one value y works for every
continuation agreeing with g below n. The past need not be encoded by
the immediately preceding value. -/
def historyDC (σ : Ty) (p : Form (σ::(N ⇒ₜ σ)::N::Γ)) : Form Γ :=
  .imp (.all N (.all (N ⇒ₜ σ) (.ex σ (.all (N ⇒ₜ σ)
    (.imp (beforeForm σ) (p.subst (usePast σ)))))))
    (.ex (N ⇒ₜ σ) (.all N (p.subst (usePath σ))))

variable {ρ : Values Γ} {f g y : V}

theorem sat_before (h : TransitiveZF M) (r : Valid M ρ) (n : ℕ)
    (hg : g ∈ dom M (N ⇒ₜ σ)) (hy : y ∈ dom M σ) (hf : f ∈ dom M (N ⇒ₜ σ)) :
    sat M (beforeForm σ) (push (historyEnv ρ σ n g y) (N ⇒ₜ σ) f) ↔ Before f g n := by
  let η := push (historyEnv ρ σ n g y) (N ⇒ₜ σ) f
  have hn : nat n ∈ dom M N := nat_mem_omega _
  have v : Valid M η := (((r.push hn).push hg).push hy).push hf
  let q : Form (N::N::(N ⇒ₜ σ)::σ::(N ⇒ₜ σ)::N::Γ) :=
    .eq (CoreSearch.add (.succ (.var (.succ .zero))) (.var .zero))
      (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
  have e (i j : ℕ) :
      sat M q (push (push η N (nat i)) N (nat j)) ↔ i+1+j = n := by
    have a : nat i ∈ dom M N := nat_mem_omega _
    have b : nat j ∈ dom M N := nat_mem_omega _
    unfold q
    rw [sat,eval_add h ((v.push a).push b)]
    simp only [eval,η,historyEnv,push,num_nat,nat_inj.eq_iff]
  constructor
  · intro b i hi
    have a : nat i ∈ dom M N := nat_mem_omega _
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi
    exact (sat_equal h (v.push a) _ _).mp
      (b _ a ⟨_,nat_mem_omega j,(e i j).mpr hj.symm⟩)
  · rintro b z hz ⟨w,hw,d⟩
    obtain ⟨i,rfl⟩ := mem_omega.mp hz
    obtain ⟨j,rfl⟩ := mem_omega.mp hw
    have a : nat i ∈ dom M N := nat_mem_omega _
    have c := (e i j).mp d
    exact (sat_equal h (v.push a) _ _).mpr (b i (by omega))

theorem sat_historyDC (h : TransitiveZF M) (hd : DependentChoice M) (r : Valid M ρ)
    (p : Form (σ::(N ⇒ₜ σ)::N::Γ)) : sat M (historyDC σ p) ρ := by
  intro a
  have e (n : ℕ) (g) (hg : g ∈ dom M (N ⇒ₜ σ)) : ∃ y ∈ dom M σ, Robust M ρ p n g y := by
    obtain ⟨y,hy,d⟩ := a _ (nat_mem_omega n) g hg
    refine ⟨y,hy,fun f hf b => ?_⟩
    apply (sat_substitution M p (usePast σ) (ρ := historyEnv ρ σ n f y)
      (η := push (historyEnv ρ σ n g y) (N ⇒ₜ σ) f) ?_).mp
      (d _ hf ((sat_before h r n hg hy hf).mpr b))
    intro t i
    match i with
    | .zero | .succ .zero => rfl
    | .succ (.succ _) => rfl
  obtain ⟨f,hf,b⟩ := history_path h hd r e
  refine ⟨f,hf,fun x hx => ?_⟩
  obtain ⟨i,rfl⟩ := mem_omega.mp hx
  apply (sat_substitution M p (usePath σ)
    (ρ := historyEnv ρ σ i f (val f (nat i))) ?_).mpr (b i)
  intro t l
  match l with
  | .zero | .succ .zero | .succ (.succ .zero) => rfl
  | .succ (.succ (.succ _)) => rfl

end

end Idempotent_Ultrafilters.Universe.FullType
