module

public import Idempotent_Ultrafilters.FullTypeChoice
public import Idempotent_Ultrafilters.UniverseChoice

/-! # Full finite-type comprehension and pointed dependent choice -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.FullType

open ForcingName Higher.Lambda
open scoped Classical

noncomputable section

variable {M : Set V} {k : ℕ} {Γ Δ : Ctx} {σ τ : Ty}


variable {ρ : Values Γ}

def indicator (P : Prop) : V := if P then nat 0 else nat 1

theorem indicator_mem (P : Prop) : indicator P ∈ ZFSet.omega := by
  unfold indicator
  split <;> exact nat_mem_omega _

@[simp] theorem indicator_zero (P : Prop) : indicator P = nat 0 ↔ P := by
  by_cases a : P <;> simp [indicator,a,nat_inj.eq_iff]

theorem indicator_term (h : TransitiveZF M) {P : Env k → Prop} (d : Definable M P) :
    Term M (fun v => indicator (P v)) := by
  apply Term.of_graph (fun _ _ => h.transitive h.infinity (indicator_mem _))
  have b := d.reindex (Fin.succ : Fin k → Fin (k+1))
  apply ((b.and ((first M k).eq (Term.param (nat_mem_model h 0)))).or
    (b.neg.and ((first M k).eq (Term.param (nat_mem_model h 1))))).congr
  intro v _
  change _ ↔ v 0 = indicator (P (v ∘ Fin.succ))
  by_cases e : P (v ∘ Fin.succ) <;> simp [indicator,e]

theorem sat_iff (M : Set V) (p q : Form Γ) (ρ : Values Γ) :
    sat M (p.iff q) ρ ↔ (sat M p ρ ↔ sat M q ρ) :=
  iff_iff_implies_and_implies.symm

def keepInput (σ : Ty) : Subst (σ::Γ) (σ::(σ ⇒ₜ N)::Γ)
  | _, .zero => .var .zero
  | _, .succ j => .var (.succ (.succ j))

def comprehension (σ : Ty) (p : Form (σ::Γ)) : Form Γ :=
  .ex (σ ⇒ₜ N) (.all σ ((Form.eq (.app (.var (.succ .zero)) (.var .zero)) .zero).iff
    (p.subst (keepInput σ))))

theorem sat_comprehension (h : TransitiveZF M) (r : Valid M ρ) (p : Form (σ::Γ)) :
    sat M (comprehension σ p) ρ := by
  let f (x : V) := indicator (sat M p (push ρ σ x))
  have t : Term M (fun v : Env 1 => f (v 0)) :=
    indicator_term h (sat_def h p ((r.params h (k := 0)).bind σ))
  have a (x) (_ : x ∈ dom M σ) : f x ∈ dom M N := indicator_mem _
  refine ⟨build M σ N f,build_arrow h t a,fun x hx => ?_⟩
  rw [sat_iff,sat_substitution M p (keepInput σ) (ρ := push ρ σ x) ?_]
  · change val (build M σ N f) x = nat 0 ↔ _
    rw [build_apply hx (a x hx)]
    exact indicator_zero _
  · intro t i
    cases i <;> rfl

def dcStep (σ : Ty) : Subst (σ::σ::Γ) (N::(N ⇒ₜ σ)::σ::Γ)
  | _, .zero => .app (.var (.succ .zero)) (.succ (.var .zero))
  | _, .succ .zero => .app (.var (.succ .zero)) (.var .zero)
  | _, .succ (.succ j) => .var (.succ (.succ (.succ j)))

def dc (σ : Ty) (p : Form (σ::σ::Γ)) : Form Γ :=
  .imp (.all σ (.ex σ p)) (.all σ (.ex (N ⇒ₜ σ) (.and
    (Equal σ (.app (.var .zero) .zero) (.var (.succ .zero)))
    (.all N (p.subst (dcStep σ))))))

theorem seq_mem {s : ℕ → V} (hs : omegaGraph s ∈ M) (a : ∀ i, s i ∈ dom M σ) :
    omegaGraph s ∈ dom M (N ⇒ₜ σ) := by
  refine arrow_iff.mpr ⟨⟨hs,?_⟩,Diagonal.functional s,?_⟩
  · intro z hz
    obtain ⟨i,rfl⟩ := mem_omegaGraph.mp hz
    exact ZFSet.mem_prod.mpr ⟨_,nat_mem_omega i,_,a i,rfl⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := mem_omega.mp hx
    exact ⟨_,a i,pair_mem_omegaGraph.mpr rfl⟩

@[simp] theorem val_sequence (s : ℕ → V) (i : ℕ) : val (omegaGraph s) (nat i) = s i :=
  readAt_graph s i

theorem relation_set (h : TransitiveZF M) (r : Valid M ρ) (p : Form (σ::σ::Γ)) :
    ∃ R ∈ M, ∀ x ∈ dom M σ, ∀ y ∈ dom M σ,
      ZFSet.pair x y ∈ R ↔ sat M p (push (push ρ σ x) σ y) := by
  let D := dom M σ
  let P (z : V) := ∃ x ∈ D, ∃ y ∈ D, z = ZFSet.pair x y ∧ sat M p (push (push ρ σ x) σ y)
  have u := Term.param (n := 0) (dom_mem h σ)
  have b : Definable M (fun v : Env 1 => P (v 0)) := by
    apply Tower.bex h (Term.param (dom_mem h σ))
    apply Tower.bex h (Term.param (dom_mem h σ))
    exact ((first M 0).weaken.weaken.eq ((first M 1).weaken.pair (first M 2) h)).and
      (sat_def h p (((r.params h (k := 1)).bind σ).bind σ))
  have m := ((u.product u h).comprehend h (fun _ => P) b).closed Fin.elim0 (fun i => Fin.elim0 i)
  refine ⟨_,m,fun x hx y hy => ?_⟩
  change ZFSet.pair x y ∈ ZFSet.sep P (ZFSet.prod D D) ↔ _
  rw [ZFSet.mem_sep,and_iff_right (ZFSet.mem_prod.mpr ⟨x,hx,y,hy,rfl⟩)]
  constructor
  · rintro ⟨z,_,w,_,e,b⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    exact b
  · exact fun a => ⟨_,hx,_,hy,rfl,a⟩

theorem sat_dc (h : TransitiveZF M) (hd : DependentChoice M) (r : Valid M ρ)
    (p : Form (σ::σ::Γ)) : sat M (dc σ p) ρ := by
  intro total a ha
  obtain ⟨R,m,e⟩ := relation_set h r p
  have sr : Serial (dom M σ) R := by
    intro x hx
    obtain ⟨y,hy,b⟩ := total x hx
    exact ⟨_,hy,(e x hx y hy).mpr b⟩
  obtain ⟨s,ms,z,t,q⟩ := hd _ (dom_mem h σ) _ m sr a ha
  have gs := seq_mem ms t
  refine ⟨_,gs,(sat_equal h ((r.push ha).push gs) _ _).mpr ?_,fun x hx => ?_⟩
  · exact (val_sequence _ _).trans z
  · obtain ⟨n,rfl⟩ := mem_omega.mp hx
    apply (sat_substitution M p (dcStep σ)
      (ρ := push (push ρ σ (s n)) σ (s (n+1))) ?_).mpr ((e _ (t n) _ (t (n+1))).mp (q n))
    intro τ j
    match j with
    | .zero => simp only [dcStep,eval,push,num_nat,val_sequence]
    | .succ .zero => exact val_sequence _ _
    | .succ (.succ _) => rfl

end

end Idempotent_Ultrafilters.Universe.FullType
