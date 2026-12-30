module

public import Idempotent_Ultrafilters.FullTypeSchemes
public import Idempotent_Ultrafilters.UniverseProjectPair

/-! # Dependent choice with access to the entire finite history -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.FullType

open ForcingName Higher.Lambda
open scoped Classical

noncomputable section

variable {M : Set V} {k : ℕ} {Γ Δ : Ctx} {σ τ : Ty}


theorem inhabited_dom (h : TransitiveZF M) (σ : Ty) : ∃ x, x ∈ dom M σ := by
  induction σ with
  | N => exact ⟨_,nat_mem_omega 0⟩
  | arr σ τ _ ih =>
    obtain ⟨x,hx⟩ := ih
    have m := h.transitive (dom_mem h τ) hx
    exact ⟨build M σ τ (fun _ => x),build_arrow h (Term.param m) (fun _ _ => hx)⟩

def Before (f g : V) (n : ℕ) := ∀ i < n, val f (nat i) = val g (nat i)

theorem extend (h : TransitiveZF M) {g y : V} (hg : g ∈ dom M (N ⇒ₜ σ))
    (hy : y ∈ dom M σ) (n : ℕ) :
    ∃ q ∈ dom M (N ⇒ₜ σ), Before q g n ∧ val q (nat n) = y := by
  let F (x : V) := if x = nat n then y else val g x
  have a (x) (hx : x ∈ dom M N) : F x ∈ dom M σ := by
    unfold F
    split
    · exact hy
    · exact (eval_at hg hx).1
  have t : Term M (fun v : Env 1 => F (v 0)) := by
    have tg := Term.param (n := 2) ((arrow_iff.mp hg).1.1)
    have ty := Term.param (n := 2) (h.transitive (dom_mem h σ) hy)
    have x := (first M 0).weaken
    have b := x.eq (Term.param (nat_mem_model h n))
    apply Term.of_graph
    · intro v hv
      unfold F
      split
      · exact h.transitive (dom_mem h σ) hy
      · exact (val_term h (Term.param ((arrow_iff.mp hg).1.1)) (first M 0)).closed v hv
    apply ((b.and ((first M 1).eq ty)).or
      (b.neg.and ((first M 1).eq (val_term h tg x)))).congr
    intro v _
    change _ ↔ v 0 = F (drop v 0)
    by_cases e : drop v 0 = nat n <;> simp [F,e]
  refine ⟨build M N σ F,build_arrow h t a,fun i hi => ?_,?_⟩
  · rw [build_apply (nat_mem_omega i) (a _ (nat_mem_omega i))]
    simp [F,nat_inj.eq_iff,hi.ne]
  · rw [build_apply (nat_mem_omega n) (a _ (nat_mem_omega n))]
    simp [F]

theorem before_def (h : TransitiveZF M) {x y : Env k → V} {n : Env k → ℕ}
    (a : Term M x) (b : Term M y) (c : Number M n) :
    Definable M (fun v => Before (x v) (y v) (n v)) := by
  unfold Before
  apply allNat h
  have i := (first M k).num h
  exact ((i.mem c.lift).congr (fun _ _ => nat_mem)).imp
    ((val_term h a.weaken i).eq (val_term h b.weaken i))

def historyEnv (ρ : Values Γ) (σ : Ty) (n : ℕ) (g y : V) :=
  push (push (push ρ N (nat n)) (N ⇒ₜ σ) g) σ y

def Robust (M : Set V) (ρ : Values Γ) (p : Form (σ::(N ⇒ₜ σ)::N::Γ)) (n : ℕ) (g y : V) :=
  ∀ f ∈ dom M (N ⇒ₜ σ), Before f g n → sat M p (historyEnv ρ σ n f y)

variable {ρ : Values Γ} {p : Form (σ::(N ⇒ₜ σ)::N::Γ)}

theorem robust_def (h : TransitiveZF M) (r : Valid M ρ)
    {n : Env k → ℕ} {g y : Env k → V} (a : Number M n) (b : Term M g) (c : Term M y) :
    Definable M (fun v => Robust M ρ p (n v) (g v) (y v)) := by
  unfold Robust
  apply Tower.ball h (Term.param (dom_mem h _))
  apply (before_def h (first M k) b.weaken a.lift).imp
  apply sat_def h p (r := fun v : Env (k+1) => historyEnv ρ σ (n (drop v)) (v 0) (y (drop v)))
  intro t l
  match l with
  | .zero => exact c.weaken
  | .succ .zero => exact first M k
  | .succ (.succ .zero) => exact a.lift
  | .succ (.succ (.succ j)) => exact r.params h _ j

def next (M : Set V) (ρ : Values Γ) (p : Form (σ::(N ⇒ₜ σ)::N::Γ)) (z : V) : Prop :=
  let i := num (leftPart (leftPart z))
  let g := rightPart (leftPart z)
  let q := rightPart (rightPart z)
  leftPart (rightPart z) = nat (i+1) ∧ Before q g i ∧ Robust M ρ p i g (val q (nat i))

def states (M : Set V) (σ : Ty) := ZFSet.prod ZFSet.omega (dom M (N ⇒ₜ σ))

def edges (M : Set V) (ρ : Values Γ) (p : Form (σ::(N ⇒ₜ σ)::N::Γ)) :=
  ZFSet.sep (next M ρ p) (ZFSet.prod (states M σ) (states M σ))

theorem states_mem (h : TransitiveZF M) (σ : Ty) : states M σ ∈ M :=
  ((Term.param (n := 0) h.infinity).product (Term.param (dom_mem h (N ⇒ₜ σ))) h).closed
    Fin.elim0 (fun i => Fin.elim0 i)

theorem state {z : V} (a : z ∈ states M σ) :
    leftPart z ∈ ZFSet.omega ∧ rightPart z ∈ dom M (N ⇒ₜ σ) := by
  obtain ⟨i,hi,g,hg,rfl⟩ := ZFSet.mem_prod.mp a
  simpa only [leftPart_pair,rightPart_pair] using And.intro hi hg

theorem edges_mem (h : TransitiveZF M) (r : Valid M ρ) : edges M ρ p ∈ M := by
  have t := Term.param (n := 0) (states_mem h σ)
  have z := first M 0
  have i := (((z.leftPart h).leftPart h).num h)
  have g := (z.leftPart h).rightPart h
  have q := (z.rightPart h).rightPart h
  have a : Definable M (fun v : Env 1 => next M ρ p (v 0)) :=
    (((z.rightPart h).leftPart h).eq (Number.succ i h)).and
      ((before_def h q g i).and (robust_def h r i g (val_term h q i)))
  exact ((t.product t h).comprehend h (fun _ => next M ρ p) a).closed
    Fin.elim0 (fun l => Fin.elim0 l)

theorem serial (h : TransitiveZF M)
    (e : ∀ n g, g ∈ dom M (N ⇒ₜ σ) → ∃ y ∈ dom M σ, Robust M ρ p n g y) :
    Serial (states M σ) (edges M ρ p) := by
  intro z hz
  let i := num (leftPart z)
  have g := (state hz).2
  obtain ⟨y,hy,t⟩ := e i _ g
  obtain ⟨q,hq,b,a⟩ := extend h g hy i
  have u : ZFSet.pair (nat (i+1)) q ∈ states M σ :=
    ZFSet.mem_prod.mpr ⟨_,nat_mem_omega _,_,hq,rfl⟩
  refine ⟨_,u,ZFSet.mem_sep.mpr ⟨ZFSet.mem_prod.mpr ⟨_,hz,_,u,rfl⟩,?_⟩⟩
  simp only [next,leftPart_pair,rightPart_pair]
  exact ⟨rfl,b,a.symm ▸ t⟩

theorem history_path (h : TransitiveZF M) (hd : DependentChoice M) (r : Valid M ρ)
    (e : ∀ n g, g ∈ dom M (N ⇒ₜ σ) → ∃ y ∈ dom M σ, Robust M ρ p n g y) :
    ∃ f ∈ dom M (N ⇒ₜ σ), ∀ n, sat M p (historyEnv ρ σ n f (val f (nat n))) := by
  obtain ⟨a,ha⟩ := inhabited_dom h (N ⇒ₜ σ)
  have t : ZFSet.pair (nat 0) a ∈ states M σ :=
    ZFSet.mem_prod.mpr ⟨_,nat_mem_omega _,_,ha,rfl⟩
  obtain ⟨s,ms,z,w,b⟩ := hd _ (states_mem h σ) _ (edges_mem h r)
    (serial h e) _ t
  let g (i : ℕ) := rightPart (s i)
  have hg (i : ℕ) : g i ∈ dom M (N ⇒ₜ σ) := (state (w i)).2
  have level (i : ℕ) : leftPart (s i) = nat i := by
    induction i with
    | zero => rw [z,leftPart_pair]
    | succ i ih =>
      have c := (ZFSet.mem_sep.mp (b i)).2
      simp only [next,leftPart_pair,rightPart_pair,ih,num_nat] at c
      exact c.1
  have step (i : ℕ) : Before (g (i+1)) (g i) i ∧
      Robust M ρ p i (g i) (val (g (i+1)) (nat i)) := by
    have c := (ZFSet.mem_sep.mp (b i)).2
    simp only [next,leftPart_pair,rightPart_pair,level,num_nat] at c
    exact c.2
  let F (x : V) := val (rightPart (readAt (omegaGraph s) (num x + 1))) x
  have tf : Term M (fun v : Env 1 => F (v 0)) :=
    val_term h (((Term.param ms).readAt (Number.succ ((first M 0).num h) h) h).rightPart h)
      (first M 0)
  have fa (i : ℕ) : F (nat i) = val (g (i+1)) (nat i) := by simp [F,g]
  have fm (x) (hx : x ∈ dom M N) : F x ∈ dom M σ := by
    obtain ⟨i,rfl⟩ := mem_omega.mp hx
    rw [fa]
    exact (eval_at (hg _) (nat_mem_omega _)).1
  let f := build M N σ F
  have mf := build_arrow h tf fm
  have ef (i : ℕ) : val f (nat i) = val (g (i+1)) (nat i) :=
    (build_apply (nat_mem_omega i) (fm _ (nat_mem_omega i))).trans (fa i)
  have prefix_eq (n : ℕ) : Before f (g n) n := by
    induction n with
    | zero => exact fun _ hi => (Nat.not_lt_zero _ hi).elim
    | succ n ih =>
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with a | rfl
      · exact (ih _ a).trans ((step n).1 _ a).symm
      · exact ef _
  refine ⟨f,mf,fun i => ?_⟩
  rw [ef]
  exact (step i).2 _ mf (prefix_eq i)

end

end Idempotent_Ultrafilters.Universe.FullType
