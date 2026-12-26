module

public import Idempotent_Ultrafilters.MassMerge
public import Idempotent_Ultrafilters.MassExtend
public import Idempotent_Ultrafilters.MassUpdate
public import Idempotent_Ultrafilters.MassUpdateAverage

/-! # One common update solves a finite family of translated windows -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Set

variable {M N : Set V}

open Filter Demand
open scoped symmDiff

variable {H B t : V} {w : V → ℝ} {v : Mixed.Family}

theorem equation_turn (h : TransitiveZF M) {g j b : V} (hg : g ∈ masks M)
    (hj : j ∈ masks M) (hb : b ∈ H) (m i : ℕ) (x : V) :
    Equation M H (ZFSet.pair j b) m i (turn M H g x) ↔
      Equation M H (ZFSet.pair (g ∆ j) b) m i x := by
  simp only [Equation,pair_turn hj hb,leftPart_pair,rightPart_pair,
    turn_comp h hj hg,symm_comm j g]

theorem trial_accuracy (h : TransitiveZF M) (mh : H ∈ M) (mb : B ∈ M) (sub : B ⊆ H)
    (ht : t ∈ H) (fresh : t ∉ B) (mv : family v ∈ M)
    (hw : Charge M (world M H) w) (good : Good M H (family v) B w)
    (r : Ready M H B w t) {L : V} (fin : FiniteV L)
    (ok : ∀ a ∈ L, Valid M (family v) (insert t B) (leftPart a)) (n : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ a ∈ L, ∀ᶠ j in atTop, ∀ z, Charge M (world M H) z →
      (∀ A ∈ active M H B, z A = w A) →
      |z (window M H (leftPart a) n i) - z (window M H (leftPart a) n j)| < ε := by
  let S := {a | a ∈ L}
  let _ : Finite S := Set.finite_coe_iff.mpr fin
  have one (a : S) := ok a a.property
  have all : ∀ᶠ i in atTop, ∀ a : S, ∀ᶠ j in atTop, ∀ z, Charge M (world M H) z →
      (∀ A ∈ active M H B, z A = w A) →
      |z (window M H (leftPart a) n i) - z (window M H (leftPart a) n j)| < ε := by
    apply eventually_all.mpr
    intro a
    obtain ⟨_,_,⟨d⟩⟩ := trial_window h mh mb sub ht fresh hw good.1 good.2.1 r
      (one a).2.1 (one a).2.2.1 (h.transitive mv (one a).2.2.2) (start (leftPart a))
    exact d.accurate h (active_alg h mh mb) n he
  exact all.mono fun i hi a ha => hi ⟨a,ha⟩

theorem turn_window (h : TransitiveZF M) (mh : H ∈ M) (sub : B ⊆ H) (ht : t ∈ H)
    {a g x E U : V} {m n k i : ℕ} (va : Valid M (family v) (insert t B) a)
    (hg : g ∈ masks M) (hx : x ∈ world M H) (su : U ⊆ base a) (ak : start a ≤ k)
    (inc : ∀ j ∈ masks M, ∀ b ∈ B, ZFSet.pair j b ∈ tests a → ZFSet.pair (g ∆ j) b ∈ E)
    (mn : m ≤ n) (km : k ≤ m) (mu : nat m ∈ U) (old : Test M H E m i x)
    (new : ∀ j ∈ masks M, Equation M H (ZFSet.pair j t) m i x) :
    turn M H g x ∈ window M H a n i := by
  refine mem_trial.mpr ⟨turn_into h mh hg x hx,m,mn,ak.trans km,su mu,?_⟩
  intro c mc
  obtain ⟨j,mj,b,mb,rfl⟩ := ZFSet.mem_prod.mp (va.2.2.1 mc)
  rcases ZFSet.mem_insert_iff.mp mb with rfl | mb
  · exact (equation_turn h hg mj ht m i x).mpr (new _ (mask_xor h hg mj))
  · exact (equation_turn h hg mj (sub mb) m i x).mpr (old _ (inc j mj b mb mc))

theorem precision {k u : ℕ} (le : u ≤ k) : frac u u ≤ frac k k := by
  rw [frac_diag,frac_diag]
  exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right le 1)) _

theorem finite_step (h : TransitiveZF M) (mh : H ∈ M) (mb : B ∈ M) (sub : B ⊆ H)
    (ht : t ∈ H) (fresh : t ∉ B) (mv : family v ∈ M) (free : FreeBase (reals M) v)
    (hw : Charge M (world M H) w) (good : Good M H (family v) B w)
    (r : Ready M H B w t) : FiniteStep M H (family v) B t w := by
  intro L fin ok
  obtain ⟨Γ,sg,fg,ne,cl,all,E,fe,se,U,mu,k,bound,inc⟩ := Demand.merge h mb free fin ok
  let δ := 1 / ((k : ℝ) + 1) / 3
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨n,hn⟩ := good.2.2 E fe se U mu k δ hd
  obtain ⟨i,hi,close⟩ := (hn.and (trial_accuracy h mh mb sub ht fresh mv hw good r
    fin ok n hd)).exists
  obtain ⟨f,df,hf,works⟩ := update h mh mb sub ht fresh good.2.1 r fe se
    (h.transitive mv mu) k n i
  obtain ⟨z,hz,eq,inv,est⟩ := average_update h mh sub hw good.1 sg fg ne cl df hf
  refine ⟨z,hz,fun a ma => ⟨eq,fun A _ => inv _ (all a ma) A,n,?_⟩⟩
  have va := ok a ma
  obtain ⟨_,_,⟨d⟩⟩ := trial_window h mh mb sub ht fresh hw good.1 good.2.1 r
    va.2.1 va.2.2.1 (h.transitive mv va.2.2.2) (start (leftPart a))
  have mE := h.transitive (active_alg h mh mb).family
    (trial_active h mh mb sub good.2.1 fe se U k n i)
  obtain ⟨su,ak,uk⟩ := bound a ma
  have lower : w (trial M H E U k n i) ≤ z (window M H (leftPart a) n i) := by
    apply est _ mE _ (d.inside n i)
    intro x hx
    have mx := (mem_trial.mp hx).1
    obtain ⟨m,mn,km,um,old,new⟩ := works x hx
    exact ⟨mx,fun g hg => turn_window h mh sub ht va (sg hg) (hf x mx).1
      su ak (inc a ma g hg) mn km um old new⟩
  filter_upwards [close a ma] with j near
  apply lt_of_le_of_lt (precision uk)
  rw [frac_diag]
  have near' := (abs_lt.mp (near z hz eq)).2
  change 1 - 1 / ((k : ℝ) + 1) < z (window M H (leftPart a) n j)
  unfold δ at hd hi near'
  linarith

end Idempotent_Ultrafilters.Universe.Mass
