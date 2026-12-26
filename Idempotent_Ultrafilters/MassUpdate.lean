module

public import Idempotent_Ultrafilters.MassTrial
public import Idempotent_Ultrafilters.MassActiveTurn

/-!
# Simultaneous assignment of a fresh orbit

For each input choose the least return of the old finite test. All
translates of a new answer label are then set at this one return.
The choice and the whole assignment are definable, without requiring
an enumeration of the masks.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName

variable {M : Set V} {H B t E U : V} {w : V → ℝ}

namespace Update

private def Hit (M : Set V) (H E U : V) (k i : ℕ) (x : V) (m : ℕ) :=
  k ≤ m ∧ nat m ∈ U ∧ Test M H E m i x

private def Accept (M : Set V) (H t E U : V) (k i : ℕ) (x z : V) :=
  ∃ m, (Hit M H E U k i x m ∧ ∀ j < m, ¬ Hit M H E U k i x j) ∧
    turn M H (leftPart z) x ∈ readAt (row M (coords M H) t m) i

private noncomputable def assign (M : Set V) (H B t E U : V) (k i : ℕ) (x : V) :=
  (x ∩ coords M B) ∪ ZFSet.sep (Accept M H t E U k i x) (ZFSet.prod (masks M) {t})

private theorem hit_def (h : TransitiveZF M) (mh : H ∈ M) (me : E ∈ M) (mu : U ∈ M)
    (k i : ℕ) {l : ℕ} {x : Env l → V} {m : Env l → ℕ} (tx : Term M x) (tm : Number M m) :
    Definable M fun v => Hit M H E U k i (x v) (m v) :=
  (Diagonal.le (Term.param (nat_mem_model h k)) tm).and
    ((Term.mem tm (Term.param mu)).and
      (test_def h mh (Term.param me) tm (Term.param (nat_mem_model h i)) tx))

private theorem internal (h : TransitiveZF M) (mh : H ∈ M) (mb : B ∈ M)
    (mt : t ∈ M) (me : E ∈ M) (mu : U ∈ M) (k i : ℕ) :
    Endomap M (assign M H B t E U k i) := by
  intro l x tx
  refine (tx.intersection (Term.param (coords_mem h mb)) h).join ?_ h
  apply ((Term.param (masks_mem h)).product ((Term.param mt).singleton h) h).comprehend h
    (fun v => Accept M H t E U k i (x v))
  unfold Accept
  apply exNat h
  have m := (first M (l+1)).num h
  apply Definable.and
  · apply (hit_def h mh me mu k i tx.weaken.weaken m).and
    apply allNat h
    have j := (first M (l+2)).num h
    exact ((j.mem m.lift).congr fun _ _ => nat_mem).imp
      (hit_def h mh me mu k i tx.weaken.weaken.weaken j).neg
  · have y := turn_term h (Term.param mh) ((first M l).leftPart h).weaken tx.weaken.weaken
    have a := row_term h (Term.param (coords_mem h mh)) (Term.param mt) m
    exact y.mem (a.readAt (Term.param (nat_mem_model h i)) h)

private theorem apart (fresh : t ∉ B) {z : V} (hz : z ∈ ZFSet.prod (masks M) {t}) :
    z ∉ coords M B := by
  obtain ⟨g,_,b,hb,rfl⟩ := ZFSet.mem_prod.mp hz
  obtain rfl := ZFSet.mem_singleton.mp hb
  intro e
  rcases ZFSet.mem_union.mp e with nat|pair
  · exact pair_not_omega _ _ nat
  · exact fresh (ZFSet.pair_mem_prod.mp pair).2

private theorem preserves (h : TransitiveZF M) (mh : H ∈ M) (sub : B ⊆ H)
    (ht : t ∈ H) (fresh : t ∉ B) (me : E ∈ M) (mu : U ∈ M) (k i : ℕ)
    {x : V} (hx : x ∈ world M H) (mb : B ∈ M) :
    assign M H B t E U k i x ∈ world M H ∧
    assign M H B t E U k i x ∩ coords M B = x ∩ coords M B := by
  have term := Endomap.closed (internal h mh mb (h.transitive mh ht) me mu k i)
    (mem_internalPower.mp hx).1
  refine ⟨mem_internalPower.mpr ⟨term,?_⟩,?_⟩
  · intro z hz
    rcases ZFSet.mem_union.mp hz with old|new
    · exact coords_mono M sub (ZFSet.mem_inter.mp old).2
    · obtain ⟨g,hg,b,hb,rfl⟩ := ZFSet.mem_prod.mp (ZFSet.mem_sep.mp new).1
      obtain rfl := ZFSet.mem_singleton.mp hb
      exact pair_coords hg ht
  · ext z
    rw [ZFSet.mem_inter,ZFSet.mem_inter]
    apply and_congr_left
    intro hz
    have no : z ∉ ZFSet.prod (masks M) {t} := fun e => apart fresh e hz
    simp only [assign,ZFSet.mem_union,ZFSet.mem_inter,ZFSet.mem_sep,hz,no,and_true,false_and,or_false]

private theorem turn_same (h : TransitiveZF M) (mh : H ∈ M) (sub : B ⊆ H)
    {g A x y : V} (hg : g ∈ masks M) (ha : A ∈ active M H B)
    (hx : x ∈ world M H) (hy : y ∈ world M H) (eq : x ∩ coords M B = y ∩ coords M B) :
    turn M H g x ∈ A ↔ turn M H g y ∈ A := by
  have d := (mem_supported.mp (turn_active h mh sub hg ha)).2
  simpa only [mem_inverse,and_iff_right hx,and_iff_right hy] using d x hx y hy eq

end Update

open Update

theorem update (h : TransitiveZF M) (mh : H ∈ M) (mb : B ∈ M) (sub : B ⊆ H)
    (ht : t ∈ H) (fresh : t ∉ B) (old : ∀ b ∈ B, Ready M H B w b)
    (new : Ready M H B w t) (fin : FiniteV E) (inc : E ⊆ ZFSet.prod (masks M) B)
    (mu : U ∈ M) (k n i : ℕ) :
    ∃ f : V → V, Endomap M f ∧
      (∀ x ∈ world M H, f x ∈ world M H ∧ f x ∩ coords M B = x ∩ coords M B) ∧
      ∀ x ∈ trial M H E U k n i, ∃ m ≤ n, k ≤ m ∧ nat m ∈ U ∧ Test M H E m i (f x) ∧
        ∀ g ∈ masks M, Equation M H (ZFSet.pair g t) m i (f x) := by
  classical
  have me := finiteV_mem h fin fun _ e =>
    h.transitive (coords_mem h mb) (ZFSet.mem_union.mpr (Or.inr (inc e)))
  let f := assign M H B t E U k i
  have pres := fun x (hx : x ∈ world M H) => preserves h mh sub ht fresh me mu k i hx mb
  refine ⟨f,internal h mh mb (h.transitive mh ht) me mu k i,pres,?_⟩
  intro x ex
  obtain ⟨hx,n',hn',ok⟩ := mem_trial.mp ex
  have someHit : ∃ m, Hit M H E U k i x m := ⟨n',ok⟩
  let m := Nat.find someHit
  obtain ⟨low,u,test⟩ := Nat.find_spec someHit
  have hy : f x ∈ world M H := (pres x hx).1
  have eq : f x ∩ coords M B = x ∩ coords M B := (pres x hx).2
  refine ⟨m,(Nat.find_min' someHit (m := n') ok).trans hn',low,u,?_,?_⟩
  · intro a ha
    have e := test a ha
    obtain ⟨g,hg,b,hb,rfl⟩ := ZFSet.mem_prod.mp (inc ha)
    have bit : ZFSet.pair g b ∈ f x ↔ ZFSet.pair g b ∈ x := by
      have same : ZFSet.pair g b ∈ f x ∩ coords M B ↔ ZFSet.pair g b ∈ x ∩ coords M B :=
        by rw [eq]
      simpa only [ZFSet.mem_inter,and_iff_left (pair_coords hg hb)] using same
    simp only [Equation,leftPart_pair,rightPart_pair] at e ⊢
    rw [bit,turn_same h mh sub hg ((old b hb m).2.1 i) hy hx eq]
    exact e
  · intro g hg
    have member : ZFSet.pair g t ∈ ZFSet.prod (masks M) {t} :=
      ZFSet.pair_mem_prod.mpr ⟨hg,ZFSet.mem_singleton.mpr rfl⟩
    have no := apart fresh member
    simp only [Equation,leftPart_pair,rightPart_pair]
    rw [turn_same h mh sub hg ((new m).2.1 i) hy hx eq]
    simp only [f,assign,ZFSet.mem_union,ZFSet.mem_inter,no,and_false,false_or,ZFSet.mem_sep,
      member,true_and,Accept,leftPart_pair,← Nat.find_eq_iff someHit]
    refine ⟨?_,fun e => ⟨m,rfl,e⟩⟩
    rintro ⟨_,rfl,p⟩
    exact p

end Idempotent_Ultrafilters.Universe.Mass
