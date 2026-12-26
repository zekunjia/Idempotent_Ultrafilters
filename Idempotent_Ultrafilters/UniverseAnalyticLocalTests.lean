module

public import Idempotent_Ultrafilters.UniverseAnalyticLocal

/-! # Compositional rules for internal local tests with numerical parameters -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Analytic

open ForcingName

/-- Numerical parameters are indexed from the innermost binder outwards. -/
abbrev Args (d : ℕ) := Fin d → ℕ

def Decoded (M : Set V) {d : ℕ} (P : Args d → Predicate) : Prop :=
  ∀ {k : ℕ} {a : Env k → Args d} {x y r : Env k → Set ℕ},
    (∀ i, Number M fun v => a v i) → RealTerm M x → RealTerm M y → RealTerm M r →
    Definable M fun v => P (a v) (x v) (y v) (Recovery.decode (r v))

structure LocalNat (M : Set V) {d : ℕ} (f : Args d → Reading ℕ) : Prop where
  term : ∀ {k : ℕ} {a : Env k → Args d} {x y r : Env k → Set ℕ},
    (∀ i, Number M fun v => a v i) → RealTerm M x → RealTerm M y → RealTerm M r →
    Number M fun v => f (a v) (x v) (y v) (Recovery.decode (r v))
  localAt : ∀ a, Locally (f a)

structure LocalTest (M : Set V) {d : ℕ} (P : Args d → Predicate) : Prop where
  decoded : Decoded M P
  localAt : ∀ a, Locally (P a)

structure ClosedTest (M : Set V) {d : ℕ} (P : Args d → Predicate) : Prop where
  decoded : Decoded M P
  closed : ∀ a, PrefixClosed M (P a)

variable {M : Set V} {d : ℕ} {f g : Args d → Reading ℕ} {P Q : Args d → Predicate}

/-- A finite tuple of readings can be inspected below a locally chosen bound. -/
theorem Locally.below {u : Reading ℕ} (hu : Locally u) {R : ℕ → Predicate}
    (hr : ∀ i, Locally (R i)) (op : ℕ → (ℕ → Prop) → Prop)
    (he : ∀ n p q, (∀ i < n, p i ↔ q i) → (op n p ↔ op n q)) :
    Locally fun X Y z => op (u X Y z) (fun i => R i X Y z) := by
  apply hu.bind (t := fun n X Y z => op n (fun i => R i X Y z))
  intro n X Y z
  choose k hk using fun i => hr i X Y z
  obtain ⟨b,hb⟩ := ((Set.finite_Iio n).image k).bddAbove
  refine ⟨b,fun B C w e => propext (he n _ _ ?_)⟩
  intro i hi
  have hki : k i ≤ b := hb ⟨i,hi,rfl⟩
  exact (hk i B C w (fun j hj => e j (hj.trans_le hki))).to_iff

private theorem bind_args (h : TransitiveZF M) {k : ℕ} {a : Env k → Args d}
    (ha : ∀ i, Number M fun v => a v i) (i : Fin (d+1)) :
    Number M fun v : Env (k+1) => (Fin.cons (num (v 0)) (a (drop v)) : Args (d+1)) i := by
  cases i using Fin.cases with
  | zero => exact (first M k).num h
  | succ i => exact (ha i).lift

namespace LocalNat

theorem arg (M : Set V) (i : Fin d) : LocalNat M (fun a _ _ _ => a i) :=
  ⟨fun ha _ _ _ => ha i,fun a => .const (a i)⟩

theorem const (h : TransitiveZF M) (n : ℕ) :
    LocalNat M (d := d) (fun _ _ _ _ => n) :=
  ⟨fun _ _ _ _ => Term.param (nat_mem_model h n),fun _ => .const n⟩

theorem map (hf : LocalNat M f) {t : ℕ → ℕ} (ht : Unary M t) :
    LocalNat M fun a X Y z => t (f a X Y z) :=
  ⟨fun ha hx hy hr => ht (hf.term ha hx hy hr),fun a => (hf.localAt a).map t⟩

theorem map₂ (hf : LocalNat M f) (hg : LocalNat M g) {t : ℕ → ℕ → ℕ} (ht : Binary M t) :
    LocalNat M fun a X Y z => t (f a X Y z) (g a X Y z) :=
  ⟨fun ha hx hy hr => ht (hf.term ha hx hy hr) (hg.term ha hx hy hr),
    fun a => (hf.localAt a).map₂ (hg.localAt a) t⟩

theorem cell (hf : LocalNat M f) (hg : LocalNat M g) (h : TransitiveZF M) :
    LocalNat M fun a X Y z => Bases.cell (f a X Y z) (g a X Y z) :=
  hf.map₂ hg (t := Bases.cell) (fun i j => numbered h i j)

theorem read (hf : LocalNat M f) (h : TransitiveZF M) :
    LocalNat M fun a X Y z => z (f a X Y z) :=
  ⟨fun ha hx hy hr => Recovery.decode_term h hr (hf.term ha hx hy hr),
    fun a => (hf.localAt a).read⟩

theorem track (hf : LocalNat M f) (h : TransitiveZF M) (t : ℕ) :
    LocalNat M fun a X Y z => z (Bases.cell t (f a X Y z)) :=
  ((const h t).cell hf h).read h

theorem left (hf : LocalNat M f) : LocalTest M fun a X Y z => f a X Y z ∈ X :=
  ⟨fun ha hx hy hr => FilterTest.digit (hf.term ha hx hy hr) hx,
    fun a => (hf.localAt a).left⟩

theorem right (hf : LocalNat M f) : LocalTest M fun a X Y z => f a X Y z ∈ Y :=
  ⟨fun ha hx hy hr => FilterTest.digit (hf.term ha hx hy hr) hy,
    fun a => (hf.localAt a).right⟩

theorem mem (hf : LocalNat M f) {A : Set ℕ} (ha : A ∈ reals M) :
    LocalTest M fun a X Y z => f a X Y z ∈ A :=
  ⟨fun hb hx hy hr => FilterTest.digit (hf.term hb hx hy hr) (Term.param ha),
    fun a => (hf.localAt a).map (· ∈ A)⟩

theorem test (hf : LocalNat M f) (hg : LocalNat M g) {R : ℕ → ℕ → Prop}
    (ht : Diagonal.BinaryTest M R) :
    LocalTest M fun a X Y z => R (f a X Y z) (g a X Y z) :=
  ⟨fun ha hx hy hr => ht (hf.term ha hx hy hr) (hg.term ha hx hy hr),
    fun a => (hf.localAt a).map₂ (hg.localAt a) R⟩

theorem eq (hf : LocalNat M f) (hg : LocalNat M g) :
    LocalTest M fun a X Y z => f a X Y z = g a X Y z :=
  hf.test hg (R := Eq) (fun i j => (i.eq j).congr fun _ _ => nat_inj.eq_iff)

theorem le (hf : LocalNat M f) (hg : LocalNat M g) :
    LocalTest M fun a X Y z => f a X Y z ≤ g a X Y z :=
  hf.test hg (R := (· ≤ ·)) (fun i j => Diagonal.le i j)

theorem lt (hf : LocalNat M f) (hg : LocalNat M g) :
    LocalTest M fun a X Y z => f a X Y z < g a X Y z :=
  hf.test hg (R := (· < ·)) (fun i j => (i.mem j).congr fun _ _ => nat_mem)

end LocalNat

namespace LocalTest

theorem congr (hp : LocalTest M P) (e : ∀ a X Y z, P a X Y z ↔ Q a X Y z) :
    LocalTest M Q := by
  rwa [← show P = Q from funext fun a => funext fun X => funext fun Y =>
    funext fun z => propext (e a X Y z)]

theorem neg (hp : LocalTest M P) : LocalTest M fun a X Y z => ¬ P a X Y z :=
  ⟨fun ha hx hy hr => (hp.decoded ha hx hy hr).neg,
    fun a => (hp.localAt a).map Not⟩

theorem and (hp : LocalTest M P) (hq : LocalTest M Q) :
    LocalTest M fun a X Y z => P a X Y z ∧ Q a X Y z :=
  ⟨fun ha hx hy hr => (hp.decoded ha hx hy hr).and (hq.decoded ha hx hy hr),
    fun a => (hp.localAt a).map₂ (hq.localAt a) And⟩

theorem or (hp : LocalTest M P) (hq : LocalTest M Q) :
    LocalTest M fun a X Y z => P a X Y z ∨ Q a X Y z :=
  ⟨fun ha hx hy hr => (hp.decoded ha hx hy hr).or (hq.decoded ha hx hy hr),
    fun a => (hp.localAt a).map₂ (hq.localAt a) Or⟩

theorem imp (hp : LocalTest M P) (hq : LocalTest M Q) :
    LocalTest M fun a X Y z => P a X Y z → Q a X Y z :=
  ⟨fun ha hx hy hr => (hp.decoded ha hx hy hr).imp (hq.decoded ha hx hy hr),
    fun a => (hp.localAt a).map₂ (hq.localAt a) (fun p q => p → q)⟩

theorem iff (hp : LocalTest M P) (hq : LocalTest M Q) :
    LocalTest M fun a X Y z => P a X Y z ↔ Q a X Y z :=
  ⟨fun ha hx hy hr => (hp.decoded ha hx hy hr).iff (hq.decoded ha hx hy hr),
    fun a => (hp.localAt a).map₂ (hq.localAt a) Iff⟩

theorem close (hp : LocalTest M P) : ClosedTest M P :=
  ⟨hp.decoded,fun a => (hp.localAt a).closed M⟩

theorem allBelow {R : Args (d+1) → Predicate} (hr : LocalTest M R)
    (hf : LocalNat M f) (h : TransitiveZF M) :
    LocalTest M fun a X Y z => ∀ n < f a X Y z, R (Fin.cons n a) X Y z := by
  constructor
  · intro k a x y r ha hx hy hd
    apply allNat h
    have lt := (((first M k).num h).mem (hf.term ha hx hy hd).lift).congr
      (Q := fun v => num (v 0) < f (a (drop v)) (x (drop v)) (y (drop v))
        (Recovery.decode (r (drop v)))) fun _ _ => nat_mem
    exact lt.imp (hr.decoded (a := fun v : Env (k+1) => Fin.cons (num (v 0)) (a (drop v)))
      (bind_args h ha) hx.weaken hy.weaken hd.weaken)
  · intro a
    exact (hf.localAt a).below (R := fun i => R (Fin.cons i a))
      (fun i => hr.localAt _) (fun n p => ∀ i < n, p i)
      fun _ _ _ e => forall_congr' fun i => imp_congr_right fun hi => e i hi

theorem exBelow {R : Args (d+1) → Predicate} (hr : LocalTest M R)
    (hf : LocalNat M f) (h : TransitiveZF M) :
    LocalTest M fun a X Y z => ∃ n < f a X Y z, R (Fin.cons n a) X Y z := by
  have hn := (hr.neg.allBelow hf h).neg
  push Not at hn
  exact hn

end LocalTest

namespace ClosedTest

theorem congr (hp : ClosedTest M P) (e : ∀ a X Y z, P a X Y z ↔ Q a X Y z) :
    ClosedTest M Q := by
  rwa [← show P = Q from funext fun a => funext fun X => funext fun Y =>
    funext fun z => propext (e a X Y z)]

theorem and (hp : ClosedTest M P) (hq : ClosedTest M Q) :
    ClosedTest M fun a X Y z => P a X Y z ∧ Q a X Y z := by
  refine ⟨fun ha hx hy hr => (hp.decoded ha hx hy hr).and (hq.decoded ha hx hy hr),?_⟩
  intro a X hx Y hy z hz ap
  constructor
  · apply hp.closed a X hx Y hy z hz
    intro k
    obtain ⟨B,hb,C,hc,w,hw,e,eq⟩ := ap k
    exact ⟨B,hb,C,hc,w,hw,e.1,eq⟩
  · apply hq.closed a X hx Y hy z hz
    intro k
    obtain ⟨B,hb,C,hc,w,hw,e,eq⟩ := ap k
    exact ⟨B,hb,C,hc,w,hw,e.2,eq⟩

/-- Quantification drops the first numerical parameter. -/
theorem all {R : Args (d+1) → Predicate} (ht : ClosedTest M R) (h : TransitiveZF M) :
    ClosedTest M fun a : Args d => fun X Y z => ∀ n, R (Fin.cons n a) X Y z := by
  refine ⟨?_,fun a => PrefixClosed.all (P := fun i => R (Fin.cons i a)) fun i =>
    ht.closed (Fin.cons i a)⟩
  intro k a x y r ha hx hy hr
  apply allNat h
  exact ht.decoded (a := fun v : Env (k+1) => Fin.cons (num (v 0)) (a (drop v)))
    (bind_args h ha) hx.weaken hy.weaken hr.weaken

/-- Specialize the parameters without needing a coded enumeration of them. -/
theorem spec (hp : ClosedTest M P) (h : TransitiveZF M) (a : Args d) :
    Internal M (P a) ∧ PrefixClosed M (P a) := by
  refine ⟨?_,hp.closed a⟩
  apply internal_of_decode h
  intro k x y r hx hy hr
  exact hp.decoded (a := fun _ => a) (fun i => Term.param (nat_mem_model h (a i))) hx hy hr

end ClosedTest

/-- A row indexed by i is tested at every m in Y past the cutoff read
from track t at i. The row test may itself inspect the witness. -/
theorem LocalTest.rows {R : Args (d+2) → Predicate}
    (hr : LocalTest M R) (h : TransitiveZF M) (t : ℕ) :
    ClosedTest M fun a : Args d => fun X Y z => ∀ i m : ℕ,
      m ∈ Y → z (Bases.cell t i) ≤ m → R (Fin.cons m (Fin.cons i a)) X Y z := by
  have i := LocalNat.arg M (1 : Fin (d+2))
  have m := LocalNat.arg M (0 : Fin (d+2))
  exact ((m.right.imp (((i.track h t).le m).imp hr)).close.all h).all h

end Idempotent_Ultrafilters.Universe.Rel.Analytic
