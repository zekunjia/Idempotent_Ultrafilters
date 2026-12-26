module

public import Idempotent_Ultrafilters.InternalStrings

/-!
# Internal Baire codes

A code has disjoint signs and countably many dense requirements. At a
countable union, the negative sign means that no extension admits any
positive child. Each child's decision set is an extra requirement.
-/

@[expose] public section

open Set

namespace Idempotent_Ultrafilters.Higher.Internal

abbrev Test := Set ℕ → Prop

structure Scheme where
  pos : Region
  neg : Region
  req : ℕ → Region

def Scheme.decide (K : Scheme) : Region := fun p => K.pos p ∨ K.neg p

structure Valid (K : Scheme) (P : Test) : Prop where
  pos_up : Up K.pos
  neg_up : Up K.neg
  disjoint : ∀ p, K.pos p → ¬ K.neg p
  dense : Dense K.decide
  req_up : ∀ n, Up (K.req n)
  req_dense : ∀ n, Dense (K.req n)
  correct : ∀ X, (∀ n, Hits X (K.req n)) →
    (Hits X K.pos → P X) ∧ (Hits X K.neg → ¬ P X)

namespace Scheme

def swap (K : Scheme) : Scheme := ⟨K.neg, K.pos, K.req⟩

def atom (p : Prop) : Scheme := ⟨fun _ => p, fun _ => ¬ p, fun _ _ => True⟩

def bit (n : ℕ) : Scheme :=
  ⟨fun p => n < p.length ∧ p.getI n = true,
   fun p => n < p.length ∧ ¬ p.getI n = true, fun _ _ => True⟩

def side (K : Scheme) : ℕ → Region
  | 0 => K.decide
  | i+1 => K.req i

def union (F : ℕ → Scheme) : Scheme where
  pos := fun p => ∃ i, (F i).pos p
  neg := fun p => ∀ q, Ext p q → ∀ i, ¬ (F i).pos q
  req := fun n => (F n.unpair.1).side n.unpair.2

end Scheme

namespace Valid

variable {K : Scheme} {P : Test}

theorem decide_up (h : Valid K P) : Up K.decide := by
  intro p q hp
  exact Or.imp (h.pos_up hp) (h.neg_up hp)

theorem swap (h : Valid K P) : Valid K.swap (fun X => ¬ P X) := by
  refine ⟨h.neg_up, h.pos_up, fun p hn hp => h.disjoint p hp hn, ?_,
    h.req_up, h.req_dense, ?_⟩
  · intro p
    obtain ⟨q, he, hq⟩ := h.dense p
    exact ⟨q, he, Or.symm hq⟩
  · intro X hx
    exact ⟨(h.correct X hx).2, fun z => not_not.mpr ((h.correct X hx).1 z)⟩

theorem atom (p : Prop) : Valid (.atom p) (fun _ => p) := by
  refine ⟨fun _ _ _ h => h, fun _ _ _ h => h, fun _ hp hn => hn hp,
    fun s => ⟨s, Ext.refl _, Classical.em p⟩, fun _ _ _ _ _ => trivial,
    fun _ s => ⟨s, Ext.refl _, trivial⟩, ?_⟩
  exact fun _ _ => ⟨fun ⟨_, _, h⟩ => h, fun ⟨_, _, h⟩ => h⟩

theorem bit (n : ℕ) : Valid (.bit n) (fun X => n ∈ X) := by
  refine ⟨?_, ?_, fun _ hp hn => hn.2 hp.2, ?_, fun _ _ _ _ _ => trivial,
    fun _ s => ⟨s, Ext.refl _, trivial⟩, ?_⟩
  · intro p q hp h
    exact ⟨lt_of_lt_of_le h.1 hp.1, (hp.2 n h.1).symm.trans h.2⟩
  · intro p q hp h
    exact ⟨lt_of_lt_of_le h.1 hp.1, fun e => h.2 ((hp.2 n h.1).trans e)⟩
  · intro p
    obtain ⟨q, he, hn⟩ := extend p n
    by_cases h : q.getI n = true
    · exact ⟨q, he, .inl ⟨hn, h⟩⟩
    · exact ⟨q, he, .inr ⟨hn, h⟩⟩
  · intro X _
    constructor
    · rintro ⟨p, h, hn, hg⟩
      exact (h n hn).mp hg
    · rintro ⟨p, h, hn, hg⟩ hx
      exact hg ((h n hn).mpr hx)

theorem union {F : ℕ → Scheme} {p : ℕ → Test} (h : ∀ i, Valid (F i) (p i)) :
    Valid (.union F) (fun X => ∃ i, p i X) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro a b hab ⟨i, hi⟩
    exact ⟨i, (h i).pos_up hab hi⟩
  · intro a b hab ha t ht
    exact ha t (hab.trans ht)
  · rintro a ⟨i, hi⟩ hn
    exact hn a (Ext.refl _) i hi
  · intro a
    by_cases e : ∃ b, Ext a b ∧ ∃ i, (F i).pos b
    · obtain ⟨b, he, hb⟩ := e
      exact ⟨b, he, .inl hb⟩
    · exact ⟨a, Ext.refl _, .inr (fun b he i hi => e ⟨b, he, i, hi⟩)⟩
  · intro n
    change Up ((F n.unpair.1).side n.unpair.2)
    cases n.unpair.2 with
    | zero => exact (h _).decide_up
    | succ i => exact (h _).req_up i
  · intro n
    change Dense ((F n.unpair.1).side n.unpair.2)
    cases n.unpair.2 with
    | zero => exact (h _).dense
    | succ i => exact (h _).req_dense i
  · intro X hX
    have meet (i j : ℕ) : Hits X ((F i).side j) := by
      simpa only [Scheme.union, Nat.unpair_pair] using hX (Nat.pair i j)
    have hc (i : ℕ) := (h i).correct X (fun j => meet i (j+1))
    constructor
    · rintro ⟨a, ha, i, hi⟩
      exact ⟨i, (hc i).1 ⟨a, ha, hi⟩⟩
    · rintro ⟨a, ha, hn⟩ ⟨i, hi⟩
      obtain ⟨b, hb, he⟩ := meet i 0
      rcases he with hp|hm
      · rcases le_total a.length b.length with l|l
        · exact hn b (ha.compare hb l) i hp
        · exact hn a (Ext.refl _) i ((h i).pos_up (hb.compare ha l) hp)
      · exact (hc i).2 ⟨b, hb, hm⟩ hi

end Valid

variable {D : Domain}

def Uniform {α : Type} [Primcodable α] (D : Domain) (P : α → Test) : Prop :=
  ∃ K : α → Scheme,
    Coded D (fun z : α × Word => (K z.1).pos z.2) ∧
    Coded D (fun z : α × Word => (K z.1).neg z.2) ∧
    Coded D (fun z : (α × ℕ) × Word => (K z.1.1).req z.1.2 z.2) ∧
    ∀ a, Valid (K a) (P a)

def IsSet (x : D.Real) : Prop := ∀ i, x.val i ≤ 1

def support (x : D.Real) : Set ℕ := {i | x.val i = 0}

theorem realize {X : Set ℕ} (h : Coded D (· ∈ X)) :
    ∃ x : D.Real, IsSet x ∧ support x = X := by
  obtain ⟨x, hx⟩ := h
  refine ⟨D.sign x, fun _ => min_le_right _ _, ?_⟩
  ext i
  change min (x.val i) 1 = 0 ↔ _
  rw [Nat.min_eq_zero_iff]
  simpa using hx i

theorem opposite {U : D.Functional} (hf : D.FreeUF U) (x y : D.Real) (k : ℕ)
    (h : ∀ i ≥ k, (x.val i = 0 ↔ ¬ y.val i = 0)) : U x = 0 ↔ ¬ U y = 0 := by
  constructor
  · intro hx hy
    obtain ⟨i, hi, hz⟩ := hf.unbounded _ (hf.inter _ _ hx hy) k
    change max (x.val i) (y.val i) = 0 at hz
    exact (h i hi.le).mp (by omega) (by omega)
  · intro hy
    rcases hf.either x with hx|hx
    · exact hx
    have hb := (hf.either y).resolve_left hy
    obtain ⟨i, hi, hz⟩ := hf.unbounded _ (hf.inter _ _ hx hb) k
    change max (1 - x.val i) (1 - y.val i) = 0 at hz
    have := (h i hi.le).mpr (by omega)
    omega

/-- A tail flip keeps the starting sign while reversing the decision of
the free functional. Both witnesses are built inside the same domain. -/
theorem disagreement {α : Type} [Primcodable α] (H : Comprehension D)
    {U : D.Functional} (hf : D.FreeUF U) {P : α → Test} (hp : Uniform D P) (a : α) :
    ∃ x : D.Real, IsSet x ∧ ¬ (U x = 0 ↔ P a (support x)) := by
  obtain ⟨K, _, _, hreq, hv⟩ := hp
  obtain ⟨s, _, hs⟩ := (hv a).dense []
  let E := (K a).req
  let k := s.length
  let F := fun i p => E i p ∧ E i (flip k p)
  have hc : Coded D (fun z : ℕ × Word => E z.1 z.2) :=
    H.map hreq (((Primrec.const a).pair Primrec.fst).pair Primrec.snd)
  have cF : Coded D (fun z : ℕ × Word => F z.1 z.2) :=
    hc.conj (H.map hc (Primrec.fst.pair ((flip_primrec k).comp Primrec.snd)))
  have hd (i : ℕ) : Dense (F i) := joint_dense ((hv a).req_up i) ((hv a).req_dense i) k
  obtain ⟨X, cX, hx, hg⟩ := meet H s F cF hd
  let Y := {i : ℕ | (i < k ∧ i ∈ X) ∨ (k ≤ i ∧ i ∉ X)}
  have cY : Coded D (· ∈ Y) :=
    ((H.lt Primrec.id (Primrec.const k)).conj cX).disj
      ((H.le (Primrec.const k) Primrec.id).conj cX.neg)
  have hy : Along s Y := by
    intro i hi
    simpa [Y, show i < k from hi, not_le_of_gt (show i < k from hi)] using hx i hi
  have hX (i : ℕ) : Hits X (E i) := by
    obtain ⟨p, h, e, _⟩ := hg i
    exact ⟨p, h, e⟩
  have hY (i : ℕ) : Hits Y (E i) := by
    obtain ⟨p, h, _, e⟩ := hg i
    refine ⟨flip k p, ?_, e⟩
    intro j hj
    rw [flip_length] at hj
    rw [flip_bit _ _ hj]
    by_cases l : j < k
    · simp [Y, l, not_le_of_gt l, h j hj]
    · simp [Y, l, le_of_not_gt l, ← h j hj]
  obtain ⟨x, sx, ex⟩ := realize cX
  obtain ⟨y, sy, ey⟩ := realize cY
  have ho : U x = 0 ↔ ¬ U y = 0 := by
    apply opposite hf x y k
    intro i hi
    change i ∈ support x ↔ i ∉ support y
    rw [ex, ey]
    simp [Y, hi, not_lt_of_ge hi]
  by_contra! h
  have aX := h x sx
  have aY := h y sy
  rw [ex] at aX
  rw [ey] at aY
  rcases hs with ep|en
  · exact ho.mp (aX.mpr (((hv a).correct X hX).1 ⟨s, hx, ep⟩))
      (aY.mpr (((hv a).correct Y hY).1 ⟨s, hy, ep⟩))
  · have nx := ((hv a).correct X hX).2 ⟨s, hx, en⟩
    have ny := ((hv a).correct Y hY).2 ⟨s, hy, en⟩
    exact nx (aX.mp (ho.mpr (fun u => ny (aY.mp u))))

end Idempotent_Ultrafilters.Higher.Internal
