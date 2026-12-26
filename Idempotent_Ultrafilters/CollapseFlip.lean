module

public import Idempotent_Ultrafilters.CollapseFlipAction

/-! # A ground-definable interchange fixing a condition and all other rows -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName
open scoped Classical

variable {K X : V} {M : Set V} {k : ℕ}

namespace Flip

open Block

private theorem branch {P : Env k → Prop} {a b : Env k → V}
    (hp : Definable M P) (ha : Term M a) (hb : Term M b) :
    Term M (fun v => if P v then a v else b v) := by
  apply Term.of_graph
  · intro v hv
    split
    · exact ha.closed _ hv
    · exact hb.closed _ hv
  have p := hp.reindex Fin.succ
  have u := first M k
  apply ((p.imp (u.eq ha.weaken)).and (p.neg.imp (u.eq hb.weaken))).congr
  intro v _
  change ((P (Fin.tail v) → v 0 = a (Fin.tail v)) ∧
    (¬P (Fin.tail v) → v 0 = b (Fin.tail v))) ↔
    v 0 = if P (Fin.tail v) then a (Fin.tail v) else b (Fin.tail v)
  by_cases e : P (Fin.tail v) <;> simp [e]

theorem toggle_term (h : TransitiveZF M) (hx : X ∈ M) (b : ℕ)
    {r z : Env k → V} {i : Env k → ℕ}
    (hr : Term M r) (hi : Number M i) (hz : Term M z) :
    Term M (fun v => toggle X b (r v) (i v) (z v)) := by
  have h0 := Term.param (n := k) (nat_mem_model h 0)
  have h1 := Term.param (n := k) (nat_mem_model h 1)
  have test : Definable M (fun v => b ≤ i v) :=
    (hi.mem (Term.param (nat_mem_model h b))).neg.congr fun _ _ => by simp
  convert branch ((hr.eq (Term.param hx)).and test)
    (branch (hz.eq h0) h1 (branch (hz.eq h1) h0 hz)) hz using 1
  funext v
  unfold toggle
  split_ifs <;> rfl

def Output (M : Set V) (X : V) (b : ℕ) (x z : V) :=
  ∃ Y ∈ M, ∃ y ∈ M, ∃ i, entry Y i y ∈ x ∧ entry Y i (toggle X b Y i y) = z

theorem output_def (h : TransitiveZF M) (hx : X ∈ M) (b : ℕ)
    {x z : Env k → V} (ha : Term M x) (hz : Term M z) :
    Definable M fun v => Output M X b (x v) (z v) := by
  unfold Output
  apply Hierarchy.exValue
  apply Hierarchy.exValue
  apply exNat h
  have Y := (first M k).weaken.weaken
  have y := (first M (k+1)).weaken
  have i := (first M (k+2)).num h
  exact ((entry_term h Y i y).mem ha.weaken.weaken.weaken).and
    ((entry_term h Y i (toggle_term h hx b Y i y)).eq hz.weaken.weaken.weaken)

theorem output_iff (h : TransitiveZF M) (hk : K ∈ M)
    (h0 : nat 0 ∈ X) (h1 : nat 1 ∈ X) (b : ℕ) (p : Condition K) (z : V) :
    Output M X b p.val z ↔ z ∈ (perm K h0 h1 b p).val := by
  rw [show perm K h0 h1 b p = action h0 h1 b p from rfl,image]
  constructor
  · rintro ⟨Y,_,y,_,i,he,e⟩
    exact ⟨Y,i,y,he,e⟩
  · rintro ⟨Y,i,y,he,e⟩
    obtain ⟨Z,hZ,j,u,hu,eq⟩ := item p he
    obtain ⟨rfl,rfl,rfl⟩ := entry_inj.mp eq
    have hm := h.transitive hk hZ
    exact ⟨_,hm,_,h.transitive hm hu,_,he,e⟩

theorem perm_def (h : TransitiveZF M) (hk : K ∈ M)
    (hx : X ∈ K) (h0 : nat 0 ∈ X) (h1 : nat 1 ∈ X) (b : ℕ)
    {x y : Env k → V} (ha : Term M x) (hy : Term M y) :
    Definable M (fun v => ∃ p : Condition K, p.val = x v ∧ (perm K h0 h1 b p).val = y v) := by
  have hd : Definable M (fun v => ∀ z ∈ M, Output M X b (x v) z ↔ z ∈ y v) := by
    apply Hierarchy.allValue
    have z := first M k
    exact (output_def h (h.transitive hk hx) b ha.weaken z).iff (z.mem hy.weaken)
  apply ((condition_def h hk ha).and hd).congr
  intro v hv
  constructor
  · rintro ⟨⟨p,e⟩,hd⟩
    rw [← e] at hd
    exact ⟨p,e,h.extensionality ((perm K h0 h1 b p).mem h hk) (hy.closed v hv)
      fun z hz => (output_iff h hk h0 h1 b p z).symm.trans (hd z hz)⟩
  · rintro ⟨p,e,e'⟩
    rw [← e,← e']
    exact ⟨⟨p,rfl⟩,fun z _ => output_iff h hk h0 h1 b p z⟩

end Flip

theorem flip (h : TransitiveZF M) (hk : K ∈ M) {X : V}
    (hx : X ∈ K) (h0 : nat 0 ∈ X) (h1 : nat 1 ∈ X) (p : P K) :
    ∃ b : ℕ, ∃ f : P K ≃o P K, (site h hk).GroundMap f ∧ f p = p ∧
      (∀ q : P K, (∀ z ∈ (decode K q).val, ∀ i y, z = ZFSet.pair (ZFSet.pair X i) y → False) →
        f q = q) ∧ ∀ q : P K, ∀ i : ℕ, b ≤ i → ∀ u : Bool,
          ZFSet.pair (ZFSet.pair X (nat i)) (nat u.toNat) ∈ (decode K (f q)).val ↔
          ZFSet.pair (ZFSet.pair X (nat i)) (nat (!u).toNat) ∈ (decode K q).val := by
  let d := iso K
  obtain ⟨b,hb⟩ := Block.bound (d p)
  let e := Flip.perm K h0 h1 b
  let f := (d.trans e).trans d.symm
  have eq (a : P K) : d (f a) = e (d a) := d.apply_symm_apply _
  refine ⟨b,f,?_,?_,?_,?_⟩
  · intro k x y ha hy
    apply (Flip.perm_def h hk hx h0 h1 b ha hy).congr
    intro v _
    change _ ↔ ∃ a : P K, (d a).val = x v ∧ (d (f a)).val = y v
    simp only [eq]
    constructor
    · rintro ⟨a,ha,ha'⟩
      exact ⟨d.symm a,by rwa [d.apply_symm_apply],by rwa [d.apply_symm_apply]⟩
    · exact fun ⟨a,ha,ha'⟩ => ⟨_,ha,ha'⟩
  · apply d.injective
    rw [eq]
    exact Flip.fixed h0 h1 b (d p) (hb X)
  · intro q hq
    apply d.injective
    rw [eq]
    exact Flip.fixed h0 h1 b (d q) fun _ _ he => (hq _ he _ _ rfl).elim
  · intro q i hi u
    change Block.entry X i (nat u.toNat) ∈ (d (f q)).val ↔
      Block.entry X i (nat (!u).toNat) ∈ (d q).val
    rw [eq]
    exact (Flip.mem_action h0 h1 b _ _ _ _).trans (by rw [Flip.bit X hi u])

end Idempotent_Ultrafilters.Universe.Collapse
