module

public import Idempotent_Ultrafilters.CollapsePermAction
public import Idempotent_Ultrafilters.CollapseSite
public import Idempotent_Ultrafilters.RawSymmetry

/-!
# Definable weak homogeneity of the collapse

The graph of the order automorphism can be tested in the transitive
ground. No code for an external enumeration of the rows is required.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName Levy

variable {K : V} {M : Set V} {k : ℕ}

namespace Block

theorem swap_def (h : TransitiveZF M) (B : ℕ) {i j : Env k → ℕ}
    (hi : Number M i) (hj : Number M j) :
    Definable M fun v => j v = swapBlocks B (i v) := by
  have hb : Number M (fun _ : Env k => B) := Term.param (nat_mem_model h B)
  have lt {a b : Env k → ℕ} (ha : Number M a) (hb' : Number M b) :
      Definable M (fun v => a v < b v) := (ha.mem hb').congr fun _ _ => nat_mem
  have eq {a b : Env k → ℕ} (ha : Number M a) (hb' : Number M b) :
      Definable M (fun v => a v = b v) := (ha.eq hb').congr fun _ _ => nat_inj.eq_iff
  apply (((lt hi hb).and (eq hj (plus h hi hb))).or
    (((lt hj hb).and (eq hi (plus h hj hb))).or
      ((lt hi (plus h hb hb)).neg.and (eq hj hi)))).congr
  intro v _
  dsimp only [swapBlocks]
  split_ifs <;> omega

theorem entry_term (h : TransitiveZF M) {a b : Env k → V} {i : Env k → ℕ}
    (ha : Term M a) (hi : Number M i) (hb : Term M b) :
    Term M fun v => entry (a v) (i v) (b v) :=
  (ha.pair hi h).pair hb h

def Output (M : Set V) (B : ℕ) (x z : V) :=
  ∃ X ∈ M, ∃ y ∈ M, ∃ i j, j = swapBlocks B i ∧ entry X i y ∈ x ∧ entry X j y = z

theorem output_def (h : TransitiveZF M) (B : ℕ) {x z : Env k → V}
    (hx : Term M x) (hz : Term M z) :
    Definable M fun v => Output M B (x v) (z v) := by
  unfold Output
  apply Hierarchy.exValue
  apply Hierarchy.exValue
  apply exNat h
  apply exNat h
  have X := (first M k).weaken.weaken.weaken
  have y := (first M (k+1)).weaken.weaken
  have i := ((first M (k+2)).num h).lift
  have j := (first M (k+3)).num h
  exact (swap_def h B i j).and
    (((entry_term h X i y).mem hx.weaken.weaken.weaken.weaken).and
      ((entry_term h X j y).eq hz.weaken.weaken.weaken.weaken))

theorem output_iff (h : TransitiveZF M) (hk : K ∈ M) (B : ℕ) (p : Condition K) (z : V) :
    Output M B p.val z ↔ z ∈ (perm K B p).val := by
  rw [show perm K B p = rename B p from rfl,mem_rename]
  constructor
  · rintro ⟨X,_,y,_,i,j,rfl,he,e⟩
    exact ⟨X,i,y,he,e⟩
  · rintro ⟨X,i,y,he,e⟩
    obtain ⟨Y,hY,j,u,hu,eq⟩ := item p he
    obtain ⟨rfl,rfl,rfl⟩ := entry_inj.mp eq
    have hm := h.transitive hk hY
    exact ⟨_,hm,_,h.transitive hm hu,_,_,rfl,he,e⟩

theorem perm_def (h : TransitiveZF M) (hk : K ∈ M) (B : ℕ)
    {x y : Env k → V} (hx : Term M x) (hy : Term M y) :
    Definable M (fun v => ∃ a : Condition K, a.val = x v ∧ (perm K B a).val = y v) := by
  have hd : Definable M (fun v => ∀ z ∈ M, Output M B (x v) z ↔ z ∈ y v) := by
    apply Hierarchy.allValue
    have z := first M k
    exact (output_def h B hx.weaken z).iff (z.mem hy.weaken)
  apply ((condition_def h hk hx).and hd).congr
  intro v hv
  constructor
  · rintro ⟨⟨p,e⟩,hd⟩
    rw [← e] at hd
    exact ⟨p,e,h.extensionality ((perm K B p).mem h hk) (hy.closed v hv)
      fun z hz => (output_iff h hk B p z).symm.trans (hd z hz)⟩
  · rintro ⟨p,e,e'⟩
    rw [← e,← e']
    exact ⟨⟨p,rfl⟩,fun z _ => output_iff h hk B p z⟩

end Block

theorem weak_homogeneous (h : TransitiveZF M) (hk : K ∈ M) (p q : Condition K) :
    ∃ e : Condition K ≃o Condition K, (∃ r, r ≤ e p ∧ r ≤ q) ∧
      ∀ {k : ℕ} {x y : Env k → V}, Term M x → Term M y →
        Definable M (fun v => ∃ a : Condition K, a.val = x v ∧ (e a).val = y v) := by
  obtain ⟨B,he⟩ := Block.compatible p q
  exact ⟨_,he,fun hx hy => Block.perm_def h hk B hx hy⟩

theorem site_homogeneous (h : TransitiveZF M) (hk : K ∈ M) :
    (site h hk).WeakHomogeneous := by
  intro p q
  let d := iso K
  obtain ⟨e,⟨r,hr,hq⟩,he⟩ := weak_homogeneous h hk (d p) (d q)
  let f := (d.trans e).trans d.symm
  have eq (a : P K) : d (f a) = e (d a) := d.apply_symm_apply _
  refine ⟨f,⟨d.symm r,?_,?_⟩,?_⟩
  · rw [← d.le_iff_le,d.apply_symm_apply,eq]
    exact hr
  · rw [← d.le_iff_le,d.apply_symm_apply]
    exact hq
  · intro k x y hx hy
    apply (he hx hy).congr
    intro v _
    change _ ↔ ∃ a : P K, (d a).val = x v ∧ (d (f a)).val = y v
    simp only [eq]
    constructor
    · rintro ⟨a,ha,ha'⟩
      exact ⟨d.symm a,by rwa [d.apply_symm_apply],by rwa [d.apply_symm_apply]⟩
    · exact fun ⟨a,ha,ha'⟩ => ⟨_,ha,ha'⟩

end Idempotent_Ultrafilters.Universe.Collapse
