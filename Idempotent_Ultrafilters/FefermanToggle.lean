module

public import Idempotent_Ultrafilters.FefermanHull
public import Idempotent_Ultrafilters.CollapseAvoid

/-! # Bit toggles preserve the pointed pair and the finite-stage model -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman.Toggle

open ForcingName Collapse
open scoped Classical

variable {M : Set V} {G : Set (P rows)} {K D : V} {h : TransitiveZF M}

noncomputable def swap (i : ℕ) (D k z : V) : V :=
  if leftPart k = alphabet i ∧ rightPart k ∈ D then
    if z = nat i then ZFSet.omega else if z = ZFSet.omega then nat i else z
  else z

noncomputable def move (i : ℕ) (D t : V) :=
  ZFSet.pair (leftPart t) (swap i D (leftPart t) (rightPart t))

theorem twice (i : ℕ) (D k : V) : Function.Involutive (swap i D k) := by
  intro z
  by_cases e : leftPart k = alphabet i ∧ rightPart k ∈ D
  · by_cases a : z = nat i
    · simp [swap,e,a,(omega_ne i).symm]
    by_cases b : z = ZFSet.omega
    · simp [swap,e,b,(omega_ne i).symm]
    simp [swap,e,a,b]
  simp [swap,e]

@[simp] theorem move_pair (i : ℕ) (D k z : V) :
    move i D (ZFSet.pair k z) = ZFSet.pair k (swap i D k z) := by simp [move]

theorem row_move (i : ℕ) (D : V) {z : V} (hz : Row K z) : Row K (move i D z) := by
  obtain ⟨X,hx,j,hj,y,hy,rfl⟩ := hz
  rw [move_pair]
  refine ⟨X,hx,j,hj,_,?_,rfl⟩
  simp only [swap,leftPart_pair,rightPart_pair]
  split
  next e =>
    rw [e.1]
    split_ifs
    · simp [alphabet]
    · simp [alphabet]
    · rwa [← e.1]
  exact hy

theorem move_twice (i : ℕ) (D : V) {z : V} (hz : Row K z) : move i D (move i D z) = z := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := hz
  rw [move_pair,move_pair,twice]

noncomputable def act (i : ℕ) (D : V) (p : Condition K) : Condition K where
  val := ZFSet.range (fun z : ↥p.val => move i D z.val)
  fin := by
    apply (p.fin.image (move i D)).subset
    intro z hz
    obtain ⟨u,e⟩ := ZFSet.mem_range.mp hz
    exact ⟨_,u.property,e⟩
  graph := by
    intro k y z hy hz
    obtain ⟨⟨a,ma⟩,ea⟩ := ZFSet.mem_range.mp hy
    obtain ⟨⟨b,mb⟩,eb⟩ := ZFSet.mem_range.mp hz
    obtain ⟨_,_,_,_,_,_,rfl⟩ := p.row a ma
    obtain ⟨_,_,_,_,_,_,rfl⟩ := p.row b mb
    simp only [move_pair] at ea eb
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp ea
    obtain ⟨e,rfl⟩ := ZFSet.pair_inj.mp eb
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    rw [p.graph ma mb]
  row := by
    intro z hz
    obtain ⟨u,rfl⟩ := ZFSet.mem_range.mp hz
    exact row_move _ _ (p.row _ u.property)

theorem image (i : ℕ) (D : V) (p : Condition K) (z : V) :
    z ∈ (act i D p).val ↔ ∃ t ∈ p.val, move i D t = z := by
  rw [act,ZFSet.mem_range]
  exact ⟨fun ⟨t,e⟩ => ⟨_,t.property,e⟩,fun ⟨t,ht,e⟩ => ⟨⟨t,ht⟩,e⟩⟩

theorem self (i : ℕ) (D : V) : Function.Involutive (act (K := K) i D) := by
  intro p
  apply Condition.inj
  apply ZFSet.ext
  intro z
  rw [image]
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨v,hv,rfl⟩ := (image _ _ _ _).mp hu
    rwa [move_twice _ _ (p.row _ hv)]
  · exact fun hz => ⟨_,(image _ _ _ _).mpr ⟨z,hz,rfl⟩,move_twice _ _ (p.row _ hz)⟩

theorem mono (i : ℕ) (D : V) : Monotone (act (K := K) i D) := by
  intro p q le z hz
  obtain ⟨t,ht,rfl⟩ := (image _ _ _ _).mp hz
  exact (image _ _ _ _).mpr ⟨_,le ht,rfl⟩

noncomputable def perm (i : ℕ) (D K : V) : Condition K ≃o Condition K where
  toFun := act i D
  invFun := act i D
  left_inv := self i D
  right_inv := self i D
  map_rel_iff' := by
    intro p q
    change act i D p ≤ act i D q ↔ p ≤ q
    refine ⟨fun e => ?_,fun e => mono i D e⟩
    have m := mono i D e
    rwa [self i D p,self i D q] at m

noncomputable def change (i : ℕ) (D K : V) : P K ≃o P K :=
  ((iso K).trans (perm i D K)).trans (iso K).symm

theorem read (i : ℕ) (D : V) (p : P K) :
    Collapse.decode K (change i D K p) = act i D (Collapse.decode K p) :=
  (iso K).apply_symm_apply _

theorem code (i : ℕ) (D : V) {p : P K} {L : V} {q : P L}
    (eq : (Collapse.decode K p).val = (Collapse.decode L q).val) :
    (Collapse.decode K (change i D K p)).val =
      (Collapse.decode L (change i D L q)).val := by
  rw [read,read]
  apply ZFSet.ext
  intro z
  rw [image,image,eq]

theorem restrict (i : ℕ) (D : V) (a : V) (G : Set (P K)) :
    trace a (change i D K '' G) = change i D a '' trace a G := by
  ext p
  constructor
  · rintro ⟨_,⟨q,hq,rfl⟩,eq⟩
    refine ⟨_,⟨q,hq,?_⟩,(change i D a).apply_symm_apply p⟩
    have e := code i D eq
    rw [read,read,read,self] at e
    change (Collapse.decode a (change i D a p)).val = _
    rwa [read]
  · rintro ⟨r,⟨q,hq,eq⟩,rfl⟩
    exact ⟨_,Set.mem_image_of_mem _ hq,code i D eq⟩

private theorem branch {k : ℕ} {P : Env k → Prop} {a b : Env k → V}
    (hp : Definable M P) (ha : Term M a) (hb : Term M b) :
    Term M (fun v => if P v then a v else b v) := by
  apply Term.of_graph
  · intro v hv
    split
    · exact ha.closed _ hv
    · exact hb.closed _ hv
  have t := hp.reindex Fin.succ
  apply ((t.imp ((first M k).eq ha.weaken)).and (t.neg.imp ((first M k).eq hb.weaken))).congr
  intro v _
  change ((P (Fin.tail v) → v 0 = a (Fin.tail v)) ∧
    (¬P (Fin.tail v) → v 0 = b (Fin.tail v))) ↔
    v 0 = if P (Fin.tail v) then a (Fin.tail v) else b (Fin.tail v)
  by_cases e : P (Fin.tail v) <;> simp [e]

theorem move_term (h : TransitiveZF M) (i : ℕ) (md : D ∈ M)
    {k : ℕ} {z : Env k → V} (hz : Term M z) :
    Term M fun v => move i D (z v) := by
  have a := hz.leftPart h
  have b := hz.rightPart h
  have x := Term.param (n := k) (nat_mem_model h i)
  have y := Term.param (n := k) h.infinity
  have mx : alphabet i ∈ M := h.pairing _ (nat_mem_model h i) _ h.infinity
  apply a.pair _ h
  convert branch (((a.leftPart h).eq (Term.param mx)).and ((a.rightPart h).mem (Term.param md)))
      (branch (b.eq x) y (branch (b.eq y) x b)) b using 1
  funext v
  unfold swap
  split_ifs <;> rfl

theorem ground (h : TransitiveZF M) (mK : K ∈ M) (i : ℕ) (md : D ∈ M) :
    (site h mK).GroundMap (change i D K) := by
  intro k x y hx hy
  have d : Definable M fun v => ∀ z ∈ M, z ∈ y v ↔ ∃ t ∈ x v, move i D t = z := by
    apply Hierarchy.allValue
    apply ((first M k).mem hy.weaken).iff
    apply Tower.bex h hx.weaken
    exact (move_term h i md (first M (k+1))).eq (first M k).weaken
  apply ((hx.mem (Term.param (site h mK).inside)).and d).congr
  intro v hv
  let S := site h mK
  have eq (p : P K) (z : V) :
      z ∈ S.code (change i D K p) ↔ ∃ t ∈ S.code p, move i D t = z := by
    change z ∈ (Collapse.decode K _).val ↔ _
    rw [read,image]
    rfl
  constructor
  · rintro ⟨m,e⟩
    obtain ⟨p,ep⟩ := (S.elements _).mp m
    rw [← ep] at e
    exact ⟨p,ep,h.extensionality (S.internal h _) (hy.closed v hv) fun z mz =>
      (eq p z).trans (e z mz).symm⟩
  · rintro ⟨p,ep,eq'⟩
    rw [← ep,← eq']
    exact ⟨S.point _,fun z _ => eq p z⟩

theorem view (hg : (cohen h).GroundGeneric G) (i : ℕ) (md : D ∈ M) :
    View h G (change i D rows '' G) := by
  let S := cohen h
  have gm : S.GroundMap (change i D rows) := ground h (rows_mem h) i md
  refine ⟨S.transport_generic h gm hg,S.transport_ext h gm hg,?_⟩
  apply ZFSet.ext
  intro x
  rw [mem_seed,mem_seed]
  apply and_congr_right
  intro _
  apply exists_congr
  intro a
  apply exists_congr
  intro fa
  apply exists_congr
  intro sa
  have mg := stage_generic h hg fa sa
  let T := site h (stage_mem h fa sa)
  rw [stage,stage,restrict,T.transport_ext h (ground h (stage_mem h fa sa) i md) mg]

end Idempotent_Ultrafilters.Universe.Feferman.Toggle
