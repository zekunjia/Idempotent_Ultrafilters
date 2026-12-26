module

public import Idempotent_Ultrafilters.UniversePlain

/-! # Parameter-free relations evaluated on a restricted real sort -/

@[expose] public section

namespace Idempotent_Ultrafilters.Mixed

variable {n r m s : ℕ} {S : Family}

def PlainOrderOn (S : Family) (R : Bases.OrderRel) : Prop :=
  ∃ φ : Formula 0 2, φ.Plain ∧ ∀ X ∈ S, ∀ Y ∈ S,
    R X Y ↔ φ.evalOn S ∅ (Fin.elim0,push X (push Y Fin.elim0))

def PlainRelationOn (S : Family) (P : Tuple n r → Prop) : Prop :=
  ∃ φ : Formula n r, φ.Plain ∧ ∀ v, (∀ i, v.2 i ∈ S) → (P v ↔ φ.evalOn S ∅ v)

/-- Renaming commutes with restriction to the real sort, including
formulas that use the additional family predicate. -/
theorem Formula.renameOn (φ : Formula n r) (σ : Fin n → Fin m) (τ : Fin r → Fin s) :
    ∃ ψ : Formula m s, (φ.Plain → ψ.Plain) ∧ ∀ S w (v : Tuple m s),
      φ.evalOn S w (v.1 ∘ σ,v.2 ∘ τ) ↔ ψ.evalOn S w v := by
  induction φ generalizing m s with
  | atom a => exact ⟨.atom (a.liftBy σ τ),fun _ => trivial,fun _ _ v => (a.lift_eval σ τ v).symm⟩
  | query i => exact ⟨.query (τ i),id,fun _ _ _ => Iff.rfl⟩
  | neg _ ih =>
    obtain ⟨ψ,p,e⟩ := ih σ τ
    exact ⟨.neg ψ,p,fun S w v => not_congr (e S w v)⟩
  | conj _ _ ih jh =>
    obtain ⟨ψ,p,e⟩ := ih σ τ
    obtain ⟨χ,q,f⟩ := jh σ τ
    exact ⟨.conj ψ χ,fun t => ⟨p t.1,q t.2⟩,fun S w v => and_congr (e S w v) (f S w v)⟩
  | exNat _ ih =>
    obtain ⟨ψ,p,e⟩ := ih (shift σ) τ
    refine ⟨.exNat ψ,p,fun S w v => exists_congr fun i => ?_⟩
    simpa only [push_shift] using e S w (push i v.1,v.2)
  | exSet _ ih =>
    obtain ⟨ψ,p,e⟩ := ih σ (shift τ)
    refine ⟨.exSet ψ,p,fun S w v => exists_congr fun X => and_congr_right fun _ => ?_⟩
    simpa only [push_shift] using e S w (v.1,push X v.2)

theorem PlainOrderOn.apply {R : Bases.OrderRel} (hr : PlainOrderOn S R) (i j : Fin r) :
    PlainRelationOn S (fun v : Tuple n r => R (v.2 i) (v.2 j)) := by
  obtain ⟨φ,p,e⟩ := hr
  let τ := push i (push j Fin.elim0)
  obtain ⟨ψ,q,f⟩ := φ.renameOn (Fin.elim0 : Fin 0 → Fin n) τ
  refine ⟨ψ,q p,fun v hv => (e _ (hv i) _ (hv j)).trans ?_⟩
  have v₀ : v.1 ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 := funext fun k => Fin.elim0 k
  have v₂ : v.2 ∘ τ = push (v.2 i) (push (v.2 j) Fin.elim0) := by
    funext k
    cases k using Fin.cases with
    | zero => rfl
    | succ k =>
      cases k using Fin.cases with
      | zero => rfl
      | succ k => exact Fin.elim0 k
  rw [← v₀,← v₂]
  exact f S ∅ v

namespace PlainRelationOn

variable {P Q : Tuple n r → Prop}

theorem congr (p : PlainRelationOn S P) (h : ∀ v, (∀ i, v.2 i ∈ S) → (Q v ↔ P v)) :
    PlainRelationOn S Q := by
  obtain ⟨φ,a,e⟩ := p
  exact ⟨φ,a,fun v hv => (h v hv).trans (e v hv)⟩

theorem neg (p : PlainRelationOn S P) : PlainRelationOn S (fun v => ¬ P v) := by
  obtain ⟨φ,a,e⟩ := p
  exact ⟨.neg φ,a,fun v hv => not_congr (e v hv)⟩

theorem conj (p : PlainRelationOn S P) (q : PlainRelationOn S Q) :
    PlainRelationOn S (fun v => P v ∧ Q v) := by
  obtain ⟨φ,a,e⟩ := p
  obtain ⟨ψ,b,f⟩ := q
  exact ⟨.conj φ ψ,⟨a,b⟩,fun v hv => and_congr (e v hv) (f v hv)⟩

theorem disj (p : PlainRelationOn S P) (q : PlainRelationOn S Q) :
    PlainRelationOn S (fun v => P v ∨ Q v) :=
  (p.neg.conj q.neg).neg.congr fun _ _ => by tauto

theorem imp (p : PlainRelationOn S P) (q : PlainRelationOn S Q) :
    PlainRelationOn S (fun v => P v → Q v) :=
  (p.neg.disj q).congr fun _ _ => imp_iff_not_or

theorem iff (p : PlainRelationOn S P) (q : PlainRelationOn S Q) :
    PlainRelationOn S (fun v => P v ↔ Q v) :=
  ((p.imp q).conj (q.imp p)).congr fun _ _ => iff_iff_implies_and_implies

theorem exNat {R : Tuple n r → ℕ → Prop}
    (p : PlainRelationOn S fun v : Tuple (n+1) r => R (restNat v) (v.1 0)) :
    PlainRelationOn S fun v => ∃ i, R v i := by
  obtain ⟨φ,a,e⟩ := p
  exact ⟨.exNat φ,a,fun v hv => exists_congr fun i => e (push i v.1,v.2) hv⟩

theorem allNat {R : Tuple n r → ℕ → Prop}
    (p : PlainRelationOn S fun v : Tuple (n+1) r => R (restNat v) (v.1 0)) :
    PlainRelationOn S fun v => ∀ i, R v i :=
  (exNat (R := fun v i => ¬ R v i) p.neg).neg.congr fun _ _ => by simp

theorem exSet {R : Tuple n r → Set ℕ → Prop}
    (p : PlainRelationOn S fun v : Tuple n (r+1) => R (restSet v) (v.2 0)) :
    PlainRelationOn S fun v => ∃ X ∈ S, R v X := by
  obtain ⟨φ,a,e⟩ := p
  exact ⟨.exSet φ,a,fun v hv => exists_congr fun X => and_congr_right fun hx =>
    e (v.1,push X v.2) (push_mem hx hv)⟩

theorem allSet {R : Tuple n r → Set ℕ → Prop}
    (p : PlainRelationOn S fun v : Tuple n (r+1) => R (restSet v) (v.2 0)) :
    PlainRelationOn S fun v => ∀ X ∈ S, R v X :=
  (exSet (R := fun v X => ¬ R v X) p.neg).neg.congr fun _ _ => by simp

theorem same (i j : Fin r) : PlainRelationOn S fun v : Tuple n r => v.2 i = v.2 j :=
  ⟨.atom (.same i j),trivial,fun _ _ => Iff.rfl⟩

theorem lt {a b : Tuple n r → ℕ} (ha : Numeric a) (hb : Numeric b) :
    PlainRelationOn S fun v => a v < b v := by
  obtain ⟨t,e⟩ := ha
  obtain ⟨u,f⟩ := hb
  exact ⟨.atom (.lt t u),trivial,fun v _ => by dsimp only; rw [e,f]; rfl⟩

theorem mem {a : Tuple n r → ℕ} (ha : Numeric a) (i : Fin r) :
    PlainRelationOn S fun v => a v ∈ v.2 i := by
  obtain ⟨t,e⟩ := ha
  exact ⟨.atom (.mem t i),trivial,fun v _ => by dsimp only; rw [e]; rfl⟩

end PlainRelationOn

end Idempotent_Ultrafilters.Mixed
