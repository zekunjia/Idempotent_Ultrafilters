module

public import Idempotent_Ultrafilters.PlainRelative
public import Idempotent_Ultrafilters.UniverseLogic

/-! # Real parameters and a distinguished predicate in the two-sorted language -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.MixedDomain

open Mixed Set

variable {n r k : ℕ} {S W : Family}

def Rel (S W : Family) (P : Tuple n r → Prop) :=
  ∃ (k : ℕ) (a : Fin k → Set ℕ), (∀ i, a i ∈ S) ∧ ∃ φ : Mixed.Formula n (r+k),
    ∀ v, (∀ i, v.2 i ∈ S) → (P v ↔ φ.evalOn S W (v.1, Fin.append v.2 a))

namespace Rel

variable {P Q : Tuple n r → Prop}

theorem congr (h : Rel S W P) (e : ∀ v, (∀ i, v.2 i ∈ S) → (P v ↔ Q v)) :
    Rel S W Q := by
  obtain ⟨k,a,m,φ,p⟩ := h
  exact ⟨k,a,m,φ,fun v hv => (e v hv).symm.trans (p v hv)⟩

theorem basic (φ : Mixed.Formula n r) :
    Rel S W fun v => φ.evalOn S W v := by
  refine ⟨0,Fin.elim0,fun i => Fin.elim0 i,φ,fun v _ => ?_⟩
  have e : Fin.append v.2 (Fin.elim0 : Fin 0 → Set ℕ) = v.2 :=
    funext (Fin.append_left _ _)
  rw [e]
  rfl

theorem neg (h : Rel S W P) : Rel S W fun v => ¬ P v := by
  obtain ⟨k,a,m,φ,p⟩ := h
  exact ⟨k,a,m,φ.neg,fun v hv => not_congr (p v hv)⟩

private theorem extend {l : ℕ} (φ : Mixed.Formula n (r+k)) (u : Fin k → Fin l) :
    ∃ ψ : Mixed.Formula n (r+l), ∀ (v : Tuple n r) (a : Fin l → Set ℕ),
      φ.evalOn S W (v.1,Fin.append v.2 (a ∘ u)) ↔ ψ.evalOn S W (v.1,Fin.append v.2 a) := by
  obtain ⟨ψ,_,e⟩ := φ.renameOn id (joinIndex (id : Fin r → Fin r) u)
  refine ⟨ψ,fun v a => ?_⟩
  have g : Fin.append v.2 a ∘ joinIndex id u = Fin.append v.2 (a ∘ u) := by
    funext i
    cases i using Fin.addCases <;> simp [joinIndex]
  exact g ▸ e S W (v.1,Fin.append v.2 a)

theorem and (h : Rel S W P) (d : Rel S W Q) : Rel S W fun v => P v ∧ Q v := by
  obtain ⟨k,a,ma,φ,p⟩ := h
  obtain ⟨l,b,mb,ψ,q⟩ := d
  obtain ⟨φ',e⟩ := extend (S := S) (W := W) (r := r) φ (Fin.castAdd l)
  obtain ⟨ψ',f⟩ := extend (S := S) (W := W) (r := r) ψ (Fin.natAdd k)
  refine ⟨k+l,Fin.append a b,?_,.conj φ' ψ',fun v hv => ?_⟩
  · intro i
    cases i using Fin.addCases <;> simp [ma,mb]
  · have g : Fin.append a b ∘ Fin.castAdd l = a := funext (Fin.append_left a b)
    have j : Fin.append a b ∘ Fin.natAdd k = b := funext (Fin.append_right a b)
    simp only [Mixed.Formula.evalOn,← e,← f,g,j,p v hv,q v hv]

theorem or (h : Rel S W P) (d : Rel S W Q) : Rel S W fun v => P v ∨ Q v :=
  (h.neg.and d.neg).neg.congr fun _ _ => by tauto

theorem iff (h : Rel S W P) (d : Rel S W Q) : Rel S W fun v => P v ↔ Q v :=
  ((h.and d).or (h.neg.and d.neg)).congr fun _ _ => by tauto

theorem exNum (P : Tuple n r → ℕ → Prop)
    (h : Rel S W fun v : Tuple (n+1) r => P (restNat v) (v.1 0)) :
    Rel S W fun v => ∃ i, P v i := by
  obtain ⟨k,a,m,φ,p⟩ := h
  exact ⟨k,a,m,φ.exNat,fun v hv => exists_congr fun i => p (push i v.1,v.2) hv⟩

theorem allNum (P : Tuple n r → ℕ → Prop)
    (h : Rel S W fun v : Tuple (n+1) r => P (restNat v) (v.1 0)) :
    Rel S W fun v => ∀ i, P v i :=
  (exNum (fun v i => ¬ P v i) h.neg).neg.congr fun _ _ => by simp

theorem exReal (P : Tuple n r → Set ℕ → Prop)
    (h : Rel S W fun v : Tuple n (r+1) => P (restSet v) (v.2 0)) :
    Rel S W fun v => ∃ X ∈ S, P v X := by
  obtain ⟨k,a,m,φ,p⟩ := h
  obtain ⟨ψ,_,e⟩ := φ.renameOn id (Definable.bindIndex r k)
  refine ⟨k,a,m,ψ.exSet,fun v hv => exists_congr fun X => and_congr_right fun hx => ?_⟩
  have g : push X (Fin.append v.2 a) ∘ Definable.bindIndex r k = Fin.append (push X v.2) a := by
    funext i
    cases i using Fin.addCases with
    | left i => cases i using Fin.cases <;> simp [Definable.bindIndex,push]
    | right i => simp [Definable.bindIndex,push]
  apply (p (v.1,push X v.2) (push_mem hx hv)).trans
  rw [← g]
  exact e S W (v.1,push X (Fin.append v.2 a))

end Rel

end Idempotent_Ultrafilters.Universe.MixedDomain
