module

public import Idempotent_Ultrafilters.MixedDomainAtoms
public import Idempotent_Ultrafilters.RelativeLDef

/-! # Decoding satisfaction with no new family parameters -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.MixedDomain

open Mixed Set

variable {n r k : ℕ} {S W : Family}

variable {e : ℕ → V} {Y : V}

def Span (Y : V) (S : Family) (e : ℕ → V) :=
  ∀ x, x ∈ Y ↔ x ∈ range e ∨ ∃ X ∈ S, real X = x

theorem Index.sat (a : Index S W e) (s : Span Y S e)
    (φ : ForcingName.Formula k) (t : Tuple n r → Env k)
    (ht : ∀ i, Value S e fun v => t v i) :
    Rel S W fun v => φ.sat {z | z ∈ Y} (t v) := by
  induction φ generalizing n r with
  | eq i j => exact a.equal (ht i) (ht j)
  | mem i j => exact a.mem (ht i) (ht j)
  | neg φ ih => exact (ih t ht).neg
  | and φ ψ ih jh => exact (ih t ht).and (jh t ht)
  | @ex k φ ih =>
    let R (v : Tuple n r) (x : V) := φ.sat {z | z ∈ Y} (Fin.cons x (t v))
    have p : Rel S W fun v => ∃ i, R v (e i) := by
      apply Rel.exNum
      apply ih (fun v => Fin.cons (e (v.1 0)) (t (restNat v)))
      intro j
      cases j using Fin.cases with
      | zero => exact .indexed (.var 0)
      | succ j => simpa only [Fin.cons_succ] using (ht j).number
    have q : Rel S W fun v => ∃ X ∈ S, R v (real X) := by
      apply Rel.exReal
      apply ih (fun v => Fin.cons (real (v.2 0)) (t (restSet v)))
      intro j
      cases j using Fin.cases with
      | zero => exact .subset (.var 0)
      | succ j => simpa only [Fin.cons_succ] using (ht j).set
    apply (p.or q).congr
    intro v _
    constructor
    · rintro (⟨i,h⟩|⟨X,m,h⟩)
      · exact ⟨_,(s _).mpr (.inl (mem_range_self i)),h⟩
      · exact ⟨_,(s _).mpr (.inr ⟨X,m,rfl⟩),h⟩
    · rintro ⟨x,hx,p⟩
      rcases (s _).mp hx with ⟨i,rfl⟩|⟨X,m,rfl⟩
      · exact Or.inl ⟨i,p⟩
      · exact Or.inr ⟨X,m,p⟩

theorem Rel.input {P : Set ℕ → Prop}
    (h : Rel S W fun v : Tuple 0 1 => P (v.2 0)) :
    DefinableOn S W {X ∈ S | P X} := by
  obtain ⟨k,b,mb,φ,t⟩ := h
  let u : Fin (1+k) → Fin (k+1) := Fin.append (fun _ => 0) Fin.succ
  obtain ⟨ψ,_,d⟩ := φ.renameOn id u
  refine ⟨0,k,ψ,Fin.elim0,b,mb,?_⟩
  ext X
  apply and_congr_right
  intro m
  let v := push X Fin.elim0
  apply (t (Fin.elim0,v) (push_mem m (fun i => Fin.elim0 i))).trans
  have g : push X b ∘ u = Fin.append v b := by
    funext i
    cases i using Fin.addCases with
    | left i =>
      obtain rfl := Subsingleton.elim i 0
      simp [u,push,v]
    | right i => simp [u,push]
  change φ.evalOn S W (Fin.elim0,Fin.append v b) ↔ _
  rw [← g]
  exact d S W (Fin.elim0,push X b)

theorem Index.decode (a : Index S W e) (s : Span Y S e)
    {A : Family} (sub : A ⊆ S) (d : RelativeL.Defines Y (family A)) :
    DefinableOn S W A := by
  obtain ⟨n,φ,b,m,t⟩ := d
  let P (X : Set ℕ) := φ.sat {z | z ∈ Y} (Fin.cons (real X) b)
  have same : A = {X ∈ S | P X} := by
    ext X
    refine ⟨fun p => ⟨sub p,((t _).mp (mem_family.mpr p)).2⟩,fun p => ?_⟩
    exact mem_family.mp ((t _).mpr ⟨(s _).mpr (.inr ⟨X,p.1,rfl⟩),p.2⟩)
  rw [same]
  apply Rel.input
  apply a.sat s φ (fun v => Fin.cons (real (v.2 0)) b)
  intro j
  cases j using Fin.cases with
  | zero => exact .subset (.var 0)
  | succ i =>
    simp only [Fin.cons_succ]
    rcases (s _).mp (m i) with ⟨j,u⟩|⟨X,mx,u⟩
    · rw [← u]
      exact .indexed (numeral j)
    · rw [← u]
      exact .subset (.param mx)

end Idempotent_Ultrafilters.Universe.MixedDomain
