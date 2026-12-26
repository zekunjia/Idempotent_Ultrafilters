module

public import Idempotent_Ultrafilters.ForcingNameLaws

/-! # Symmetry of the forcing relation -/

@[expose] public section

namespace Idempotent_Ultrafilters.ForcingName

open Set

universe u v w

variable {P : Type u} [Preorder P] {σ : P ≃o P}

namespace Assertion

def Moves (σ : P ≃o P) (A B : Assertion P) := ∀ p, A.forces p ↔ B.forces (σ p)

variable {A B C D : Assertion P} {I : Type v} {J : Type w}
  {F : I → Assertion P} {H : J → Assertion P}

theorem moves_gate {a b : P} (h : σ a = b) : Moves σ (gate a) (gate b) := by
  subst b
  intro p
  rw [forces_gate,forces_gate]
  constructor
  · intro hf q
    obtain ⟨x,rfl⟩ := σ.surjective q
    intro hq
    obtain ⟨y,hy,ha⟩ := hf x (σ.le_iff_le.mp hq)
    exact ⟨σ y,σ.monotone hy,σ.monotone ha⟩
  · intro hf q hq
    obtain ⟨s,hs,ha⟩ := hf _ (σ.monotone hq)
    obtain ⟨y,rfl⟩ := σ.surjective s
    exact ⟨y,σ.le_iff_le.mp hs,σ.le_iff_le.mp ha⟩

theorem moves_noneOf (h : ∀ i, ∃ j, Moves σ (F i) (H j))
    (k : ∀ j, ∃ i, Moves σ (F i) (H j)) :
    Moves σ (noneOf F) (noneOf H) := by
  intro p
  constructor
  · intro hn q
    obtain ⟨r,rfl⟩ := σ.surjective q
    intro hq j hj
    obtain ⟨i,hi⟩ := k j
    exact hn r (σ.le_iff_le.mp hq) i ((hi r).mpr hj)
  · intro hn q hq i hi
    obtain ⟨j,hj⟩ := h i
    exact hn _ (σ.monotone hq) j ((hj q).mp hi)

theorem Moves.neg (h : Moves σ A B) : Moves σ A.neg B.neg :=
  moves_noneOf (fun _ => ⟨(),h⟩) (fun _ => ⟨(),h⟩)

theorem moves_any (h : ∀ i, ∃ j, Moves σ (F i) (H j))
    (k : ∀ j, ∃ i, Moves σ (F i) (H j)) : Moves σ (any F) (any H) :=
  (moves_noneOf h k).neg

theorem moves_any_equiv (e : I ≃ J) (h : ∀ i, Moves σ (F i) (H (e i))) :
    Moves σ (any F) (any H) := by
  apply moves_any (fun i => ⟨e i,h i⟩)
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  exact ⟨i,h i⟩

theorem moves_all_equiv (e : I ≃ J) (h : ∀ i, Moves σ (F i) (H (e i))) :
    Moves σ (all F) (all H) := by
  intro p
  rw [forces_all,forces_all]
  constructor
  · intro a j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact (h i p).mp (a i)
  · exact fun b i => (h i p).mpr (b (e i))

theorem Moves.both (h : Moves σ A B) (k : Moves σ C D) : Moves σ (A.both C) (B.both D) := by
  intro p
  rw [forces_both,forces_both,h p,k p]

theorem Moves.imp (h : Moves σ A B) (k : Moves σ C D) : Moves σ (A.imp C) (B.imp D) :=
  (h.both k.neg).neg

end Assertion

namespace Name

/-- Relabel every edge by the same order automorphism. -/
def rename (σ : P ≃o P) : Name P → Name P
  | ⟨I,a,f⟩ => ⟨I,σ ∘ a,fun i => rename σ (f i)⟩

@[simp] theorem rename_symm (σ : P ≃o P) (x : Name P) :
    rename σ.symm (rename σ x) = x := by
  induction x with
  | mk I a f ih =>
    rw [rename,rename]
    congr 1
    · funext i
      simp
    · exact funext ih

/-- Besides relabeling edges, the indexing type of every family of
children may be changed by a bijection. This accommodates check names
without requiring a largest condition. -/
inductive Moves (σ : P ≃o P) : Name P → Name P → Prop
  | node {I J : Type u} {a : I → P} {b : J → P}
      {f : I → Name P} {g : J → Name P} (e : I ≃ J)
      (edge : ∀ i, σ (a i) = b (e i)) (children : ∀ i, Moves σ (f i) (g (e i))) :
      Moves σ ⟨I,a,f⟩ ⟨J,b,g⟩

theorem moves_rename (σ : P ≃o P) (x : Name P) : Moves σ x (rename σ x) := by
  induction x with
  | mk I a f ih => exact Moves.node (Equiv.refl I) (fun _ => rfl) ih

theorem moves_fromPSet (σ : P ≃o P) (x : PSet.{u}) :
    Moves σ (fromPSet x) (fromPSet x) := by
  induction x with
  | mk I f ih =>
    exact Moves.node (Equiv.prodCongr (Equiv.refl I) σ.toEquiv) (fun _ => rfl) (fun i => ih i.1)

theorem moves_check (σ : P ≃o P) (x : ZFSet.{u}) : Moves σ (check x) (check x) :=
  moves_fromPSet σ x.out

variable {x x' y y' : Name P}

theorem Moves.val_eq (h : Moves σ x x') (G : Set P) :
    x.val G = x'.val (σ '' G) := by
  induction h with
  | node e h _ ih =>
    apply ZFSet.ext
    intro z
    rw [mem_val,mem_val]
    constructor
    · rintro ⟨i,hi,he⟩
      exact ⟨e i,⟨_,hi,h i⟩,(ih i).symm.trans he⟩
    · rintro ⟨j,⟨q,hq,hqj⟩,he⟩
      obtain ⟨i,rfl⟩ := e.surjective j
      have hh := σ.injective (hqj.trans (h i).symm)
      subst q
      exact ⟨i,hq,(ih i).trans he⟩

open Assertion

theorem Moves.equality (h : Moves σ x x') (k : Moves σ y y') :
    Assertion.Moves σ (x.equality y) (x'.equality y') := by
  induction h generalizing y y' with
  | node e h _ ih =>
    cases k with
    | node d k hk =>
      rw [Name.equality,Name.equality]
      apply Assertion.Moves.both
      · apply moves_all_equiv e
        intro i
        apply (moves_gate (h i)).imp
        apply moves_any_equiv d
        intro j
        exact (moves_gate (k j)).both (ih i (hk j))
      · apply moves_all_equiv d
        intro j
        apply (moves_gate (k j)).imp
        apply moves_any_equiv e
        intro i
        exact (moves_gate (h i)).both (ih i (hk j))

theorem Moves.membership (h : Moves σ x x') (k : Moves σ y y') :
    Assertion.Moves σ (x.membership y) (x'.membership y') := by
  cases k with
  | node d k hk =>
    apply moves_any_equiv d
    intro j
    exact (moves_gate (k j)).both (h.equality (hk j))

end Name

/-- Exact invariance of a domain of syntactic names. -/
def Invariant (σ : P ≃o P) (D : Set (Name P)) :=
  ∀ x, x ∈ D ↔ Name.rename σ x ∈ D

namespace Formula

variable {n : ℕ} {D : Set (Name P)} {v w : Fin n → Name P}

theorem symmetry (φ : Formula n) (hd : Invariant σ D)
    (hv : ∀ i, Name.Moves σ (v i) (w i)) :
    Assertion.Moves σ (φ.compile D v) (φ.compile D w) := by
  induction φ with
  | eq i j => exact (hv i).equality (hv j)
  | mem i j => exact (hv i).membership (hv j)
  | neg a ih => exact (ih hv).neg
  | and a b ih jh => exact (ih hv).both (jh hv)
  | ex a ih =>
    have aux (x : Name P) :
        Assertion.Moves σ (a.compile D (Fin.cons x v))
          (a.compile D (Fin.cons (Name.rename σ x) w)) := by
      apply ih
      intro i
      cases i using Fin.cases with
      | zero => simpa using Name.moves_rename σ x
      | succ i => simpa using hv i
    rw [compile,compile]
    apply Assertion.moves_any
    · exact fun x => ⟨⟨_,(hd _).mp x.property⟩,aux x.val⟩
    · intro y
      have h : Name.rename σ (Name.rename σ.symm y.val) = y.val :=
        Name.rename_symm σ.symm y.val
      have hy : Name.rename σ.symm y.val ∈ D := (hd _).mpr (h.symm ▸ y.property)
      refine ⟨⟨_,hy⟩,?_⟩
      simpa only [h] using aux (Name.rename σ.symm y.val)

theorem check_symmetry (φ : Formula n) (hd : Invariant σ D)
    (a : Fin n → ZFSet.{u}) (p : P) :
    (φ.compile D (Name.check ∘ a)).forces p ↔
    (φ.compile D (Name.check ∘ a)).forces (σ p) :=
  φ.symmetry hd (fun i => Name.moves_check σ (a i)) p

/-- Weak homogeneity need only use the automorphisms preserving
the chosen domain of names. -/
theorem homogeneous (φ : Formula n)
    (hh : ∀ p q : P, ∃ σ : P ≃o P, Invariant σ D ∧ ∃ r, r ≤ σ p ∧ r ≤ q)
    (a : Fin n → ZFSet.{u}) {p : P} (hf : (φ.compile D (Name.check ∘ a)).forces p)
    (s : P) : (φ.compile D (Name.check ∘ a)).forces s := by
  apply Assertion.regular
  intro q _
  obtain ⟨σ,hd,r,hr,hq⟩ := hh p q
  exact ⟨r,hq,(φ.compile D (Name.check ∘ a)).stronger hr ((φ.check_symmetry hd a p).mp hf)⟩

theorem generic_agreement (φ : Formula n)
    (hh : ∀ p q : P, ∃ σ : P ≃o P, Invariant σ D ∧ ∃ r, r ≤ σ p ∧ r ≤ q)
    (a : Fin n → ZFSet.{u}) {G H : Set P}
    (hg : IsFilter G) (hi : IsFilter H)
    (gm : Meets G (φ.compile D (Name.check ∘ a)).demands)
    (hm : Meets H (φ.compile D (Name.check ∘ a)).demands) :
    φ.sat (model D G) a ↔ φ.sat (model D H) a := by
  have eq {K : Set P} (hk : IsFilter K)
      (km : Meets K (φ.compile D (Name.check ∘ a)).demands) :
      φ.sat (model D K) a ↔ ∀ p, (φ.compile D (Name.check ∘ a)).forces p := by
    have h : eval K (Name.check ∘ a) = a :=
      funext fun i => Name.val_check hk.inhabited (a i)
    have ht := truth hk km
    rw [h] at ht
    refine ht.trans ⟨?_,?_⟩
    · rintro ⟨p,_,hp⟩
      exact φ.homogeneous hh a hp
    · obtain ⟨p,hp⟩ := hk.inhabited
      exact fun hf => ⟨p,hp,hf p⟩
  exact (eq hg gm).trans (eq hi hm).symm

end Formula
end Idempotent_Ultrafilters.ForcingName
