module

public import Idempotent_Ultrafilters.ForcingName

/-! # Well-founded names and their atomic forcing relations -/

@[expose] public section

namespace Idempotent_Ultrafilters.ForcingName

open Set

universe u

/-- A well-founded tree of subnames, each attached to a condition.
The branching type is small, but it need not be countable. -/
structure Name (P : Type u) : Type (u+1) where
  index : Type u
  label : index → P
  sub : index → Name P

namespace Name

variable {P : Type u} {G : Set P}

/-- Only children whose edge labels belong to the filter contribute. -/
noncomputable def val : Name P → Set P → ZFSet.{u}
  | ⟨I,a,f⟩, G => ZFSet.range (fun i : {i : I // a i ∈ G} => val (f i.val) G)

theorem mem_val {x : ZFSet.{u}} {y : Name P} :
    x ∈ y.val G ↔ ∃ i, y.label i ∈ G ∧ (y.sub i).val G = x := by
  cases y
  simp [val]

/-- Repeating each branch at every condition works even without a top. -/
def fromPSet : PSet.{u} → Name P
  | ⟨I,f⟩ => ⟨I × P,Prod.snd,fun i => fromPSet (f i.1)⟩

theorem val_fromPSet (hG : G.Nonempty) (x : PSet.{u}) :
    (fromPSet x : Name P).val G = ZFSet.mk x := by
  induction x with
  | mk I f ih =>
    apply ZFSet.ext
    intro z
    rw [mem_val,← ZFSet.mk_out z,ZFSet.mk_mem_iff,PSet.mem_def]
    constructor
    · rintro ⟨⟨i,p⟩,_,he⟩
      change (fromPSet (f i) : Name P).val G = _ at he
      exact ⟨i,ZFSet.exact (he.symm.trans (ih i))⟩
    · rintro ⟨i,he⟩
      obtain ⟨p,hp⟩ := hG
      exact ⟨(i,p),hp,(ih i).trans (ZFSet.sound he).symm⟩

noncomputable def check (x : ZFSet.{u}) : Name P := fromPSet x.out

@[simp] theorem val_check (hG : G.Nonempty) (x : ZFSet.{u}) :
    (check x : Name P).val G = x := (val_fromPSet hG x.out).trans (ZFSet.mk_out x)

/-- For a coding of conditions by sets, the name for the coded filter. -/
noncomputable def generic (e : P → ZFSet.{u}) : Name P :=
  ⟨P,id,fun p => check (e p)⟩

theorem val_generic (hG : G.Nonempty) (e : P → ZFSet.{u}) :
    (generic e).val G = ZFSet.range (fun p : G => e p.val) := by
  ext z
  rw [mem_val,ZFSet.mem_range]
  simp [generic,val_check hG]

theorem mem_generic {e : P → ZFSet.{u}} (he : Function.Injective e)
    (hG : G.Nonempty) (p : P) : e p ∈ (generic e).val G ↔ p ∈ G := by
  rw [val_generic hG,ZFSet.mem_range]
  simp [he.eq_iff]

/-- A syntactic sufficient condition for countably many atomic demands. -/
def HC : Name P → Prop
  | ⟨I,_,f⟩ => Countable I ∧ ∀ i, HC (f i)

variable [Preorder P]

open Assertion

/-- The two directions of extensional comparison recursively match
enabled children. No reference to any particular filter occurs here. -/
def equality : Name P → Name P → Assertion P
  | ⟨_,a,f⟩, ⟨_,b,g⟩ =>
    both
      (all fun i => (gate (a i)).imp (Assertion.any fun j =>
        (gate (b j)).both (equality (f i) (g j))))
      (all fun j => (gate (b j)).imp (Assertion.any fun i =>
        (gate (a i)).both (equality (f i) (g j))))

def membership (x y : Name P) : Assertion P :=
  Assertion.any fun j => (gate (y.label j)).both (equality x (y.sub j))

@[simp] theorem holds_equality {x y : Name P} :
    (equality x y).holds G ↔ x.val G = y.val G := by
  induction x generalizing y with
  | mk I a f ih =>
    cases y with
    | mk J b g =>
      simp only [equality,holds_both,holds_all,holds_imp,holds_any,holds_gate,ih]
      constructor
      · rintro ⟨h,k⟩
        apply ZFSet.ext
        intro z
        rw [mem_val,mem_val]
        constructor
        · rintro ⟨i,hi,hi'⟩
          obtain ⟨j,hj,he⟩ := h i hi
          exact ⟨j,hj,he.symm.trans hi'⟩
        · rintro ⟨j,hj,hj'⟩
          obtain ⟨i,hi,he⟩ := k j hj
          exact ⟨i,hi,he.trans hj'⟩
      · intro he
        constructor
        · intro i hi
          have hh : (f i).val G ∈ (Name.mk J b g).val G := by
            rw [← he]
            exact mem_val.mpr ⟨i,hi,rfl⟩
          obtain ⟨j,hj,hj'⟩ := mem_val.mp hh
          exact ⟨j,hj,hj'.symm⟩
        · intro j hj
          have hh : (g j).val G ∈ (Name.mk I a f).val G := by
            rw [he]
            exact mem_val.mpr ⟨j,hj,rfl⟩
          exact mem_val.mp hh

@[simp] theorem holds_membership {x y : Name P} :
    (membership x y).holds G ↔ x.val G ∈ y.val G := by
  rw [mem_val]
  simp [membership,eq_comm]

theorem equality_truth {x y : Name P} (hg : IsFilter G)
    (hm : Meets G (equality x y).demands) :
    x.val G = y.val G ↔ ∃ p ∈ G, (equality x y).forces p :=
  holds_equality.symm.trans ((equality x y).truth G hg hm)

theorem membership_truth {x y : Name P} (hg : IsFilter G)
    (hm : Meets G (membership x y).demands) :
    x.val G ∈ y.val G ↔ ∃ p ∈ G, (membership x y).forces p :=
  holds_membership.symm.trans ((membership x y).truth G hg hm)

theorem HC.equality_small {x y : Name P} (hx : x.HC) (hy : y.HC) :
    (equality x y).Small := by
  induction x generalizing y with
  | mk I a f ih =>
    cases y with
    | mk J b g =>
      rw [HC] at hx hy
      obtain ⟨hI,hx⟩ := hx
      obtain ⟨hJ,hy⟩ := hy
      rw [equality]
      exact (small_all (fun i => (small_gate _).imp
        (small_any fun j => (small_gate _).both (ih i (hx i) (hy j))))).both
        (small_all fun j => (small_gate _).imp
          (small_any fun i => (small_gate _).both (ih i (hx i) (hy j))))

theorem HC.membership_small {x y : Name P} (hx : x.HC) (hy : y.HC) :
    (membership x y).Small := by
  cases y with
  | mk J b g =>
    rw [HC] at hy
    obtain ⟨hJ,hy⟩ := hy
    exact small_any fun j : J => (small_gate _).both (hx.equality_small (hy j))

end Name
end Idempotent_Ultrafilters.ForcingName
