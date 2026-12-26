module

public import Idempotent_Ultrafilters.SecondCompact

/-! # Numbers as congruence classes and sets as extensions of names -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second

open Lambda.Henkin

namespace Ground.Admissible

variable {H : List Form} {d : Atom → Prop} (h : Admissible H d)

include h in
theorem apply {p q : Clause} (r : Rule H (p.imp q)) : p.Sat d → q.Sat d :=
  (Clause.sat_imp d p q).mp (h r)

def equivalence : Setoid Name where
  r a b := d (.eq a b)
  iseqv := ⟨fun a => h (.refl a),fun {a b} => h.apply (.symm a b),
    fun {a b c} p q => h.apply (.trans a b c) ⟨p,q⟩⟩

abbrev Domain := Quotient h.equivalence

def number (a : Name) : h.Domain := Quotient.mk h.equivalence a

theorem eq_iff (a b : Name) : h.number a = h.number b ↔ d (.eq a b) :=
  ⟨Quotient.exact,@Quotient.sound Name h.equivalence a b⟩

def subset (x : Name) : Set h.Domain :=
  {t | @Quotient.lift Name Prop h.equivalence (fun a => d (.mem a x)) (fun a b r =>
    propext ⟨fun p => h.apply (.mem a b x) ⟨r,p⟩,
      fun q => h.apply (.mem b a x) ⟨h.apply (.symm a b) r,q⟩⟩) t}

theorem subset_zero : h.subset .zero = ∅ := by
  ext a
  refine Quotient.inductionOn a fun t => ?_
  exact iff_false_intro (show ¬ d (.mem t .zero) from h (.empty t))

def system : System where
  Num := h.Domain
  sets := Set.range h.subset
  zero := h.number .zero
  succ := Quotient.lift (fun a => h.number a.succ)
    (fun a b e => (h.eq_iff _ _).mpr (h.apply (.succ a b) e))
  un p := Quotient.lift (fun a => h.number (.un p a))
    (fun a b e => (h.eq_iff _ _).mpr (h.apply (.un p a b) e))
  bin p := Quotient.lift₂ (fun a b => h.number (.bin p a b))
    (fun a c b e u v => (h.eq_iff _ _).mpr (h.apply (.bin p a b c e) ⟨u,v⟩))

theorem onto : Function.Surjective h.number :=
  fun a => Quotient.inductionOn a fun t => ⟨t,rfl⟩

private theorem lookup {A : Type} (f : Name → A) (v : List Name) (i : ℕ) :
    (v.map f)[i]?.getD (f .zero) = f (v[i]?.getD .zero) := by
  rw [List.getElem?_map]
  cases v[i]? <;> rfl

theorem value (v : List Name) (t : Term) :
    t.eval h.system (v.map h.number) = h.number (name v t) := by
  induction t with
  | var i => exact lookup h.number v i
  | zero => rfl
  | succ p ih => rw [Term.eval,ih]; rfl
  | un f p ih => rw [Term.eval,ih]; rfl
  | bin f p q ih jh => rw [Term.eval,ih,jh]; rfl

theorem contains (v w : List Name) (t : Term) (i : ℕ) :
    (Form.mem t i).holds h.system (v.map h.number) (w.map h.subset) ↔
      d (.mem (name v t) (w[i]?.getD .zero)) := by
  have e := lookup h.subset w i
  rw [h.subset_zero] at e
  erw [Form.holds,h.value,e]
  rfl

end Ground.Admissible

end Idempotent_Ultrafilters.Higher.Second
