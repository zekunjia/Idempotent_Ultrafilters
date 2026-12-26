module

public import Idempotent_Ultrafilters.SecondGround
public import Idempotent_Ultrafilters.SecondBase

/-! # Soundness of finite two-sorted ground proofs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Ground

open scoped Classical

namespace Interpretation

variable {α : Type}

/-- An unfulfilled request has the given default as its value. -/
noncomputable def pick (d : α) (P : α → Prop) : α :=
  if h : ∃ a, P a then h.choose else d

theorem picked (d : α) {P : α → Prop} (h : ∃ a, P a) : P (pick d P) := by
  rw [pick,dite_eq_left h]
  exact h.choose_spec

variable {S : System} (b : S.Base)

/-- The projections interpret the same witness name at two different sorts.
The second component carries membership in the set domain by construction. -/
noncomputable def value : Name → S.Num × S.sets
  | .zero => (S.zero,⟨∅,b.empty⟩)
  | .succ a => (S.succ (value a).1,⟨∅,b.empty⟩)
  | .un h a => (S.un h (value a).1,⟨∅,b.empty⟩)
  | .bin h a c => (S.bin h (value a).1 (value c).1,⟨∅,b.empty⟩)
  | .eps p v w =>
    let vs := v.map (fun x => (value x).1)
    let ws := w.map (fun x => (value x).2.val)
    (pick S.zero fun a => p.holds S (a::vs) ws,
     pick (⟨∅,b.empty⟩ : S.sets) fun X => p.holds S vs (X.val::ws))

noncomputable def numbers (v : List Name) := v.map fun x => (value b x).1
noncomputable def sets (w : List Name) := w.map fun x => (value b x).2.val

theorem valid (w : List Name) : ∀ X ∈ sets b w, X ∈ S.sets := by
  intro X hx
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx
  exact (value b x).2.property

theorem number_name (v : List Name) (t : Term) :
    (value b (name v t)).1 = t.eval S (numbers b v) := by
  induction t with
  | var i =>
    rw [name,Term.eval,numbers,List.getElem?_map]
    simpa only [value] using (Option.getD_map (fun x => (value b x).1) .zero v[i]?).symm
  | zero => rw [name,value,Term.eval]
  | succ p ih => rw [name,value,Term.eval,ih]
  | un h p ih => rw [name,value,Term.eval,ih]
  | bin h p q ih jh => rw [name,value,Term.eval,ih,jh]

noncomputable def truthValue : Atom → Prop
  | .eq a c => (value b a).1 = (value b c).1
  | .mem a x => (value b a).1 ∈ (value b x).2.val
  | .number p v w => p.ex.holds S (numbers b v) (sets b w)
  | .subset p v w => p.setEx.holds S (numbers b v) (sets b w)

theorem expansion (v w : List Name) (p : Form) :
    (expand v w p).Sat (truthValue b) ↔ p.holds S (numbers b v) (sets b w) := by
  induction p with
  | eq p q =>
    change (value b (name v p)).1 = (value b (name v q)).1 ↔ _
    rw [number_name,number_name,Form.holds]
  | mem p i =>
    change (value b (name v p)).1 ∈ (value b (w[i]?.getD .zero)).2.val ↔ _
    rw [number_name,Form.holds,sets,List.getElem?_map]
    have he := (Option.getD_map (fun x => (value b x).2.val) .zero w[i]?).symm
    simp only [value] at he
    rw [he]
  | neg p ih => exact not_congr ih
  | both p q ih jh => exact and_congr ih jh
  | ex | setEx => rfl

theorem rules {H : List Form} (hyp : ∀ q ∈ H, q.holds S [] []) {c : Clause}
    (d : Rule H c) : c.Sat (truthValue b) := by
  cases d with
  | input h => exact (expansion b _ _ _).mpr (hyp _ h)
  | scheme ax v w =>
    exact (expansion b v w _).mpr ((System.base_iff S).mp b ax _ _ (valid b w))
  | refl => exact Eq.refl _
  | symm => exact (Clause.sat_imp _ _ _).mpr fun e => Eq.symm e
  | trans => exact (Clause.sat_imp _ _ _).mpr fun e => Eq.trans e.1 e.2
  | succ =>
    simp only [Clause.sat_imp, Clause.eq, Clause.Sat, truthValue, value]
    exact congrArg S.succ
  | un h =>
    simp only [Clause.sat_imp, Clause.eq, Clause.Sat, truthValue, value]
    exact congrArg (S.un h)
  | bin h =>
    simp only [Clause.sat_imp, Clause.eq, Clause.Sat, truthValue, value]
    exact fun e => congrArg₂ (S.bin h) e.1 e.2
  | mem a c x =>
    rw [Clause.sat_imp]
    change (value b a).1 = (value b c).1 ∧ (value b a).1 ∈ (value b x).2.val →
      (value b c).1 ∈ (value b x).2.val
    exact fun e => e.1 ▸ e.2
  | empty => simp [Clause.mem,Clause.Sat,truthValue,value]
  | introN p v w a =>
    rw [Clause.sat_imp,expansion,expansion,Form.holds]
    exact fun h => ⟨(value b a).1,h⟩
  | introS p v w x =>
    rw [Clause.sat_imp,expansion,expansion,Form.holds]
    exact fun h => ⟨_,(value b x).2.property,h⟩
  | chooseN p v w =>
    rw [Clause.sat_imp,expansion,expansion,Form.holds]
    simp only [numbers,List.map_cons,value,sets]
    exact fun h => picked S.zero h
  | chooseS p v w =>
    rw [Clause.sat_imp,expansion,expansion,Form.holds]
    simp only [numbers,List.map_cons,value,sets]
    rintro ⟨X,hX,h⟩
    exact picked (⟨∅,b.empty⟩ : S.sets)
      (P := fun Y => p.holds S (numbers b v) (Y.val::sets b w)) ⟨⟨X,hX⟩,h⟩

end Interpretation

theorem Proof.sound {H : List Form} {p : Form} (pf : Proof H p) (S : System)
    (b : S.Base) (hyp : ∀ q ∈ H, q.holds S [] []) : p.holds S [] [] := by
  obtain ⟨L,valid,entails⟩ := pf
  exact (Interpretation.expansion b [] [] p).mp
    (entails (Interpretation.truthValue b) fun c hc => Interpretation.rules b hyp (valid c hc))

end Idempotent_Ultrafilters.Higher.Second.Ground
