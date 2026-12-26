module

public import Idempotent_Ultrafilters.LevelValue

/-!
# Relational diagrams for a hierarchy of definitions

A diagram describes equality and membership without using set values.
Membership at a strictly lower argument is determined by satisfaction.
The representative condition rules out extra members at later levels.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

open Universe (V)

structure Diagram (I : Type) [LinearOrder I] (E R : Name I → Name I → Prop) : Prop where
  refl : ∀ s, s.Valid → E s s
  symm : ∀ s t, s.Valid → t.Valid → E s t → E t s
  trans : ∀ s t u, s.Valid → t.Valid → u.Valid → E s t → E t u → E s u
  resp : ∀ a b c d, a.Valid → b.Valid → c.Valid → d.Valid →
    E a b → E c d → (R a c ↔ R b d)
  ext : ∀ s t, s.Valid → t.Valid → (E s t ↔ ∀ u, u.Valid → (R u s ↔ R u t))
  repr : ∀ s t, s.Valid → t.Valid → R s t → ∃ u, u.Valid ∧ u.level < t.level ∧ E s u
  evaluate : ∀ s t, s.Valid → t.Valid → s.level < t.level →
    (R s t ↔ t.form.Holds {u | u.Valid ∧ u.level < t.level} E R (s :: t.params))

variable {I : Type} [LinearOrder I] [WellFoundedLT I]
  {E R : Name I → Name I → Prop} {s t : Name I}

theorem earlier_image (i : I) :
    value '' {u : Name I | u.Valid ∧ u.level < i} = earlier i := by
  ext z
  simp only [Set.mem_image,Set.mem_ofPred_eq,earlier,and_assoc]

theorem canonical_diagram (I : Type) [LinearOrder I] [WellFoundedLT I] :
    Diagram I (fun s t => value s = value t) (fun s t => value s ∈ value t) where
  refl _ _ := rfl
  symm _ _ _ _ e := e.symm
  trans _ _ _ _ _ _ e f := e.trans f
  resp _ _ _ _ _ _ _ _ e f := by rw [e,f]
  ext s t hs ht := by
    constructor
    · intro e u _
      rw [e]
    · intro e
      apply ZFSet.ext
      intro z
      constructor
      · intro hz
        obtain ⟨u,hu,_,rfl⟩ := ((mem_value hs z).mp hz).1
        exact (e u hu).mp hz
      · intro hz
        obtain ⟨u,hu,_,rfl⟩ := ((mem_value ht z).mp hz).1
        exact (e u hu).mpr hz
  repr s t _ ht e := by
    obtain ⟨u,hu,hlt,he⟩ := ((mem_value ht _).mp e).1
    exact ⟨u,hu,hlt,he.symm⟩
  evaluate s t hs ht hlt := by
    rw [mem_value ht,and_iff_right (show value s ∈ earlier t.level from ⟨s,hs,hlt,rfl⟩)]
    exact (Form.holds_map value (earlier_image t.level) (fun _ _ => Iff.rfl)
      (fun _ _ => Iff.rfl) t.form (s :: t.params)).symm

namespace Diagram

def CorrectAt (E R : Name I → Name I → Prop) (i : I) :=
  ∀ s t, s.Valid → t.Valid → s.level ≤ i → t.level ≤ i →
    (E s t ↔ value s = value t) ∧ (R s t ↔ value s ∈ value t)

/-- At a given level the rows strictly below it determine every column
up to that level, before the new equivalence classes are identified. -/
theorem columns (hd : Diagram I E R) {i : I} (ih : ∀ j < i, CorrectAt E R j)
    (hs : s.Valid) (ht : t.Valid) (hsi : s.level < i) (hti : t.level ≤ i) :
    R s t ↔ value s ∈ value t := by
  rcases lt_or_eq_of_le hti with lt | rfl
  · exact (ih _ (max_lt hsi lt) s t hs ht (le_max_left _ _) (le_max_right _ _)).2
  · rw [hd.evaluate s t hs ht hsi,mem_value ht,
      and_iff_right (show value s ∈ earlier t.level from ⟨s,hs,hsi,rfl⟩)]
    have both (u : Name I) (hu : u.Valid ∧ u.level < t.level) (v : Name I)
        (hv : v.Valid ∧ v.level < t.level) :=
      ih _ (max_lt hu.2 hv.2) u v hu.1 hv.1 (le_max_left _ _) (le_max_right _ _)
    have params : ∀ u ∈ s :: t.params, u.Valid ∧ u.level < t.level := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hm
      · exact ⟨hs,hsi⟩
      · exact Name.params_lt ht hm
    exact Form.holds_map_on value (earlier_image t.level)
      (fun u hu v hv => (both u hu v hv).1) (fun u hu v hv => (both u hu v hv).2)
      t.form (s :: t.params) params

theorem correct_at (hd : Diagram I E R) (i : I) : CorrectAt E R i := by
  induction i using (wellFounded_lt (α := I)).induction with
  | h i ih =>
    have eqv (a b : Name I) (ha : a.Valid) (hb : b.Valid) (hai : a.level ≤ i) (hbi : b.level ≤ i) :
        E a b ↔ value a = value b := by
      rw [hd.ext a b ha hb]
      constructor
      · intro e
        apply ZFSet.ext
        intro z
        constructor
        · intro hz
          obtain ⟨u,hu,lt,rfl⟩ := ((mem_value ha z).mp hz).1
          have hui := lt_of_lt_of_le lt hai
          exact (hd.columns ih hu hb hui hbi).mp ((e u hu).mp
            ((hd.columns ih hu ha hui hai).mpr hz))
        · intro hz
          obtain ⟨u,hu,lt,rfl⟩ := ((mem_value hb z).mp hz).1
          have hui := lt_of_lt_of_le lt hbi
          exact (hd.columns ih hu ha hui hai).mp ((e u hu).mpr
            ((hd.columns ih hu hb hui hbi).mpr hz))
      · intro e u hu
        constructor
        · intro h
          obtain ⟨v,hv,lt,ev⟩ := hd.repr u a hu ha h
          have hvi := lt_of_lt_of_le lt hai
          have hm := (hd.columns ih hv ha hvi hai).mp
            ((hd.resp u v a a hu hv ha ha ev (hd.refl a ha)).mp h)
          rw [e] at hm
          exact (hd.resp u v b b hu hv hb hb ev (hd.refl b hb)).mpr
            ((hd.columns ih hv hb hvi hbi).mpr hm)
        · intro h
          obtain ⟨v,hv,lt,ev⟩ := hd.repr u b hu hb h
          have hvi := lt_of_lt_of_le lt hbi
          have hm := (hd.columns ih hv hb hvi hbi).mp
            ((hd.resp u v b b hu hv hb hb ev (hd.refl b hb)).mp h)
          rw [← e] at hm
          exact (hd.resp u v a a hu hv ha ha ev (hd.refl a ha)).mpr
            ((hd.columns ih hv ha hvi hai).mpr hm)
    intro a b ha hb hai hbi
    refine ⟨eqv a b ha hb hai hbi,?_⟩
    constructor
    · intro h
      obtain ⟨v,hv,lt,ev⟩ := hd.repr a b ha hb h
      have hvi := lt_of_lt_of_le lt hbi
      rw [(eqv a v ha hv hai hvi.le).mp ev]
      exact (hd.columns ih hv hb hvi hbi).mp
        ((hd.resp a v b b ha hv hb hb ev (hd.refl b hb)).mp h)
    · intro h
      obtain ⟨v,hv,lt,ev⟩ := ((mem_value hb _).mp h).1
      have hvi := lt_of_lt_of_le lt hbi
      have eq := (eqv a v ha hv hai hvi.le).mpr ev.symm
      rw [ev.symm] at h
      exact (hd.resp a v b b ha hv hb hb eq (hd.refl b hb)).mpr
        ((hd.columns ih hv hb hvi hbi).mpr h)

theorem eq_iff (hd : Diagram I E R) (hs : s.Valid) (ht : t.Valid) :
    E s t ↔ value s = value t :=
  (hd.correct_at (max s.level t.level) s t hs ht (le_max_left _ _) (le_max_right _ _)).1

theorem mem_iff (hd : Diagram I E R) (hs : s.Valid) (ht : t.Valid) :
    R s t ↔ value s ∈ value t :=
  (hd.correct_at (max s.level t.level) s t hs ht (le_max_left _ _) (le_max_right _ _)).2

end Diagram
end Idempotent_Ultrafilters.Constructible
