module

public import Idempotent_Ultrafilters.LevelMap
public import Idempotent_Ultrafilters.LevelNumber
public import Mathlib.Data.List.Lex

/-!
# A canonical ordering of finite definitions

Prefix words have explicit binary branching markers, so the first
complete definition in a concatenation can be recovered uniquely.
The ordering first compares levels and then compares words by length
and lexicographically. Every increasing relabelling of the levels
preserves and reflects it.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible.Name

variable {I J : Type}

def word : Name I → List (I × ℕ)
  | .base i φ => [(i,φ.number + 1)]
  | .arg t u => (t.level,0) :: (t.word ++ u.word)

theorem word_append {t u : Name I} {a b : List (I × ℕ)}
    (h : t.word ++ a = u.word ++ b) : t = u ∧ a = b := by
  induction t generalizing u a b with
  | base i φ =>
    cases u with
    | base j ψ =>
      simp only [word,List.cons_append,List.nil_append,List.cons.injEq,
        Prod.mk.injEq,Nat.add_right_cancel_iff] at h
      obtain ⟨⟨rfl,e⟩,rfl⟩ := h
      rw [Form.number_injective e]
      exact ⟨rfl,rfl⟩
    | arg u v => simp [word] at h
  | arg t t' ih ih' =>
    cases u with
    | base j ψ => simp [word] at h
    | arg u u' =>
      simp only [word,List.cons_append,List.append_assoc,List.cons.injEq] at h
      obtain ⟨rfl,h'⟩ := ih h.2
      obtain ⟨rfl,rfl⟩ := ih' h'
      exact ⟨rfl,rfl⟩

theorem word_injective : Function.Injective (word (I := I)) :=
  fun _ _ h => (word_append (a := []) (b := []) (by simpa using h)).1

theorem level_map (f : I → J) (t : Name I) : (t.map f).level = f t.level :=
  map_level f t

theorem word_map (f : I → J) (t : Name I) :
    (t.map f).word = t.word.map (fun a => (f a.1,a.2)) := by
  induction t with
  | base => rfl
  | arg _ _ ih jh => simp only [map,word,level_map,ih,jh,List.map_cons,List.map_append]

variable [LinearOrder I] [LinearOrder J]

def Before (t u : Name I) : Prop :=
  t.level < u.level ∨ (t.level = u.level ∧
    List.Shortlex (Prod.Lex (· < ·) (· < ·)) t.word u.word)

private abbrev token (a b : I × ℕ) : Prop := Prod.Lex (· < ·) (· < ·) a b

theorem before_wf [WellFoundedLT I] : WellFounded (Before (I := I)) := by
  have hw : WellFounded (token (I := I)) := wellFounded_lt.prod_lex wellFounded_lt
  have h := (wellFounded_lt (α := I)).prod_lex (List.Shortlex.wf hw)
  refine Subrelation.wf ?_ (InvImage.wf (fun t : Name I => (t.level,t.word)) h)
  intro t u he
  unfold InvImage
  exact Prod.lex_def.mpr he

theorem before_tri (t u : Name I) : t.Before u ∨ t = u ∨ u.Before t := by
  rcases lt_trichotomy t.level u.level with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases trichotomous_of (List.Shortlex token) t.word u.word with a | e | b
    · exact Or.inl (Or.inr ⟨h,a⟩)
    · exact Or.inr (Or.inl (word_injective e))
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm,b⟩))
  · exact Or.inr (Or.inr (Or.inl h))

private theorem lex_trans {a b c : List (I × ℕ)}
    (hab : List.Lex token a b) (hbc : List.Lex token b c) : List.Lex token a c := by
  induction hab generalizing c with
  | nil => cases hbc <;> exact .nil
  | rel h =>
    cases hbc with
    | rel h' => exact .rel (IsTrans.trans _ _ _ h h')
    | cons => exact .rel h
  | cons _ ih =>
    cases hbc with
    | rel h => exact .rel h
    | cons h => exact .cons (ih h)

theorem before_trans {t u v : Name I} (h : t.Before u) (g : u.Before v) : t.Before v := by
  rcases h with h | ⟨e,h⟩ <;> rcases g with g | ⟨d,g⟩
  · exact Or.inl (lt_trans h g)
  · exact Or.inl (h.trans_eq d)
  · exact Or.inl (e.trans_lt g)
  refine Or.inr ⟨e.trans d,?_⟩
  rw [List.shortlex_def] at h g ⊢
  rcases h with h | ⟨a,h⟩ <;> rcases g with g | ⟨b,g⟩
  · exact Or.inl (lt_trans h g)
  · exact Or.inl (h.trans_eq b)
  · exact Or.inl (a.trans_lt g)
  · exact Or.inr ⟨a.trans b,lex_trans h g⟩

theorem before_irrefl (t : Name I) : ¬ t.Before t := by
  rintro (e | ⟨_,e⟩)
  · exact lt_irrefl _ e
  · exact asymm e e

private theorem lex_map (f : I ↪o J) {a b : List (I × ℕ)}
    (hab : List.Lex token a b) :
    List.Lex token (a.map (fun x => (f x.1,x.2))) (b.map (fun x => (f x.1,x.2))) := by
  induction hab with
  | nil => exact .nil
  | cons _ ih => exact .cons ih
  | rel h =>
    apply List.Lex.rel
    simpa only [token,Prod.lex_def,f.lt_iff_lt,f.injective.eq_iff] using h

private theorem map_before (f : I ↪o J) {t u : Name I} (h : t.Before u) :
    (t.map f).Before (u.map f) := by
  simp only [Before,level_map,word_map,f.lt_iff_lt,f.injective.eq_iff,
    List.shortlex_def,List.length_map] at h ⊢
  exact h.imp_right fun ⟨e,h'⟩ =>
    ⟨e,h'.imp_right fun ⟨d,h''⟩ => ⟨d,lex_map f h''⟩⟩

theorem before_map (f : I ↪o J) (t u : Name I) :
    (t.map f).Before (u.map f) ↔ t.Before u := by
  refine ⟨fun h => ?_,map_before f⟩
  rcases before_tri t u with e | rfl | e
  · exact e
  · exact (before_irrefl _ h).elim
  · exact (before_irrefl _ (before_trans h (map_before f e))).elim

end Idempotent_Ultrafilters.Constructible.Name
