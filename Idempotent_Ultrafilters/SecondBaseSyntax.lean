module

public import Idempotent_Ultrafilters.SecondSyntax

/-! # Quantifier-free syntax with finite parameter lists -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.System

variable {S : System}

theorem Base.empty (h : S.Base) : (∅ : Set S.Num) ∈ S.sets := by
  simpa using h.qf (P := fun i => ¬ i = i) (.neg (.eq .first .first))

theorem Expr.reify {f : S.Num → S.Num → S.Num} (h : S.Expr f) :
    ∃ u : List S.Num, ∀ v : List S.Num, u ⊆ v →
      ∃ t : Term, ∀ i j, t.eval S (j::i::v) = f i j := by
  induction h with
  | first => exact ⟨[],fun _ _ => ⟨.var 1,fun _ _ => rfl⟩⟩
  | second => exact ⟨[],fun _ _ => ⟨.var 0,fun _ _ => rfl⟩⟩
  | param a =>
    refine ⟨[a],fun v sub => ?_⟩
    obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp (sub (List.mem_singleton_self a))
    refine ⟨.var (k+2),fun _ _ => ?_⟩
    simp [Term.eval,List.getElem?_eq_getElem hk,eq]
  | next _ ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨u,fun v sub => ?_⟩
    obtain ⟨t,ht⟩ := hu v sub
    exact ⟨.succ t,fun i j => congrArg S.succ (ht i j)⟩
  | unary h _ ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨u,fun v sub => ?_⟩
    obtain ⟨t,ht⟩ := hu v sub
    exact ⟨.un h t,fun i j => congrArg (S.un h) (ht i j)⟩
  | binary h _ _ ih jh =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨w,hw⟩ := jh
    refine ⟨u ++ w,fun v sub => ?_⟩
    obtain ⟨s,hs⟩ := hu v (List.Subset.trans (List.subset_append_left _ _) sub)
    obtain ⟨t,ht⟩ := hw v (List.Subset.trans (List.subset_append_right _ _) sub)
    exact ⟨.bin h s t,fun i j => congrArg₂ (S.bin h) (hs i j) (ht i j)⟩

/-- Parameter supports permit changing indices when two predicates share an
assignment. The first two number slots remain reserved. -/
def Supported (S : System) (P : S.Num → S.Num → Prop) : Prop :=
  ∃ (u : List S.Num) (r : List (Set S.Num)), (∀ X ∈ r, X ∈ S.sets) ∧
    ∀ (v : List S.Num) (w : List (Set S.Num)), u ⊆ v → r ⊆ w →
      ∃ p : Form, Second.Matrix p ∧ ∀ i j, p.holds S (j::i::v) w ↔ P i j

variable {P Q : S.Num → S.Num → Prop}

theorem Supported.neg (hp : S.Supported P) : S.Supported fun i j => ¬ P i j := by
  obtain ⟨u,r,valid,f⟩ := hp
  refine ⟨u,r,valid,fun v w hv hw => ?_⟩
  obtain ⟨p,m,h⟩ := f v w hv hw
  exact ⟨p.neg,m.neg,fun i j => not_congr (h i j)⟩

theorem Supported.combine (hp : S.Supported P) (hq : S.Supported Q) :
    ∃ (u : List S.Num) (r : List (Set S.Num)), (∀ X ∈ r, X ∈ S.sets) ∧
    ∀ (v : List S.Num) (w : List (Set S.Num)), u ⊆ v → r ⊆ w →
      ∃ p q : Form, Second.Matrix p ∧ Second.Matrix q ∧
        (∀ i j, p.holds S (j::i::v) w ↔ P i j) ∧ (∀ i j, q.holds S (j::i::v) w ↔ Q i j) := by
  obtain ⟨u,r,hr,f⟩ := hp
  obtain ⟨t,s,hs,g⟩ := hq
  refine ⟨u ++ t,r ++ s,?_,fun v w hv hw => ?_⟩
  · intro X hx
    exact (List.mem_append.mp hx).elim (hr X) (hs X)
  obtain ⟨p,m,a⟩ := f v w (List.Subset.trans (List.subset_append_left _ _) hv)
    (List.Subset.trans (List.subset_append_left _ _) hw)
  obtain ⟨q,n,b⟩ := g v w (List.Subset.trans (List.subset_append_right _ _) hv)
    (List.Subset.trans (List.subset_append_right _ _) hw)
  exact ⟨p,q,m,n,a,b⟩

theorem Matrix.reify (hp : S.Matrix P) : S.Supported P := by
  induction hp with
  | eq s t =>
    obtain ⟨u,hu⟩ := s.reify
    obtain ⟨r,hr⟩ := t.reify
    refine ⟨u ++ r,[],by simp,fun v w hv _ => ?_⟩
    obtain ⟨a,ha⟩ := hu v (List.Subset.trans (List.subset_append_left _ _) hv)
    obtain ⟨b,hb⟩ := hr v (List.Subset.trans (List.subset_append_right _ _) hv)
    exact ⟨.eq a b,.eq a b,fun i j => by rw [Form.holds,ha,hb]⟩
  | @mem _ X t hx =>
    obtain ⟨u,hu⟩ := t.reify
    refine ⟨u,[X],by simpa using hx,fun v w hv hw => ?_⟩
    obtain ⟨a,ha⟩ := hu v hv
    obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp (hw (List.mem_singleton_self X))
    refine ⟨.mem a k,.mem a k,fun i j => ?_⟩
    simp [Form.holds,ha,List.getElem?_eq_getElem hk,eq]
  | neg _ ih => exact ih.neg
  | both _ _ ih jh =>
    obtain ⟨u,r,valid,f⟩ := ih.combine jh
    refine ⟨u,r,valid,fun v w hv hw => ?_⟩
    obtain ⟨p,q,m,n,a,b⟩ := f v w hv hw
    exact ⟨p.both q,.both m n,fun i j => and_congr (a i j) (b i j)⟩
  | either _ _ ih jh =>
    obtain ⟨u,r,valid,f⟩ := ih.combine jh
    refine ⟨u,r,valid,fun v w hv hw => ?_⟩
    obtain ⟨p,q,m,n,a,b⟩ := f v w hv hw
    exact ⟨p.or q,.neg (.both m.neg n.neg),fun i j =>
      (Form.holds_or _ _ _ _ _).trans (or_congr (a i j) (b i j))⟩

end Idempotent_Ultrafilters.Higher.Second.System
