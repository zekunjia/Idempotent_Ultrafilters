module

public import Idempotent_Ultrafilters.FragmentOrder

/-!
# An absolute class well-order of finite ordinal trees

Independence of the container gives an absolute comparison. The least
element theorem also works on collections not known to be bounded by a
single set: a countable descending sequence would itself have a bound.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

namespace SeedOrder

variable {T x y z : V}

def Absolute (x y : V) := ∃ T : V, T.IsTransitive ∧ Whole T x y

theorem absolute_iff (ht : T.IsTransitive) (hx : x ∈ T) (hy : y ∈ T) :
    Absolute x y ↔ Whole T x y := by
  refine ⟨?_,fun p => ⟨T,ht,p⟩⟩
  rintro ⟨U,hu,e⟩
  obtain ⟨xu,yu⟩ := (whole U).inside e
  exact (whole_agree hu ht xu yu hx hy).mp e

private theorem bound (B : V) : ∃ T : V, T.IsTransitive ∧ B ⊆ T := by
  let s := Nat.rec (motive := fun _ => V) B (fun _ t => ZFSet.sUnion t)
  have mem (n : ℕ) : s n ∈ ZFSet.range s := ZFSet.mem_range.mpr ⟨n,rfl⟩
  refine ⟨ZFSet.sUnion (ZFSet.range s),?_,fun _ hx => ZFSet.mem_sUnion.mpr ⟨_,mem 0,hx⟩⟩
  intro x hx y hy
  obtain ⟨u,hu,e⟩ := ZFSet.mem_sUnion.mp hx
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hu
  exact ZFSet.mem_sUnion.mpr ⟨_,mem (i+1),ZFSet.mem_sUnion.mpr ⟨x,e,hy⟩⟩

namespace Absolute

theorem refl (p : PureSeed x) : Absolute x x := by
  obtain ⟨T,ht,b⟩ := bound ({x} : V)
  exact ⟨T,ht,contains (fun _ e _ d => ht.subset_of_mem e d) p (b (ZFSet.mem_singleton.mpr rfl))⟩

theorem pure (e : Absolute x y) : PureSeed x ∧ PureSeed y := by
  obtain ⟨T,_,n,p⟩ := e
  have aux (i) : ∀ a, stage T i a a → PureSeed a := by
    induction i with
    | zero => exact fun _ q => .ord q.2.2.1
    | succ i ih =>
      intro a q
      rcases next_diag.mp q with old|⟨_,_,u,_,v,_,rfl,hu,hv⟩
      · exact ih _ old
      · exact .pair (ih _ hu) (ih _ hv)
  have d := (ordered T n).diag p
  exact ⟨aux _ _ d.1,aux _ _ d.2⟩

theorem diag : Absolute x x ↔ PureSeed x := ⟨fun e => e.pure.1,refl⟩

theorem antisymm (xy : Absolute x y) (yx : Absolute y x) : x = y := by
  obtain ⟨T,ht,e⟩ := xy
  obtain ⟨hx,hy⟩ := (whole T).inside e
  exact (whole T).antisymm e ((absolute_iff ht hy hx).mp yx)

theorem trans (xy : Absolute x y) (yz : Absolute y z) : Absolute x z := by
  obtain ⟨T,ht,e⟩ := xy
  obtain ⟨U,hu,d⟩ := yz
  obtain ⟨hx,hy⟩ := (whole T).inside e
  have hz := ((whole U).inside d).2
  have t := ht.union hu
  have tx : x ∈ T ∪ U := ZFSet.mem_union.mpr (Or.inl hx)
  have ty : y ∈ T ∪ U := ZFSet.mem_union.mpr (Or.inl hy)
  have tz : z ∈ T ∪ U := ZFSet.mem_union.mpr (Or.inr hz)
  exact ⟨_,t,(whole (T ∪ U)).trans ((absolute_iff t tx ty).mp ⟨T,ht,e⟩)
    ((absolute_iff t ty tz).mp ⟨U,hu,d⟩)⟩

theorem least (A : Set V) (ha : ∀ x ∈ A, PureSeed x) (ne : A.Nonempty) :
    ∃ x ∈ A, ∀ y ∈ A, Absolute x y := by
  classical
  by_contra hn
  have step (i : A) : ∃ j : A, ¬ Absolute i.val j.val := by
    by_contra! h
    exact hn ⟨_,i.property,fun y hy => h ⟨y,hy⟩⟩
  obtain ⟨a,ea⟩ := ne
  let f := Nat.rec (motive := fun _ => A) ⟨a,ea⟩ (fun _ i => (step i).choose)
  let s (n : ℕ) := (f n).val
  obtain ⟨T,ht,b⟩ := bound (ZFSet.range s)
  have mem (n : ℕ) : s n ∈ T := b (ZFSet.mem_range.mpr ⟨n,rfl⟩)
  have d (x) (hx : x ∈ Set.range s) : Whole T x x := by
    obtain ⟨n,rfl⟩ := hx
    exact (absolute_iff ht (mem n) (mem n)).mp (refl (ha _ (f n).property))
  obtain ⟨_,⟨n,rfl⟩,m⟩ := (whole T).least (Set.range s) d (Set.range_nonempty s)
  exact (step (f n)).choose_spec ⟨T,ht,m _ ⟨n+1,rfl⟩⟩

theorem total (hx : PureSeed x) (hy : PureSeed y) : Absolute x y ∨ Absolute y x := by
  obtain ⟨z,hz,m⟩ := least {x,y} (by simp [hx,hy]) ⟨x,by simp⟩
  rcases Set.mem_insert_iff.mp hz with rfl|h
  · exact Or.inl (m y (by simp))
  · obtain rfl := Set.mem_singleton_iff.mp h
    exact Or.inr (m x (by simp))

end Absolute

end SeedOrder

namespace Fragment

open Filter

theorem Expr.absolute {n : ℕ} {x y : Env n → V} (hx : Expr x) (hy : Expr y) :
    Test fun _ v => SeedOrder.Absolute (x v) (y v) := by
  have cover : Test fun M v => ∃ T ∈ M, T.IsTransitive ∧ x v ∈ T ∧ y v ∈ T := by
    apply exValue
    exact (top n).transitive.and ((hx.weaken.mem (top n)).and (hy.weaken.mem (top n)))
  have ev := cover.transfer fun _ h v hv => by
    obtain ⟨T,mt,tx,ty,ht⟩ := transitive_container h
      (at_zf hx.closed h v hv) (at_zf hy.closed h v hv)
    exact ⟨T,mt,fun _ e _ => ht _ e _,tx,ty⟩
  apply (exValue (fun _ v T => T.IsTransitive ∧ SeedOrder.Whole T (x v) (y v))
    ((top n).transitive_whole hx.weaken hy.weaken)).congr'
  filter_upwards [ev] with M h v hv
  obtain ⟨T,mt,ht,tx,ty⟩ := h v hv
  exact ⟨fun ⟨U,_,hu,e⟩ => ⟨U,hu,e⟩,fun e => ⟨T,mt,ht,(SeedOrder.absolute_iff ht tx ty).mp e⟩⟩

theorem Expr.pure {n : ℕ} {x : Env n → V} (a : Expr x) :
    Test fun _ v => PureSeed (x v) :=
  (a.absolute a).congr fun _ _ _ => SeedOrder.Absolute.diag

end Fragment

end Idempotent_Ultrafilters.Universe
