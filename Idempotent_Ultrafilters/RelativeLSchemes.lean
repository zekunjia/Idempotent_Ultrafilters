module

public import Idempotent_Ultrafilters.ReflectRelative
public import Idempotent_Ultrafilters.RelativeLOperations
public import Idempotent_Ultrafilters.UniverseCollects
public import Idempotent_Ultrafilters.SetFinite

/-!
# Set existence in a reflecting definable class

The outer model collects witnesses using the relativized formula.
Reflection supplies internal bounds and makes the selected subsets
definable over a set. No choice or transitivity of the reflecting
domains themselves is required.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.RelativeL

open ForcingName

structure Reflecting (M N : Set V) : Prop where
  ambient : TransitiveZF M
  sub : N ⊆ M
  trans : ∀ {a b : V}, a ∈ N → b ∈ a → b ∈ N
  test : ∀ {k : ℕ} {x : Env k → V}, Term M x → Definable M fun v => x v ∈ N
  reflect : ∀ {n : ℕ} (φ : Formula n) (X : V), X ∈ M → (∀ x ∈ X, x ∈ N) →
    ∃ Y ∈ N, X ⊆ Y ∧ (∀ z ∈ step Y, z ∈ N) ∧
      ∀ v : Env n, (∀ i, v i ∈ Y) → (φ.sat {x | x ∈ Y} v ↔ φ.sat N v)

namespace Reflecting

variable {M N : Set V} (r : Reflecting M N)

include r

/-- The members of an ambient set lying in the class are bounded by a
single set in the class. -/
theorem bound {X : V} (mx : X ∈ M) : ∃ Y ∈ N, ∀ x ∈ X, x ∈ N → x ∈ Y := by
  obtain ⟨B,mb,eb⟩ := (r.test (first M 0)).separate r.ambient mx
  obtain ⟨Y,my,sub,_⟩ := r.reflect (Formula.eq (0 : Fin 1) 0) B mb
    (fun x ex => ((eb x).mp ex).2)
  exact ⟨Y,my,fun x ex mx => sub ((eb x).mpr ⟨ex,mx⟩)⟩

theorem separates : Separate N := by
  intro n φ a ha X hx
  obtain ⟨P,mp,ep⟩ := finite_collection r.ambient (Set.finite_range a)
    (Set.range_subset_iff.mpr (fun i => r.sub (ha i)))
  let U := insert X (X ∪ P)
  have mu : U ∈ M := insert_mem r.ambient (r.sub hx)
    (Reflection.union_mem r.ambient (r.sub hx) mp)
  have su : ∀ z ∈ U, z ∈ N := by
    intro z hz
    rcases ZFSet.mem_insert_iff.mp hz with rfl|hz
    · exact hx
    rcases ZFSet.mem_union.mp hz with e|e
    · exact r.trans hx e
    obtain ⟨i,rfl⟩ := (ep z).mp e
    exact ha i
  obtain ⟨Y,_,inc,stepIn,abs⟩ := r.reflect φ U mu su
  have xy : X ⊆ Y := fun _ e => inc (ZFSet.mem_insert_of_mem _ (ZFSet.mem_union.mpr (.inl e)))
  have ay (i) : a i ∈ Y := inc (ZFSet.mem_insert_of_mem _
    (ZFSet.mem_union.mpr (.inr ((ep _).mpr ⟨i,rfl⟩))))
  have terms : Reflection.Terms {z | z ∈ Y} (fun _ : Env 1 => a) := fun i => Term.param (ay i)
  let P' (x : V) := x ∈ X ∧ φ.sat {z | z ∈ Y} (Fin.cons x a)
  have test : Definable {z | z ∈ Y} fun v : Env 1 => P' (v 0) :=
    ((first _ 0).mem (Term.param (inc (ZFSet.mem_insert _ _)))).and
      (Reflection.sat_def φ (terms.cons (first _ 0)))
  refine ⟨_,stepIn _ (sep_mem_step (P := P') test),fun x => ?_⟩
  simp only [ZFSet.mem_sep,P',← and_assoc,and_iff_right_of_imp (fun hz => xy hz)]
  exact and_congr_right fun hz =>
    abs _ (Definable.cons_mem (M := {z | z ∈ Y}) (xy hz) ay)

theorem collects : Collects N := by
  intro n φ a ha X hx he
  have params : Reflection.Terms M (fun _ : Env 2 => a) := fun i => Term.param (r.sub (ha i))
  have test : Definable M fun v : Env 2 => v 0 ∈ N ∧ Graph N φ a (v 1) (v 0) :=
    (r.test (first M 1)).and (Reflection.relative_sat r.sub r.test φ
      ((params.cons (first M 0).weaken).cons (first M 1)))
  have total (x) (ex : x ∈ X) : ∃ y ∈ M, y ∈ N ∧ Graph N φ a x y := by
    obtain ⟨y,my,e⟩ := he x ex
    exact ⟨y,r.sub my,my,e⟩
  obtain ⟨U,mu,cover⟩ := collect r.ambient (R := fun x y => y ∈ N ∧ Graph N φ a x y)
    test (r.sub hx) total
  obtain ⟨B,mb,inc⟩ := r.bound mu
  refine ⟨B,mb,fun x ex => ?_⟩
  obtain ⟨y,ey,my,e⟩ := cover x ex
  exact ⟨y,inc y ey my,e⟩

theorem replaces : Replaces N := replaces_of_collects r.trans r.separates r.collects

theorem power : ∀ X ∈ N, ∃ Y ∈ N, ∀ t, t ∈ Y ↔ t ∈ N ∧ t ⊆ X := by
  intro X hx
  obtain ⟨P,mp,ep⟩ := r.ambient.power X (r.sub hx)
  obtain ⟨B,mb,inc⟩ := r.bound mp
  let φ : Formula 2 := .neg (.ex (.and (.mem 0 1) (.neg (.mem 0 2))))
  obtain ⟨Y,my,ey⟩ := r.separates 1 φ (fun _ => X) (fun _ => hx) B mb
  refine ⟨Y,my,fun t => ?_⟩
  rw [ey]
  simp only [φ,Formula.sat,Fin.cons_zero,Fin.cons_one]
  constructor
  · rintro ⟨et,test⟩
    have mt := r.trans mb et
    exact ⟨mt,fun a ea => by_contra fun no => test ⟨a,r.trans mt ea,ea,no⟩⟩
  · rintro ⟨mt,sub⟩
    exact ⟨inc _ ((ep _).mpr ⟨r.sub mt,sub⟩) mt,fun ⟨_,_,ea,no⟩ => no (sub ea)⟩

end Reflecting

end Idempotent_Ultrafilters.Universe.RelativeL
