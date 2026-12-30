module

public import Idempotent_Ultrafilters.OrdinalRealMap

/-! # Factoring off one fixed parameter in a definability hull

Replace the extra parameter by a variable. Restricting both variables to
one sufficiently large layer produces a relation with no extra parameter.
Only the section at the original parameter has to be single-valued.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Fixed

open ForcingName Hierarchy Set

variable {M : Set V} {B x : V}

def params (M : Set V) (B : V) := insert B (seedParams M)

theorem includes (M : Set V) (B : V) : seedParams M ⊆ params M B :=
  subset_insert _ _

theorem numbers (h : TransitiveZF M) (B : V) : IncludesNumbers (params M B) :=
  ⟨includes _ _ (seed_numbers h).omega,fun n => includes _ _ ((seed_numbers h).small n)⟩

theorem section_rule (hx : x ∈ hullOf M (params M B)) :
    ∃ R : V → V → Prop, (∀ {n : ℕ} {a b : Env n → V},
      Expr M (seedParams M) a → Expr M (seedParams M) b →
      Named M (seedParams M) (fun v => R (a v) (b v))) ∧
    ∀ y ∈ M, R B y ↔ y = x := by
  classical
  obtain ⟨_,k,t,ht,φ,e⟩ := hx
  let f (z : V) (i : Fin k) := if t i = B then z else t i
  let R (z y : V) := φ.sat M (Fin.append (fun _ : Fin 1 => y) (f z))
  refine ⟨R,?_,?_⟩
  · intro n a b ha hb'
    have mem {l : ℕ} {g : Env l → V} (hg : Expr M (seedParams M) g) :
        Named M (seedParams M) (fun v => g v ∈ M) :=
      (hg.eq hg).congr fun v hv => iff_of_true rfl (hg.closed v hv)
    apply Named.instantiate Subset.rfl mem φ
      (e := fun v => Fin.append (fun _ : Fin 1 => b v) (f (a v)))
    intro i
    cases i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hb'
    | right i =>
      simp only [Fin.append_right,f]
      by_cases eq : t i = B
      · simp only [ite_eq_left eq]
        exact ha
      · simp only [ite_eq_right eq]
        exact Expr.param ⟨(ht i).1,(mem_insert_iff.mp (ht i).2).resolve_left eq⟩
  · have ef : f B = t := by
      funext i
      by_cases d : t i = B <;> simp [f,d]
    intro y hy
    unfold R
    rw [ef]
    exact (e (fun _ => y) (fun _ => hy)).symm

theorem section_hull (h : TransitiveZF M) (hb : B ∈ M)
    (hx : x ∈ hullOf M (params M B)) :
    ∃ F ∈ hullOf M (seedParams M), ∀ y ∈ M, ZFSet.pair B y ∈ F ↔ y = x := by
  obtain ⟨R,named,atB⟩ := section_rule hx
  obtain ⟨L,hl,c⟩ := bounded h (h.pairing _ hb _ hx.1)
  have bx := hl.transitive h c (ZFSet.mem_pair.mpr (Or.inl rfl))
  have xx := hl.transitive h c (ZFSet.mem_pair.mpr (Or.inr rfl))
  let T := top M (seedParams M)
  obtain ⟨F,hf,ef⟩ := relation_set h (hl.mem h) (hl.mem h) (R := R)
    (named (T 1) (T 0).weaken).forget
  refine ⟨F,hull_by_membership h hf ?_,?_⟩
  · have hn := layer_named (S := seedParams M) h (fun _ _ => seedParams.ordinal) hl
    have ht : Named M (seedParams M) (fun v : Env 1 =>
        ∃ a ∈ L, ∃ b ∈ L, R a b ∧ ZFSet.pair a b = v 0) := by
      apply (hull_expr hn).someIn h
      apply (hull_expr hn).someIn h
      exact (named (T 1).weaken (T 2)).and (((T 1).weaken.pair (T 2) h).eq (T 0).weaken.weaken)
    exact ht.congr fun _ _ => (ef _).symm
  · intro y hy
    rw [ef]
    constructor
    · rintro ⟨a,_,b,_,r,e⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
      exact (atB _ hy).mp r
    · rintro rfl
      exact ⟨B,bx,_,xx,(atB _ hy).mpr rfl,rfl⟩

def Reads (M : Set V) (B p x : V) : Prop :=
  x ∈ M ∧ ∃ F ∈ M, Presents M p F ∧ ∀ y ∈ M, ZFSet.pair B y ∈ F ↔ y = x

theorem Reads.unique (h : TransitiveZF M) {p y : V}
    (a : Reads M B p x) (b : Reads M B p y) : x = y := by
  obtain ⟨mx,F,_,f,e⟩ := a
  obtain ⟨_,G,_,g,d⟩ := b
  obtain rfl := Presents.unique h f g
  exact (d _ mx).mp ((e _ mx).mpr rfl)

theorem reads_named (h : TransitiveZF M) (hb : B ∈ M) {k : ℕ} {p x : Env k → V}
    (hp : Expr M (params M B) p) (hx : Expr M (params M B) x) :
    Named M (params M B) fun v => Reads M B (p v) (x v) := by
  let inst := numbers h B
  let T := top M (params M B)
  unfold Reads
  apply ((hx.eq hx).congr (fun v hv => iff_of_true rfl (hx.closed v hv))).and
  apply Named.someValue
  apply (OrdinalSeed.presentation_named h hp.weaken (T k)).and
  apply Named.allValue
  have b := Expr.param (n := k+2) (S := params M B) ⟨hb,mem_insert _ _⟩
  exact ((b.pair (T (k+1)) h).mem (T k).weaken).iff ((T (k+1)).eq hx.weaken.weaken)

theorem reads_iff (h : TransitiveZF M) (hb : B ∈ M) :
    x ∈ hullOf M (params M B) ↔ ∃ p ∈ M, p ∈ seedParams M ∧ Reads M B p x := by
  constructor
  · intro hx
    obtain ⟨F,hf,e⟩ := section_hull h hb hx
    obtain ⟨p,mp,sp,w⟩ := (presented h).mp hf
    exact ⟨p,mp,sp,hx.1,F,hf.1,w,e⟩
  · rintro ⟨p,mp,sp,mx,F,mf,w,e⟩
    have nf := ((presented h).mpr ⟨p,mp,sp,w⟩).2.mono (includes M B)
    have b := Expr.param (n := 1) (S := params M B) ⟨hb,mem_insert _ _⟩
    exact ⟨mx,((b.pair (top M (params M B) 0) h).mem
      (hull_expr ⟨mf,nf⟩)).congr fun v hv => e _ (hv 0)⟩

theorem visible (h : TransitiveZF M) (hb : B ∈ M) : Visible M (params M B) := by
  let inst := numbers h B
  have t := top M (params M B) 1
  have e := (OrdinalSeed.seed_param h t).and (reads_named h hb t (top M (params M B) 0).weaken)
  apply e.ex.congr
  intro v _
  simp only [Fin.cons_zero,drop_cons]
  exact (reads_iff h hb).symm

end Idempotent_Ultrafilters.Universe.Fixed
