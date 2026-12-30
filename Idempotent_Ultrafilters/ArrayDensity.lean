module

public import Idempotent_Ultrafilters.UniverseArrays
public import Idempotent_Ultrafilters.UniverseDiagonal

/-!
# Reading all ground reals from a family of arrays

Suppose that on each infinite ground reservoir some array realizes each
finite column pattern cofinally often. For a given ground real, take the
least sufficiently large column matching each initial segment. The range
is an internal reservoir on which every row eventually has the right bit.
Genericity then produces a single array whose row tests give that real.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V} {B : Mixed.Family} {r y : Set ℕ}

namespace ArrayDensity

private def agreement (y r : Set ℕ) (i : ℕ) : Set ℕ :=
  {k | Bases.cell i k ∈ y ↔ i ∈ r}

private theorem agreement_term (h : TransitiveZF M) (hr : r ∈ reals M)
    {k : ℕ} {a : Env k → Set ℕ} {i : Env k → ℕ} (ha : RealTerm M a) (hi : Number M i) :
    RealTerm M fun v => agreement (a v) r (i v) := by
  have t : RealTerm M (fun _ : Env (k+1) => r) := Term.param hr
  exact realAbstraction h (fun v n => Bases.cell (i v) n ∈ a v ↔ i v ∈ r)
    ((FilterTest.digit (numbered h hi.lift ((first M k).num h)) ha.weaken).iff
      (FilterTest.digit hi.lift t))

private def decidesRows (M : Set V) (B : Mixed.Family) (r X : Set ℕ) :=
  ∃ y ∈ reals M, y ∈ B ∧ ∀ i, (X \ agreement y r i).Finite

private theorem decidesRows_def (h : TransitiveZF M) (hb : family B ∈ M) (hr : r ∈ reals M) :
    Definable M fun v : Env 1 => decidesRows M B r (asReal (v 0)) := by
  unfold decidesRows
  apply exReal h
  have x := (first M 0).toReal h
  have a := (first M 1).toReal h
  apply ((a.mem (Term.param hb)).congr fun _ _ => mem_family).and
  apply allNat h
  exact almost_def h x.weaken.weaken (agreement_term h hr a.weaken ((first M 2).num h))

private theorem thinRows (h : TransitiveZF M) (hr : r ∈ reals M) (hy : y ∈ reals M)
    (p : Reservoir M) (d : ∀ m N : ℕ, ∃ k ∈ p.val, N < k ∧ ∀ i < m, Bases.cell i k ∈ y ↔ i ∈ r) :
    ∃ q ≤ p, ∀ i, (q.val \ agreement y r i).Finite := by
  let P (m k : ℕ) := k ∈ p.val ∧ m < k ∧ ∀ i < m, Bases.cell i k ∈ y ↔ i ∈ r
  have test : Diagonal.BinaryTest M P := by
    intro n a b ha hb
    have x : RealTerm M (fun _ : Env n => p.val) := Term.param p.mem
    have t : RealTerm M (fun _ : Env n => y) := Term.param hy
    apply (FilterTest.digit hb x).and
    apply ((ha.mem hb).congr fun _ _ => nat_mem).and
    apply allNat h
    have j := (first M n).num h
    exact ((j.mem ha.lift).congr fun _ _ => nat_mem).imp
      (FilterTest.digit hb.lift (agreement_term h hr t.weaken j))
  have he (m : ℕ) : ∃ k, P m k := d m m
  let f := Diagonal.pick he
  have hf (m : ℕ) : P m (f m) := Diagonal.pick_spec he m
  have hm : range f ∈ reals M := Diagonal.range_mem h
    (Diagonal.least h test he ((first M 1).num h))
  have hi : (range f).Infinite :=
    infinite_of_forall_exists_gt fun m => ⟨f m,mem_range_self _,(hf m).2.1⟩
  refine ⟨⟨range f,hm,hi⟩,Reservoir.of_subset ?_,?_⟩
  · rintro _ ⟨m,rfl⟩
    exact (hf m).1
  · intro i
    apply ((finite_Iic i).image f).subset
    rintro _ ⟨⟨m,rfl⟩,hn⟩
    exact ⟨m,le_of_not_gt (fun e => hn ((hf m).2.2 i e)),rfl⟩

end ArrayDensity

open ArrayDensity

theorem Generic.read_array (h : TransitiveZF M) (hb : family B ∈ M)
    (dense : ∀ X ∈ reals M, X.Infinite → ∃ y ∈ B, ∀ (r : Set ℕ) (m N : ℕ),
      ∃ k ∈ X, N < k ∧ ∀ i < m, Bases.cell i k ∈ y ↔ i ∈ r)
    {G : Set (Reservoir M)} (hg : Generic G) :
    ∀ r ∈ reals M, ∃ y ∈ B, ∀ i : ℕ, i ∈ r ↔ {k : ℕ | Bases.cell i k ∈ y} ∈ genericFamily G := by
  intro r hr
  have hd (p : Reservoir M) : ∃ q ≤ p, decidesRows M B r q.val := by
    obtain ⟨y,hy,d⟩ := dense _ p.mem p.inf
    have ym : y ∈ reals M := h.transitive hb (mem_family.mpr hy)
    obtain ⟨q,hq,e⟩ := thinRows h hr ym p (d r)
    exact ⟨q,hq,y,ym,hy,e⟩
  obtain ⟨p,hp,y,ym,hy,e⟩ := hg.hit h (decidesRows M B r) (decidesRows_def h hb hr) hd
  refine ⟨y,hy,fun i => ?_⟩
  have a : RealTerm M (fun _ : Env 0 => y) := Term.param ym
  have j : Number M (fun _ : Env 0 => i) := Term.param (nat_mem_model h i)
  have hm := (agreement_term h hr a j).closed Fin.elim0 (fun k => Fin.elim0 k)
  have hit := hg.contains hp hm (e i)
  constructor
  · intro hi
    simpa only [agreement,hi,iff_true] using hit
  · intro ht
    by_contra hi
    apply ((hg.free h).compl_iff ((hg.free h).subset ht)).mpr ht
    have eq : {k : ℕ | Bases.cell i k ∈ y}ᶜ = agreement y r i := by
      ext k
      simp [agreement,hi]
    rw [eq]
    exact hit

end Idempotent_Ultrafilters.Universe
