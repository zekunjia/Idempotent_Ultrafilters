module

public import Idempotent_Ultrafilters.LawBorelCode
public import Idempotent_Ultrafilters.UniversePaths

/-!
# Reflecting the intersection of a coded countable open test and a compact body

In the graph of approximants, a step both increases the length of the
current prefix and settles the next open test by a single word.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample

open ForcingName Set Words Track

namespace Certificate

variable {W : Set V} {r : Set ℕ} {K : Mixed.Family}

noncomputable def index (x : V) := num (leftPart x)
noncomputable def len (x : V) := num (leftPart (rightPart x))
noncomputable def bits (x : V) := asReal (rightPart (rightPart x))

def Step (r : Set ℕ) (x y : V) :=
  index y = index x + 1 ∧ index x < len x ∧ len x ≤ len y ∧
  (∀ i < len x, i ∈ bits x ↔ i ∈ bits y) ∧
  ∃ c, Bases.cell (index x) c ∈ r ∧ size c ≤ len x ∧
    ∀ i < size c, i ∈ bits x ↔ entry c i = 1

theorem step_def (h : TransitiveZF W) (mr : r ∈ reals W) :
    Definable W fun v : Env 2 => Step r (v 0) (v 1) := by
  have x := first W 1
  have y := Term.var W (1 : Fin 2)
  have n := (x.leftPart h).num h
  have lx := ((x.rightPart h).leftPart h).num h
  have ly := ((y.rightPart h).leftPart h).num h
  have ax := ((x.rightPart h).rightPart h).toReal h
  have ay := ((y.rightPart h).rightPart h).toReal h
  apply (eqNat ((y.leftPart h).num h) (n.succ h)).and
  apply ((n.mem lx).congr fun _ _ => nat_mem).and
  apply (Diagonal.le lx ly).and
  apply Definable.and
  · apply allNat h
    have i := (first W 2).num h
    exact ((i.mem lx.lift).congr fun _ _ => nat_mem).imp
      ((FilterTest.digit i ax.weaken).iff (FilterTest.digit i ay.weaken))
  apply exNat h
  have c := (first W 2).num h
  apply (FilterTest.digit (numbered h n.lift c) (A := fun _ => r) (Term.param mr)).and
  apply (Diagonal.le (size_def h c) lx.lift).and
  apply allNat h
  have i := (first W 3).num h
  apply ((i.mem (size_def h c.lift)).congr fun _ _ => nat_mem).imp
  exact (FilterTest.digit i ax.weaken.weaken).iff
    (((entry_def h c.lift i).eq (Term.param (nat_mem_model h 1))).congr fun _ _ => nat_inj.eq_iff)

def Body (K : Mixed.Family) (A : Set ℕ) :=
  ∀ n : ℕ, ∃ B ∈ K, ∀ i < n, i ∈ B ↔ i ∈ A

theorem reflect (h : TransitiveZF W) (dc : DependentChoice W)
    (mr : r ∈ reals W) (mk : family K ∈ W) {A : Set ℕ}
    (code : GCode r A) (body : Body K A) :
    ∃ B ∈ reals W, GCode r B ∧ Body K B := by
  obtain ⟨U,mu,eu⟩ := cross_mem h h.infinity mk
  obtain ⟨V₀,mv,ev⟩ := cross_mem h h.infinity mu
  choose c hit read using code
  let l (n : ℕ) := max (n+1) ((Finset.range (n+1)).sup fun i => size (c i))
  have large (n) : n < l n := Nat.lt_of_succ_le (le_max_left _ _)
  have bound (n) : size (c n) ≤ l n :=
    (Finset.le_sup (f := fun i => size (c i))
      (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans (le_max_right _ _)
  have grow (n) : l n ≤ l (n+1) := max_le_max (Nat.le_succ _)
    (Finset.sup_mono (Finset.range_mono (Nat.le_succ _)))
  choose B mb d using body
  let f (n : ℕ) := ZFSet.pair (nat n) (ZFSet.pair (nat (l n)) (real (B (l n))))
  have mf (n) : f n ∈ V₀ := (ev _).mpr ⟨_,nat_mem_omega _,_,
    (eu _).mpr ⟨_,nat_mem_omega _,_,mem_family.mpr (mb _),rfl⟩,rfl⟩
  have edge (n) : Step r (f n) (f (n+1)) := by
    simp only [Step,f,index,len,bits,leftPart_pair,rightPart_pair,num_nat,asReal_real]
    exact ⟨trivial,large n,grow n,fun i hi =>
      (d _ i hi).trans (d _ i (hi.trans_le (grow n))).symm,c n,hit n,bound n,
      fun i hi => (d _ i (hi.trans_le (bound n))).trans (read _ i hi)⟩
  obtain ⟨s,ms,s0,state,step⟩ := internal_path_of_definable h dc mv (step_def h mr) mf edge
  have mi (n : ℕ) : index (s n) = n := by
    induction n with
    | zero => simp [s0,index,f]
    | succ n ih => rw [(step n).1,ih]
  have room (n) : n < len (s n) := by simpa only [mi] using (step n).2.1
  have live (n) : bits (s n) ∈ K := by
    obtain ⟨_,_,z,mz,e⟩ := (ev _).mp (state n)
    obtain ⟨_,_,u,mu,e'⟩ := (eu _).mp mz
    obtain ⟨Z,zK,rfl⟩ := mem_family_iff.mp mu
    simpa only [bits,← e,← e',rightPart_pair,asReal_real] using zK
  let Y := {i | i ∈ bits (s i)}
  have my : Y ∈ reals W := by
    have j := (first W 0).num h
    have u := Diagonal.term h ms j
    exact (realAbstraction h (fun _ : Env 0 => fun i => i ∈ bits (s i))
      (FilterTest.digit j (((u.rightPart h).rightPart h).toReal h))).closed
      Fin.elim0 (fun i => Fin.elim0 i)
  have move (i a b : ℕ) (ab : a ≤ b) (hi : i < len (s a)) :
      i < len (s b) ∧ (i ∈ bits (s a) ↔ i ∈ bits (s b)) := by
    induction b,ab using Nat.le_induction with
    | base => exact ⟨hi,Iff.rfl⟩
    | succ b _ ih =>
      exact ⟨ih.1.trans_le (step b).2.2.1,ih.2.trans ((step b).2.2.2.1 i ih.1)⟩
  have link (i n : ℕ) (hi : i < len (s n)) : i ∈ Y ↔ i ∈ bits (s n) := by
    rcases le_total i n with e|e
    · exact (move i i n e (room i)).2
    exact (move i n i e hi).2.symm
  refine ⟨Y,my,fun n => ?_,fun n => ⟨_,live n,fun i hi => (link i n (hi.trans (room n))).symm⟩⟩
  obtain ⟨k,hk,le,bit⟩ := (step n).2.2.2.2
  rw [mi] at hk
  exact ⟨k,hk,fun i hi => (link i n (hi.trans_le le)).trans (bit i hi)⟩

end Certificate

open MeasureTheory

theorem body_iff {K : Mixed.Family} {z : Law.Sample} :
    z ∈ Dyadic.samples (Dyadic.weave numbers) K ↔
      Certificate.Body K (Rel.Profile.Tag.raw z) := by
  rw [Dyadic.samples,mem_preimage,Dyadic.body,mem_iInter]
  refine forall_congr' fun n => ?_
  constructor
  · rintro ⟨A,ma,a⟩
    exact ⟨A,ma,fun i hi => a ⟨i,hi⟩⟩
  rintro ⟨A,ma,a⟩
  exact ⟨A,ma,fun i => a i.val i.isLt⟩

/-- In particular the coded trace of a conull region cannot be empty
inside any positive internally coded compact body. -/
theorem on_compact {W : Set V} {r : Set ℕ} {K : Mixed.Family}
    {ν : ProbabilityMeasure Law.Sample} (h : TransitiveZF W) (dc : DependentChoice W)
    (mr : r ∈ reals W) (large : ν.toMeasure (region r) = 1) (mk : family K ∈ W)
    (pos : ν.toMeasure (Dyadic.samples (Dyadic.weave numbers) K) ≠ 0) :
    ∃ z ∈ Dyadic.samples (Dyadic.weave numbers) K, z ∈ region r ∧
      Rel.Profile.Tag.raw z ∈ reals W := by
  have e := (mem_ae_iff_prob_eq_one (μ := ν.toMeasure)
    (region_gdelta r).measurableSet).mpr large
  by_contra no
  apply pos
  apply measure_mono_null _ (mem_ae_iff.mp e)
  intro z hz mz
  obtain ⟨A,ma,code,body⟩ := Certificate.reflect h dc mr mk mz (body_iff.mp hz)
  obtain ⟨y,rfl⟩ := Rel.Profile.Tag.raw_onto A
  exact no ⟨y,body_iff.mpr body,code,ma⟩

end Idempotent_Ultrafilters.Universe.Sample
