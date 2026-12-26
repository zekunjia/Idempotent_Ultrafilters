module

public import Idempotent_Ultrafilters.PlainRelative
public import Idempotent_Ultrafilters.UniverseArrays

/-! # Reading additive-basis records inside a real sort

Restricting the order at both ends lets us use the same notions of
coverage, eligibility and minimality as for the full real sort.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.BasisOrder

open ForcingName Bases Mixed Mixed.PlainRelationOn

variable {M : Set V} {R : OrderRel} {n r : ℕ} {J : Family}
  {X S A d t : Set ℕ}

def Restricted (M : Set V) (R : OrderRel) :=
  ∀ ⦃X Y⦄, R X Y → X ∈ reals M ∧ Y ∈ reals M

def Reports (M : Set V) (R : OrderRel) (X S : Set ℕ) :=
  ∃ d ∈ reals M, ∃ t ∈ reals M, Record R d t X ∧ Entry d t X S

theorem row_mem (h : TransitiveZF M) (hd : d ∈ reals M) (i : ℕ) : row d i ∈ reals M :=
  (array_row h hd (a := fun _ => i) (Term.param (nat_mem_model h i))).closed
    Fin.elim0 (fun j => Fin.elim0 j)

theorem entry_mem (h : TransitiveZF M) (hd : d ∈ reals M) (ht : t ∈ reals M)
    (e : Entry d t X S) : X ∈ reals M ∧ S ∈ reals M := by
  obtain ⟨i,rfl,rfl⟩ := e
  exact ⟨row_mem h hd i,row_mem h ht i⟩

private theorem member {a b : Tuple n r → ℕ} (ha : Numeric a) (hb : Numeric b) (i : Fin r) :
    PlainRelationOn J fun v => b v ∈ row (v.2 i) (a v) :=
  mem (((ha.add hb).mul (ha.add hb)).add ha) i

private theorem row_eq (i : Fin n) (d x : Fin r) :
    PlainRelationOn J fun v : Tuple n r => row (v.2 d) (v.1 i) = v.2 x := by
  have e : PlainRelationOn J fun v : Tuple n r => ∀ j, j ∈ row (v.2 d) (v.1 i) ↔ j ∈ v.2 x := by
    apply PlainRelationOn.allNat
    exact (member (Numeric.var i.succ) (Numeric.var 0) d).iff (mem (Numeric.var 0) x)
  exact e.congr fun _ _ => Set.ext_iff

theorem entry_on (d t x s : Fin r) :
    PlainRelationOn J fun v : Tuple n r => Entry (v.2 d) (v.2 t) (v.2 x) (v.2 s) := by
  unfold Entry
  apply PlainRelationOn.exNat
  exact (row_eq 0 d x).conj (row_eq 0 t s)

theorem basis_on (s : Fin r) :
    PlainRelationOn J fun v : Tuple n r => Basis (v.2 s) := by
  unfold Basis
  apply conj
  · apply PlainRelationOn.allNat
    apply PlainRelationOn.exNat
    exact member (Numeric.var 1) (Numeric.var 0) s
  apply conj
  · apply PlainRelationOn.allNat
    exact (member (Numeric.var 0) Numeric.zero s).neg
  apply conj
  · apply PlainRelationOn.allNat
    apply PlainRelationOn.allNat
    apply imp (lt (Numeric.var 0) (Numeric.var 1)).neg
    apply PlainRelationOn.allNat
    exact (member (Numeric.var 1) (Numeric.var 0) s).imp (member (Numeric.var 2) (Numeric.var 0) s)
  apply PlainRelationOn.allNat
  apply PlainRelationOn.allNat
  apply imp (member (Numeric.var 1) (Numeric.var 0) s)
  apply PlainRelationOn.exNat
  apply PlainRelationOn.allNat
  exact (member (Numeric.var 1) (Numeric.var 0) s).imp
    (member (Numeric.var 3) ((Numeric.var 2).add (Numeric.var 0)) s)

theorem below_on (s t : Fin r) :
    PlainRelationOn J fun v : Tuple n r => Below (v.2 s) (v.2 t) := by
  unfold Below
  apply PlainRelationOn.allNat
  apply PlainRelationOn.exNat
  apply PlainRelationOn.allNat
  exact (member (Numeric.var 1) (Numeric.var 0) s).imp (member (Numeric.var 2) (Numeric.var 0) t)

theorem positive_on (s a : Fin r) :
    PlainRelationOn J fun v : Tuple n r => Positive (v.2 s) (v.2 a) := by
  unfold Positive
  apply PlainRelationOn.allNat
  exact (member Numeric.zero (Numeric.var 0) s).imp (mem (Numeric.var 0) a)

theorem decides_on (s a : Fin r) :
    PlainRelationOn J fun v : Tuple n r => Decides (v.2 s) (v.2 a) := by
  unfold Decides
  apply disj (positive_on s a)
  apply PlainRelationOn.allNat
  exact (member Numeric.zero (Numeric.var 0) s).imp (mem (Numeric.var 0) a).neg

theorem covers_on (h : TransitiveZF M) (hs : Restricted M R) (hr : PlainOrderOn (reals M) R)
    (d t a : Fin r) : PlainRelationOn (reals M) fun v : Tuple n r =>
      Covers R (v.2 d) (v.2 t) (v.2 a) := by
  have test : PlainRelationOn (reals M) fun v : Tuple n r =>
      ∀ X ∈ reals M, (R X (v.2 a) ∨ X = v.2 a) ↔ ∃ S ∈ reals M, Entry (v.2 d) (v.2 t) X S := by
    apply allSet
    apply PlainRelationOn.iff ((hr.apply 0 a.succ).disj (same 0 a.succ))
    apply exSet
    exact entry_on d.succ.succ t.succ.succ 1 0
  apply test.congr
  intro v hv
  have inside := fun {Y U} (e : Entry (v.2 d) (v.2 t) Y U) => entry_mem h (hv d) (hv t) e
  constructor
  · intro c X _
    refine ⟨fun hx => ?_,fun ⟨S,_,e⟩ => (c X).mpr ⟨S,e⟩⟩
    obtain ⟨S,e⟩ := (c X).mp hx
    exact ⟨S,(inside e).2,e⟩
  · intro c X
    constructor
    · intro hx
      have mx := hx.elim (fun e => (hs e).1) (fun e => e.symm ▸ hv a)
      obtain ⟨S,_,e⟩ := (c X mx).mp hx
      exact ⟨S,e⟩
    · rintro ⟨S,e⟩
      exact (c X (inside e).1).mpr ⟨S,(inside e).2,e⟩

theorem checks_on (h : TransitiveZF M) (hr : PlainOrderOn (reals M) R)
    (d t x s : Fin r) : PlainRelationOn (reals M) fun v : Tuple n r =>
      Checks R (v.2 d) (v.2 t) (v.2 x) (v.2 s) := by
  unfold Checks
  apply conj (basis_on s)
  apply conj (decides_on s x)
  have test : PlainRelationOn (reals M) fun v : Tuple n r =>
      ∀ Y ∈ reals M, ∀ T ∈ reals M,
        Entry (v.2 d) (v.2 t) Y T → R Y (v.2 x) → Below (v.2 s) T := by
    apply allSet
    apply allSet
    exact (entry_on d.succ.succ t.succ.succ 1 0).imp
      ((hr.apply 1 x.succ.succ).imp (below_on s.succ.succ 0))
  exact test.congr fun _ hv => ⟨fun e Y _ T _ => e Y T,fun e Y T p =>
    have m := entry_mem h (hv d) (hv t) p
    e Y m.1 T m.2 p⟩

theorem record_on (h : TransitiveZF M) (hs : Restricted M R) (hr : PlainOrderOn (reals M) R)
    (d t a : Fin r) : PlainRelationOn (reals M) fun v : Tuple n r =>
      Record R (v.2 d) (v.2 t) (v.2 a) := by
  unfold Record
  apply conj (covers_on h hs hr d t a)
  have test : PlainRelationOn (reals M) fun v : Tuple n r =>
      ∀ X ∈ reals M, ∀ S ∈ reals M, Entry (v.2 d) (v.2 t) X S →
        Checks R (v.2 d) (v.2 t) X S ∧
        ∀ T ∈ reals M, Checks R (v.2 d) (v.2 t) X T → ¬ R T S := by
    apply allSet
    apply allSet
    apply imp (entry_on d.succ.succ t.succ.succ 1 0)
    apply conj (checks_on h hr d.succ.succ t.succ.succ 1 0)
    apply allSet
    exact (checks_on h hr d.succ.succ.succ t.succ.succ.succ 2 0).imp (hr.apply 0 1).neg
  apply test.congr
  intro v hv
  constructor
  · intro e X _ S _ p
    exact ⟨(e X S p).1,fun T _ => (e X S p).2 T⟩
  · intro e X S p
    obtain ⟨mx,ms⟩ := entry_mem h (hv d) (hv t) p
    obtain ⟨q,l⟩ := e X mx S ms p
    exact ⟨q,fun T r u => l T (hs u).1 r u⟩

theorem reports_on (h : TransitiveZF M) (hs : Restricted M R) (hr : PlainOrderOn (reals M) R)
    (x s : Fin r) : PlainRelationOn (reals M) fun v : Tuple n r =>
      Reports M R (v.2 x) (v.2 s) := by
  unfold Reports
  apply exSet
  apply exSet
  exact (record_on h hs hr 1 0 x.succ.succ).conj (entry_on 1 0 x.succ.succ s.succ.succ)

end Idempotent_Ultrafilters.Universe.BasisOrder
