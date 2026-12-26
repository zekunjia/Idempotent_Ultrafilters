module

public import Idempotent_Ultrafilters.ComparisonExactCode
public import Idempotent_Ultrafilters.TransferExtraComparison
public import Idempotent_Ultrafilters.FragmentFiltersAddition

/-! # Absolute tests on individual array codes -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Arrays.Serial

open ForcingName Set Words SeedCode

def even (d : Set ℕ) := {n | n+n ∈ d}
def odd (d : Set ℕ) := {n | n+n+1 ∈ d}

def hits (A Y d : Set ℕ) :=
  even (even d) = Y ∧ ∃ i, i ∈ odd (even d) ∧
    (mask A = mask (Bases.row (even (even (odd d))) i) ∨
     mask A = mask (Bases.row (odd (even (odd d))) i))

private theorem ev (A B : Set ℕ) : even (zip A B) = A := Set.ext (zip_even A B)
private theorem od (A B : Set ℕ) : odd (zip A B) = B := Set.ext (zip_odd A B)

theorem hits_iff {R : Words.Family} (A Y : Set ℕ) :
    (∃ d ∈ serials R, hits A Y d) ↔ Occurs R (mask A) true Y := by
  have e {I : Instance} (s : Solution I) :
      hits A Y (serial (Arrays.record s)) ↔ exhibits (Arrays.record s) A Y := by
    simp only [hits,serial,ev,od,Bases.row_pack,mem_ofPred_eq,labels_record,exhibits]
    rw [Arrays.record,readAt_graph]
    simp only [fields,real_inj.eq_iff]
  constructor
  · rintro ⟨_,⟨I,s,r,rfl⟩,d⟩
    exact ⟨I,s,r,(displays s A Y).mp ((e s).mp d)⟩
  · rintro ⟨I,s,r,u⟩
    exact ⟨_,⟨I,s,r,rfl⟩,(e s).mpr ((displays s A Y).mpr u)⟩

def supports (b : Bool) (X Y : Set ℕ) :=
  if b then X ⊆ Y else (X ∩ Y).Infinite

def checks (b : Bool) (A X d : Set ℕ) :=
  hits A (even (even d)) d ∧ supports b X (even (even d))

theorem check_iff {W : Set V} (hw : TransitiveZF W) {R : Words.Family} (d : Internal W R)
    (b : Bool) (A X : Set ℕ) :
    (∃ c ∈ serials R, checks b A X c) ↔
      ∃ Y ∈ reals W, Occurs R (mask A) true Y ∧ supports b X Y := by
  constructor
  · rintro ⟨c,t,p,q⟩
    have a := (hits_iff A _).mp ⟨c,t,p⟩
    obtain ⟨I,s,r,eq,_⟩ := a
    exact ⟨_,eq ▸ d.support hw I s r,(hits_iff A _).mp ⟨c,t,p⟩,q⟩
  · rintro ⟨Y,_,o,a⟩
    obtain ⟨c,t,p⟩ := (hits_iff A Y).mpr o
    exact ⟨c,t,by rw [checks,p.1]; exact ⟨p,a⟩⟩

open Fragment

variable {n : ℕ} {a b : Env n → Set ℕ} {i : Env n → ℕ}

private theorem coev (e : Fragment.Expr fun v => real (a v)) :
    Fragment.Expr fun v => real (even (a v)) := by
  apply by_digits
  have j := (Fragment.top n).num
  exact digit (add j j) e.weaken

private theorem cood (e : Fragment.Expr fun v => real (a v)) :
    Fragment.Expr fun v => real (odd (a v)) := by
  apply by_digits
  have j := (Fragment.top n).num
  exact digit (add j j).succ e.weaken

private theorem pull (e : Fragment.Expr fun v => real (a v))
    (j : Fragment.Expr fun v => nat (i v)) :
    Fragment.Expr fun v => real (Bases.row (a v) (i v)) := by
  apply by_digits
  have k := add j.weaken (Fragment.top n).num
  exact digit (add (mul k k) j.weaken) e.weaken

private theorem masks (e : Fragment.Expr fun v => real (a v))
    (f : Fragment.Expr fun v => real (b v)) :
    Fragment.Test fun _ v => mask (a v) = mask (b v) := by
  apply Fragment.Test.congr _ (fun _ _ _ => mask_eq.symm)
  apply Fragment.allNat
  have i := (Fragment.top n).num
  exact ((i.eq (.nat 0)).congr fun _ _ _ => nat_inj.eq_iff).neg.imp
    ((digit i e.weaken).iff (digit i f.weaken))

private theorem support_test (e : Fragment.Expr fun v => real (a v))
    (f : Fragment.Expr fun v => real (b v)) (t : Bool) :
    Fragment.Test fun _ v => supports t (a v) (b v) := by
  cases t
  · have u : Fragment.Test fun _ v => ∀ i : ℕ, ∃ j ∈ a v ∩ b v, i < j := by
      apply Fragment.allNat
      apply Fragment.exNat
      have j := (Fragment.top (n+1)).num
      have k := (Fragment.top n).num.weaken
      exact ((digit j e.weaken.weaken).and (digit j f.weaken.weaken)).and
        ((k.mem j).congr fun _ _ _ => nat_mem)
    apply u.congr
    intro _ v _
    exact ⟨fun h fin => by
      obtain ⟨k,hk⟩ := fin.bddAbove
      obtain ⟨j,hj,lt⟩ := h k
      exact lt.not_ge (hk hj),fun h => (show (a v ∩ b v).Infinite from h).exists_gt⟩
  · change Fragment.Test fun _ v => ∀ ⦃j⦄, j ∈ a v → j ∈ b v
    apply Fragment.allNat
    have j := (Fragment.top n).num
    exact (digit j e.weaken).imp (digit j f.weaken)

theorem checks_test {x : Env n → Set ℕ} (t : Bool)
    (e : Fragment.Expr fun v => real (a v)) (f : Fragment.Expr fun v => real (b v))
    (c : Fragment.Expr fun v => real (x v)) :
    Fragment.Test fun _ v => checks t (a v) (b v) (x v) := by
  apply Fragment.Test.and _ (support_test f (coev (coev c)) t)
  apply Fragment.Test.and
  · exact ((coev (coev c)).eq (coev (coev c))).congr fun _ _ _ => iff_of_true rfl rfl
  apply Fragment.exNat
  have i := (Fragment.top n).num
  have q := (coev (cood c)).weaken
  exact (digit i (cood (coev c)).weaken).and
    ((masks e.weaken (pull (coev q) i)).or (masks e.weaken (pull (cood q) i)))

end Idempotent_Ultrafilters.Universe.Arrays.Serial
