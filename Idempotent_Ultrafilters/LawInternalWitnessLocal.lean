module

public import Idempotent_Ultrafilters.LawInternalWitnessCode

/-! # Reflection of synchronized open checks by a single path -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Joint

open ForcingName Set Words Track Rel.Profile.Tag

variable {W : Set V} {r A X : Set ℕ} {f : ℕ → ℕ}

def tag (n : ℕ) := n+n+1
def Limit (_ j b : ℕ) := tag (tag (tag j)) < b

theorem limit_def (h : TransitiveZF W) {k} {n j b : Env k → ℕ}
    (_ : Number W n) (mj : Number W j) (mb : Number W b) :
    Definable W fun v => Limit (n v) (j v) (b v) := by
  have a := (plus h mj mj).succ h
  have c := (plus h a a).succ h
  exact (((plus h c c).succ h).mem mb).congr fun _ _ => nat_mem

private theorem accept_transfer {n j} {a b : Set ℕ}
    (h : ∀ i ≤ j, i ∈ a ↔ i ∈ b) (e : Accept r n j a) : Accept r n j b := by
  obtain ⟨c,m,d,v⟩ := e
  exact ⟨c,m,d,fun i hi => (h i (hi.le.trans d)).symm.trans (v i hi)⟩

private theorem move {n j b} {u v : Set ℕ}
    (l : Limit n j b) (a : ∀ i < b, i ∈ u ↔ i ∈ v)
    (e : Check r A X f n j u) : Check r A X f n j v := by
  obtain ⟨h,c,d,q,m,ms,g,t⟩ := e
  unfold Limit tag at l
  have ul (i : ℕ) (hi : i ≤ j) : i ∈ left u ↔ i ∈ left v :=
    a (i+i) (by omega)
  have ur (i : ℕ) (hi : i ≤ j) : i ∈ right u ↔ i ∈ right v :=
    a (i+i+1) (by omega)
  have x (i : ℕ) (hi : i ≤ j+j+1) : i ∈ left (left u) ↔ i ∈ left (left v) :=
    a ((i+i)+(i+i)) (by omega)
  have y (i : ℕ) (hi : i ≤ j+j+1) : i ∈ left (right u) ↔ i ∈ left (right v) :=
    a ((i+i)+(i+i)+1) (by omega)
  refine ⟨h,accept_transfer ul c,accept_transfer ur d,?_,m,ms,g,?_⟩
  · unfold Flip
    rw [← x _ (by omega),← y _ (by omega)]
    exact q
  intro i hi
  let p := f (Bases.cell i m)
  obtain ⟨hp,xp,yp⟩ := t i hi
  change p ≤ j at hp
  change p ≤ j ∧ Same p i _ ∧ Same p i _
  refine ⟨hp,?_,?_⟩
  · unfold Same
    rw [← x _ (by omega),← x _ (by omega)]
    exact xp
  · unfold Same
    rw [← y _ (by omega),← y _ (by omega)]
    exact yp

theorem joint_code (h : TransitiveZF W) (mr : r ∈ reals W) (ma : A ∈ reals W)
    (ms : X ∈ reals W) (mf : MapCode W f) :
    ∃ q ∈ reals W, ∀ u, GCode q u ↔ ∀ n, ∃ j, Check r A X f n j u := by
  apply gcode_of_local h (R := Limit) (check_def h mr ma ms mf) (limit_def h)
  · exact fun n j => ⟨_,Nat.lt_succ_self _⟩
  exact fun _ _ _ l _ _ a => ⟨move l a,move l (fun _ i => (a _ i).symm)⟩

theorem reflect (h : TransitiveZF W) (dc : DependentChoice W)
    (mr : r ∈ reals W) (ma : A ∈ reals W) (ms : X ∈ reals W) (mf : MapCode W f)
    {u : Set ℕ} (e : ∀ n, ∃ j, Check r A X f n j u) :
    ∃ v ∈ reals W, ∀ n, ∃ j, Check r A X f n j v := by
  obtain ⟨q,mq,test⟩ := joint_code h mr ma ms mf
  have body : Certificate.Body (reals W) u := by
    intro n
    have c : (u ∩ Iio n).Finite := (finite_Iio n).subset inter_subset_right
    exact ⟨_,Two.finite_real h c,fun i hi => ⟨fun a => a.1,fun a => ⟨a,hi⟩⟩⟩
  obtain ⟨v,mv,hv,_⟩ := Certificate.reflect h dc mq (reals_mem h) ((test _).mpr e) body
  exact ⟨v,mv,(test _).mp hv⟩

end Idempotent_Ultrafilters.Universe.Sample.Joint
