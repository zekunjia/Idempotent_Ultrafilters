module

public import Idempotent_Ultrafilters.FragmentAbsolute
public import Idempotent_Ultrafilters.FragmentEval

/-!
# Codes for points defined from one pure parameter

A point code pairs a binary formula with a finite ordinal tree. Its
meaning is read in the specified set, not in the surrounding universe.
Only the syntax and evaluation certificates require a finite fragment.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

namespace Bounded

theorem code_inj {n : ℕ} {φ ψ : Formula n} : code φ = code ψ ↔ φ = ψ := by
  induction φ with
  | eq i j => cases ψ <;> simp [code,nat_inj.eq_iff,Fin.val_inj]
  | mem i j => cases ψ <;> simp [code,nat_inj.eq_iff,Fin.val_inj]
  | neg φ ih => cases ψ <;> simp [code,ih]
  | and φ χ ih jh => cases ψ <;> simp [code,ih,jh]
  | ex φ ih => cases ψ <;> simp [code,ih]

theorem Tag.pure {r : V} (e : Tag r) : PureSeed r := by
  induction e with
  | number i =>
    exact .ord (Nat.rec (motive := fun n => (nat n).IsOrdinal)
      ZFSet.isOrdinal_empty (fun _ h => ZFSet.isOrdinal_succ h) i)
  | pair _ _ ih jh => exact .pair ih jh

end Bounded

namespace Fragment

open Bounded Filter

variable {M : Set V} {W q x y : V} {k : ℕ}

def Point (W q x : V) :=
  x ∈ W ∧ ∃ p ∈ W, PureSeed p ∧ ∃ φ : Formula 2, q = ZFSet.pair (code φ) p ∧
    ∀ y ∈ W, φ.sat {z | z ∈ W} (Fin.cons y (fun _ : Fin 1 => p)) ↔ y = x

theorem Point.pure (p : Point W q x) : PureSeed q := by
  obtain ⟨_,_,_,hp,φ,rfl,_⟩ := p
  exact .pair (code_tag φ).pure hp

theorem Point.unique (p : Point W q x) (r : Point W q y) : x = y := by
  obtain ⟨hx,a,_,_,φ,rfl,f⟩ := p
  obtain ⟨_,b,_,_,ψ,e,g⟩ := r
  obtain ⟨u,rfl⟩ := ZFSet.pair_inj.mp e
  obtain rfl := code_inj.mp u
  exact (g x hx).mp ((f x hx).mpr rfl)

theorem Point.mem (c : Complete M) (hw : W ∈ M)
    (pair : ∀ a ∈ M, ∀ b ∈ M, ZFSet.pair a b ∈ M) (p : Point W q x) : q ∈ M := by
  obtain ⟨_,a,ha,_,φ,rfl,_⟩ := p
  exact pair _ (c.2.1.syntax_mem φ) _ (c.1 hw ha)

private def Witness (M : Set V) (W q x : V) :=
  x ∈ W ∧ ∃ p ∈ W, PureSeed p ∧ ∃ r ∈ M, (∃ φ : Formula 2, code φ = r) ∧
    q = ZFSet.pair r p ∧ ∃ s ∈ M, Tracks W s (fun _ : Fin 1 => p) ∧
      ∀ y ∈ W, Realizes M W r s y ↔ y = x

private theorem witness_iff (c : Complete M) (hw : W ∈ M) :
    Witness M W q x ↔ Point W q x := by
  constructor
  · rintro ⟨hx,p,hp,tree,_,_,⟨φ,rfl⟩,eq,s,ms,tr,d⟩
    refine ⟨hx,p,hp,tree,φ,eq,fun y hy => ?_⟩
    exact (c.2.1.realizes hw hy (fun _ => hp) ms tr φ (c.2.2 W hw 2 φ)).symm.trans (d y hy)
  · rintro ⟨hx,p,hp,tree,φ,eq,d⟩
    obtain ⟨s,ms,_,tr⟩ := c.2.1.has_tracks hw (v := fun _ : Fin 1 => p) (fun _ => hp)
    refine ⟨hx,p,hp,tree,_,c.2.1.syntax_mem φ,⟨φ,rfl⟩,eq,s,ms,tr,fun y hy => ?_⟩
    exact (c.2.1.realizes hw hy (fun _ => hp) ms tr φ (c.2.2 W hw 2 φ)).trans (d y hy)

private theorem singleton_tracks {w s p : Env k → V} (hw : Expr w) (hs : Expr s) (hp : Expr p) :
    Test fun _ v => Tracks (w v) (s v) (fun _ : Fin 1 => p v) := by
  have t : Test fun _ v => ∀ z ∈ w v, ZFSet.pair (nat 0) z ∈ s v ↔ z = p v := by
    apply ball hw
    exact (hs.weaken.relation (Expr.nat 0) (top k)).iff ((top k).eq hp.weaken)
  apply t.congr
  intro _ v _
  exact ⟨fun e i => by obtain rfl := Subsingleton.elim i 0; exact e,fun tr => tr 0⟩

theorem point {w q x : Env k → V} (hw : Expr w) (hq : Expr q) (hx : Expr x) :
    Test fun _ v => Point (w v) (q v) (x v) := by
  have test : Test fun M v => Witness M (w v) (q v) (x v) := by
    unfold Witness
    apply (hx.mem hw).and
    apply bex hw
    apply (top k).pure.and
    apply exValue
    apply (wellFormed (i := fun _ => 2) (Expr.nat 2) (top (k+1))).and
    apply (hq.weaken.weaken.eq ((top (k+1)).pair (top k).weaken)).and
    apply exValue
    apply (singleton_tracks hw.weaken.weaken.weaken (top (k+2)) (top k).weaken.weaken).and
    apply ball hw.weaken.weaken.weaken
    have y := top (k+3)
    exact (realizes hw.weaken.weaken.weaken.weaken (top (k+1)).weaken.weaken
      (top (k+2)).weaken y).iff (y.eq hx.weaken.weaken.weaken.weaken)
  apply test.congr'
  filter_upwards [complete,hw.closed] with M c e v hv using witness_iff c (e v hv)

end Fragment

end Idempotent_Ultrafilters.Universe
