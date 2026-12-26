module

public import Idempotent_Ultrafilters.FragmentConstructible

/-! # Selecting elements by their least constructible presentations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Fragment

open ForcingName Set RelativeL

variable {M : Set V} {x y b : V}

def Select (M : Set V) (b x : V) :=
  x ∈ b ∧ ∀ y ∈ M, y ∈ b → x = y ∨ Earlier M x y

theorem Select.unique (h : TransitiveZF M) (mb : b ∈ M)
    (a : Select M b x) (d : Select M b y) : x = y := by
  have c := at_zf closed h
  by_contra ne
  have xy := (a.2 y (h.transitive mb d.1) d.1).resolve_left ne
  have yx := (d.2 x (h.transitive mb a.1) a.1).resolve_left (Ne.symm ne)
  exact ((xy.sound c).trans valid (yx.sound c)).ne rfl

theorem select_exists (h : TransitiveZF M) (hl : build M ∅ = M)
    (mb : b ∈ M) (ne : ∃ x, x ∈ b) : ∃ x, Select M b x := by
  have rep (x : V) (e : x ∈ b) : Seen M x :=
    key_exists h (hl.symm ▸ h.transitive mb e)
  let Q := fun a p => ∃ x ∈ b, Key a p x
  have ok (a p) (e : Q a p) : a.IsOrdinal ∧ PureSeed p := by
    obtain ⟨_,_,k⟩ := e
    exact valid _ _ _ k
  obtain ⟨w,hw⟩ := ne
  obtain ⟨a,_,p,_,d⟩ := rep _ hw
  obtain ⟨u,v,⟨x,hx,t⟩,f⟩ := Before.least ok ⟨a,p,w,hw,d⟩
  refine ⟨x,hx,fun y _ hy => or_iff_not_imp_left.mpr fun d => ?_⟩
  suffices c : Compare Key x y from ((rep _ hy).contains (at_zf closed h) c).1
  refine ⟨u,v,t,fun c r j => ?_⟩
  apply (f c r ⟨y,hy,j⟩).resolve_right
  rintro ⟨rfl,rfl⟩
  exact d (unique _ _ _ _ t j)

theorem select_test {n : ℕ} {f g : Env n → V} (a : Expr f) (d : Expr g) :
    Test fun N v => Select N (f v) (g v) := by
  apply (d.mem a).and
  apply allValue
  exact ((top n).mem a.weaken).imp
    ((d.weaken.eq (top n)).or (earlier d.weaken (top n)))

end Idempotent_Ultrafilters.Universe.Fragment
