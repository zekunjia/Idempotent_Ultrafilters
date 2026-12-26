module

public import Idempotent_Ultrafilters.ArithmeticMinimalRules

/-!
# Detection before invoking any choice rule

The only induction matrices are numerical equations or implications
between such equations and negations. Unboundedness is expressed by
the tail enumerated from the successor of the bound.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Minimal.Resources

open Henkin Search Term CoreSearch

variable {L : Logic} (k : Resources L) {Γ : Ctx} {H : List (Form Γ)}
  {u : Var Γ F} {v : Var Γ R}

include k

theorem hold_zero (f : Term Γ R) (i : Term Γ N) (a : L.derives H (isZero ((scan f).app i))) :
    L.derives H (isZero ((scan f).app i.succ)) := by
  apply L.classical
  have d : L.derives ((isZero ((scan f).app i.succ)).neg::H) (isZero (f.app i)).neg :=
    L.intro (L.mp (L.add L.first) (k.trans (k.advance_scan f i) (k.hit L.first _)))
  exact L.mp L.first (k.trans (k.advance_scan f i) (k.trans (k.miss d _) (L.add a)))

theorem tail (j : Var Γ N) (a : L.derives H (isZero (app (.var v) (.var j)))) :
    L.derives H (.all N (isZero ((scan (.var (.succ v))).app
      (add (.succ (.var (.succ j))) (.var .zero))))) := by
  let f : Term (N::Γ) R := .var (.succ v)
  let b : Term (N::Γ) N := .succ (.var (.succ j))
  let i : Term (N::Γ) N := .var .zero
  let p := isZero ((scan f).app (add b i))
  apply k.induct p (.eq ..)
  · exact k.trans (k.arg (k.equation (.recZero (.succ (.var j)) inc)) (scan (.var v)))
      (k.trans (k.advance_scan (.var v) (.var j)) (k.hit a _))
  have e : L.derives (p::up H N) (.eq (add b i.succ) (add b i).succ) :=
    k.trans (k.equation (.recStep b inc i)) (k.trans
      (k.atNum (.beta (.lam (.succ (.var .zero))) i) _)
      (k.equation (.beta (.succ (.var .zero)) (add b i))))
  exact k.trans (k.arg e (scan f)) (k.hold_zero f (add b i) L.first)

theorem unchanged (v : Var Γ R) (d : L.derives H (hasZero v).neg) :
    L.derives H (forever v) := by
  let i : Term (N::Γ) N := .var .zero
  let f : Term (N::Γ) R := .var (.succ v)
  let p : Form (N::Γ) := .eq ((scan f).app i) one
  apply k.induct p (.eq ..)
  · exact k.trans (k.scan_at (.var v) zero) (k.equation (.recZero ..))
  have r : L.derives (up H N) (hasZero (.succ v)).neg :=
    L.subst d fun v => .var (.succ v)
  have s : L.derives (p::up H N) (isZero (f.app i)).neg :=
    L.intro (L.mp (L.add (L.add r)) (L.witness k.num i L.first))
  exact k.trans (k.advance_scan f i) (k.trans (k.miss s _) L.first)

theorem barred (x : Term Γ R) (i : Term Γ N) (a : L.derives H (isZero (x.app i)))
    (b : L.derives H (isZero ((opposite x).app i))) : L.derives H .bot := by
  have e : L.derives H (.eq ((opposite x).app i) (CoreSearch.flip ((x.wk.inst i).app i))) :=
    k.equation (.beta (CoreSearch.flip (x.wk.app (.var .zero))) i)
  rw [drop_wk] at e
  have w : L.derives H (.eq (CoreSearch.flip (x.app i)) (CoreSearch.flip zero)) :=
    k.congr a (CoreSearch.flip (.var .zero))
  exact L.mp k.nonzero (k.trans (k.sym (k.trans e (k.trans w (k.equation (.recZero ..))))) b)

theorem far (r : L.derives H (requirements u)) (x : Term Γ R)
    (d : L.derives H (mem (.var u) x)) (j : Term Γ N) : L.derives H (later x j) := by
  have h : L.derives H (.ex N (isZero ((x.wk.wk.subst (Subst.lift (Subst.single j))).app
      (add j.wk.succ (.var .zero))))) :=
    L.spec k.num j (L.mp (L.spec k.real x (L.right r)) d)
  rwa [drop_middle] at h

/-- Only numerical observations of the chosen alternative are required.
In particular there is no need to replace equal functions inside a
type-two argument. -/
structure Tests (D : Logic) where
  premise : ∀ {Δ : Ctx}, Var Δ F → Form Δ
  shift : ∀ {Δ τ} (u : Var Δ F), (premise u).wk (τ := τ) = premise (.succ u)
  offset : ∀ {Δ J} {a : Var Δ F}, D.derives J (premise a) → ∀ x,
    D.derives J (mem (.var a) x) → ∀ j, D.derives J (later x j)
  alternative : ∀ {Δ J} {a : Var Δ F}, D.derives J (premise a) → ∀ v : Var Δ R,
    D.derives J (detected a v).neg →
    ∃ y, D.derives J (mem (.var a) y) ∧
      ∀ {K : List (Form (N::Δ))} (i : Term (N::Δ) N),
        D.derives K (isZero ((scan (.var (.succ v))).app i)) →
        D.derives K (isZero (y.wk.app i)) → D.derives K .bot

def offsetTests : Tests L where
  premise := requirements
  shift _ := rfl
  offset := k.far
  alternative r a d :=
    ⟨opposite (scan (.var a)),L.mp (L.spec k.real (scan (.var a)) (L.left r)) d,
      fun {_} i => k.barred (scan (.var (.succ a))) i⟩

omit k in
theorem Tests.weaken (s : Tests L) {τ : Ty} (r : L.derives H (s.premise u)) :
    L.derives (up H τ) (s.premise (.succ u)) := by
  rw [← s.shift]
  exact L.subst r (fun a => .var (.succ a))

theorem detect (s : Tests L) (r : L.derives H (s.premise u)) (v : Var Γ R) :
    L.derives H ((detected u v).iff (hasZero v)) := by
  apply L.conj
  · apply L.intro
    apply L.classical
    apply L.obtain k.num (s.offset (J := (hasZero v).neg::detected u v::H)
      (L.add (L.add r)) (scan (.var v)) (L.add L.first) zero)
    have d : L.derives (up ((hasZero v).neg::detected u v::H) N) (hasZero (.succ v)).neg :=
      L.hyp (List.mem_map.mpr ⟨_,List.mem_cons_self ..,rfl⟩)
    have g := L.spec k.num (add one (.var .zero)) (k.unchanged _ d)
    exact L.mp k.nonzero (k.trans (L.add (k.sym g)) L.first)
  · apply L.intro
    apply L.obtain k.num L.first
    let H' := isZero (app (.var (.succ (τ := N) v)) (.var .zero)) :: up (hasZero v::H) N
    have r' : L.derives H' (s.premise (.succ u)) :=
      L.add (s.weaken (L.add (q := hasZero v) r))
    apply L.classical
    let H'' := (detected (.succ u) (.succ v)).neg::H'
    obtain ⟨x,d,b⟩ := s.alternative (J := H'') (L.add r') (.succ v) L.first
    apply L.obtain k.num (s.offset (L.add r') x d (.var .zero))
    have g : L.derives (up H'' N) (isZero
        (app (.var (.succ (.succ v))) (.var (.succ .zero)))) :=
      L.hyp (List.mem_map.mpr ⟨_,List.mem_cons_of_mem _ (List.mem_cons_self ..),rfl⟩)
    exact b (add (succ (.var (.succ .zero))) (.var .zero))
      (L.add (L.spec k.num (.var .zero) (k.tail (.succ .zero) g))) L.first

/-- The two filter clauses suffice to identify a numerical atom with
the existential zero test. This step is independent of choice. -/
theorem equivalence (r : L.derives H (requirements u)) (v : Var Γ R) :
    L.derives H ((detected u v).iff (hasZero v)) :=
  k.detect k.offsetTests r v

end Idempotent_Ultrafilters.Higher.Lambda.Minimal.Resources
