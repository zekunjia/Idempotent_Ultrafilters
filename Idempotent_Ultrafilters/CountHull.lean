module

public import Idempotent_Ultrafilters.ReflectRelative
public import Idempotent_Ultrafilters.UniverseSmallUnion
public import Idempotent_Ultrafilters.InnerSmallBase
public import Idempotent_Ultrafilters.UniverseChoice

/-!
# Countable elementary hulls for individual membership formulas

Inside a transitive model of dependent choice, a countable set of parameters
can be enlarged to a countable subdomain reflecting any given formula. The
ambient domain is just a set; no axioms on its membership structure are needed.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Reflection

variable {M : Set V} {A X Y S : V} {n : ℕ}

theorem SmallSet.binary_union (h : TransitiveZF M) (dc : DependentChoice M)
    (mx : X ∈ M) (my : Y ∈ M) (sx : SmallSet M X) (sy : SmallSet M Y) :
    SmallSet M (X ∪ Y) := by
  let P (i : ℕ) (Z : V) := (nat i = nat 0 ∧ Z = X) ∨ (nat i ≠ nat 0 ∧ Z = Y)
  have test : Definable M (fun v : Env 2 => P (num (v 0)) (v 1)) := by
    have eq := ((first M 1).num h).eq (Term.param (nat_mem_model h 0))
    have z := Term.var M (1 : Fin 2)
    exact (eq.and (z.eq (Term.param mx))).or (eq.neg.and (z.eq (Term.param my)))
  have total (i) : ∃ Z ∈ M, P i Z := by
    by_cases e : nat i = nat 0
    · exact ⟨_,mx,Or.inl ⟨e,rfl⟩⟩
    · exact ⟨_,my,Or.inr ⟨e,rfl⟩⟩
  obtain ⟨s,ms,ps⟩ := choose_sequence h dc (P := P) test total
  have small (i) : SmallSet M (s i) := by
    rcases ps i with ⟨_,e⟩|⟨_,e⟩
    · rwa [e]
    · rwa [e]
  apply (SmallSet.union h dc ms small).subset
  intro x hx
  apply mem_limit.mpr
  rcases ZFSet.mem_union.mp hx with hx|hx
  · have e := ((ps 0).resolve_right (fun bad => bad.1 rfl)).2
    exact ⟨0,by rwa [e]⟩
  · have e := ((ps 1).resolve_left (fun bad => Nat.one_ne_zero (nat_inj bad.1))).2
    exact ⟨1,by rwa [e]⟩

namespace CountHull

/-- Choose countably many witnesses by induction on the arity of the
parameter tuple. A partial enumeration need not have exact range. -/
theorem small_witnesses (h : TransitiveZF M) (dc : DependentChoice M)
    {P : Env n → V → Prop} (hp : Test M P) (mx : X ∈ M) (sx : SmallSet M X) :
    ∃ Y ∈ M, SmallSet M Y ∧ Bounds M P X Y := by
  induction n with
  | zero =>
    by_cases he : ∃ y ∈ M, P Fin.elim0 y
    · obtain ⟨y,hy,he⟩ := he
      refine ⟨_,insert_mem h hy h.empty,SmallSet.insert h (SmallSet.empty h) hy,
        fun v _ _ => ⟨y,ZFSet.mem_insert _ _,?_⟩⟩
      rwa [show v = Fin.elim0 from funext fun i => Fin.elim0 i]
    · refine ⟨∅,h.empty,SmallSet.empty h,fun v _ hv => ?_⟩
      rw [show v = Fin.elim0 from funext fun i => Fin.elim0 i] at hv
      exact (he hv).elim
  | succ n ih =>
    obtain ⟨f,mf,fn,onto⟩ := sx
    let idx (i : ℕ) := applyGraph f (nat i)
    let Q (a : V) (v : Env n) (z : V) := P (Fin.cons a v) z
    let R (i : ℕ) (Y : V) := SmallSet M Y ∧ (idx i ∈ X → Bounds M (Q (idx i)) X Y)
    have test : Definable M (fun w : Env 2 => R (num (w 0)) (w 1)) := by
      have a := (Term.param mf).app ((first M 1).num h) h (fun _ _ => fn)
      have y := Term.var M (1 : Fin 2)
      apply (small_def h y).and
      apply (a.mem (Term.param mx)).imp
      apply bounds_param h (Term.param mx) y (fun w => Q (idx (num (w 0))))
      intro l σ v z hv hz
      exact hp (hv.cons (a.reindex σ)) hz
    have total (i) : ∃ Y ∈ M, R i Y := by
      by_cases e : idx i ∈ X
      · have d : Test M (Q (idx i)) := by
          intro k v z hv hz
          exact hp (hv.cons (Term.param (h.transitive mx e))) hz
        obtain ⟨Y,my,sy,b⟩ := ih d
        exact ⟨Y,my,sy,fun _ => b⟩
      · exact ⟨∅,h.empty,SmallSet.empty h,fun t => (e t).elim⟩
    obtain ⟨s,ms,ok⟩ := choose_sequence h dc (P := R) test total
    refine ⟨_,h.unions _ (Fusion.range_mem h ms),
      SmallSet.union h dc ms (fun i => (ok i).1),bounds_succ.mpr ?_⟩
    intro a ea
    obtain ⟨i,ei⟩ := onto a ea
    have eq : idx i = a := fn.apply_eq ei
    have b := (ok i).2 (eq.symm ▸ ea)
    rw [eq] at b
    exact b.mono fun _ e => mem_limit.mpr ⟨i,e⟩

/-- Close under all subformula witnesses needed for assignments drawn
from X, retaining the previously collected parameters in A. -/
theorem small_ready (h : TransitiveZF M) (dc : DependentChoice M)
    (ms : S ∈ M) (mx : X ∈ M) (sx : SmallSet M X) (φ : Formula n)
    (ma : A ∈ M) (sa : SmallSet M A) (sub : A ⊆ S) :
    ∃ Y ∈ M, SmallSet M Y ∧ A ⊆ Y ∧ Y ⊆ S ∧ Ready {z | z ∈ S} X Y φ := by
  induction φ generalizing A with
  | eq | mem => exact ⟨A,ma,sa,fun _ e => e,sub,trivial⟩
  | neg a ih => exact ih ma sa sub
  | and a b ih jh =>
    obtain ⟨Y,my,sy,ay,ys,r⟩ := ih ma sa sub
    obtain ⟨Z,mz,sz,yz,zs,t⟩ := jh my sy ys
    exact ⟨Z,mz,sz,fun _ e => yz (ay e),zs,r.mono yz,t⟩
  | ex a ih =>
    obtain ⟨Y,my,sy,ay,ys,r⟩ := ih ma sa sub
    have inside : {z | z ∈ S} ⊆ M := fun _ e => h.transitive ms e
    have d : Test M (fun v z => z ∈ S ∧ Witness {x | x ∈ S} a v z) := by
      intro k v z hv hz
      exact (hz.mem (Term.param ms)).and
        (relative_witness inside (fun t => t.mem (Term.param ms)) a hv hz)
    obtain ⟨U,mu,su,b⟩ := small_witnesses h dc
      (P := fun v z => z ∈ S ∧ Witness {x | x ∈ S} a v z) d mx sx
    obtain ⟨Z,mz,ez⟩ := ((first M 0).mem (Term.param ms)).separate h mu
    have sz : SmallSet M Z := su.subset fun _ e => ((ez _).mp e).1
    have zs : Z ⊆ S := fun _ e => ((ez _).mp e).2
    have yz : Y ⊆ Y ∪ Z := fun _ e => ZFSet.mem_union.mpr (Or.inl e)
    refine ⟨_,union_mem h my mz,SmallSet.binary_union h dc my mz sy sz,
      fun _ e => yz (ay e),fun _ e => (ZFSet.mem_union.mp e).elim (fun t => ys t)
        (fun t => zs t),r.mono yz,?_⟩
    rintro v hv ⟨u,hu,p⟩
    obtain ⟨z,hz,ez',q⟩ := b v hv ⟨u,inside hu,hu,p⟩
    exact ⟨z,ZFSet.mem_union.mpr (Or.inr ((ez _).mpr ⟨hz,ez'⟩)),q⟩

end CountHull

/-- Internal downward reflection for a prescribed formula, using only DC. -/
theorem count_hull_dc (h : TransitiveZF M) (dc : DependentChoice M)
    {S A : V} (ms : S ∈ M) (ma : A ∈ M) (sa : SmallSet M A) (sub : A ⊆ S)
    {n : ℕ} (φ : Formula n) :
    ∃ B ∈ M, SmallSet M B ∧ A ⊆ B ∧ B ⊆ S ∧
      ∀ v : Env n, (∀ i, v i ∈ B) → (φ.sat {z | z ∈ S} v ↔ φ.sat {z | z ∈ B} v) := by
  obtain ⟨P,mp,ep⟩ := h.power _ ms
  obtain ⟨D,md,ed⟩ := (small_def h (first M 0)).separate h mp
  have mem (X) : X ∈ D ↔ (X ∈ M ∧ X ⊆ S) ∧ SmallSet M X := by rw [ed,ep]
  let R (X Y : V) := X ⊆ Y ∧ Ready {z | z ∈ S} X Y φ
  have test : Definable M (fun v : Env 2 => R (v 0) (v 1)) := by
    have inside : {z | z ∈ S} ⊆ M := fun _ e => h.transitive ms e
    have x := first M 1
    have y := Term.var M (1 : Fin 2)
    exact (Tower.sub h x y).and
      (relative_ready_def h inside (fun t => t.mem (Term.param ms)) x y φ)
  obtain ⟨L,ml,el⟩ := relation_set h md md (R := R) test
  have serial : Serial D L := by
    intro X ex
    obtain ⟨⟨mx,xs⟩,sx⟩ := (mem X).mp ex
    obtain ⟨Y,my,sy,xy,ys,r⟩ := CountHull.small_ready h dc ms mx sx φ mx sx xs
    have ey := (mem Y).mpr ⟨⟨my,ys⟩,sy⟩
    exact ⟨Y,ey,(el _).mpr ⟨X,ex,Y,ey,⟨xy,r⟩,rfl⟩⟩
  obtain ⟨s,m,h0,ins,path⟩ := dc D md L ml serial A ((mem A).mpr ⟨⟨ma,sub⟩,sa⟩)
  have step (i) : R (s i) (s (i+1)) := by
    obtain ⟨_,_,_,_,e,p⟩ := (el _).mp (path i)
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp p
    exact e
  have mono : Monotone s := monotone_nat_of_le_succ fun i => (step i).1
  have bounded (i) : s i ⊆ S := ((mem _).mp (ins i)).1.2
  refine ⟨limit s,h.unions _ (Fusion.range_mem h m),
    SmallSet.union h dc m (fun i => ((mem _).mp (ins i)).2),
    fun _ e => mem_limit.mpr ⟨0,by rwa [h0]⟩,?_,?_⟩
  · intro x ex
    obtain ⟨i,e⟩ := mem_limit.mp ex
    exact bounded i e
  · intro v hv
    exact (reflect_limit mono (fun i => (step i).2) (fun i _ e => bounded i e) v hv).symm

theorem count_hull (h : TransitiveZF M) (hc : InternalChoice M)
    {S A : V} (ms : S ∈ M) (ma : A ∈ M) (sa : SmallSet M A) (sub : A ⊆ S)
    {n : ℕ} (φ : Formula n) :
    ∃ B ∈ M, SmallSet M B ∧ A ⊆ B ∧ B ⊆ S ∧
      ∀ v : Env n, (∀ i, v i ∈ B) → (φ.sat {z | z ∈ S} v ↔ φ.sat {z | z ∈ B} v) :=
  count_hull_dc h (hc.dependentChoice h) ms ma sa sub φ

end Idempotent_Ultrafilters.Universe
