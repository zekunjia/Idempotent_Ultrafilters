module

public import Idempotent_Ultrafilters.PurePath
public import Idempotent_Ultrafilters.PureMeet

/-! # Pure decision for Mathias forcing over a selective ultrafilter

A ground-coded set of conditions either captures the empty stem on a
large set or can be avoided there. In the positive case the simultaneous
choice of tails turns an accepted prefix into a compatible condition.
This decides truth uniformly over all generic filters containing the
resulting empty-stem condition. -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Pure

open ForcingName Set

variable {M : Set V} {w : Mixed.Family} {D K x : V}

private def start (h : TransitiveZF M) (hs : SelectiveOn M w) {A : Set ℕ} (ha : A ∈ w) :
    Cond M w :=
  ⟨⟨∅,finite_empty,A,hs.1.subset ha,large_infinite h hs.1 ha,
    fun i e => (notMem_empty i e).elim⟩,ha⟩

private theorem capture_hits (h : TransitiveZF M) (hc : InternalChoice M)
    (hw : family w ∈ M) (hs : SelectiveOn M w) (hd : D ∈ M)
    (he : Captured M w (front w D) ∅) :
    ∃ A ∈ w, ∀ X : Set ℕ, X.Infinite → X ⊆ A →
      ∃ p ∈ through M w X, Mathias.code p.val ∈ D := by
  by_cases z : ∅ ∈ front w D
  · obtain ⟨_,A,ha,v,d⟩ := z
    exact ⟨A,ha,fun _ _ sub => ⟨start h hs ha,
      ⟨empty_subset _,sub.trans subset_union_right⟩,d⟩⟩
  obtain ⟨A,ha,t⟩ := he
  obtain ⟨B,hb,b⟩ := choose_tails h hc hw hs hd
  refine ⟨_,hs.1.inter ha hb,fun X hi sub => ?_⟩
  obtain ⟨n,a⟩ := Galvin.Accept.absolute h (hc.dependentChoice h)
    (front_mem h hw hd hs.1) (empty_real h) (hs.1.subset ha) t
    (sub.trans inter_subset_left) hi
  rw [empty_union] at a
  let s := X ∩ Iio n
  have f : s.Finite := a.1
  have ne : s.Nonempty := nonempty_iff_ne_empty.mpr (show s ≠ ∅ from fun e => z (e ▸ a))
  let k := f.toFinset.max' (by simpa using ne)
  have hk : k ∈ s := f.mem_toFinset.mp (Finset.max'_mem _ _)
  have upper : s ⊆ Iic k := fun j hj => Finset.le_max' _ j (f.mem_toFinset.mpr hj)
  obtain ⟨U,hu,⟨v,d⟩,u⟩ := b k (sub hk.1).2 s upper a
  refine ⟨⟨⟨s,f,U,hs.1.subset hu,v.2.1,v.2.2⟩,hu⟩,⟨inter_subset_left,?_⟩,d⟩
  intro j hj
  rcases lt_or_ge j n with l | l
  · exact Or.inl ⟨hj,l⟩
  · exact Or.inr (u j (sub hj).2 (lt_of_lt_of_le hk.2 l))

theorem pure (h : TransitiveZF M) (hc : InternalChoice M) (hw : family w ∈ M)
    (hs : SelectiveOn M w) (hd : D ∈ M) :
    ∃ q : Cond M w, q.val.s = ∅ ∧ ((∀ r ≤ q, Mathias.code r.val ∉ D) ∨
      ∀ r ≤ q, ∃ u ≤ r, ∃ v : Cond M w, Mathias.code v.val ∈ D ∧ u ≤ v) := by
  by_cases e : Captured M w (front w D) ∅
  · obtain ⟨A,ha,t⟩ := capture_hits h hc hw hs hd e
    refine ⟨start h hs ha,rfl,Or.inr fun r hr => ?_⟩
    let X := r.val.s ∪ r.val.A
    have sub : X ⊆ A := union_subset (fun _ a => (hr.2.1 a).resolve_left (by simp [start]))
      hr.2.2
    have hi : X.Infinite := r.val.inf.mono subset_union_right
    obtain ⟨v,hv,d⟩ := t X hi sub
    have fit : r ∈ through M w X := ⟨subset_union_left,Subset.rfl⟩
    obtain ⟨u,_,ur,uv⟩ := (through_filter h hs.1 hi).common fit hv
    exact ⟨u,ur,v,d,uv⟩
  have hn : PicksNumbers M w := fun _ p e => select_numbers h hc hw hs p e
  have ht : PicksStems M w := fun _ p e => select_stems h hc hw hs p e
  obtain ⟨A,ha,t⟩ := bad_tail h hw (front_mem h hw hd hs.1) hs.1 hn ht
  obtain ⟨i,hi⟩ := (large_infinite h hs.1 ha).nonempty
  refine ⟨start h hs (hs.1.inter ha (tail h hs.1 i)),rfl,Or.inl fun r hr d => ?_⟩
  have sub : r.val.s ⊆ A ∩ Ioi i := fun _ a => (hr.2.1 a).resolve_left (by simp [start])
  obtain ⟨n,b⟩ := finite_high _ r.val.fin
  have bad := bad_extend hi (empty_subset _) e t (n+1) r.val.s sub
    (fun _ hj => Nat.lt_succ_of_le (b hj))
  have hit : r.val.s ∈ front w D :=
    ⟨r.val.fin,r.val.A,r.property,⟨r.val.fin,r.val.inf,r.val.lt⟩,d⟩
  rw [empty_union] at bad
  apply bad
  refine ⟨_,hs.1.univ,fun _ _ _ _ => ⟨0,?_⟩⟩
  simpa using hit

theorem decide_names (h : TransitiveZF M) (hc : InternalChoice M) (hw : family w ∈ M)
    (hs : SelectiveOn M w) {k : ℕ} (φ : Formula k) {a : Env k} (ha : ∀ i, a i ∈ M) :
    ∃ q : Cond M w, q.val.s = ∅ ∧ ∀ G H, (site h hw).GroundGeneric G →
      (site h hw).GroundGeneric H → q ∈ G → q ∈ H →
      (φ.sat ((site h hw).ext G) (fun i => (site h hw).value G (a i)) ↔
       φ.sat ((site h hw).ext H) (fun i => (site h hw).value H (a i))) := by
  let S := site h hw
  let A := φ.compile S.names (fun i => S.unpack (a i))
  have defn := S.evaluate_def h φ (a := fun _ : Env 1 => a) (first M 0)
    (fun i => Term.param (ha i))
  obtain ⟨D,hd,ed⟩ := defn.separate h S.inside
  have test (r : Cond M w) : Mathias.code r.val ∈ D ↔ A.forces r :=
    (ed _).trans ((and_iff_right (S.point r)).trans (S.evaluate_iff (S.atoms h) φ ha r))
  obtain ⟨q,eq,alt⟩ := pure h hc hw hs hd
  have uniform (G : Set (Cond M w)) (hg : S.GroundGeneric G) (hq : q ∈ G) :
      φ.sat (S.ext G) (fun i => S.value G (a i)) ↔ A.forces q := by
    rw [S.truth h hg φ ha]
    refine ⟨?_,fun hf => ⟨q,hq,(S.evaluate_iff (S.atoms h) φ ha q).mpr hf⟩⟩
    rintro ⟨r,hr,hr'⟩
    rcases alt with avoid | dense
    · obtain ⟨u,_,uq,ur⟩ := hg.1.common hq hr
      exact (avoid u uq ((test u).mpr
        (A.stronger ur ((S.evaluate_iff (S.atoms h) φ ha r).mp hr')))).elim
    · apply A.regular q
      intro t ht
      obtain ⟨u,hu,v,hv,uv⟩ := dense t ht
      exact ⟨u,hu,A.stronger uv ((test v).mp hv)⟩
  exact ⟨q,eq,fun G H hg hh hq hq' => (uniform G hg hq).trans (uniform H hh hq').symm⟩

theorem decide (h : TransitiveZF M) (hc : InternalChoice M) (hw : family w ∈ M)
    (hs : SelectiveOn M w) (hk : K ∈ M) (hx : x ∈ M) (φ : Formula 3) :
    ∃ q : Cond M w, q.val.s = ∅ ∧ ∀ G H, (site h hw).GroundGeneric G →
      (site h hw).GroundGeneric H → q ∈ G → q ∈ H →
      (φ.sat ((site h hw).ext G) (Fin.cons (real (Mathias.path (Subtype.val '' G))) (args K x)) ↔
       φ.sat ((site h hw).ext H) (Fin.cons (real (Mathias.path (Subtype.val '' H)))
         (args K x))) := by
  let S := site h hw
  obtain ⟨u,hu,eu⟩ := Mathias.path_name h
  let a : Env 3 := Fin.cons u (fun i : Fin 2 => S.standard (args K x i))
  have ha : ∀ i, a i ∈ M := Definable.cons_mem hu
    (fun i => S.standard_mem h (Definable.cons_mem (v := fun _ : Fin 1 => K) hx (fun _ => hk) i))
  have eq (G : Set (Cond M w)) (hg : S.GroundGeneric G) :
      (fun i => S.value G (a i)) =
        Fin.cons (real (Mathias.path (Subtype.val '' G))) (args K x) := by
    funext i
    cases i using Fin.cases with
    | zero => exact (value_eq h hw G u).trans (eu _ (hg.1.inhabited.image Subtype.val))
    | succ i => simp only [a,Fin.cons_succ,S.standard_value hg.1.inhabited]
  obtain ⟨q,es,test⟩ := decide_names h hc hw hs φ ha
  refine ⟨q,es,fun G H hg hh hq hq' => ?_⟩
  rw [← eq G hg,← eq H hh]
  exact test G H hg hh hq hq'

theorem decide_through (h : TransitiveZF M) (hc : InternalChoice M) (hw : family w ∈ M)
    (hs : SelectiveOn M w) (hk : K ∈ M) (hx : x ∈ M) (φ : Formula 3) :
    ∃ A ∈ w, ∀ X Y : Set ℕ, X.Infinite → Y.Infinite → X ⊆ A → Y ⊆ A →
      (site h hw).GroundGeneric (through M w X) → (site h hw).GroundGeneric (through M w Y) →
      (φ.sat ((site h hw).ext (through M w X)) (Fin.cons (real X) (args K x)) ↔
       φ.sat ((site h hw).ext (through M w Y)) (Fin.cons (real Y) (args K x))) := by
  obtain ⟨q,e,t⟩ := decide h hc hw hs hk hx φ
  have fit (X : Set ℕ) (a : X ⊆ q.val.A) : q ∈ through M w X :=
    ⟨by rw [e]; exact empty_subset _,a.trans subset_union_right⟩
  refine ⟨_,q.property,fun X Y _ _ a b g j => ?_⟩
  simpa only [through_path h hs.1] using t _ _ g j (fit X a) (fit Y b)

end Idempotent_Ultrafilters.Universe.Pure
