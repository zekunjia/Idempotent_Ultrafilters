module

public import Idempotent_Ultrafilters.UniverseTrackReflect
public import Idempotent_Ultrafilters.UniverseSetTerms

/-! # Labeled increasing branches over a selective ultrafilter -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V} {S A : V}

namespace Track

theorem mem_initial {s : ℕ → V} {n : ℕ} {x : V} :
    x ∈ initial s n ↔ ∃ i < n, ZFSet.pair (nat i) (s i) = x := by
  rw [initial,ZFSet.mem_range]
  exact ⟨fun ⟨i,e⟩ => ⟨i.val,i.isLt,e⟩, fun ⟨i,hi,e⟩ => ⟨⟨i,hi⟩,e⟩⟩

theorem initial_term (h : TransitiveZF M) {k : ℕ} {n : Env k → ℕ} {t : Env k → V}
    (hn : Number M n) (ht : Term M t) :
    Term M (fun v => initial (readAt (t v)) (n v)) := by
  apply Term.of_membership h
  · intro v hv
    apply finiteV_mem h
    · exact (Set.finite_range (fun i : Fin (n v) =>
        ZFSet.pair (nat i.val) (readAt (t v) i.val))).subset fun _ e => ZFSet.mem_range.mp e
    · intro z e
      obtain ⟨i,_,rfl⟩ := mem_initial.mp e
      have hi : Number M (fun _ : Env k => i) := Term.param (nat_mem_model h i)
      exact (hi.pair (ht.readAt hi h) h).closed _ hv
  simp only [mem_initial]
  apply exNat h
  have i := (first M (k+1)).num h
  exact ((i.mem hn.lift.lift).congr fun _ _ => nat_mem).and
    ((i.pair (ht.weaken.weaken.readAt i h) h).eq (first M k).weaken)

noncomputable def positions (s : ℕ → V) (i : ℕ) := num (leftPart (s i))

def along (S : V) : Rule := fun n X s =>
  initial s n ∈ S ∧ ∀ i < n,
    (∀ j < i, positions s j < positions s i) ∧
    (i ∈ X ↔ ∃ j < n, positions s j = i)

theorem along_internal (h : TransitiveZF M) (ms : S ∈ M) : Internal M (along S) := by
  intro k n X t hn hx ht
  apply ((initial_term h hn ht).mem (Term.param ms)).and
  apply allNat h
  have i := (first M k).num h
  apply ((i.mem hn.lift).congr fun _ _ => nat_mem).imp
  apply Definable.and
  · apply allNat h
    have j := (first M (k+1)).num h
    have a := ((ht.weaken.weaken.readAt j h).leftPart h).num h
    have b := ((ht.weaken.weaken.readAt i.lift h).leftPart h).num h
    exact ((j.mem i.lift).congr fun _ _ => nat_mem).imp ((a.mem b).congr fun _ _ => nat_mem)
  · apply (FilterTest.digit i hx.weaken).iff
    apply exNat h
    have j := (first M (k+1)).num h
    have a := ((ht.weaken.weaken.readAt j h).leftPart h).num h
    exact ((j.mem hn.lift.lift).congr fun _ _ => nat_mem).and
      ((a.eq i.lift).congr fun _ _ => nat_inj.eq_iff)

theorem along_local (S : V) : Local (along S) := by
  intro n X Y s t hX hs
  have sides : initial s n = initial t n := by
    apply congrArg ZFSet.range
    exact funext fun i => congrArg (ZFSet.pair _) (hs i.val i.isLt)
  have d (i : ℕ) (hi : i < n) : positions s i = positions t i := by
    simp only [positions,hs i hi]
  unfold along
  rw [sides]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [hX i hi,d i hi]
  apply and_congr
  · apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    rw [d j (lt_trans hj hi)]
  · apply iff_congr Iff.rfl
    apply exists_congr
    intro j
    exact and_congr_right fun hj => by rw [d j hj]

noncomputable def labeled (f : ℕ → ℕ) (g : ℕ → V) (i : ℕ) := ZFSet.pair (nat (f i)) (g i)

theorem along_iff {X : Set ℕ} {f : ℕ → ℕ} {g : ℕ → V} :
    (∀ n, along S n X (labeled f g)) ↔
      (∀ n, initial (labeled f g) n ∈ S) ∧ StrictMono f ∧ range f = X := by
  have e : positions (labeled f g) = f := by
    funext i
    simp only [positions,labeled,leftPart_pair,num_nat]
  unfold along
  rw [e]
  constructor
  · intro r
    refine ⟨fun n => (r n).1,fun {i j} hij => ((r (j+1)).2 j (Nat.lt_succ_self j)).1 i hij,?_⟩
    ext i
    constructor
    · rintro ⟨j,rfl⟩
      exact ((r (f j + j + 1)).2 (f j) (by omega)).2.mpr ⟨j,by omega,rfl⟩
    intro hi
    obtain ⟨j,_,hj⟩ := ((r (i+1)).2 i (Nat.lt_succ_self i)).2.mp hi
    exact ⟨j,hj⟩
  rintro ⟨r,m,rfl⟩ n
  refine ⟨r n,fun i hi => ⟨fun j hj => m hj,?_⟩⟩
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨j,lt_of_le_of_lt (m.id_le j) hi,rfl⟩
  · exact fun ⟨j,_,hj⟩ => ⟨j,hj⟩

end Track

open Track

/-- The tree may have arbitrary labels. The source branch need not itself
be internal. The output branch, with its full sequence of paired entries,
does have a code in the smaller model. -/
theorem Pure.reflect_branch (h : TransitiveZF M) (hc : InternalChoice M)
    {w : Mixed.Family} (hw : family w ∈ M) (hs : SelectiveOn M w)
    (ma : A ∈ M) (ms : S ∈ M)
    {f : ℕ → ℕ} {g : ℕ → V} (inc : StrictMono f) (labels : ∀ i, g i ∈ A)
    (path : ∀ n, initial (labeled f g) n ∈ S) (ps : Pseudo w (range f)) :
    ∃ x : ℕ → ℕ, ∃ y : ℕ → V, StrictMono x ∧ (∀ i, y i ∈ A) ∧
      (∀ n, initial (labeled x y) n ∈ S) ∧ range x ∈ w ∧ omegaGraph (labeled x y) ∈ M := by
  have r : BranchReflection M w (range f) := fun _ hu _ hl _ hi _ hb _ sy yi =>
    Pure.reflect_below h hc hw hs hu hl hi hb ps sy yi
  obtain ⟨U,mu,eq⟩ := cross_mem h h.infinity ma
  have inside (i) : labeled f g i ∈ U :=
    (eq _).mpr ⟨_,nat_mem_omega _,_,labels i,rfl⟩
  obtain ⟨Y,hy,t,mt,ht,a⟩ := Track.reflect r h mu (along_internal h ms)
    (along_local _) (Set.Subset.rfl) ps.1 inside (along_iff.mpr ⟨path,inc,rfl⟩)
  have ev (i) : ∃ n : ℕ, ∃ y ∈ A, ZFSet.pair (nat n) y = t i := by
    obtain ⟨z,hz,y,my,e⟩ := (eq _).mp (ht i)
    obtain ⟨n,rfl⟩ := mem_omega.mp hz
    exact ⟨n,y,my,e⟩
  choose x y my et using ev
  have ex : labeled x y = t := funext et
  subst t
  obtain ⟨p,m,rfl⟩ := along_iff.mp a
  exact ⟨x,y,m,my,p,hy,mt⟩

end Idempotent_Ultrafilters.Universe
