module

public import Idempotent_Ultrafilters.LawInternalWitnessLocal

/-! # Internal samples and a common diagonal for addressed tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Joint

open ForcingName Set Words Track Rel.Profile.Tag

variable {W : Set V} {r A X : Set ℕ} {f : ℕ → ℕ}
  {s t : Law.Sample} {K : Set Law.Sample}

theorem flip_iff :
    (∀ n, Flip A n (raw s) (raw t)) ↔
      Arrays.mask A = symmDiff (support s.1) (support t.1) := by
  constructor
  · intro h
    ext w
    have e := h (encode w - 1)
    have l := lo_lt_encode w
    rw [Flip,even_bit,even_bit,show encode w - 1 + 1 = encode w by omega,decode_encode] at e
    exact e
  intro e n
  have q := Set.ext_iff.mp e (Words.decode (n+1))
  rw [Flip,even_bit,even_bit]
  rw [Arrays.mask,mem_preimage,encode_decode (Nat.succ_ne_zero _)] at q
  exact q

theorem specifications {u : Set ℕ} (e : raw s = left (left u)) (d : raw t = left (right u)) :
    (∀ n, ∃ j, Check r A X f n j u) ↔
      GCode r (left u) ∧ GCode r (right u) ∧ Law.Paired (reading f) (Arrays.mask A) X s t := by
  constructor
  · intro a
    choose j hj using a
    refine ⟨fun n => ?_,fun n => ?_,flip_iff.mp fun n => ?_,?_⟩
    · obtain ⟨c,k,_,eq⟩ := (hj n).2.1
      exact ⟨c,k,eq⟩
    · obtain ⟨c,k,_,eq⟩ := (hj n).2.2.1
      exact ⟨c,k,eq⟩
    · rw [e,d]
      exact (hj n).2.2.2.1
    intro L finite
    obtain ⟨N,b⟩ := finite.bddAbove
    let n := max N (L.sup id)
    obtain ⟨m,hm,g,test⟩ := (hj n).2.2.2.2
    apply g.not_ge
    apply le_trans (b _) (le_max_left _ _)
    refine ⟨hm,fun i hi => ?_⟩
    have le : i ≤ n := (Finset.le_sup (f := id) hi).trans (le_max_right _ _)
    rw [tail_bit,tail_bit,e,d]
    exact (test i le).2
  rintro ⟨b,c,l,h⟩ n
  obtain ⟨i,mi,bi⟩ := b n
  obtain ⟨k,mk,bk⟩ := c n
  obtain ⟨m,⟨xm,ag⟩,g⟩ := (h (Finset.range (n+1))).exists_gt n
  let R := Finset.range (n+1)
  let q := fun i => f (Bases.cell i m)
  refine ⟨max (max n (size i)) (max (size k) (R.sup q)),by omega,
    ⟨i,mi,by omega,bi⟩,⟨k,mk,by omega,bk⟩,?_,m,xm,g,fun z hz => ?_⟩
  · rw [← e,← d]; exact flip_iff.mpr l n
  have hz' : z ∈ R := Finset.mem_range.mpr (Nat.lt_succ_of_le hz)
  have u := ag z hz'
  rw [tail_bit,tail_bit,e,d] at u
  exact ⟨(Finset.le_sup (f := q) hz').trans ((le_max_right _ _).trans (le_max_right _ _)),u⟩

theorem left_mem (h : TransitiveZF W) {u : Set ℕ} (m : u ∈ reals W) :
    left u ∈ reals W :=
  (left_term h (u := fun _ : Env 0 => u) (Term.param m)).closed Fin.elim0 (fun i => Fin.elim0 i)

theorem right_mem (h : TransitiveZF W) {u : Set ℕ} (m : u ∈ reals W) :
    right u ∈ reals W :=
  (right_term h (u := fun _ : Env 0 => u) (Term.param m)).closed Fin.elim0 (fun i => Fin.elim0 i)

theorem pair (h : TransitiveZF W) (dc : DependentChoice W)
    (code : PositiveCode W K) (ma : A ∈ reals W) (ms : X ∈ reals W) (mf : MapCode W f)
    (a : s ∈ K) (b : t ∈ K) (p : Law.Paired (reading f) (Arrays.mask A) X s t) :
    ∃ z ∈ K, raw z ∈ reals W ∧ ∃ w ∈ K, raw w ∈ reals W ∧
      Law.Paired (reading f) (Arrays.mask A) X z w := by
  obtain ⟨r,mr,eq⟩ := code
  obtain ⟨i,hi⟩ := (eq _).mp a
  obtain ⟨j,hj⟩ := (eq _).mp b
  let u := SeedCode.zip (SeedCode.zip (raw s) i) (SeedCode.zip (raw t) j)
  have act : ∀ n, ∃ l, Check r A X f n l u := by
    apply (specifications (s := s) (t := t) (by simp [u]) (by simp [u])).mpr
    exact ⟨by simpa [u] using hi,by simpa [u] using hj,p⟩
  obtain ⟨v,mv,q⟩ := reflect h dc mr ma ms mf act
  obtain ⟨z,ez⟩ := raw_onto (left (left v))
  obtain ⟨w,ew⟩ := raw_onto (left (right v))
  obtain ⟨hz,hw,hp⟩ := (specifications ez ew).mp q
  refine ⟨z,(eq _).mpr ⟨right (left v),?_⟩,ez.symm ▸ left_mem h (left_mem h mv),
    w,(eq _).mpr ⟨right (right v),?_⟩,ew.symm ▸ left_mem h (right_mem h mv),hp⟩
  · rwa [ez,unzip]
  · rwa [ew,unzip]

theorem rows (h : TransitiveZF W) (mf : MapCode W f) (ms : raw s ∈ reals W) :
    ProfileRows W (reading f) s := by
  have out : {i | s.2 i = true} ∈ reals W := by
    have eq : {i | s.2 i = true} = right (raw s) := Set.ext fun i => (odd_bit s i).symm
    rw [eq]
    exact right_mem h ms
  refine ⟨?_,out⟩
  have idm : Unary W (fun i => i) := fun a => a
  have step : Endomap W (fun x => real (Law.testSet (reading f) s (num x))) := by
    intro k a ha
    apply realAbstraction h (fun v m => m ∈ Law.testSet (reading f) s (num (a v)))
    have p := apply_number h (f := f) mf (numbered h (ha.num h).lift ((first W k).num h))
    exact FilterTest.digit p (A := fun _ => {i | s.2 i = true}) (Term.param out)
  simpa only [num_nat] using Site.map_omega h (idm.graph_mem h)
    (F := fun x => real (Law.testSet (reading f) s (num x))) step

end Idempotent_Ultrafilters.Universe.Sample.Joint
