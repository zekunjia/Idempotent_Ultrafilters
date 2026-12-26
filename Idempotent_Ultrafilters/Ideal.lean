module

public import Idempotent_Ultrafilters.Words
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Interval.Finset.Nat


/-!
# A local calculus of decisions modulo an ideal

All masks are allowed. A reservoir decides a mask when the chosen sign holds
outside an exceptional mask in the ideal. No global choice of signs is assumed.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Words

open Set
open scoped Classical

structure Passing (J : Set Mask) : Prop where
  empty : ∅ ∈ J
  sub : ∀ {A B : Mask}, A ⊆ B → B ∈ J → A ∈ J
  union : ∀ {A B : Mask}, A ∈ J → B ∈ J → A ∪ B ∈ J
  mx_iff : ∀ C, mx C ∈ J ↔ C.Finite
  endpoints : ∀ C, (mx C \ mn C) ∪ (mn C \ mx C) ∈ J
  refine : ∀ A, A ∉ J → ∃ C : Set ℕ, C.Infinite ∧ mx C \ A ∈ J
  recur : ∀ A, A ∉ J → ∃ s ∈ A, sec A s ∉ J

def Holds (J : Set Mask) (C : Set ℕ) (A : Mask) : Prop := mx C \ A ∈ J

def Decides (J : Set Mask) (C : Set ℕ) (A : Mask) : Prop :=
  Holds J C A ∨ Holds J C Aᶜ

def Good (J : Set Mask) (C : Set ℕ) (A : Mask) : Prop :=
  Holds J C A ∧ ∀ s, Decides J C (sec A s)

variable {J : Set Mask} {C D : Set ℕ} {A B : Mask}

theorem Holds.mono (h : Holds J C A) (hj : Passing J) (hsub : A ⊆ B) :
    Holds J C B :=
  hj.sub (sdiff_subset_sdiff_right hsub) h

theorem Holds.inter (h : Holds J C A) (hj : Passing J) (h' : Holds J C B) :
    Holds J C (A ∩ B) := by
  unfold Holds at *
  rw [sdiff_inter]
  exact hj.union h h'

theorem Holds.restrict (h : Holds J C A) (hj : Passing J) (hsub : D ⊆ C) :
    Holds J D A :=
  hj.sub (sdiff_subset_sdiff_left (preimage_mono hsub)) h

theorem Holds.almost (h : Holds J C A) (hj : Passing J) (hsub : (D \ C).Finite) :
    Holds J D A := by
  apply hj.sub _ (hj.union h ((hj.mx_iff _).mpr hsub))
  rintro s ⟨hs,ha⟩
  exact if h' : hi s ∈ C then .inl ⟨h',ha⟩ else .inr ⟨hs,h'⟩

theorem Holds.not_small (h : Holds J C A) (hj : Passing J) (hc : C.Infinite) :
    A ∉ J := by
  intro ha
  apply hc
  apply (hj.mx_iff C).mp
  exact hj.sub (fun s hs => or_iff_not_imp_left.mpr fun hn => ⟨hs,hn⟩) (hj.union ha h)

theorem Passing.top (hj : Passing J) (C : Set ℕ) : Holds J C univ := by
  simpa [Holds] using hj.empty

theorem Passing.max_hold (hj : Passing J) (C : Set ℕ) : Holds J C (mx C) := by
  simpa [Holds] using hj.empty

theorem Passing.min_hold (hj : Passing J) (C : Set ℕ) : Holds J C (mn C) :=
  hj.sub subset_union_left (hj.endpoints C)

theorem Passing.thin (hj : Passing J) (hc : C.Infinite) (A : Mask) :
    ∃ D : Set ℕ, D.Infinite ∧ D ⊆ C ∧ Decides J D A := by
  by_cases h : mx C ∩ A ∈ J
  · refine ⟨C, hc, Subset.rfl, Or.inr ?_⟩
    apply hj.sub _ h
    exact fun _ hx => ⟨hx.1,not_not.mp hx.2⟩
  obtain ⟨D,hd,he⟩ := hj.refine _ h
  have hf : (D \ C).Finite := by
    apply (hj.mx_iff (D \ C)).mp
    apply hj.sub _ he
    intro s hs
    exact ⟨hs.1,fun h' => hs.2 h'.1⟩
  have hi : (D ∩ C).Infinite :=
    by
      apply (hd.sdiff hf).mono
      intro n hs
      exact ⟨hs.1,Classical.byContradiction fun hn => hs.2 ⟨hs.1,hn⟩⟩
  refine ⟨D ∩ C, hi, inter_subset_right, Or.inl ?_⟩
  exact ((show Holds J D (mx C ∩ A) from he).mono hj inter_subset_right).restrict hj
    inter_subset_left

/-- One infinite reservoir almost decides every member of a countable menu. -/
theorem Passing.fusion (hj : Passing J) (hc : C.Infinite) (A : ℕ → Mask) :
    ∃ D : Set ℕ, D.Infinite ∧ D ⊆ C ∧ ∀ i, Decides J D (A i) := by
  let Carrier := {X : Set ℕ // X.Infinite}
  have aux (i : ℕ) (X : Carrier) : ∃ Y : Carrier, Y.val ⊆ X.val ∧ Decides J Y.val (A i) := by
    obtain ⟨Y,hy,hsub,hd⟩ := hj.thin X.property (A i)
    exact ⟨⟨Y,hy⟩,hsub,hd⟩
  choose step hsub hdec using aux
  let r : ℕ → Carrier := Nat.rec ⟨C,hc⟩ step
  have hm : Antitone (fun n => (r n).val) :=
    antitone_nat_of_succ_le fun n => hsub n (r n)
  choose f hf hgt using fun i => (r (i+1)).property.exists_gt i
  have hi : (range f).Infinite := by
    intro h
    obtain ⟨b,hb⟩ := h.bddAbove
    exact (hgt b).not_ge (hb (mem_range_self b))
  refine ⟨range f, hi, ?_, fun i => ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact hm (Nat.zero_le (i+1)) (hf i)
  have hfin : (range f \ (r (i+1)).val).Finite := by
    apply ((finite_Iio i).image f).subset
    rintro _ ⟨⟨j,rfl⟩,hn⟩
    exact ⟨j,lt_of_not_ge fun h => hn (hm (Nat.succ_le_succ h) (hf j)),rfl⟩
  exact (hdec i (r i)).imp (fun h => h.almost hj hfin) (fun h => h.almost hj hfin)

theorem Passing.high (hj : Passing J) (C : Set ℕ) (n : ℕ) :
    Holds J C {s | n < lo s} := by
  apply hj.sub _ (hj.union (hj.endpoints (Iic n)) ((hj.mx_iff _).mpr (finite_Iic n)))
  rintro s ⟨_,hn⟩
  by_cases h : hi s ≤ n
  · exact .inr h
  · exact .inl (.inr ⟨show lo s ≤ n from le_of_not_gt hn,h⟩)

theorem Holds.separate (ha : Holds J C A) (hj : Passing J)
    (hb : Holds J D Aᶜ) : (C ∩ D).Finite := by
  apply (hj.mx_iff _).mp
  apply hj.sub _ (hj.union ha hb)
  rintro s ⟨hs,ht⟩
  exact if h : s ∈ A then .inr ⟨ht,not_not.mpr h⟩ else .inl ⟨hs,h⟩

theorem Decides.inter (h : Decides J C A) (hj : Passing J) (k : Decides J C B) :
    Decides J C (A ∩ B) := by
  rcases h with h | h
  · rcases k with k | k
    · exact .inl (h.inter hj k)
    · exact .inr (k.mono hj (compl_subset_compl.mpr inter_subset_right))
  · exact .inr (h.mono hj (compl_subset_compl.mpr inter_subset_left))

theorem Good.inter (h : Good J C A) (hj : Passing J) (k : Good J C B) :
    Good J C (A ∩ B) := by
  refine ⟨h.1.inter hj k.1, fun s => ?_⟩
  have e : sec (A ∩ B) s = sec A s ∩ sec B s := by
    ext t
    simp only [sec, mem_ofPred_eq, mem_inter_iff]
    exact ⟨fun ⟨a,b,c⟩ => ⟨⟨a,b⟩,a,c⟩,fun ⟨⟨a,b⟩,_,c⟩ => ⟨a,b,c⟩⟩
  rw [e]
  exact (h.2 s).inter hj (k.2 s)

theorem Good.next (h : Good J C A) (hj : Passing J) {s : Word}
    (hs : Holds J C (sec A s)) : Good J C (sec A s) := by
  refine ⟨hs, fun t => ?_⟩
  by_cases ht : hi s < lo t
  · have e : sec (sec A s) t = sec A (glue s t) := by
      ext u
      simp only [sec, mem_ofPred_eq, hi_glue ht, glue_assoc]
      exact ⟨fun ⟨a,_,b⟩ => ⟨a,b⟩, fun ⟨a,b⟩ => ⟨a,by rwa [lo_glue a],b⟩⟩
    rw [e]
    exact h.2 _
  · right
    apply (hj.top C).mono hj
    rintro u _ ⟨a,b,_⟩
    exact ht (by rwa [lo_glue a] at b)

theorem Passing.good_max (hj : Passing J) (C : Set ℕ) : Good J C (mx C) := by
  refine ⟨hj.max_hold C, fun s => Or.inl ?_⟩
  apply ((hj.max_hold C).inter hj (hj.high C (hi s))).mono hj
  rintro t ⟨ht,hle⟩
  exact ⟨hle,show hi (glue s t) ∈ C by rwa [hi_glue hle]⟩

def hit (J : Set Mask) (C : Set ℕ) (A : Mask) : Mask :=
  {s | Holds J C (sec A s)}

/-- Local recurrence upgrades a positive decision to a positive return decision. -/
theorem Good.returns (h : Good J C A) (hj : Passing J) : Holds J C (hit J C A) := by
  let B := (mx C \ hit J C A) ∩ A
  by_contra hn
  have hb : B ∉ J := by
    intro hbad
    apply hn
    apply hj.sub _ (hj.union hbad h.1)
    intro s hs
    exact if ha : s ∈ A then .inl ⟨hs,ha⟩ else .inr ⟨hs.1,ha⟩
  obtain ⟨s,hs,hsec⟩ := hj.recur _ hb
  have hneg := (h.2 s).resolve_left hs.1.2
  apply hsec
  apply hj.sub _ hneg
  rintro t ⟨ht,hg⟩
  have hc : hi (glue s t) ∈ C := hg.1.1
  rw [hi_glue ht] at hc
  exact ⟨hc,not_not.mpr ⟨ht,hg.2⟩⟩

theorem Good.step (h : Good J C A) (hj : Passing J) (hc : C.Infinite) (n : ℕ) :
    ∃ l r : Word, lo l = hi r ∧ lo l > n ∧ lo r > n ∧ l ∈ A ∧ r ∈ A ∧
      Good J C (sec A l) ∧ Good J C (sec A r) := by
  let K := (A ∩ hit J C A) ∩ {s | n < lo s}
  have hk : Holds J C K := (h.1.inter hj (h.returns hj)).inter hj (hj.high C n)
  by_contra hn
  apply hk.not_small hj hc
  apply hj.sub _ (hj.endpoints (lo '' K))
  intro r hr
  right
  refine ⟨⟨r,hr,rfl⟩,?_⟩
  rintro ⟨l,hl,e⟩
  exact hn ⟨l,r,e,hl.2,hr.2,hl.1.1,hr.1.1,h.next hj hl.1.2,h.next hj hr.1.2⟩

end Idempotent_Ultrafilters.Words
