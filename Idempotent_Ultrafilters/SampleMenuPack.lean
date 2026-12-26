module

public import Idempotent_Ultrafilters.SampleMenu
public import Idempotent_Ultrafilters.RelProfileTail

/-! # Three numerical tracks for paired choices and their joint tail bound -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Menu

open ForcingName

variable {W : Set V} {d : Menu} {s t k : ℕ → ℕ}

private theorem selected_mem (h : TransitiveZF W) (hs : MapCode W s)
    {P : ℕ → Prop} (hp : {i | P i} ∈ reals W) :
    {i | P (Bases.cell i (s i))} ∈ reals W := by
  have i := (first W 0).num h
  have a : RealTerm W (fun _ : Env 1 => {j | P j}) := Term.param hp
  exact (realAbstraction h (fun _ : Env 0 => fun j => P (Bases.cell j (s j)))
    (FilterTest.digit (numbered h i (apply_number h hs i)) a)).closed
    Fin.elim0 (fun i => Fin.elim0 i)

theorem maskSet_mem (h : TransitiveZF W) (hi : d.Indexed W) (hs : MapCode W s) :
    d.maskSet s ∈ reals W := selected_mem h hs hi.mask

theorem bound (h : TransitiveZF W) (hi : d.Indexed W) (hs : MapCode W s)
    (ht : MapCode W t) {Y : Set ℕ} (hy : Y ∈ reals W) (es : d.Tail s Y) (et : d.Tail t Y) :
    ∃ k : ℕ → ℕ, MapCode W k ∧ ∀ i m : ℕ, m ∈ Y → k i ≤ m → d.agree s i m ∧ d.agree t i m := by
  apply Rel.Profile.cutoff_exists h (selected_mem h hs hi.row) (selected_mem h ht hi.row) hy
  intro i
  obtain ⟨a,ha⟩ := es i
  obtain ⟨b,hb⟩ := et i
  exact ⟨max a b,fun m hm e =>
    ⟨ha m ((le_max_left _ _).trans e) hm,hb m ((le_max_right _ _).trans e) hm⟩⟩

def line (z : ℕ → ℕ) (t i : ℕ) := z (Bases.cell t i)

theorem line_mem (h : TransitiveZF W) {z : ℕ → ℕ} (hz : MapCode W z) (r : ℕ) :
    MapCode W (line z r) := by
  have a : Unary W (line z r) := fun i =>
    apply_number h (f := z) hz (numbered h (Term.param (nat_mem_model h r)) i)
  exact a.graph_mem h

/-- The unused locations of the witness are filled by the least admissible value. -/
theorem combine (h : TransitiveZF W) (hs : MapCode W s) (ht : MapCode W t)
    (hk : MapCode W k) : ∃ z, MapCode W z ∧ line z 0 = s ∧ line z 1 = t ∧ line z 2 = k := by
  let hits (r : ℕ) (f : ℕ → ℕ) (i n : ℕ) := ∀ j, i = Bases.cell r j → n = f j
  let P (i n : ℕ) := hits 0 s i n ∧ hits 1 t i n ∧ hits 2 k i n
  have total (i : ℕ) : ∃ n, P i n := by
    by_cases e : ∃ a j, i = Bases.cell a j
    · obtain ⟨a,j,rfl⟩ := e
      refine ⟨if a = 0 then s j else if a = 1 then t j else k j,?_,?_,?_⟩ <;>
        intro u e <;> obtain ⟨rfl,rfl⟩ := Bases.cell_injective e <;> simp
    · exact ⟨0,fun j eq => (e ⟨_,j,eq⟩).elim,fun j eq => (e ⟨_,j,eq⟩).elim,
        fun j eq => (e ⟨_,j,eq⟩).elim⟩
  have test : Diagonal.BinaryTest W P := by
    intro l i n hi hn
    have part (r : ℕ) {f : ℕ → ℕ} (hf : MapCode W f) :
        Definable W (fun v => hits r f (i v) (n v)) := by
      unfold hits
      apply allNat h
      have j := (first W l).num h
      have x := numbered h (Term.param (nat_mem_model h r)) j
      exact ((hi.lift.eq x).congr fun _ _ => nat_inj.eq_iff).imp
        ((hn.lift.eq (apply_number h hf j)).congr fun _ _ => nat_inj.eq_iff)
    exact (part 0 hs).and ((part 1 ht).and (part 2 hk))
  have u : Unary W (Diagonal.pick total) := fun i => Diagonal.least h test total i
  have e := Diagonal.pick_spec total
  exact ⟨_,u.graph_mem h,funext fun j => (e _).1 j rfl,
    funext fun j => (e _).2.1 j rfl,funext fun j => (e _).2.2 j rfl⟩

end Idempotent_Ultrafilters.Universe.Sample.Menu
