module

public import Idempotent_Ultrafilters.SampleMenu

/-! # Reading countable menus from four internal tables -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample

open ForcingName

structure MenuTable where
  compat : V
  mask : V
  bit : V
  row : V

namespace MenuTable

structure Internal (T : MenuTable) (B : Set V) : Prop where
  compat : T.compat ∈ B
  mask : T.mask ∈ B
  bit : T.bit ∈ B
  row : T.row ∈ B

/-- A number outside the range of the pairing code has no key. -/
def atKey (s : ℕ → V) (n : ℕ) (P : V → Prop) : Prop :=
  ∃ i k, n = Bases.cell i k ∧ P (ZFSet.pair (s i) (nat k))

def menu (T : MenuTable) (s : ℕ → V) : Menu where
  compat n m := atKey s n (fun x => atKey s m (fun y => ZFSet.pair x y ∈ T.compat))
  mask n := atKey s n (· ∈ T.mask)
  bit n := atKey s n (· ∈ T.bit)
  row n := atKey s n (· ∈ T.row)

theorem atKey_cell (s : ℕ → V) (i k : ℕ) (P : V → Prop) :
    atKey s (Bases.cell i k) P ↔ P (ZFSet.pair (s i) (nat k)) := by
  refine ⟨?_,fun e => ⟨i,k,rfl,e⟩⟩
  rintro ⟨j,l,e,he⟩
  obtain ⟨rfl,rfl⟩ := Bases.cell_injective e
  exact he

@[simp] theorem menu_compat (T : MenuTable) (s : ℕ → V) (i k j l : ℕ) :
    (T.menu s).compat (Bases.cell i k) (Bases.cell j l) ↔
      ZFSet.pair (ZFSet.pair (s i) (nat k)) (ZFSet.pair (s j) (nat l)) ∈ T.compat := by
  simp only [menu,atKey_cell]

@[simp] theorem menu_mask (T : MenuTable) (s : ℕ → V) (i k : ℕ) :
    (T.menu s).mask (Bases.cell i k) ↔ ZFSet.pair (s i) (nat k) ∈ T.mask :=
  atKey_cell s i k _

@[simp] theorem menu_bit (T : MenuTable) (s : ℕ → V) (i k : ℕ) :
    (T.menu s).bit (Bases.cell i k) ↔ ZFSet.pair (s i) (nat k) ∈ T.bit :=
  atKey_cell s i k _

@[simp] theorem menu_row (T : MenuTable) (s : ℕ → V) (i k : ℕ) :
    (T.menu s).row (Bases.cell i k) ↔ ZFSet.pair (s i) (nat k) ∈ T.row :=
  atKey_cell s i k _

variable {W : Set V} {s : ℕ → V} {T : MenuTable}

private theorem atKey_def (h : TransitiveZF W) (hs : omegaGraph s ∈ W)
    {l : ℕ} {n : Env l → ℕ} (hn : Number W n) (P : Env l → V → Prop)
    (hp : ∀ {x : Env (l+2) → V}, Term W x →
      Definable W fun v => P (drop (drop v)) (x v)) :
    Definable W (fun v => atKey s (n v) (P v)) := by
  unfold atKey
  apply exNat h
  apply exNat h
  have i := ((first W l).num h).lift
  have k := (first W (l+1)).num h
  exact ((hn.lift.lift.eq (numbered h i k)).congr fun _ _ => nat_inj.eq_iff).and
    (hp ((Diagonal.term h hs i).pair k h))

theorem indexed (h : TransitiveZF W) (ht : T.Internal W) (hs : omegaGraph s ∈ W) :
    (T.menu s).Indexed W := by
  have unary {U : V} (hu : U ∈ W) : {n | atKey s n (· ∈ U)} ∈ reals W := by
    have d := atKey_def h hs ((first W 0).num h) (fun _ x => x ∈ U)
      (fun x => x.mem (Term.param hu))
    exact (realAbstraction h (fun _ : Env 0 => fun n => atKey s n (· ∈ U)) d).closed
      Fin.elim0 (fun i => Fin.elim0 i)
  refine ⟨?_,unary ht.mask,unary ht.bit,unary ht.row⟩
  intro l n m hn hm
  apply atKey_def h hs hn (fun v x => atKey s (m v) (fun y => ZFSet.pair x y ∈ T.compat))
  intro x hx
  apply atKey_def h hs hm.lift.lift (fun v y => ZFSet.pair (x v) y ∈ T.compat)
  intro y hy
  exact (hx.weaken.weaken.pair hy h).mem (Term.param ht.compat)

end MenuTable

end Idempotent_Ultrafilters.Universe.Sample
