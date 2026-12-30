module

public import Idempotent_Ultrafilters.WeakBaireMain

/-! # Reindexing arbitrary real columns in the weak frame -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak

variable {C : Frame false} {d : Weak C}

/-- A pairing backed by programs in the same arithmetic, including its
two inverse projections. -/
structure Address (d : Weak C) where
  pack : PRCode 2
  fst : PRCode 1
  snd : PRCode 1
  unpack : ∀ i j, d.M.unary fst (d.M.binary pack i j) = i ∧
    d.M.unary snd (d.M.binary pack i j) = j
  repack : ∀ i, d.M.binary pack (d.M.unary fst i) (d.M.unary snd i) = i

namespace Address

variable (a : Address d)

def pair := d.M.binary a.pack
def left := d.M.unary a.fst
def right := d.M.unary a.snd

def encode : PRCode 1 := a.pack.at2 PRCode.left PRCode.right
def decode : PRCode 1 := PRCode.pair.at2 a.fst a.snd

theorem encode_eq (i : C.Num) : d.M.unary a.encode i = a.pair (C.left i) (C.right i) := by
  unfold encode pair Frame.left Frame.right
  rw [d.implements.as_left d.core,d.implements.as_right d.core]
  unfold PRCode.Model.unary
  rw [d.M.run_at2]
  rfl

theorem decode_eq (i : C.Num) : d.M.unary a.decode i = C.pair (a.left i) (a.right i) := by
  unfold decode Frame.pair
  rw [d.implements.as_pair d.core]
  unfold PRCode.Model.unary
  rw [d.M.run_at2]
  rfl

@[simp] theorem split₁ (i j : C.Num) : a.left (a.pair i j) = i := (a.unpack i j).1
@[simp] theorem split₂ (i j : C.Num) : a.right (a.pair i j) = j := (a.unpack i j).2
@[simp] theorem join_split (i : C.Num) : a.pair (a.left i) (a.right i) = i := a.repack i

theorem bijective : Function.Bijective (d.M.unary a.decode) :=
  Function.bijective_iff_has_inverse.mpr ⟨d.M.unary a.encode,
    fun i => by simp [encode_eq,decode_eq],fun i => by simp [encode_eq,decode_eq]⟩

def Correspond (T Y : C.Real) := ∀ i j, C.read Y (a.pair i j) = C.read T (C.pair i j)

theorem forward (T : C.Real) : ∃ Y, a.Correspond T Y := by
  obtain ⟨r,hr⟩ := d.captured (PRCode.Model.Computed.id.unary a.decode)
  obtain ⟨Y,e⟩ := C.compose T r
  exact ⟨Y,fun i j => by simp only [e,hr,decode_eq,split₁,split₂]⟩

theorem backward (Y : C.Real) : ∃ T, a.Correspond T Y := by
  obtain ⟨r,hr⟩ := d.captured (PRCode.Model.Computed.id.unary a.encode)
  obtain ⟨T,e⟩ := C.compose Y r
  exact ⟨T,fun i j => by simp only [e,hr,encode_eq,left_pair,right_pair]⟩

variable {a} {T Y : C.Real}

theorem Correspond.bits (e : a.Correspond T Y) : C.Bits T ↔ C.Bits Y := by
  constructor
  · intro t i
    rw [← a.join_split i,e]
    exact t _
  intro y i
  rw [← C.pair_left_right i,← e]
  exact y _

end Address

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak
