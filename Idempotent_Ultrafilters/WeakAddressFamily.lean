module

public import Idempotent_Ultrafilters.WeakAddressTruth

/-! # Changing both nested addresses of a uniform three-track family -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak

variable {C : Frame false} {d : Weak C}

namespace Address

variable (a : Address d)

def index : PRCode 1 :=
  PRCode.pair.at2 a.fst (PRCode.pair.at2 (a.decode.at1 (a.fst.at1 a.snd)) (a.snd.at1 a.snd))

theorem index_eq (x : C.Num) :
    d.M.unary a.index x =
      C.pair (a.left x) (C.pair (d.M.unary a.decode (a.left (a.right x))) (a.right (a.right x))) := by
  unfold index PRCode.Model.unary
  rw [d.M.run_at2,d.M.run_at2,d.M.run_at1,d.M.run_at1,d.M.run_at1]
  unfold Frame.pair
  rw [d.implements.as_pair d.core]
  rfl

def reader (p : PRCode 1) := a.encode.at1 (p.at1 a.index)

theorem reader_eq (p : PRCode 1) (x : C.Num) :
    d.M.unary (a.reader p) x =
      d.M.unary a.encode (d.M.unary p (d.M.unary a.index x)) := by
  unfold reader PRCode.Model.unary
  rw [d.M.run_at1,d.M.run_at1]
  rfl

def track (Y : C.Real) (k : ℕ) (i w : C.Num) :=
  C.read Y (a.pair (C.numeral k) (a.pair i w)) = C.zero

def Tracks (B : C.Real) (P N R : C.Num → C.Num → Prop) : Prop :=
  (∀ i, C.Up (P i)) ∧
  (∀ i, C.Up (N i)) ∧
  (∀ i, C.Up (R i)) ∧
  (∀ i, C.Dense fun w => P i w ∨ N i w) ∧
  (∀ i w, P i w → ¬ N i w) ∧
  (∀ i, C.Dense (R i)) ∧
  ∀ X, (∀ i, C.Hits X (R i)) → ∀ i,
    (C.Hits X (P i) ↔ a.asserts B i X) ∧
    (C.Hits X (N i) → ¬ a.asserts B i X)

theorem tracks {B Y Z : C.Real} (h : ThreeTrack B (field C Y 0) (field C Y 1) (field C Y 2))
    (e : ∀ i, C.read Z i = C.read Y (d.M.unary a.index i)) :
    a.Tracks B (a.track Z 0) (a.track Z 1) (a.track Z 2) := by
  have eq (k i) : a.track Z k i = field C Y k (d.M.unary a.decode i) := by
    funext w
    simp only [track,field,e,index_eq,split₁,split₂]
  obtain ⟨p,n,r,den,dis,dense,ok⟩ := h
  unfold Tracks
  simp only [eq]
  refine ⟨fun i => p _,fun i => n _,fun i => r _,fun i => den _,fun i => dis _,
    fun i => dense _,fun X meet i => ?_⟩
  rw [a.query]
  refine ok X (fun j => ?_) _
  obtain ⟨u,rfl⟩ := a.bijective.2 j
  exact meet u

theorem family_from_one [C.SyntaxLaws] [C.DomainLaws] (h : a.SatAll) :
    ∃ p : PRCode 1, ∀ B, ∃ T Y, C.Bits T ∧ a.Clauses (source C B) T ∧ C.Bits Y ∧
      (∀ i, C.read Y i = C.read T (d.M.unary p i)) ∧
      a.Tracks B (a.track Y 0) (a.track Y 1) (a.track Y 2) := by
  obtain ⟨p,hp⟩ := d.family_from_one (a.truth.mp h)
  refine ⟨a.reader p,fun B => ?_⟩
  obtain ⟨T,Y,b,c,v,e,k⟩ := hp B
  obtain ⟨U,l⟩ := a.forward T
  obtain ⟨r,hr⟩ := d.captured (PRCode.Model.Computed.id.unary a.index)
  obtain ⟨Z,f⟩ := C.compose Y r
  have j (i) : C.read Z i = C.read Y (d.M.unary a.index i) :=
    (f i).trans (congrArg (C.read Y) (hr i))
  refine ⟨U,Z,l.bits.mp b,(l.clauses _).mpr c,fun i => j i ▸ v _,
    fun i => ?_,a.tracks k j⟩
  rw [j,e,a.reader_eq,a.encode_eq,l,C.pair_left_right]

end Address

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak
