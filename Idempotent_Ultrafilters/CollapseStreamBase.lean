module

public import Idempotent_Ultrafilters.CollapsePerm

/-!
# Streams for a single collapse coordinate

Initial segments form a dense family of conditions. Extension between
two segments is exactly agreement up to the shorter specified length.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName

variable {X : V} {f g : ℕ → V}

def stream (X : V) (f : ℕ → V) : Set (P {X}) :=
  {p | ∀ i : ℕ, ∀ y, ZFSet.pair (ZFSet.pair X (nat i)) y ∈ (decode {X} p).val → y = f i}

theorem single_row {p : P {X}} {z : V} (hz : z ∈ (decode {X} p).val) :
    ∃ i : ℕ, ∃ y ∈ X, ZFSet.pair (ZFSet.pair X (nat i)) y = z := by
  obtain ⟨a,ha,j,hj,y,hy,eq⟩ := (decode {X} p).row z hz
  obtain rfl := ZFSet.mem_singleton.mp ha
  obtain ⟨i,rfl⟩ := mem_omega.mp hj
  exact ⟨i,y,hy,eq⟩

noncomputable def segment (X : V) (f : ℕ → V) (n : ℕ) : V :=
  ZFSet.range (fun i : Fin n => Block.entry X i.val (f i.val))

private theorem mem_segment {n : ℕ} {z : V} :
    z ∈ segment X f n ↔ ∃ i < n, Block.entry X i (f i) = z := by
  rw [segment,ZFSet.mem_range]
  exact ⟨fun ⟨i,hi⟩ => ⟨i.val,i.isLt,hi⟩,fun ⟨i,hi,ei⟩ => ⟨⟨i,hi⟩,ei⟩⟩

noncomputable def prefixCondition (X : V) (f : ℕ → V)
    (hf : ∀ i, f i ∈ X) (n : ℕ) : Condition {X} where
  val := segment X f n
  fin := by
    apply (Set.finite_range (fun i : Fin n => Block.entry X i.val (f i.val))).subset
    intro z hz
    exact ZFSet.mem_range.mp hz
  graph := by
    intro u a b ha hb
    obtain ⟨i,_,ei⟩ := mem_segment.mp ha
    obtain ⟨j,_,ej⟩ := mem_segment.mp hb
    obtain ⟨hi,ea⟩ := ZFSet.pair_inj.mp ei
    obtain ⟨hj,eb⟩ := ZFSet.pair_inj.mp ej
    have eq := nat_inj (ZFSet.pair_inj.mp (hi.trans hj.symm)).2
    exact ea.symm.trans ((congrArg f eq).trans eb)
  row := by
    intro z hz
    obtain ⟨i,_,ei⟩ := mem_segment.mp hz
    exact ⟨X,ZFSet.mem_singleton.mpr rfl,_,nat_mem_omega i,_,hf i,ei⟩

noncomputable def block (X : V) (f : ℕ → V) (hf : ∀ i, f i ∈ X) (n : ℕ) : P {X} :=
  (decode {X}).symm (prefixCondition X f hf n)

theorem mem_block (hf : ∀ i, f i ∈ X) (n i : ℕ) (y : V) :
    ZFSet.pair (ZFSet.pair X (nat i)) y ∈ (decode {X} (block X f hf n)).val ↔
      i < n ∧ y = f i := by
  rw [block,Equiv.apply_symm_apply]
  change Block.entry X i y ∈ segment X f n ↔ _
  rw [mem_segment]
  constructor
  · rintro ⟨j,hj,eq⟩
    obtain ⟨_,rfl,ey⟩ := Block.entry_inj.mp eq
    exact ⟨hj,ey.symm⟩
  · rintro ⟨hi,rfl⟩
    exact ⟨i,hi,rfl⟩

theorem block_mem_stream (hf : ∀ i, f i ∈ X) (n : ℕ) :
    block X f hf n ∈ stream X f :=
  fun i y e => ((mem_block hf n i y).mp e).2

theorem le_block (hf : ∀ i, f i ∈ X) (n : ℕ) {p : P {X}} :
    p ≤ block X f hf n ↔ ∀ i < n,
      ZFSet.pair (ZFSet.pair X (nat i)) (f i) ∈ (decode {X} p).val := by
  constructor
  · exact fun hp i hi => hp ((mem_block hf n i _).mpr ⟨hi,rfl⟩)
  · intro hp z hz
    obtain ⟨i,y,_,rfl⟩ := single_row hz
    obtain ⟨hi,rfl⟩ := (mem_block hf n i y).mp hz
    exact hp i hi

theorem block_le (hf : ∀ i, f i ∈ X) (hg : ∀ i, g i ∈ X) (m n : ℕ) :
    block X f hf m ≤ block X g hg n ↔ n ≤ m ∧ ∀ i < n, f i = g i := by
  rw [le_block]
  constructor
  · intro h
    have e (i : ℕ) (hi : i < n) := (mem_block hf m i _).mp (h i hi)
    exact ⟨le_of_not_gt fun hm => lt_irrefl m (e m hm).1,fun i hi => (e i hi).2.symm⟩
  · rintro ⟨hn,eq⟩ i hi
    exact (mem_block hf m i _).mpr ⟨hi.trans_le hn,(eq i hi).symm⟩

theorem stream_bound (hf : ∀ i, f i ∈ X) {p : P {X}} (hp : p ∈ stream X f) :
    ∃ n, block X f hf n ≤ p := by
  obtain ⟨n,hn⟩ := Block.bound (decode {X} p)
  refine ⟨n,?_⟩
  intro z hz
  obtain ⟨i,y,_,rfl⟩ := single_row hz
  exact (mem_block hf n i y).mpr ⟨hn X i y hz,hp i y hz⟩

theorem exists_block_le (hx : ∃ y, y ∈ X) (p : P {X}) :
    ∃ f : ℕ → V, ∃ hf : ∀ i, f i ∈ X, ∃ n, block X f hf n ≤ p := by
  have ex (i : ℕ) : ∃ a ∈ X, ∀ y, Block.entry X i y ∈ (decode {X} p).val → y = a := by
    by_cases e : ∃ y, Block.entry X i y ∈ (decode {X} p).val
    · obtain ⟨y,hy⟩ := e
      obtain ⟨j,b,hb,eq⟩ := single_row hy
      obtain ⟨_,rfl,rfl⟩ := Block.entry_inj.mp eq
      exact ⟨_,hb,fun _ et => (decode {X} p).graph et hy⟩
    · obtain ⟨y,hy⟩ := hx
      exact ⟨y,hy,fun b hb => (e ⟨b,hb⟩).elim⟩
  choose f hf he using ex
  exact ⟨f,hf,stream_bound hf (p := p) he⟩

theorem stream_filter (hf : ∀ i, f i ∈ X) : IsFilter (stream X f) where
  inhabited := ⟨_,block_mem_stream hf 0⟩
  upward := fun hp hq i y e => hp i y (hq e)
  common := by
    intro p q hp hq
    obtain ⟨m,hm⟩ := stream_bound hf hp
    obtain ⟨n,hn⟩ := stream_bound hf hq
    exact ⟨_,block_mem_stream hf (max m n),
      ((block_le hf hf _ _).mpr ⟨le_max_left _ _,fun _ _ => rfl⟩).trans hm,
      ((block_le hf hf _ _).mpr ⟨le_max_right _ _,fun _ _ => rfl⟩).trans hn⟩

end Idempotent_Ultrafilters.Universe.Collapse
