module

public import Idempotent_Ultrafilters.FefermanPackCharts

/-! # Reading finite patterns from the individual bits of a Cohen filter -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman.Pack

open ForcingName Collapse
open scoped Classical

variable {M : Set V}

variable {G J : Set (P rows)} {c a : V}

def Seen (G : Set (P rows)) (z : V) := ∃ p ∈ G, z ∈ (Collapse.decode rows p).val

theorem collect (g : IsFilter G) {Z : Set V} (f : Z.Finite)
    (e : ∀ z ∈ Z, Seen G z) :
    ∃ p ∈ G, ∀ z ∈ Z, z ∈ (Collapse.decode rows p).val := by
  induction Z, f using Set.Finite.induction_on with
  | empty =>
    obtain ⟨p,hp⟩ := g.inhabited
    exact ⟨p,hp,by simp⟩
  | @insert z Z _ _ ih =>
    obtain ⟨p,hp,a⟩ := ih (fun _ h => e _ (.inr h))
    obtain ⟨q,hq,b⟩ := e z (.inl rfl)
    obtain ⟨r,hr,rp,rq⟩ := g.common hp hq
    refine ⟨r,hr,?_⟩
    rintro w (rfl|h)
    · exact rq b
    · exact rp (a _ h)

theorem pattern (g : IsFilter G) {Z : Set V} (f : Z.Finite)
    (e : ∀ z ∈ Z, Seen G z) :
    ∃ p ∈ G, ∀ z, z ∈ (Collapse.decode rows p).val ↔ z ∈ Z := by
  obtain ⟨r,hr,sub⟩ := collect g f e
  let q := Collapse.decode rows r
  let t : Condition rows :=
    { val := ZFSet.sep (· ∈ Z) q.val
      fin := q.fin.subset fun _ m => (ZFSet.mem_sep.mp m).1
      graph := fun _ _ _ x y => q.graph (ZFSet.mem_sep.mp x).1 (ZFSet.mem_sep.mp y).1
      row := fun _ m => q.row _ (ZFSet.mem_sep.mp m).1 }
  let p := (Collapse.decode rows).symm t
  have eq : Collapse.decode rows p = t := Equiv.apply_symm_apply _ _
  have rp : r ≤ p := by
    change (Collapse.decode rows p).val ⊆ (Collapse.decode rows r).val
    rw [eq]
    exact fun _ m => (ZFSet.mem_sep.mp m).1
  refine ⟨p,g.upward hr rp,fun z => ?_⟩
  rw [eq]
  exact ⟨fun m => (ZFSet.mem_sep.mp m).2,fun m => ZFSet.mem_sep.mpr ⟨sub z m,m⟩⟩

theorem all_seen (g : IsFilter G) (p : P rows) :
    p ∈ G ↔ ∀ z ∈ (Collapse.decode rows p).val, Seen G z := by
  refine ⟨fun h _ m => ⟨_,h,m⟩,fun e => ?_⟩
  obtain ⟨q,hq,w⟩ := collect g (Collapse.decode rows p).fin e
  exact g.upward hq (show q ≤ p from fun _ m => w _ m)

theorem trace_agree (s : c ⊆ rows) (g : IsFilter G) (v : IsFilter J)
    (e : ∀ z, Row c z → (Seen J z ↔ Seen G z)) : trace c J = trace c G := by
  ext p
  rw [mem_trace s v,mem_trace s g]
  have a := (Collapse.decode c p).row
  constructor
  · rintro ⟨q,hq,b⟩
    exact collect g (Collapse.decode c p).fin fun z m => (e z (a z m)).mp ⟨_,hq,b m⟩
  · rintro ⟨q,hq,b⟩
    exact collect v (Collapse.decode c p).fin fun z m => (e z (a z m)).mpr ⟨_,hq,b m⟩

theorem early (g : IsFilter J) (d l : ℕ) :
    ∃ p ∈ J, ∀ i < d, ∀ j < l, ∀ u, Seen J (bit i j u) → bit i j u ∈ (Collapse.decode rows p).val := by
  let Z := Set.range (fun x : Fin d × Fin l × Bool => bit x.1.val x.2.1.val x.2.2)
  have f : Z.Finite := Set.finite_range _
  obtain ⟨p,hp,e⟩ := collect g (f.inter_of_left {z | Seen J z}) fun _ m => m.2
  exact ⟨p,hp,fun i hi j hj u m => e _ ⟨⟨(⟨i,hi⟩,⟨j,hj⟩,u),rfl⟩,m⟩⟩

end Idempotent_Ultrafilters.Universe.Feferman.Pack
