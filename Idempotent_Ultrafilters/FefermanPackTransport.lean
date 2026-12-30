module

public import Idempotent_Ultrafilters.FefermanPackPattern
public import Idempotent_Ultrafilters.FefermanPackBounds
public import Idempotent_Ultrafilters.FefermanPackView

/-! # A common change of presentation preserving every earlier bit -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman.Pack

open ForcingName Collapse
open scoped Classical

variable {M : Set V}

variable {G J : Set (P rows)} {c a : V} {k n d l : ℕ} {h : TransitiveZF M}

def permits (c : V) (k n : ℕ) (z : V) :=
  Row c z ∨ ∃ j u, bit k j u = z ∧ j.unpair.1 < n

theorem protected_iff (i j : ℕ) (u : Bool) :
    permits c k n (bit i j u) ↔ protectedAt c k n i j := by
  rw [permits,Chart.row_bit,protectedAt]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨w,b,e,m⟩
    obtain ⟨rfl,rfl,rfl⟩ := Chart.bit_inj e
    exact ⟨rfl,m⟩
  · rintro ⟨rfl,m⟩
    exact ⟨_,_,rfl,m⟩

noncomputable def route (c : V) (k n d l : ℕ) :=
  fetch k n d l ∘ place c k n d l

noncomputable def inverse (c : V) (k n d l : ℕ) :=
  place c k n d l ∘ fetch k n d l

theorem route_fixed (kd : k < d) (kc : alphabet k ∉ c) (dc : alphabet d ∉ c)
    {z : V} (r : Row rows z) (a : permits c k n z) :
    Chart.move (route c k n d l) z = z := by
  obtain ⟨i,j,u,rfl⟩ := (row_iff _).mp r
  have b := (protected_iff _ _ _).mp a
  rw [Chart.move_bit,route,Function.comp_apply,place_fixed kd dc b,fetch_fixed kd kc dc b]

theorem late (kd : k < d) (kc : alphabet k ∉ c) (dc : alphabet d ∉ c)
    {i j : ℕ} (id : i < d) (lj : l ≤ j) (u : Bool) :
    permits c k (n+1) (Chart.move (route c k n d l) (bit i j u)) := by
  by_cases a : protectedAt c k n i j
  · rw [Chart.move_bit,route,Function.comp_apply,place_fixed kd dc a,fetch_fixed kd kc dc a]
    exact (protected_iff _ _ _).mpr (a.imp_right fun y => ⟨y.1,Nat.lt_succ_of_lt y.2⟩)
  · have t : target c k n d l i j := ⟨id,lj,a⟩
    rw [Chart.move_bit,route,Function.comp_apply,packed t]
    exact .inr ⟨_,_,rfl,by simp⟩

theorem transport (hg : (cohen h).GroundGeneric G) (mc : c ∈ M)
    (k n d l : ℕ) (kd : k < d) :
    ∃ J, View h G J ∧ ∀ z, Row rows z →
      (Seen J z ↔ Seen G (Chart.move (route c k n d l) z)) := by
  obtain ⟨H,w,x⟩ := chart_view (fetch_twice (n := n) (l := l) kd) (fetch_chart h)
    (d+1) (fetch_bound kd) hg
  obtain ⟨J,v,y⟩ := chart_view (place_twice (k := k) (n := n) (d := d) (l := l))
    (place_chart h mc) (d+1) place_bound w.generic
  refine ⟨J,⟨v.generic,v.outer.trans w.outer,v.domain.trans w.domain⟩,fun z hz => ?_⟩
  obtain ⟨i,j,u,rfl⟩ := (row_iff _).mp hz
  rw [Chart.move_bit]
  exact (y _ _ _).trans (x _ _ _)

theorem retained (hg : (cohen h).GroundGeneric G) (v : View h G J)
    (r : ∀ z, Row rows z → (Seen J z ↔ Seen G (Chart.move (route c k n d l) z)))
    (sc : c ⊆ rows) (kd : k < d) (kc : alphabet k ∉ c) (dc : alphabet d ∉ c)
    {p : P rows} (hp : p ∈ G)
    (pl : ∀ i j u, bit i j u ∈ (Collapse.decode rows p).val → j < l) :
    p ∈ J ∧ trace c J = trace c G ∧ agreement G c k n J := by
  have same (z : V) (hz : Row rows z) (a : permits c k n z) : Seen J z ↔ Seen G z := by
    rw [r z hz,route_fixed kd kc dc hz a]
  refine ⟨(all_seen v.generic.1 p).mpr ?_,trace_agree sc hg.1 v.generic.1 ?_,?_⟩
  · intro z m
    have row := (Collapse.decode rows p).row _ m
    obtain ⟨i,j,u,rfl⟩ := (row_iff _).mp row
    have e := pl i j u m
    rw [r _ row,Chart.move_bit,route,Function.comp_apply,place_cut e,fetch_cut e]
    exact ⟨p,hp,m⟩
  · intro z hz
    obtain ⟨i,j,u,rfl⟩ := Chart.as_bit sc hz
    exact same _ ((row_iff _).mpr ⟨i,j,u,rfl⟩) (.inl hz)
  · intro q a
    rw [all_seen v.generic.1,all_seen hg.1]
    exact forall_congr' fun z => forall_congr' fun m =>
      same z ((Collapse.decode rows q).row _ m) (a z m)

end Idempotent_Ultrafilters.Universe.Feferman.Pack
