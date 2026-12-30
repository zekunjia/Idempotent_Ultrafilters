module

public import Idempotent_Ultrafilters.FefermanSupport
public import Idempotent_Ultrafilters.CollapseSupport

/-! # Localizing unique definitions by finite conditions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman

open ForcingName Collapse

variable {M : Set V} {G H J : Set (P rows)} {a b u x : V} {h : TransitiveZF M}

/-- Restrict a raw name to a cone, by refining its edge labels. -/
theorem guardName {Q : Type} [Preorder Q] (S : Site M Q) (m : TransitiveZF M)
    (p : Q) (mu : u ∈ M) :
    ∃ t ∈ M, ∀ K, IsFilter K →
      (p ∈ K → S.value K t = S.value K u) ∧ (p ∉ K → S.value K t = ∅) := by
  let R (q z : V) := S.refines q (S.code p) ∧
    ∃ r ∈ S.carrier, S.refines q r ∧ ZFSet.pair r z ∈ u
  have d : Definable M (fun v : Env 2 => R (v 0) (v 1)) := by
    apply (S.test (first M 1) (Term.param (S.internal m p))).and
    apply Tower.bex m (Term.param S.inside)
    exact (S.test (first M 1).weaken (first M 2)).and
      ((Term.param mu).relation (first M 2) (first M 0).weaken.weaken m)
  have mb := m.unions _ (m.unions _ mu)
  obtain ⟨t,mt,et⟩ := relation_set m S.inside mb d
  have rule (q z) : ZFSet.pair (S.code q) z ∈ t ↔ q ≤ p ∧
      ∃ r, q ≤ r ∧ ZFSet.pair (S.code r) z ∈ u := by
    rw [et]
    constructor
    · rintro ⟨_,_,_,_,⟨eq,r,hr,e,r'⟩,pair⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp pair
      obtain ⟨k,rfl⟩ := (S.elements r).mp hr
      exact ⟨(S.law _ _).mp eq,k,(S.law _ _).mp e,r'⟩
    · rintro ⟨eq,r,e,r'⟩
      exact ⟨_,S.point q,_,Site.child r',⟨(S.law _ _).mpr eq,_,S.point r,(S.law _ _).mpr e,r'⟩,rfl⟩
  refine ⟨t,mt,fun K hk => ⟨fun hp => ?_,fun hp => ?_⟩⟩
  · apply ZFSet.ext
    intro z
    rw [S.mem_value,S.mem_value]
    constructor
    · rintro ⟨q,hq,w,hw,rfl⟩
      obtain ⟨_,r,e,he⟩ := (rule _ _).mp hw
      exact ⟨r,hk.upward hq e,w,he,rfl⟩
    · rintro ⟨q,hq,w,hw,rfl⟩
      obtain ⟨r,hr,rp,rq⟩ := hk.common hp hq
      exact ⟨r,hr,w,(rule _ _).mpr ⟨rp,q,rq,hw⟩,rfl⟩
  · apply ZFSet.ext
    intro z
    rw [S.mem_value]
    exact ⟨fun ⟨_,hq,_,hw,_⟩ => (hp (hk.upward hq ((rule _ _).mp hw).1)).elim,
      fun hz => (ZFSet.notMem_empty _ hz).elim⟩

theorem footprint (p : P rows) : ∃ a, block a ∧ ∀ H J : Set (P rows),
    trace a H = trace a J → p ∈ H → p ∈ J := by
  let q := Collapse.decode rows p
  let a := ZFSet.range (fun z : ↥q.val => leftPart (leftPart z.val))
  have ha : block a := by
    constructor
    · have fs : Set.Finite {z | z ∈ q.val} := q.fin
      let : Finite ↥q.val := fs.to_subtype
      exact (Set.finite_range (fun z : ↥q.val => leftPart (leftPart z.val))).subset
        fun _ hz => ZFSet.mem_range.mp hz
    · intro z hz
      obtain ⟨⟨y,hy⟩,rfl⟩ := ZFSet.mem_range.mp hz
      obtain ⟨X,hx,i,_,w,_,rfl⟩ := q.row y hy
      simpa using hx
  have rows' : ∀ z ∈ q.val, Row a z := by
    intro z hz
    obtain ⟨X,_,i,hi,w,hw,e⟩ := q.row z hz
    refine ⟨X,ZFSet.mem_range.mpr ⟨⟨z,hz⟩,?_⟩,i,hi,w,hw,e⟩
    simp [← e]
  obtain ⟨r,eq⟩ := (supported p rfl).mp rows'
  refine ⟨a,ha,fun H J e hp => ?_⟩
  have hr : r ∈ trace a H := ⟨p,hp,eq⟩
  obtain ⟨t,ht,er⟩ := (show r ∈ trace a J by rwa [← e])
  have id : p = t := (Collapse.decode rows).injective (Condition.inj (eq.symm.trans er))
  rwa [id]

def LocalName (h : TransitiveZF M) (G H : Set (P rows)) (x : V) :=
  ∃ a, block a ∧ ∃ u ∈ M, Fixed h G a u ∧ (cohen h).value H u = x

theorem of_fixed (v : View h G H) (mx : x ∈ M) : LocalName h G H x := by
  let S := cohen h
  refine ⟨∅,⟨FiniteV.empty,by simp⟩,_,S.standard_mem h mx,?_,S.standard_value v.generic.1.inhabited x⟩
  intro J K j k _
  rw [S.standard_value j.generic.1.inhabited,S.standard_value k.generic.1.inhabited]

theorem LocalName.pair (hx : LocalName h G H x) (hb : LocalName h G H b) (v : View h G H) :
    LocalName h G H (ZFSet.pair x b) := by
  obtain ⟨a,ha,u,mu,fu,rfl⟩ := hx
  obtain ⟨c,hc,w,mw,fw,rfl⟩ := hb
  let S := cohen h
  have mt := (S.orderedName_term h (Term.param (n := 0) mu) (Term.param mw)).closed
    Fin.elim0 (fun i => Fin.elim0 i)
  refine ⟨_,ha.join hc,_,mt,?_,S.orderedName_value v.generic.1.inhabited _ _⟩
  intro J K j k e
  rw [S.orderedName_value j.generic.1.inhabited,S.orderedName_value k.generic.1.inhabited,
    fu j k (trace_down (left_le _ _) e),fw j k (trace_down (right_le _ _) e)]

/-- Add uniqueness to a defining formula before transferring it. -/
private def single (φ : Formula 2) : Formula 2 :=
  .and φ (.neg (.ex (.and (subst φ (Fin.cons 0 (fun _ => 2))) (.neg (.eq 0 1)))))

private theorem single_iff (φ : Formula 2) (W : Set V) (z t : V) :
    (single φ).sat W (args z t) ↔
      φ.sat W (args z t) ∧ ∀ y ∈ W, φ.sat W (args z y) → y = t := by
  have e (y : V) : Fin.cons y (args z t) ∘ (Fin.cons 0 (fun _ : Fin 1 => (2 : Fin 3))) =
      args z y := by
    funext i
    cases i using Fin.cases <;> rfl
  simp only [single,Formula.sat,sat_subst,e,Fin.cons_zero,Fin.cons_one]
  simp [args]

theorem define (v : View h G H) (mx : x ∈ (cohen h).ext H) {z : V}
    (hz : LocalName h G H z) (φ : Formula 2)
    (defn : ∀ y ∈ (cohen h).ext H, y = x ↔ φ.sat ((cohen h).ext H) (args z y)) :
    LocalName h G H x := by
  let S := cohen h
  obtain ⟨a,ha,w,mw,fw,rfl⟩ := hz
  obtain ⟨u,mu,rfl⟩ := (S.mem_ext H x).mp mx
  have ok := (single_iff φ _ (S.value H w) (S.value H u)).mpr
    ⟨(defn _ mx).mp rfl,fun _ hy he => (defn _ hy).mpr he⟩
  have argsEq (K : Set (P rows)) :
      (fun i => S.value K (args w u i)) = args (S.value K w) (S.value K u) := by
    funext i
    cases i using Fin.cases <;> rfl
  obtain ⟨p,hp,he⟩ := force_neighborhood S h v.generic (single φ)
    (a := args w u) (Definable.cons_mem mu (fun _ => mw))
  obtain ⟨b,hb,ep⟩ := footprint p
  obtain ⟨t,mt,et⟩ := guardName S h p mu
  refine ⟨_,ha.join hb,t,mt,?_,(et H v.generic.1).1 hp⟩
  have read (J) (j : View h G J) (hj : p ∈ J) :
      φ.sat (S.ext G) (args (S.value J w) (S.value J u)) ∧
        ∀ y ∈ S.ext G, φ.sat (S.ext G) (args (S.value J w) y) → y = S.value J u := by
    have ht := he J j.generic hj
    rw [argsEq,argsEq,j.outer] at ht
    exact (single_iff _ _ _ _).mp (ht.mpr ok)
  intro J K j k eq
  have eb := trace_down (right_le _ _) eq
  by_cases hj : p ∈ J
  · have hk := ep _ _ eb hj
    rw [(et J j.generic.1).1 hj,(et K k.generic.1).1 hk]
    symm
    apply (read J j hj).2 _ (k.outer ▸ (S.mem_ext K _).mpr ⟨_,mu,rfl⟩)
    rw [fw j k (trace_down (left_le _ _) eq)]
    exact (read K k hk).1
  · rw [(et J j.generic.1).2 hj,(et K k.generic.1).2 (fun hk => hj (ep _ _ eb.symm hk))]

end Idempotent_Ultrafilters.Universe.Feferman
