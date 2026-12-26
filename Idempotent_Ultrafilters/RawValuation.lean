module

public import Idempotent_Ultrafilters.RawBasic
public import Idempotent_Ultrafilters.RawConstant

/-!
# The valuation graph on a ground set of names

Attach every condition to each name in a ground set. This operation on
sets is itself a definable term and commutes with the interpretation of
finite sets. Applying it to Kuratowski pairs and then using replacement
gives a ground name for the valuation graph on any fixed ground domain.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P) {k : ℕ}

noncomputable def table (x : V) : V := ZFSet.prod S.carrier x

theorem table_mem (h : TransitiveZF M) {x : V} (hx : x ∈ M) : S.table x ∈ M := by
  obtain ⟨t,ht,he⟩ := cross_mem h S.inside hx
  have e : S.table x = t := by
    apply ZFSet.ext
    intro z
    rw [table,ZFSet.mem_prod,he]
    exact exists_congr fun _ => and_congr_right fun _ =>
      exists_congr fun _ => and_congr_right fun _ => eq_comm
  rwa [e]

theorem table_term (h : TransitiveZF M) {x : Env k → V} (hx : Term M x) :
    Term M fun v => S.table (x v) := by
  apply Term.of_graph (fun v hv => S.table_mem h (hx.closed v hv))
  have hd : Definable M fun v : Env (k+2) =>
      ∃ a ∈ S.carrier, ∃ b ∈ x (drop (drop v)), v 0 = ZFSet.pair a b := by
    apply Tower.bex h (Term.param S.inside)
    apply Tower.bex h hx.weaken.weaken.weaken
    exact (first M (k+1)).weaken.weaken.eq
      ((first M (k+2)).weaken.pair (first M (k+3)) h)
  apply (((first M (k+1)).mem (first M k).weaken).iff hd).all.congr
  intro v hv
  simp only [drop_cons,Fin.cons_zero,← ZFSet.mem_prod]
  exact ⟨fun e => h.extensionality (hv 0)
    (S.table_mem h (hx.closed _ (fun i => hv i.succ))) e,
    fun e _ _ => by rw [e]; rfl⟩

theorem mem_table_value {G : Set P} (hg : G.Nonempty) (x z : V) :
    z ∈ S.value G (S.table x) ↔ ∃ y ∈ x, S.value G y = z := by
  rw [S.mem_value]
  constructor
  · rintro ⟨p,_,y,hy,rfl⟩
    exact ⟨y,(ZFSet.pair_mem_prod.mp hy).2,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨p,hp⟩ := hg
    exact ⟨p,hp,y,ZFSet.pair_mem_prod.mpr ⟨S.point p,hy⟩,rfl⟩

theorem table_unordered {G : Set P} (hg : G.Nonempty) (x y : V) :
    S.value G (S.table {x,y}) = ({S.value G x,S.value G y} : V) := by
  apply ZFSet.ext
  intro z
  rw [S.mem_table_value hg,ZFSet.mem_pair]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (ZFSet.mem_pair.mp hw).imp (congrArg _) (congrArg _)
  · rintro (rfl|rfl)
    · exact ⟨x,ZFSet.mem_pair.mpr (Or.inl rfl),rfl⟩
    · exact ⟨y,ZFSet.mem_pair.mpr (Or.inr rfl),rfl⟩

noncomputable def orderedName (x y : V) : V := S.table {S.table {x}, S.table {x,y}}

theorem orderedName_term (h : TransitiveZF M) {x y : Env k → V}
    (hx : Term M x) (hy : Term M y) : Term M fun v => S.orderedName (x v) (y v) :=
  S.table_term h ((S.table_term h (hx.singleton h)).unordered
    (S.table_term h (hx.unordered hy h)) h)

theorem orderedName_value {G : Set P} (hg : G.Nonempty) (x y : V) :
    S.value G (S.orderedName x y) = ZFSet.pair (S.value G x) (S.value G y) := by
  have e : S.value G (S.table {x}) = ({S.value G x} : V) := by
    ext z
    simp [S.mem_table_value hg]
    exact eq_comm
  rw [orderedName,S.table_unordered hg,e,S.table_unordered hg,ZFSet.pair]

theorem valuation (h : TransitiveZF M) {G : Set P} (hg : IsFilter G)
    {A : V} (ha : A ∈ M) :
    ZFSet.range (fun z : {x : V // x ∈ A} => ZFSet.pair z.val (S.value G z.val)) ∈ S.ext G := by
  have ht := S.orderedName_term h (S.standard_term h (first M 0)) (first M 0)
  obtain ⟨B,hB,he⟩ := ht.image h ha
  refine (S.mem_ext G _).mpr ⟨_,S.table_mem h hB,ZFSet.ext fun z => ?_⟩
  rw [S.mem_table_value hg.inhabited,ZFSet.mem_range]
  constructor
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨x,hx,rfl⟩ := (he _).mp hb
    exact ⟨⟨x,hx⟩,by rw [orderedName_value _ hg.inhabited,standard_value _ hg.inhabited]⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,(he _).mpr ⟨x.val,x.property,rfl⟩,
      by rw [orderedName_value _ hg.inhabited,standard_value _ hg.inhabited]⟩

end Idempotent_Ultrafilters.Universe.Site
