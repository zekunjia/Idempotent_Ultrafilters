module

public import Idempotent_Ultrafilters.MassAtom
public import Idempotent_Ultrafilters.MassActiveTurn

/-! # Invariance under single-coordinate flips gives fair bits -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Space

open ForcingName
open scoped symmDiff

variable {M : Set V} {d : Space M} {H B A : V} {n : ℕ}

noncomputable def digits (M : Set V) (H : V) (i : ℕ) :=
  constant (bit M (coords M H) (nat i))

private theorem split_coin (mh : H ∈ M) (cx : d.X = world M H)
    (cb : d.C = active M H B) (iv : Invariant M H B d.w)
    (a : A ∈ d.C) {b : Fin n → Bool}
    (spec : ∀ x ∈ d.X, x ∈ A ↔ ∀ i : Fin n, nat i.val ∈ x ↔ b i = true) :
    d.w (A ∩ bit M (coords M H) (nat n)) = d.w (A \ bit M (coords M H) (nat n)) := by
  let g : V := {nat n}
  have mg : g ∈ masks M := by
    refine mem_masks.mpr ⟨insert_mem d.model (nat_mem_model d.model _) d.model.empty,?_⟩
    exact fun _ e => (ZFSet.mem_singleton.mp e).symm ▸ nat_mem_omega n
  have stable (x : V) (mx : x ∈ world M H) : turn M H g x ∈ A ↔ x ∈ A := by
    rw [spec _ (cx.symm ▸ turn_into d.model mh mg x mx),spec _ (cx.symm ▸ mx)]
    refine forall_congr' fun i => iff_congr ?_ Iff.rfl
    have ne := nat_inj.ne i.isLt.ne
    simp [nat_turn,mem_symm,g,ne]
  let E := bit M (coords M H) (nat n)
  have cd : A \ E ∈ d.C := d.alg.diff _ a _ (by
    rw [cb]; exact bit_supported d.model (coords_mem d.model mh) (nat_coords ..) (nat_coords ..))
  have eq : A ∩ E = inverse (world M H) (turn M H g) (A \ E) := by
    ext x
    rw [ZFSet.mem_inter,mem_inverse]
    by_cases mx : x ∈ world M H
    · have my := turn_into d.model mh mg x mx
      rw [and_iff_right mx,ZFSet.mem_sdiff,stable x mx]
      unfold E
      rw [mem_bit,mem_bit,and_iff_right mx,and_iff_right my]
      simp [nat_turn,mem_symm,g]
    · exact iff_of_false (fun e => mx (cx ▸ d.alg.sub A a e.1)) (fun e => mx e.1)
  exact (congrArg d.w eq).trans (iv g mg _ (cb ▸ cd))

theorem digit_event (mh : H ∈ M) (cb : d.C = active M H B) (i : ℕ) :
    d.Event (digits M H i) := by
  apply d.constant_event
  rw [cb]
  exact bit_supported d.model (coords_mem d.model mh) (nat_coords ..) (nat_coords ..)

theorem digits_internal (h : TransitiveZF M) (mh : H ∈ M) :
    omegaGraph (digits M H) ∈ M :=
  omegaGraph_of_term h (constant_term h (bit_term h
    (Term.param (coords_mem h mh)) ((first M 0).num h)))

private theorem words (mh : H ∈ M) (cx : d.X = world M H) (cb : d.C = active M H B)
    (iv : Invariant M H B d.w) (n : ℕ) (b : Fin n → Bool) :
    ∃ A ∈ d.C, d.w A = 1 / 2 ^ n ∧
      (∀ x ∈ d.X, x ∈ A ↔ ∀ i : Fin n, nat i.val ∈ x ↔ b i = true) ∧
      ∀ G, d.site.GroundGeneric G → (d.Hit G (constant A) ↔
        ∀ i : Fin n, d.Hit G (digits M H i.val) ↔ b i = true) := by
  induction n with
  | zero =>
    refine ⟨d.X,d.alg.univ,by simp [d.charge.total],fun x hx => by simp [hx],?_⟩
    intro G hg
    exact iff_of_true (d.hit_total hg) (fun i => Fin.elim0 i)
  | succ n ih =>
    obtain ⟨A,ha,w,spec,hit⟩ := ih (fun i => b i.castSucc)
    let E := bit M (coords M H) (nat n)
    have ce : E ∈ d.C := by
      rw [cb]
      exact bit_supported d.model (coords_mem d.model mh) (nat_coords ..) (nat_coords ..)
    have split := d.charge.split d.model (d.model.transitive d.alg.family ha)
      (d.model.transitive d.alg.family ce)
    have eq : d.w (A ∩ E) = d.w (A \ E) := split_coin mh cx cb iv ha spec
    have digit := digit_event mh cb n
    have atom : d.Event (constant A) := d.constant_event ha
    cases e : b (Fin.last n) with
    | true =>
      refine ⟨A ∩ E,d.alg.inter _ ha _ ce,?_,?_,?_⟩
      · rw [pow_succ,← div_div,← w]
        linarith
      · intro x mx
        rw [ZFSet.mem_inter,spec x mx,Fin.forall_fin_succ',e]
        simp [E,cx ▸ mx]
      · intro G hg
        have t : constant (A ∩ E) = meet (constant A) (digits M H n) := by
          apply congrArg omegaGraph
          funext i
          simp [digits,E]
        rw [t,d.hit_meet hg atom digit,hit G hg,Fin.forall_fin_succ',e]
        simp
    | false =>
      refine ⟨A \ E,d.alg.diff _ ha _ ce,?_,?_,?_⟩
      · rw [pow_succ,← div_div,← w]
        linarith
      · intro x mx
        rw [ZFSet.mem_sdiff,spec x mx,Fin.forall_fin_succ',e]
        simp [E,cx ▸ mx]
      · intro G hg
        have t : constant (A \ E) = diff (constant A) (digits M H n) := by
          apply congrArg omegaGraph
          funext i
          simp [digits,E]
        rw [t,d.hit_diff hg atom digit,hit G hg,Fin.forall_fin_succ',e]
        simp

theorem fair_digits (mh : H ∈ M) (cx : d.X = world M H) (cb : d.C = active M H B)
    (iv : Invariant M H B d.w) : d.Fair (digits M H) := by
  intro n b
  obtain ⟨A,ha,w,_,hit⟩ := words mh cx cb iv n b
  exact ⟨_,d.constant_event ha,(volume_constant d.w A).trans w,hit⟩

end Idempotent_Ultrafilters.Universe.Mass.Space
