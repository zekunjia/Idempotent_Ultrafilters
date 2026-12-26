module

public import Idempotent_Ultrafilters.RelLimit
public import Idempotent_Ultrafilters.UniverseDiagonal

/-! # Boolean tests on internal sequences of families -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Rel

open Set

variable {p r u v q : Mixed.Family} {f g : ℕ → Mixed.Family}

theorem Seq.term (hf : Seq M f) (h : TransitiveZF M) {k : ℕ} {a : Env k → ℕ}
    (ha : Number M a) : Term M fun v => family (f (a v)) :=
  Diagonal.term h hf ha

theorem Seq.eq_mem (hf : Seq M f) (h : TransitiveZF M) (hg : Seq M g) :
    {n | f n = g n} ∈ reals M := by
  have x := (first M 0).num h
  exact (realAbstraction h (fun _ : Env 0 => fun i => f i = g i)
    (((hf.term h x).eq (hg.term h x)).congr fun _ _ => family_inj.eq_iff)).closed
    Fin.elim0 (fun i => Fin.elim0 i)

theorem Seq.test_mem (hf : Seq M f) (h : TransitiveZF M) {A : Set ℕ} (ha : A ∈ reals M) :
    {n | A ∈ f n} ∈ reals M := by
  have t : RealTerm M (fun _ : Env 1 => A) := Term.param ha
  exact (realAbstraction h (fun _ : Env 0 => fun i => A ∈ f i)
    ((t.mem (hf.term h ((first M 0).num h))).congr fun _ _ => mem_family)).closed
    Fin.elim0 (fun i => Fin.elim0 i)

theorem Seq.const (h : TransitiveZF M) (hr : family r ∈ M) : Seq M fun _ => r := by
  have x : Term M (fun _ : Env 1 => family r) := Term.param hr
  obtain ⟨g,hm,he⟩ := x.graph_mem h h.infinity
  unfold Seq
  convert hm using 1
  ext z
  rw [mem_omegaGraph,he]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨nat i,nat_mem_omega _,rfl⟩
  · rintro ⟨x,hx,heq⟩
    obtain ⟨i,rfl⟩ := mem_omega.mp hx
    exact ⟨i,heq⟩

end Rel


end Idempotent_Ultrafilters.Universe
