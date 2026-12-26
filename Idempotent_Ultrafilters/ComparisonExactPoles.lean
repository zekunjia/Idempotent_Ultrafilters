module

public import Idempotent_Ultrafilters.ComparisonExactRead

/-! # Reusing a given membership parameter for the two comparison predicates -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Arrays.Serial

open ForcingName Set Words Filter

variable {W B : Set V} {R : Words.Family} {z A : Set ℕ} {δ : V} {φ : Formula 3}

def Probe (W : Set V) (φ : Formula 3) (t : Bool) (v : Env 4) :=
  ∃ c ∈ W, c ⊆ ZFSet.omega ∧ φ.sat W (Fin.cons c (args (v 3) (v 2))) ∧
    checks t (asReal (v 1)) (asReal (v 0)) (asReal c)

theorem probe_test (φ : Formula 3) (t : Bool) :
    Fragment.Test (fun W => Probe W φ t) := by
  apply Fragment.exValue (fun W v c => c ⊆ ZFSet.omega ∧
    φ.sat W (Fin.cons c (args (v 3) (v 2))) ∧
    checks t (asReal (v 1)) (asReal (v 0)) (asReal c))
  apply ((Fragment.top 4).sub Fragment.Expr.omega).and
  apply Fragment.Test.and
  · have test : Fragment.Test fun M v => φ.sat M v := ⟨φ,Eventually.of_forall fun _ _ _ => Iff.rfl⟩
    apply (test.reindex (Fin.cons (0 : Fin 5) (Fin.cons 3 (fun _ : Fin 1 => 4)))).congr
    intro _ v _
    have e : v ∘ Fin.cons (0 : Fin 5) (Fin.cons 3 (fun _ : Fin 1 => 4)) =
        Fin.cons (v 0) (args (drop v 3) (drop v 2)) := by
      funext i
      fin_cases i <;> rfl
    rw [e]
  · exact checks_test t (Fragment.Expr.var 2).toReal (Fragment.Expr.var 1).toReal
      (Fragment.top 4).toReal

noncomputable def session (x a p d : V) : Env 4 :=
  Fin.cons x (Fin.cons a (args d p))

theorem named_probe (hw : TransitiveZF W) (sub : B ⊆ W) (bz : z ∈ reals B)
    (bd : δ ∈ B) (ba : A ∈ reals B) (φ : Formula 3) (t : Bool) :
    Named W B (fun v : Env 1 => Probe W φ t (session (v 0) (real A) (real z) δ)) := by
  let v (r : Env 1) := session (r 0) (real A) (real z) δ
  have param {x : V} (mx : x ∈ B) : Expr W B (fun _ : Env 1 => x) := Expr.param ⟨sub mx,mx⟩
  have u : ∀ i, Expr W B (fun r => v r i) := by
    intro i
    fin_cases i
    · exact top W B 0
    · exact param ba
    · exact param bz
    · exact param bd
  have closed {l : ℕ} {g : Env l → V} (t : Expr W B g) :
      Named W B (fun r => g r ∈ W) :=
    (t.eq t).congr fun r hr => iff_of_true rfl (t.closed r hr)
  obtain ⟨ψ,d⟩ := probe_test φ t
  exact (Named.instantiate (Set.Subset.rfl (s := W)) closed ψ (e := v) u).congr
    fun r hr => (Fragment.at_zf d hw _ (fun i => (u i).closed r hr)).symm

theorem probe_iff (hw : TransitiveZF W) (r : Internal W R)
    (test : ∀ c ∈ reals W, c ∈ serials R ↔
      φ.sat W (Fin.cons (real c) (args δ (real z)))) (t : Bool) (A X : Set ℕ) :
    Probe W φ t (session (real X) (real A) (real z) δ) ↔
      ∃ Y ∈ reals W, Occurs R (mask A) true Y ∧ supports t X Y := by
  rw [← check_iff hw r]
  change (∃ c ∈ W, c ⊆ ZFSet.omega ∧ φ.sat W (Fin.cons c (args δ (real z))) ∧
    checks t (asReal (real A)) (asReal (real X)) (asReal c)) ↔ _
  rw [asReal_real,asReal_real]
  constructor
  · rintro ⟨c,mc,sub,e,d⟩
    obtain ⟨C,rfl⟩ := subset_omega_iff.mp sub
    exact ⟨C,(test C mc).mpr e,by rwa [asReal_real] at d⟩
  · rintro ⟨c,hc,d⟩
    have mc := domain hw (r.serials_mem hw) hc
    exact ⟨_,mc,real_subset_omega c,(test c mc).mp hc,by rwa [asReal_real]⟩

theorem named_section (hw : TransitiveZF W) (hb : TransitiveZF B) (sub : B ⊆ W)
    (bz : z ∈ reals B) (bd : δ ∈ B) (ba : A ∈ reals B) (r : Internal W R)
    (test : ∀ c ∈ reals W, c ∈ serials R ↔
      φ.sat W (Fin.cons (real c) (args δ (real z)))) (t : Bool) :
    ∃ y ∈ B, ∃ ψ : Formula 2, ∀ X ∈ reals W, Pole W R t A X ↔ ψ.sat W (args y (real X)) := by
  have d := named_probe hw sub bz bd ba φ t
  cases t
  · obtain ⟨y,my,ψ,e⟩ := pack_named hw hb.empty (fun _ a _ b => ordered_mem hb a.2 b.2) d.neg
    refine ⟨y,my.2,ψ,fun X mx => Iff.trans ?_ (e _ mx)⟩
    rw [probe_iff hw r test]
    simp [Pole,supports]
  · obtain ⟨y,my,ψ,e⟩ := pack_named hw hb.empty (fun _ a _ b => ordered_mem hb a.2 b.2) d
    refine ⟨y,my.2,ψ,fun X mx => Iff.trans ?_ (e _ mx)⟩
    rw [probe_iff hw r test]
    rfl

end Idempotent_Ultrafilters.Universe.Arrays.Serial
