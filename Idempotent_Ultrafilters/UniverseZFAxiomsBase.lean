module

public import Idempotent_Ultrafilters.UniverseDeduction

/-! # Derived connectives and the fixed axioms of Zermelo–Fraenkel set theory -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.ZFSyntax

open ForcingName

variable {n : ℕ} {M : Set V}

def all (p : Formula (n+1)) : Formula n := p.neg.ex.neg

def implies (p q : Formula n) := (p.and q.neg).neg

def bicond (p q : Formula n) := (implies p q).and (implies q p)

def either (p q : Formula n) := (p.neg.and q.neg).neg

theorem sat_all (p : Formula (n+1)) (v : Env n) :
    (all p).sat M v ↔ ∀ x ∈ M, p.sat M (Fin.cons x v) := by
  simp [all,Formula.sat]

theorem sat_implies (p q : Formula n) (v : Env n) :
    (implies p q).sat M v ↔ (p.sat M v → q.sat M v) := by
  simp [implies,Formula.sat]

theorem sat_bicond (p q : Formula n) (v : Env n) :
    (bicond p q).sat M v ↔ (p.sat M v ↔ q.sat M v) := by
  rw [bicond,Formula.sat,sat_implies,sat_implies]
  exact iff_iff_implies_and_implies.symm

theorem sat_either (p q : Formula n) (v : Env n) :
    (either p q).sat M v ↔ (p.sat M v ∨ q.sat M v) := by
  rw [either,Formula.sat,Formula.sat,Formula.sat,Formula.sat]
  tauto

def extensionality : Formula 0 :=
  all (all (implies (all (bicond (.mem 0 2) (.mem 0 1))) (.eq 1 0)))

def empty : Formula 0 := .ex (all (.neg (.mem 0 1)))

def pairing : Formula 0 :=
  all (all (.ex (all (bicond (.mem 0 1) (either (.eq 0 3) (.eq 0 2))))))

def union : Formula 0 :=
  all (.ex (all (bicond (.mem 0 1) (.ex (.and (.mem 0 3) (.mem 1 0))))))

def power : Formula 0 :=
  all (.ex (all (bicond (.mem 0 1) (all (implies (.mem 0 1) (.mem 0 3))))))

def foundation : Formula 0 :=
  all (implies (.ex (.mem 0 1))
    (.ex (.and (.mem 0 1) (all (.neg (.and (.mem 0 1) (.mem 0 2)))))))

/-- Existence of an inductive set; the empty set and singleton
successor are characterized in the language of membership. -/
def infinity : Formula 0 :=
  .ex (.and (.ex (.and (.mem 0 1) (all (.neg (.mem 0 1)))))
    (all (implies (.mem 0 1) (.ex (.and (.mem 0 2)
      (all (bicond (.mem 0 1) (either (.eq 0 2) (.mem 0 2)))))))))

end Idempotent_Ultrafilters.Universe.ZFSyntax
