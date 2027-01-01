module

public import SymPlGH.Decision.Compile.Bal.Graded.BrPath

/-!
# Reductions read by the forms of the certificate

See Lemma 44.1. A reduction (`SPath`) has the code list of its steps (`codesOf`: position and
rule code of each step). The form `pathT` along this code list reads the map of the reduction, and its
presented object is presented by the tensor product of the right-nested wraps of the objects `B_r` of its
steps (`flatPath`, `rd_pathT`). The flat presentation is equivalent to the presentation of the object of the
reduction (`flatPath_sim`). The readings are those of `GradReads` at the rules of passing grading data.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Graded FactorsC PObj

variable {s : Shape} {A : ℕ → FM} {M : Model s A} {Dt : M.WData} {g : GPart}

local notation "Rd" => Reads M.r (s.mat A) s.rows s.cols
local notation "VV" => ltabOf s g

/-! ### Reductions -/

namespace BrAll

variable (Z : BrAll M Dt g)

/-- **The flat presentation of the object of a reduction**: the tensor product of the right-nested wraps
of the objects of its steps. -/
abbrev flatPath {w : List (GLetter Z.Φ.n)} (P : SPath Z.Φ w) : Pres (genWordCat M.d Dt.G) (P.obj Z.rules).X :=
  GradRd.flatPath Z.rules P

/-- The presentation of the object of a reduction path is equivalent to its flat presentation. -/
theorem flatPath_sim : ∀ {w : List (GLetter Z.Φ.n)} (P : SPath Z.Φ w), PSim (P.obj Z.rules).pres (Z.flatPath P) :=
  GradRd.flatPath_sim Z.rules

/-- The object of every reduction path is good. -/
theorem good_obj : ∀ {w : List (GLetter Z.Φ.n)} (P : SPath Z.Φ w), GoodOb M.r (nO s g) (P.obj Z.rules).X :=
  (GradRd.RuleRd.ofBrAll Z).good_obj (GradRd.LetRd.ofBrAll Z)

/-- **The reduction form reads the map of a reduction**, every summand of its object by a listed form of the
flat presentation, and gives the letter list of its object. -/
theorem rd_pathT : ∀ {w : List (GLetter Z.Φ.n)} (P : SPath Z.Φ w),
    Rd (pathT VV g.lets g.wraps g.rules g.fac (codesOf P) (w.map (cl Z.Φ))).1 (P.map Z.rules) ∧
    (∀ q, ∃ t ∈ (pathT VV g.lets g.wraps g.rules g.fac (codesOf P) (w.map (cl Z.Φ))).2.1,
      Rd t ((Z.flatPath P).j q)) ∧
    (pathT VV g.lets g.wraps g.rules g.fac (codesOf P) (w.map (cl Z.Φ))).2.2 = M.r.ol (P.obj Z.rules).X := by
  intro w P
  obtain ⟨h1, h2, h3⟩ := (GradRd.RuleRd.ofBrAll Z).rd_pathT (GradRd.LetRd.ofBrAll Z) P
  exact ⟨h1, fun q => (h2 q).exact, h3⟩

end BrAll

end SymPlGH.Decision.Compile.Bal.Graded
