module

public import SymPlGH.Decision.Compile.Bal.Graded.BrLet
public import SymPlGH.Decision.Compile.Bal.Graded.BrFlat

/-!
# The strands of strings in a model of the shape

See Section 44. With a
grading letter (`mkLet`) for every letter of the factors, the strand of a string (`strS`) is read by the
strand forms of `Checks`: its letter lists, its cup and its evaluation (`rd_strand`), and the regrouping of
a concatenation (`rd_splitE`). The grading letters of the factors are read by the letter entries
(`GradRd.LetRd.of_hl`), and the readings are those of `GradReads` at exact scalars.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Graded FactorsC

variable {s : Shape} {A : ℕ → FM} {M : Model s A} {Dt : M.WData} {g : GPart}

/-- **The grading letters of the factors**: the grading letter of the entry of every letter. -/
def ltrOf (E : BrEnv M Dt g) (Φ : Factors) (HL : ∀ a : GLetter Φ.n, LetH M g (letIdx g.lets (cl Φ a))) :
    GLetter Φ.n → GLetS (d := M.d) Dt.G :=
  fun a => mkLet E (HL a)

section Strand

variable (E : BrEnv M Dt g) (Φ : Factors) (HL : ∀ a : GLetter Φ.n, LetH M g (letIdx g.lets (cl Φ a)))
include E HL

local notation "Rd" => Reads M.r (s.mat A) s.rows s.cols
local notation "VV" => ltabOf s g

/-- The letter list of the strand object of a grading letter is its strand code. -/
theorem ltr_s (a : GLetter Φ.n) : M.r.ol ((ltrOf E Φ HL a).g.s) = [lS (letOf g.lets (cl Φ a))] := (HL a).ol_s E
/-- The letter list of the barred strand object of a grading letter is its barred strand code. -/
theorem ltr_sb (a : GLetter Φ.n) : M.r.ol ((ltrOf E Φ HL a).g.sb) = [lSb (letOf g.lets (cl Φ a))] :=
  (HL a).ol_sb E
/-- The cup of a grading letter is read by its cup form. -/
theorem ltr_cup (a : GLetter Φ.n) : Rd (cupT (letOf g.lets (cl Φ a))) (ltrOf E Φ HL a).g.cup := (HL a).rd_cup E
/-- The right cup of a grading letter is read by its right cup form. -/
theorem ltr_cupR (a : GLetter Φ.n) : Rd (cupRT (letOf g.lets (cl Φ a))) (ltrOf E Φ HL a).cupR := (HL a).rd_cupR E

/-- **The grading letters of the factors are read by the letter entries** (exact readings). -/
theorem GradRd.LetRd.of_hl : GradRd.LetRd ⊥ M.r (s.mat A) s.rows s.cols VV (nO s g) s.gc g.lets g.wraps (ltrOf E Φ HL) :=
  ⟨E.hV, E.wordRd, ltr_s E Φ HL, ltr_sb E Φ HL, fun a => (HL a).code' E, ltr_cup E Φ HL, ltr_cupR E Φ HL,
    fun a u => .of_ex ((HL a).rd_unit E u), fun a x u => .of_ex ((HL a).rd_letter E x u)⟩

/-- **The strand forms read the strand of a string**: the letter lists, the cup and the evaluation. -/
theorem rd_strand : ∀ u : List (GLetter Φ.n),
    M.r.ol (Spaces.Graded.strS (ltrOf E Φ HL) u).V = (strandOf VV g.lets (u.map (cl Φ))).1 ∧
    M.r.ol (Spaces.Graded.strS (ltrOf E Φ HL) u).Vb = (strandOf VV g.lets (u.map (cl Φ))).2.1 ∧
    GoodOb M.r (nO s g) (Spaces.Graded.strS (ltrOf E Φ HL) u).V ∧
    GoodOb M.r (nO s g) (Spaces.Graded.strS (ltrOf E Φ HL) u).Vb ∧
    Rd (strandOf VV g.lets (u.map (cl Φ))).2.2.1 (Spaces.Graded.strS (ltrOf E Φ HL) u).c ∧
    Rd (strandOf VV g.lets (u.map (cl Φ))).2.2.2 (Spaces.Graded.strS (ltrOf E Φ HL) u).ev :=
  (GradRd.LetRd.of_hl E Φ HL).rd_strand

/-- The identification `eP` between two strands at an object is trivial for the flat reading of the
    model. -/
theorem triv_eP (S S' : GStrand (genWordCat M.d Dt.G)) (X : M.C) : M.r.Triv (GStrand.eP S S' X) :=
  GradRd.triv_eP M.r S S' X

/-- **The wrap forms read the right-nested wraps** of a presented object along a string: every summand of the
wrap is read by a listed form when every summand of the object is. -/
theorem rd_wrS (Z : PObj (genWordCat M.d Dt.G)) (hZ : GoodOb M.r (nO s g) Z.X) {LZ : List TM}
    (htZ : ∀ i, ∃ t ∈ LZ, Rd t (Z.j i)) : ∀ u : List (GLetter Φ.n),
    ∀ q, ∃ t ∈ wrS VV g.lets g.wraps (u.map (cl Φ)) LZ, Rd t ((flatW (ltrOf E Φ HL) u Z).j q) :=
  fun u q => ((GradRd.LetRd.of_hl E Φ HL).rd_wrS Z hZ (fun i => .of_ex (htZ i)) u q).exact

end Strand

end SymPlGH.Decision.Compile.Bal.Graded
