module

public import SymPlGH.Decision.Compile.Bal.Graded.BrRule
public import SymPlGH.Decision.Spaces.Graded.GCtx

/-!
# Steps and reductions read by the forms of the certificate

See Lemma 44.1.
The forms of `Checks` read the regrouping of a concatenation (`rd_splitE`), the slide (`rd_slideT`) and the
map of a step (`rd_stepMapT`): the rule at its bare occurrence, then the object `B_r` slid to the left of
the prefix. The presented object of a step is presented by the right-nested wrap of the listed
presentation of `B_r` along the prefix. The rules of passing grading data are read by the rule entries
(`GradRd.RuleRd.ofBrAll`), and the readings are those of `GradReads` at exact scalars.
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

namespace BrAll

variable (Z : BrAll M Dt g)

/-- **The regrouping form reads the regrouping of a concatenation.** -/
theorem rd_splitE : ∀ x y : List (GLetter Z.Φ.n),
    Rd (splitE VV g.lets (x.map (cl Z.Φ)) (y.map (cl Z.Φ))) (Spaces.Graded.splitE Z.ltr x y) :=
  (GradRd.LetRd.ofBrAll Z).rd_splitE

/-- **The slide form reads the slide** (the slide isometry). -/
theorem rd_slideT (u : List (GLetter Z.Φ.n)) {X : M.C} (gX : GoodOb M.r (nO s g) X) {lX : List ℕ}
    (hX : M.r.ol X = lX) :
    Rd (slideT VV (strandOf VV g.lets (u.map (cl Z.Φ))) lX) ((Spaces.Graded.strS Z.ltr u).slide X) :=
  (GradRd.LetRd.ofBrAll Z).rd_slideT u gX hX

/-- The listed rule form reads the rule map of every legal rule. -/
theorem rd_ruleR_entry (r : Rule Z.Φ.n) (h : r.Legal Z.Φ) :
    Rd (ruleR VV g.lets g.fac (rentry g (cr Z.Φ r))) (Z.ruleR' r h) := by
  have hc := (Z.HR r h).code
  have e : ruleR VV g.lets g.fac (rentry g (cr Z.Φ r)) = rForm g s (cr Z.Φ r) := by
    unfold ruleR rForm; rw [hc]
  rw [e]; exact Z.rd_ruleR r h

end BrAll

/-- **The rules of passing grading data are read by the rule entries** (exact readings). -/
theorem GradRd.RuleRd.ofBrAll (Z : BrAll M Dt g) :
    GradRd.RuleRd ⊥ M.r (s.mat A) s.rows s.cols VV (nO s g) g.lets g.fac g.rules Z.rules where
  fac_eq := Z.hΦ
  B_ol x h := Z.ruleB_ol x h
  B_good x h := Z.ruleB_good x h
  B_rd x h u := .of_ex (Z.rd_ruleB x h u)
  R_rd x h := Z.rd_ruleR_entry x h

namespace BrAll

variable (Z : BrAll M Dt g)

/-- The wrap forms of the object of a step read the summands of the right-nested wrap of `B_r` along the
prefix. -/
theorem rd_stepObj (p : List (GLetter Z.Φ.n)) (r : Rule Z.Φ.n) (h : r.Legal Z.Φ) :
    ∀ q, ∃ t ∈ wrS VV g.lets g.wraps (p.map (cl Z.Φ)) (presJ (rentry g (cr Z.Φ r)).2.1),
      Rd t ((flatW Z.ltr p (Z.ruleB r h)).j q) :=
  fun q => ((GradRd.RuleRd.ofBrAll Z).rd_stepObj (GradRd.LetRd.ofBrAll Z) p r h q).exact

/-- The letter list of the object of a step. -/
theorem ol_stepObj (p : List (GLetter Z.Φ.n)) (r : Rule Z.Φ.n) (h : r.Legal Z.Φ) :
    M.r.ol ((Spaces.Graded.strS Z.ltr p).V ⊗ ((Z.ruleB r h).X ⊗ (Spaces.Graded.strS Z.ltr p).Vb)) =
      wrSrc g.lets (p.map (cl Z.Φ)) (rentry g (cr Z.Φ r)).2.1.1 :=
  (GradRd.RuleRd.ofBrAll Z).ol_stepObj (GradRd.LetRd.ofBrAll Z) p r h

/-- The first `|p|` codes of the codes of `p` followed by `X` are the codes of `p`. -/
theorem take_map_append (p : List (GLetter Z.Φ.n)) (X : List LetC) :
    (p.map (cl Z.Φ) ++ X).take p.length = p.map (cl Z.Φ) :=
  GradRd.take_codes_append Z.Φ p X

/-- Dropping `|p| + |U|` codes from the codes of `p` followed by `U ++ Q` leaves `Q`. -/
theorem drop_map_append (p : List (GLetter Z.Φ.n)) (U Q : List LetC) :
    (p.map (cl Z.Φ) ++ (U ++ Q)).drop (p.length + U.length) = Q :=
  GradRd.drop_codes_append Z.Φ p U Q

/-- **The form of the map of a step reads it** (Section 44: `R` at the bare occurrence, `B_r` slid to the
left of the prefix). -/
theorem rd_stepMapT {w : List (GLetter Z.Φ.n)} (sd : StepD Z.Φ w) :
    Rd (stepMapT VV g.lets g.rules g.fac (w.map (cl Z.Φ)) sd.p.length (cr Z.Φ sd.r)) (sd.map Z.rules) :=
  (GradRd.RuleRd.ofBrAll Z).rd_stepMapT (GradRd.LetRd.ofBrAll Z) sd

end BrAll

end SymPlGH.Decision.Compile.Bal.Graded
