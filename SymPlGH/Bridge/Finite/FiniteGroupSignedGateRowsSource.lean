module

public import SymPlGH.Problem.Finite.FiniteGroupSignedGateWellFormed
public import SymPlGH.Source.Numeric.NumericSignedChargeChainRowsProgram
public import SymPlGH.Bridge.Challenge.ChallengeNonplanarCSPProgram

/-!
# Exact source-paid CSP rows for a signed charge chain

The numeric TM2 row compiler agrees with the raw CSP specification:
one initial equality, the charge gates in reverse word order, and one
final equality. This theorem concerns supplied fixed-language gate
templates; obtaining those templates from a charged palette is a
separate construction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open SymPlGH.Source
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_finiteGroupSignedGateRowsSource := natBitEncoding
abbrev B_finiteGroupSignedGateRowsSource := boolBitEncoding
abbrev LN_finiteGroupSignedGateRowsSource := listBitEncoding N_finiteGroupSignedGateRowsSource
abbrev T_finiteGroupSignedGateRowsSource := prodBitEncoding N_finiteGroupSignedGateRowsSource LN_finiteGroupSignedGateRowsSource
abbrev LT_finiteGroupSignedGateRowsSource := listBitEncoding T_finiteGroupSignedGateRowsSource
abbrev L_finiteGroupSignedGateRowsSource := prodBitEncoding N_finiteGroupSignedGateRowsSource B_finiteGroupSignedGateRowsSource
abbrev LL_finiteGroupSignedGateRowsSource := listBitEncoding L_finiteGroupSignedGateRowsSource
abbrev R_finiteGroupSignedGateRowsSource := prodBitEncoding LT_finiteGroupSignedGateRowsSource N_finiteGroupSignedGateRowsSource
abbrev E_finiteGroupSignedGateRowsSource := prodBitEncoding N_finiteGroupSignedGateRowsSource (prodBitEncoding N_finiteGroupSignedGateRowsSource N_finiteGroupSignedGateRowsSource)
abbrev I_finiteGroupSignedGateRowsSource := prodBitEncoding R_finiteGroupSignedGateRowsSource (prodBitEncoding LL_finiteGroupSignedGateRowsSource E_finiteGroupSignedGateRowsSource)
abbrev Input_finiteGroupSignedGateRowsSource :=
  (List (ℕ × List ℕ) × ℕ) ×
    (List (ℕ × Bool) × (ℕ × (ℕ × ℕ)))

/-- Convert the costed numeric row word to the canonical raw CSP
constraint encoding without changing its bytes. -/
noncomputable def signedChargeChainRowsProgram :
    Program Input_finiteGroupSignedGateRowsSource (List RawConstraint) I_finiteGroupSignedGateRowsSource
      (listBitEncoding RawConstraint.bitEncoding) :=
  (mapFramedList numericLeftCSPConstraintProgram).comp
    numericSignedChargeChainRowsProgram

/-- The chain rows program writes the signed charge chain rows. -/
@[simp] theorem signedChargeChainRowsProgram_run
    (templates : List SignedGateTemplate)
    (equalityLabel fresh start target : ℕ)
    (word : List (ℕ × Bool)) :
    signedChargeChainRowsProgram.run
      ((templates, fresh),
        (word, (equalityLabel, (start, target)))) =
      rawSignedChargeChainRows templates
        equalityLabel fresh start target word := by
  rw [signedChargeChainRowsProgram, Program.comp_run,
    mapFramedList_run,
    numericSignedChargeChainRowsProgram_run]
  unfold rawSignedChargeChainRows
  change (List.map numericCSPConstraint
    ((equalityLabel, [start, fresh]) ::
      (word.reverse.mapIdx fun index letter =>
        let template := templates.getD letter.1 (0, [])
        (template.1, template.2 ++
          if letter.2 then
            [fresh + index + 1, fresh + index]
          else
            [fresh + index, fresh + index + 1])) ++
      [(equalityLabel, [fresh + word.length, target])])) = _
  have hgate :
      (word.reverse.mapIdx fun index letter =>
        let template := templates.getD letter.1 (0, [])
        (template.1, template.2 ++
          if letter.2 then
            [fresh + index + 1, fresh + index]
          else
            [fresh + index, fresh + index + 1])).map
            numericCSPConstraint =
        word.reverse.mapIdx fun index letter =>
          rawSignedChargeGateRow templates fresh index letter := by
      rw [List.mapIdx_eq_ofFn, List.map_ofFn,
        List.mapIdx_eq_ofFn]
      apply List.ofFn_inj.mpr
      funext index
      rfl
  simp only [List.map_cons, List.map_append]
  rw [hgate]
  rfl

end SymPlGH.Bridge
