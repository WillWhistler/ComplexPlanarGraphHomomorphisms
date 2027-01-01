module

public import SymPlGH.Decision.Compile.Bal.RowsDec
public import SymPlGH.Decision.Compile.Bal.OddPal.Base

/-!
# The primitive states of the odd palette

See Section 44. The literal palette of a cyclic datum (`OddBase`) gives
primitive states on the charge words of its generators (`oddPrims`), boxed in their words (`oddPrims_boxed`).
Literal expressions over a smaller base are literal expressions over a larger one (`litGen_mono`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddPal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Diagram SymPlGH.Decision.Rows SymPlGH.Decision.Branch
open SymPlGH.Decision.Compile.Bal.OrdPal (LPh primsOn BaseP GenL fullOn letterOn litGen_boxed)
open RowsCert RowsEnc RowsCoh RowsLit

variable {Λ κ : Type} {nL : Λ ⊕ κ → ℕ}

/-- Literal expressions over a smaller base are literal expressions over a larger base. -/
theorem litGen_mono {base base' : Word (Λ ⊕ κ) → Word (Λ ⊕ κ) → FM → Prop}
    (h : ∀ X Y t, base X Y t → base' X Y t) {X Y : Word (Λ ⊕ κ)} {t : FM} (ht : LitGen nL base X Y t) :
    LitGen nL base' X Y t := by
  induction ht with
  | base hb => exact LitGen.base (h _ _ _ hb)
  | id X => exact LitGen.id X
  | comp _ _ ih₁ ih₂ => exact LitGen.comp ih₁ ih₂
  | tensor _ _ ih₁ ih₂ => exact LitGen.tensor ih₁ ih₂
  | adjoint _ ih => exact LitGen.adjoint ih
  | zero X Y => exact LitGen.zero X Y
  | add _ _ ih₁ ih₂ => exact LitGen.add ih₁ ih₂
  | smul c _ ih => exact LitGen.smul c ih
  | assoc X Y Z => exact LitGen.assoc X Y Z
  | lunitor X => exact LitGen.lunitor X
  | runitor X => exact LitGen.runitor X

/-- The letter list of the word built from `l` is `l` with its letters renamed. -/
theorem wlistL_wT' {σ' : Type} (lt : σ' → Λ ⊕ κ) : ∀ l : List σ', wlistL (wT lt l) = l.map lt
  | [] => rfl
  | a :: l => by simp [wT, wlistL, wlistL_wT' lt l]

end SymPlGH.Decision.Compile.Bal.OddPal
