module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCode
public import SymPlGH.Evaluation.Odd.Record.ChargedInputs

/-!
# The square root of the block dimension of the cell in the field of the record (Lemma 15.17)

Lemma 15.17 (the scales `d_B^(±1/2)` of the code of the centre), Lemma 15.25 (the roots in the field).

The block dimension of the host of the cell is `hostDB`; its square root is the value of an element of the field of
the presentation (`hostDB_root`), read in the field of the record through its embedding (`cellBlockRoot`,
`cellBlockRoot_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k}
  {Lt : ResolvedLetters Fr (2 * period) (fun _ => q)} {letterSort : Fin (2 * period) → σ}
  {reader : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort reader)

/-- **The square root of the block dimension of the cell in the field of the record**: the root `√d_B` in the field
of the presentation (`hostDB_root`) read in the field of the record. -/
def cellBlockRoot : X.L.K := X.ι (hostDB_root Y).choose

/-- **The complex value of the root is the square root of the block dimension of the cell** (Section 15). -/
theorem cellBlockRoot_spec :
    X.L.complexEmbedding (cellBlockRoot Y X) = ((Real.sqrt (hostDB Y : ℝ) : ℝ) : ℂ) :=
  (X.hι _).trans (hostDB_root Y).choose_spec

end SymPlGH.Evaluation.Odd.Record.RNatCell
