module

public import SymPlGH.Paper.Section15CentreHost

/-!
# Maps of the host applied to column states (Lemma 15.17(b), step 15.p.4)

A map `g` of the balanced product of the two strand letters at the corner that is, through the comparison with the
opened host (`FineCentreWire.hostIso`), a map `R` of the opened host, sends the column state of a compressed column
`s` to the column state of `s'` whenever the matrix of `R` sends the compression of `s` to that of `s'`
(`FineCentreWire.columnState_comp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} {c : SymPlGH.Evaluation.Odd.Fine.FineCut d}

namespace FineCentreWire

variable {W : FineCentreWire c} {r' : ℕ} {V' : Matrix (Fin W.refDim) (Fin r') ℂ}
  {hV' : CornerData (regularAlg W.refMul W.centreChain.laws) V'}
  {hp' : V' * V'ᴴ ∈ regularAlg W.refMul W.centreChain.laws}
  {hpass : ∀ p : Bool, PassesCarrier W.refMul W.refUnit
    (numberedPass W.refNumbering (W.centreRef.c (some p))) (V' * V'ᴴ)}

/-- **A map of the host read through the opened host sends a column state to the column state of the image.** -/
theorem columnState_comp {s s' : Matrix (Fin W.refDim × (hostOpened W hV' hp' hpass).Y) Unit ℂ}
    (hs : ∀ T ∈ regularAlg W.refMul W.centreChain.laws,
      openedRight W.refMul W.refUnit (hostOpened W hV' hp' hpass).c T * s =
        (T ⊗ₖ (1 : Matrix (hostOpened W hV' hp' hpass).Y (hostOpened W hV' hp' hpass).Y ℂ)) * s)
    (hs' : ∀ T ∈ regularAlg W.refMul W.centreChain.laws,
      openedRight W.refMul W.refUnit (hostOpened W hV' hp' hpass).c T * s' =
        (T ⊗ₖ (1 : Matrix (hostOpened W hV' hp' hpass).Y (hostOpened W hV' hp' hpass).Y ℂ)) * s')
    (g : letterObj (openedLetters (W.centreLetters hV' hp' hpass)) true ⊗
        letterObj (openedLetters (W.centreLetters hV' hp' hpass)) false ⟶
      letterObj (openedLetters (W.centreLetters hV' hp' hpass)) true ⊗
        letterObj (openedLetters (W.centreLetters hV' hp' hpass)) false)
    (Rm : (hostOpened W hV' hp' hpass).letter ⟶ (hostOpened W hV' hp' hpass).letter)
    (hg : BalObj.hom g = (hostIso W hV' hp' hpass).hom ≫ Rm ≫ (hostIso W hV' hp' hpass).inv)
    (hR : BimCat.mat Rm * cornerColumn s = cornerColumn s') :
    columnState hs ≫ g = columnState hs' := by
  apply BimCat.state_ext_unitVec
  change BimCat.mat (BalObj.hom (columnState hs) ≫ BalObj.hom g) *ᵥ _ =
    BimCat.mat (BalObj.hom (columnState hs')) *ᵥ _
  rw [BimCat.mat_comp, ← Matrix.mulVec_mulVec, columnState_unitVec, columnState_unitVec, hg, BimCat.mat_comp,
    BimCat.mat_comp]
  have hii : BimCat.mat (hostIso W hV' hp' hpass).hom * BimCat.mat (hostIso W hV' hp' hpass).inv = 1 := by
    rw [← BimCat.mat_comp, Iso.inv_hom_id, BimCat.mat_id]
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hii, Matrix.mul_one, ← Matrix.mulVec_mulVec,
    mulVec_col, hR]

end FineCentreWire

end SymPlGH.Paper.Section15
