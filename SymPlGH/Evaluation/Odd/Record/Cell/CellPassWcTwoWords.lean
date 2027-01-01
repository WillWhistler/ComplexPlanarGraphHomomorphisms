module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterCode
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLetterTwoWords
public import SymPlGH.Evaluation.Odd.Codes.CopyPositionMap
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The half-passages of two codes of the cell on their ranges, natural for a map of their words (Lemma 15.17)

Lemma 15.17 (the half-passages through `V` and `Vᵛ` compressed to the ranges of the codes),
Lemmas 15.16 and 15.17 (the position map is a code map natural for the carriers), Lemma 13.19.

For codes `K`, `K'` of the cell on words `U`, `U'` with passages `Pw`, `Pw'` through the letters and a map `f : U → U'`
of words carried across the letter of a kept grade, with `f e = f` and `e' f = f` for the projections of the codes,
the compression `vᴴ f̂ v` of the reading of `f` to the ranges intertwines the half-passages of the codes on their
ranges (`passWc_natural₂`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

namespace RNatCell

open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Codes
  SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Detectors.Alpha

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.EDagY Notation.AlphY Notation.CBaseY Notation.CRLY Notation.ExtCY_2


variable {U U' : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : aread (AlphY).obj U ⟶ aread (AlphY).obj U} (Pw : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)
  {e' : U' ⟶ U'} {mu' : U' ⊗ U' ⟶ U'} {u' : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U'}
  (K' : CellWordCode Y U' e' mu' u') {Pi' : aread (AlphY).obj U' ⟶ aread (AlphY).obj U'}
  (Pw' : LetterPasses (AlphY) U' e'.hom Pi' mu'.hom u'.hom)

/-- **The reading of a map of words of two codes of the cell between the coordinates of the codes.** -/
def codeRead (f : U ⟶ U') : Matrix K'.code.H K.code.H ℂ := (CRLY) f

/-- **The reading of a map of words compressed to the ranges of two codes of the cell**: `v'ᴴ f̂ v`. -/
def codeReadR (f : U ⟶ U') : Matrix K'.codeR.H K.codeR.H ℂ :=
  HMul.hMul (HMul.hMul K'.rangeIsoᴴ (codeRead Y K K' f)) K.rangeIso

/-- **The reading of a map of words absorbing the projections of two codes is between their ranges**: from
`e ≫ f = f` and `f ≫ e' = f`, `f̂ P = f̂` and `P' f̂ = f̂` for the readings `P`, `P'` of the projections. -/
theorem codeRead_absorb {f : U ⟶ U'} (hf : f.hom ∈ (EActY).actual) (hfe : e ≫ f = f) (hef : f ≫ e' = f) :
    HMul.hMul (codeRead Y K K' f) (HMul.hMul K.rangeIso K.rangeIsoᴴ) = codeRead Y K K' f ∧
      HMul.hMul (HMul.hMul K'.rangeIso K'.rangeIsoᴴ) (codeRead Y K K' f) = codeRead Y K K' f := by
  have h1 := cellLastRead_comp Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv K.he hf
  have h2 := cellLastRead_comp Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv hf K'.he
  have k1 := h1.symm.trans (congrArg (CRLY) hfe)
  have k2 := h2.symm.trans (congrArg (CRLY) hef)
  rw [K.rangeIso_range, K'.rangeIso_range]
  exact ⟨k1, k2⟩

/-- **The half-passages of two codes of the cell on their ranges intertwine the compressed reading of a map of their
words** (Lemmas 15.16 and 15.17): for `f : U → U'` actual, absorbing the projections of the codes and
carried across the letter of the kept grade by the passages of the words, the compression `v'ᴴ f̂ v` intertwines the
half-passages `passWc`. -/
theorem passWc_natural₂ (m : Charged.KeptGrade period) {f : U ⟶ U'} (hf : f.hom ∈ (EActY).actual)
    (hfe : e ≫ f = f) (hef : f ≫ e' = f)
    (h : (f.hom ▷ (ExtCY).letter (letterOf m)) ≫ (Pw'.pass (letterOf m)).map =
      (Pw.pass (letterOf m)).map ≫ ((ExtCY).letter (letterOf m) ◁ f.hom)) :
    MatrixPassNatural (passWc Y K Pw m) (passWc Y K' Pw' m) (codeReadR Y K K' f) := by
  have hab := codeRead_absorb Y K K' hf hfe hef
  have hn : MatrixPassNatural (letterTc Y K Pw (letterOf m)) (letterTc Y K' Pw' (letterOf m)) (codeRead Y K K' f) :=
    letterTq_natural₂ Y Pw Pw' (letterOf m) hf h
  exact MatrixPassNatural.compress hn K.rangeIso K'.rangeIso hab.1 hab.2

end RNatCell

end SymPlGH.Evaluation.Odd.Record
