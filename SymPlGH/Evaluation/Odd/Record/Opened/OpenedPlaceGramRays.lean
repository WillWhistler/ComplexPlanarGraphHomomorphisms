module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramBank
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedExtended
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCode
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBundles
public import SymPlGH.Evaluation.Odd.Typed.Cyclic
public import SymPlGH.Problem.Cyclic.CyclicCheckerboardRawType
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The Gram of an action of a code on the pair of a fused letter has finitely many power rays (Section 15)

Section 13 (the powers rule), Lemma 15.17 (the serial powers are actual; the reader and its adjoint are
actual).

For an action `ρ` of a code realized in the opened word of a word of charged letters by an isometry `emb`, acting on
the pair of a fused letter, whose adjoint slices are a member from the pair to the opened word beside the pair (the
charts: the pin chart of the pair and the chart of the opened word after `emb`), the Hilbert–Schmidt Gram of the slices
is a member on the opened word (`Codes.placeGram_mem_bank`, through the complex mirror of the local palette and a
conjugation of the field), so its powers lie on finitely many rays when the presentation has finite raw type
(`placeGram_finitePowerRays_of_pair`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

open scoped Notation.Lp

/-- **The chart of the opened word of a word after an isometry of a code is an isometry.** -/
theorem openedKeptChart_mul_iso (w : List (Fin (Charged.dLetters period))) {H : Type} [Fintype H] [DecidableEq H]
    {emb : Matrix (openedIdx S w) H ℂ} (hemb : embᴴ * emb = 1) :
    (openedKeptChart S w * emb)ᴴ * (openedKeptChart S w * emb) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (openedKeptChart S w)ᴴ,
    openedKeptChart_iso S w, Matrix.one_mul, hemb]

/-- **The Gram of an action on the pair of a fused letter with an actual coaction of its adjoint slices has finitely
many power rays** (for Lemma 15.17): the Gram is a member on the opened word at an isometric chart, and the
boundary rays of the local palette are finite at finite raw type. -/
theorem placeGram_finitePowerRays_of_pair (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (w : List (Fin (Charged.dLetters period))) {H : Type} [Fintype H] [DecidableEq H]
    {emb : Matrix (openedIdx S w) H ℂ} (hemb : embᴴ * emb = 1) (j : Fin 2)
    (ρ : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j))
      (H × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) ℂ)
    (hN : (fun (cy : H × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) y =>
        (placeSlice ρ cy.1)ᴴ cy.2 y) ∈ (Lp).currentCodeMapBank
      (shores (chargeWord (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)
        (chargedPair period j)))
      (Fin.append (shores (openedKeptWord D period w)) (shores (chargeWord (Lp) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period j))))
      (currents (chargeWord (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)
        (chargedPair period j)))
      (Fin.append (currents (openedKeptWord D period w)) (currents (chargeWord (Lp) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period j))))
      (pairPinChart D period j)
      (orderedProductChart (openedKeptChart S w * emb) (pairPinChart D period j))) :
    FinitePowerRays (placeGram ρ) := by
  obtain ⟨M⟩ := Typed.exists_localComplexMirror C
  have hiso : (pairPinChart D period j)ᴴ * pairPinChart D period j = 1 :=
    chargedWordChart_iso (chargedPair period j)
  have hG := placeGram_mem_bank (Lp) M.placement M.edge M.left M.right conj keep hiso ρ hN
  exact finitePowerRays_of_mem_bank (Lp) (openedKeptChart_mul_iso w hemb)
    (C.finite_markedRays_of_rawType finite _) hG

end SymPlGH.Evaluation.Odd.Record
