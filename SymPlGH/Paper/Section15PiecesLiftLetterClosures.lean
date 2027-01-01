module

public import SymPlGH.Paper.Section15PiecesLiftCupNormal
public import SymPlGH.Paper.Section15PiecesSignedCoordsAtLiftsCoords

/-!
# The closures of the letters of the generating wire preserve the trace

At a cut `e` of the calculus of the lifts, the letters of the generating wire with the printed lifted cups and caps
cut by `e` (`liftDuals_genBundle`): the closures of the maps of the calculus of words from the left (of the first letter
of every word, and of one letter) and from the right (of one letter) preserve the matrix trace. Read in the words,
these are the closures `lclM`, `lcl1M`, `rcl1M` of `LetterClosures`; at the lifts they are
`trace_leftCutClosure_gen`, `trace_leftCutClosure_one_gen`, `trace_rightCutClosure_gen`, from the normalisation of the
printed cups (`cupGram_genCupCol`). So the calculus of the lifts at the cut has signed coordinates with the trace field.

* `letterClosures_genBundle`: **the closures of the letters preserve the trace**.
* `cutSignedCoords_printed`: **signed coordinates of the calculus of the lifts at a printed cut**.

Paper: the proof of Lemma 15.72 (*the calculus of the lifts*, *closures are traces*); Theorem 13.32(a)(ii).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps.SignedCoordsAt

open CategoryTheory MonoidalCategory
open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.Section15Steps.NumberedCalculus SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "GB" => genBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) (E : LiftCut M xfer roots conj keep positive d lxfer hpc R)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LD" => wordLiftData M xfer roots conj keep positive d lxfer hpc R GB E

set_option quotPrecheck false in
set_option hygiene false in
local notation "QQ" => wordLiftDuals (liftDuals_genBundle M xfer roots conj keep positive d lxfer hpc hper R E)

set_option quotPrecheck false in
set_option hygiene false in
local notation "TT" => liftTT M xfer roots conj keep positive d lxfer hpc R GB E

theorem trace_liftTT {u : List Bool} {U : List (LiftObj M xfer roots conj keep positive d hpc)} (hu : u.map GB = U)
    (X : Matrix (LL k U) (LL k U) ℂ) : Matrix.trace (TT hu hu X) = Matrix.trace X := by
  simp only [liftTT, Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Fintype.sum_equiv _ _ _ (fun _ => rfl)

theorem trace_liftTT_three {u v : List Bool} {U V : List (LiftObj M xfer roots conj keep positive d hpc)}
    (hu : u.map GB = U) (hv : v.map GB = V) (A : Matrix (LL k U) (LL k V) ℂ) (B : Matrix (LL k V) (LL k V) ℂ)
    (C : Matrix (LL k V) (LL k U) ℂ) :
    Matrix.trace (TT hv hu A * TT hv hv B * TT hu hv C) = Matrix.trace (A * B * C) := by
  rw [liftTT_mul, liftTT_mul, trace_liftTT]

theorem lclM_genBundle (a : Bool) (W : List Bool)
    (f : Matrix (wordSpace (LD) ([a] ++ W)) (wordSpace (LD) ([a] ++ W)) ℂ)
    (hf : IsMor (wordLiftCalc M xfer roots conj keep positive d lxfer hpc hper R E GB) f) :
    Matrix.trace (lclM QQ a W f) = Matrix.trace f := by
  obtain ⟨U, V, hu, hv, h, hh, rfl⟩ := exists_of_isMor M xfer roots conj keep positive d lxfer hpc hper R E GB hf
  subst hu
  subst hv
  unfold lclM
  dsimp only [wordLiftCalc, wordLiftDuals, liftDuals_genBundle, id]
  rw [idw_wordLiftData, idw_wordLiftData,
    bTens_liftTT M xfer roots conj keep positive d lxfer hpc R GB E _ _ _ _ _ _
      (wordLeft_cut_comm M xfer roots conj keep positive d lxfer hpc R E (W.map GB)),
    bTens_liftTT M xfer roots conj keep positive d lxfer hpc R GB E _ _ _ _ _ _
      (isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E hh).1,
    liftTT_conjTranspose,
    bTens_liftTT M xfer roots conj keep positive d lxfer hpc R GB E _ _ _ _ _ _
      (wordLeft_cut_comm M xfer roots conj keep positive d lxfer hpc R E (W.map GB))]
  refine (trace_liftTT_three M xfer roots conj keep positive d lxfer hpc R E (v := [a, a] ++ W) _ _ _ _ _).trans ?_
  rw [trace_liftTT]
  exact trace_leftCutClosure_gen M xfer roots conj keep positive d lxfer hpc hper R E a (W.map GB) h hh

theorem lcl1M_genBundle (a : Bool) (f : Matrix (wordSpace (LD) [a]) (wordSpace (LD) [a]) ℂ)
    (hf : IsMor (wordLiftCalc M xfer roots conj keep positive d lxfer hpc hper R E GB) f) :
    Matrix.trace (lcl1M QQ a f) = Matrix.trace f := by
  obtain ⟨U, V, hu, hv, h, hh, rfl⟩ := exists_of_isMor M xfer roots conj keep positive d lxfer hpc hper R E GB hf
  subst hu
  subst hv
  unfold lcl1M
  dsimp only [wordLiftCalc, wordLiftDuals, liftDuals_genBundle, id]
  rw [idw_wordLiftData,
    bTens_liftTT M xfer roots conj keep positive d lxfer hpc R GB E _ _ _ _ _ _
      (isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E hh).1,
    liftTT_conjTranspose]
  refine (trace_liftTT_three M xfer roots conj keep positive d lxfer hpc R E (v := [a, a]) _ _ _ _ _).trans ?_
  rw [trace_liftTT]
  exact trace_leftCutClosure_one_gen M xfer roots conj keep positive d lxfer hpc hper R E a h hh

theorem rcl1M_genBundle (a : Bool) (f : Matrix (wordSpace (LD) [a]) (wordSpace (LD) [a]) ℂ)
    (hf : IsMor (wordLiftCalc M xfer roots conj keep positive d lxfer hpc hper R E GB) f) :
    Matrix.trace (rcl1M QQ a f) = Matrix.trace f := by
  obtain ⟨U, V, hu, hv, h, hh, rfl⟩ := exists_of_isMor M xfer roots conj keep positive d lxfer hpc hper R E GB hf
  subst hu
  subst hv
  unfold rcl1M
  dsimp only [wordLiftCalc, wordLiftDuals, liftDuals_genBundle, id]
  rw [idw_wordLiftData,
    bTens_liftTT M xfer roots conj keep positive d lxfer hpc R GB E _ _ _ _ _ _
      (wordLeft_cut_comm M xfer roots conj keep positive d lxfer hpc R E ([a].map GB)),
    liftTT_conjTranspose]
  refine (trace_liftTT_three M xfer roots conj keep positive d lxfer hpc R E (v := [a, a]) _ _ _ _ _).trans ?_
  rw [trace_liftTT]
  exact trace_rightCutClosure_gen M xfer roots conj keep positive d lxfer hpc hper R E a h hh

/-- **The closures of the letters of the generating wire preserve the trace** (the proof of Lemma 15.72, *closures
are traces*), with the printed lifted cups and caps cut by `e`. -/
theorem letterClosures_genBundle : LetterClosures QQ where
  left a W f hf := lclM_genBundle M xfer roots conj keep positive d lxfer hpc hper R E a W f hf
  left1 a f hf := lcl1M_genBundle M xfer roots conj keep positive d lxfer hpc hper R E a f hf
  right a f hf := rcl1M_genBundle M xfer roots conj keep positive d lxfer hpc hper R E a f hf

/-- **Signed coordinates of the calculus of the lifts at a printed cut** (the proof of Lemma 15.72, Theorem
13.32(a)), with the trace field: `tr f = tr(L_e) · tr ω(f)`. -/
noncomputable def cutSignedCoords_printed (O : OuterOpening (shoreFamily M)) {kk : Fin k → ℂ}
    (hcut : IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
      R O kk E.e) (hne : E.e ≠ 0) :
    CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R E.e) :=
  cutSignedCoords_of_inputs M xfer roots conj keep positive d lxfer hpc hper R E O hcut hne
    (letterClosures_genBundle M xfer roots conj keep positive d lxfer hpc hper R E)

end SymPlGH.Paper.Section15Steps.SignedCoordsAt
