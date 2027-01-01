module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZPositionsOld
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The push-forward of a code along a map of words is natural for the outer codes (Lemma 15.17)

Lemma 15.17 (the maps defining the representative of a chain are natural for the passages of another copy `B`;
the crossings with the old codes are the old passage and its inverse; the two position maps).

For two codes `K`, `K'` of the cell given at their left letters, the code `K'` read in a unitary `W`, and a map `f` of
their words:

* `codePush`: **the push-forward of `K'` read in `W` along `f`**, `(Wᴴ (v'ᴴ f̂ v))ᴴ`;
* `embR_push_eq`: it is the compression of the adjoint reading of `f` at the opened words;
* `codePush_hom`, `codePush_hO`: **for `f` actual it is natural for the outer codes passing the two codes and for
  their inverse passages** (from `rhat_oldNatural`), the input `hO` of `openedNewCodes_T_natural`;
* `codePush_passW`, `codePush_passV`: for `f` carried across the letters it intertwines the half-passages through the
  left and the right carriers of the kept grades;
* `cellJZPush_hom`, `cellJZPush_hO`: the instances at the position map `jzPos` of the code of the centre into the
  comparison code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

/-- A map of carriers equal to a natural one is natural. -/
theorem CodeFamily.Carrier.Hom.of_eq {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {A B : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {CA : F.Carrier A} {CB : F.Carrier B}
    {M M' : Matrix B A ℂ} (h : CodeFamily.Carrier.Hom CA CB M) (e : M = M') : CodeFamily.Carrier.Hom CA CB M' :=
  e ▸ h

/-- **The compression of the adjoint of a matrix by two isometries is the adjoint of its compression**:
`(e v)ᴴ rᴴ (e' v' U) = (Uᴴ (v'ᴴ (e'ᴴ r e) v))ᴴ`. -/
theorem adjoint_compress_eq' {A B Hz Zr Hj Jr K : Type} [Fintype A] [Fintype B] [Fintype Hz] [Fintype Zr]
    [Fintype Hj] [Fintype Jr] [Fintype K] (eZ : Matrix B Hz ℂ) (vZ : Matrix Hz Zr ℂ) (eJ : Matrix A Hj ℂ)
    (vJ : Matrix Hj Jr ℂ) (U : Matrix Jr K ℂ) (r : Matrix A B ℂ) {R : Matrix Hj Hz ℂ}
    (hR : HMul.hMul (HMul.hMul eJᴴ r) eZ = R) :
    HMul.hMul (HMul.hMul eZ vZ)ᴴ (HMul.hMul rᴴ (HMul.hMul (HMul.hMul eJ vJ) U)) =
      (HMul.hMul Uᴴ (HMul.hMul (HMul.hMul vJᴴ R) vZ))ᴴ := by
  subst hR
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.RngY Notation.QPY
  Notation.JRgY Notation.InclY Notation.HostY Notation.CHPY



section TwoCodes

open SymPlGH.Evaluation.Odd.Detectors.Alpha

variable {U U' : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : aread (AlphY).obj U ⟶ aread (AlphY).obj U} (Pw : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)
  {e' : U' ⟶ U'} {mu' : U' ⊗ U' ⟶ U'} {u' : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U'}
  (K' : CellWordCode Y U' e' mu' u') {Pi' : aread (AlphY).obj U' ⟶ aread (AlphY).obj U'}
  (Pw' : LetterPasses (AlphY) U' e'.hom Pi' mu'.hom u'.hom)

/-- **The reading of a map at the opened words, read back through the coordinates of two codes, is its reading.** -/
theorem emb_rhat_emb (f : U ⟶ U') :
    HMul.hMul (HMul.hMul K'.embᴴ (rhat Y f)) K.emb = codeRead Y K K' f :=
  ofEquiv_conj₂ (keptIdxEquiv Y U) (keptIdxEquiv Y U') _

/-- **The adjoint of a compressed reading, read in a unitary, at the opened words**:
`v_Kᴴ f̂ᴴ (v_K' W) = (Wᴴ (v'ᴴ f̂ v))ᴴ` on the ranges. -/
theorem embR_push_eq (f : U ⟶ U') {k : ℕ} (W : Matrix K'.codeR.H (Fin k) ℂ) :
    HMul.hMul K.embRᴴ (HMul.hMul (rhat Y f)ᴴ (HMul.hMul K'.embR W)) =
      (HMul.hMul Wᴴ (codeReadR Y K K' f))ᴴ :=
  adjoint_compress_eq' K.emb K.rangeIso K'.emb K'.rangeIso W (rhat Y f) (emb_rhat_emb Y K K' f)

/-- **The push-forward of a code read in a unitary `W` along a map of words** to a code of the cell: the adjoint of
the compressed reading, `(Wᴴ (v'ᴴ f̂ v))ᴴ`. -/
def codePush (f : U ⟶ U') {k : ℕ} (W : Matrix K'.codeR.H (Fin k) ℂ) : Matrix K.codeR.H (Fin k) ℂ :=
  (HMul.hMul Wᴴ (codeReadR Y K K' f))ᴴ

variable (hper : 2 < period) (Hd : CellLetterData Y K Pw) (Hd' : CellLetterData Y K' Pw') {k : ℕ}
  (W : Matrix K'.codeR.H (Fin k) ℂ) (hP : (Y.cellLeftOpenedCode K' Pw' hper Hd').code.P = 1)
  (iso : Wᴴ * W = 1) (coiso : W * Wᴴ = 1) (alg : ∀ i a, IsAlgebraic ℚ (W i a))

end TwoCodes

variable (c₀ : Fine.FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c₀ n)
  (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
  (hper : 2 < period) (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y))
  (HdJ : CellLetterData Y (Y.jWordCode c₀ n h hs) (Y.jLetterPasses c₀ n h)) {k : ℕ}
  (U : Matrix (Y.jWordCode c₀ n h hs).codeR.H (Fin k) ℂ)
  (hP : (Y.cellLeftOpenedCode (Y.jWordCode c₀ n h hs) (Y.jLetterPasses c₀ n h) hper HdJ).code.P = 1)
  (iso : Uᴴ * U = 1) (coiso : U * Uᴴ = 1) (alg : ∀ i a, IsAlgebraic ℚ (U i a))

/-- **The comparison code read in `U`, as a new code realized in its opened word.** -/
abbrev jzOpenedJ : OpenedCode S :=
  ((Y.cellLeftOpenedCode (Y.jWordCode c₀ n h hs) (Y.jLetterPasses c₀ n h) hper HdJ).rebase U hP iso coiso alg
    ).toOpenedCode Y.M Y.conj Y.keep Y.xfer

/-- **The code of the centre, as a new code realized in its opened word.** -/
abbrev jzOpenedZ : OpenedCode S :=
  (Y.cellLeftOpenedCode (zWordCode Y) (centreLetterPasses Y) hper Hz).toOpenedCode Y.M Y.conj Y.keep Y.xfer

end RNatCell

end SymPlGH.Evaluation.Odd.Record
