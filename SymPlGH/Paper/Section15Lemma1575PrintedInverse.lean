module

public import SymPlGH.Paper.Section15PiecesT2_1572DualWordInverse
public import SymPlGH.Paper.Section15PiecesT2_1572TransportWordsWord
public import SymPlGH.Paper.Section15Lemma1572ClauseFive
public import SymPlGH.Paper.Section15Lemma1575AssemblyDefsE
public import SymPlGH.Paper.Section15Lemma1575ReadingAssembly

/-!
# Lemma 15.75 (T2b): the inverse of the transport as printed, the transport along the dual string

For a piece `Y` with the label `x` and a map `g` from `X^♮` to `X′^♮` between the lifts of two words, (15.tptback):

* `closeRightW`: the closure of the doubled wire from the right, the partial trace over its coordinates;
* `tpDualLetterW r x g`: **the transport along the dual of `Y`**, `r⁻¹` times the closure over `Y` from the right of the
  operator `R_{X′,Y}⁻¹ (1_Y ⊗ g) R_{X,Y}` of `X^♮ ⊗_𝒩 Y` (the passage `R_{X,Y}` of the lift through the piece contains
  the projection `1_X ⊗ G` of `X^♮ ⊗_𝒩 Y`, and its inverse on `Y ⊗_𝒩 X^♮` is its adjoint);
* `tpDualStrW r xs g`: **the transport along the dual string** `T₁^∨ = Y₁^∨ ⋯ Y_M^∨`, letter by letter from the last
  to the first;
* `tpDualW r xs e`: the transport along the dual string cut by `e`, a linear map of the matrices of the lifts;
* `tpDualLetterW_cut`: on `e X^♮` the transport along `Y^∨` is determined by `g ẽ`;
* `tpDualLetterW_of_oneRelW`: **it undoes the transport along `Y`**, the closure of `G` from the right being its left
  weight `r L_(sp′)`;
* `tpDualW_strRelW`: along a string, the transport along the dual string of a map `h′` of the calculus at `ẽ` is a map
  of the calculus at `e` whose transport is `h′`;
* `tpDualW_eq_of_invTransportW`: every inverse `τ` of the transport on the words agrees with it on the calculus at `ẽ`.

Paper: Lemma 15.75 (T2b); the proof, *The transport is onto*, (15.tptback), *It undoes the transport along `Y`*.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### The closure from the right -/

section Close

variable {A A' A'' T : Type} [Fintype A] [Fintype A'] [Fintype A''] [Fintype T] [DecidableEq T]

/-- **The closure of a wire from the right**: the wire `T` closed by its cups on the right, the partial trace over its
coordinates. -/
def closeRightW (Z : Matrix (A' × T) (A × T) ℂ) : Matrix A' A ℂ :=
  Matrix.of fun a b => ∑ s, Z (a, s) (b, s)

theorem closeRightW_add (Z Z' : Matrix (A' × T) (A × T) ℂ) :
    closeRightW (Z + Z') = closeRightW Z + closeRightW Z' := by
  ext a b
  simp only [closeRightW, Matrix.of_apply, Matrix.add_apply, Finset.sum_add_distrib]

theorem closeRightW_smul (c : ℂ) (Z : Matrix (A' × T) (A × T) ℂ) :
    closeRightW (c • Z) = c • closeRightW Z := by
  ext a b
  simp only [closeRightW, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem closeRightW_kron_mul [DecidableEq A'] (X : Matrix A'' A' ℂ) (Z : Matrix (A' × T) (A × T) ℂ) :
    closeRightW ((X ⊗ₖ (1 : Matrix T T ℂ)) * Z) = X * closeRightW Z := by
  ext a b
  simp only [closeRightW, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.mul_sum]
  rw [Finset.sum_comm]

theorem closeRightW_mul_kron [DecidableEq A] (Z : Matrix (A' × T) (A × T) ℂ) (X : Matrix A A'' ℂ) :
    closeRightW (Z * (X ⊗ₖ (1 : Matrix T T ℂ))) = closeRightW Z * X := by
  ext a b
  simp only [closeRightW, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- **The closure from the right of an operator placed after a carrier** is the partial trace of the operator carried
past the carrier: `cl((c^* ⊗ 1)(1_U ⊗ X)(c ⊗ 1)) = c^* (1_U ⊗ tr_T X) c`. -/
theorem closeRightW_afterCarrier {k : ℕ} {U : Type} [Fintype U] [DecidableEq U] (c : Matrix (U × Fin k) (Fin k × U) ℂ)
    (X : Matrix (Fin k × T) (Fin k × T) ℂ) :
    closeRightW (afterCarrier c X) =
      cᴴ * ((1 : Matrix U U ℂ) ⊗ₖ SymPlGH.Evaluation.Odd.Codes.ptrR X) * c := by
  unfold afterCarrier
  rw [closeRightW_mul_kron, closeRightW_kron_mul]
  congr 2
  ext ⟨u, i⟩ ⟨u', j⟩
  simp only [closeRightW, Matrix.of_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply,
    SymPlGH.Evaluation.Odd.Codes.ptrR, Finset.mul_sum]

end Close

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
local notation "DW" => strType q [false, true]

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "PW" => PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-! ### The transport along the dual of a piece and along the dual string -/

/-- **The transport along the dual of a piece** `Y` with the label `x` ((15.tptback)): `r⁻¹` times the closure over
`Y` from the right of the operator `R_{X′,Y}⁻¹ (1_Y ⊗ g) R_{X,Y}` of `X^♮ ⊗_𝒩 Y`, for a map `g` from `X^♮` to `X′^♮`
between the lifts of the words `U`, `U′`. -/
def tpDualLetterW (r : ℂ) (x : Cs.X pieceSort) (U U' : List (LiftObj M xfer roots conj keep positive d hpc))
    (g : Matrix (Fin k × WL U') (Fin k × WL U) ℂ) : Matrix (Fin k × WL U') (Fin k × WL U) ℂ :=
  r⁻¹ • closeRightW ((datumPiecePass (PW U') x)ᴴ *
    carriedPast M xfer roots conj keep positive d lxfer hpc R (V₀) g * datumPiecePass (PW U) x)

/-- **The transport along the dual string** `T₁^∨ = Y₁^∨ ⋯ Y_M^∨` of the string `T₁ = Y₁ ⋯ Y_M` with the labels
`xs` (Lemma 15.75 (T2b)): the transports along the duals of the letters, from the last to the first. -/
def tpDualStrW (r : ℂ) (U U' : List (LiftObj M xfer roots conj keep positive d hpc)) :
    List (Cs.X pieceSort) → Matrix (Fin k × WL U') (Fin k × WL U) ℂ → Matrix (Fin k × WL U') (Fin k × WL U) ℂ
  | [], g => g
  | x :: xs, g => tpDualLetterW M xfer roots conj keep positive d lxfer hpc R r x U U' (tpDualStrW r U U' xs g)

theorem tpDualLetterW_add (r : ℂ) (x : Cs.X pieceSort) (U U' : List (LiftObj M xfer roots conj keep positive d hpc))
    (g g' : Matrix (Fin k × WL U') (Fin k × WL U) ℂ) :
    tpDualLetterW M xfer roots conj keep positive d lxfer hpc R r x U U' (g + g') =
      tpDualLetterW M xfer roots conj keep positive d lxfer hpc R r x U U' g +
        tpDualLetterW M xfer roots conj keep positive d lxfer hpc R r x U U' g' := by
  unfold tpDualLetterW
  rw [carriedPast_add, Matrix.mul_add, Matrix.add_mul, closeRightW_add, smul_add]

theorem tpDualLetterW_smul (r : ℂ) (x : Cs.X pieceSort) (U U' : List (LiftObj M xfer roots conj keep positive d hpc))
    (c : ℂ) (g : Matrix (Fin k × WL U') (Fin k × WL U) ℂ) :
    tpDualLetterW M xfer roots conj keep positive d lxfer hpc R r x U U' (c • g) =
      c • tpDualLetterW M xfer roots conj keep positive d lxfer hpc R r x U U' g := by
  unfold tpDualLetterW
  rw [carriedPast_smul, Matrix.mul_smul, Matrix.smul_mul, closeRightW_smul, smul_comm]

theorem tpDualStrW_add (r : ℂ) (U U' : List (LiftObj M xfer roots conj keep positive d hpc)) :
    ∀ (xs : List (Cs.X pieceSort)) (g g' : Matrix (Fin k × WL U') (Fin k × WL U) ℂ),
      tpDualStrW M xfer roots conj keep positive d lxfer hpc R r U U' xs (g + g') =
        tpDualStrW M xfer roots conj keep positive d lxfer hpc R r U U' xs g +
          tpDualStrW M xfer roots conj keep positive d lxfer hpc R r U U' xs g'
  | [], _, _ => rfl
  | x :: xs, g, g' => by
    simp only [tpDualStrW]
    rw [tpDualStrW_add r U U' xs g g', tpDualLetterW_add]

theorem tpDualStrW_smul (r : ℂ) (U U' : List (LiftObj M xfer roots conj keep positive d hpc)) :
    ∀ (xs : List (Cs.X pieceSort)) (c : ℂ) (g : Matrix (Fin k × WL U') (Fin k × WL U) ℂ),
      tpDualStrW M xfer roots conj keep positive d lxfer hpc R r U U' xs (c • g) =
        c • tpDualStrW M xfer roots conj keep positive d lxfer hpc R r U U' xs g
  | [], _, _ => rfl
  | x :: xs, c, g => by
    simp only [tpDualStrW]
    rw [tpDualStrW_smul r U U' xs c g, tpDualLetterW_smul]

/-- **The transport along the dual string, cut by `e`** (Lemma 15.75 (T2b)): `g ↦ (L_e ⊗ 1) tp_{T₁^∨}(g)`, a linear map
of the matrices of the lifts of the words `U`, `U′`. -/
def tpDualW (r : ℂ) (xs : List (Cs.X pieceSort)) (e : Fin k → ℂ) (U U' : List (LiftObj M xfer roots conj keep positive d hpc)) :
    Matrix (Fin k × WL U') (Fin k × WL U) ℂ →ₗ[ℂ] Matrix (Fin k × WL U') (Fin k × WL U) ℂ where
  toFun g := wordLeft M xfer roots conj keep positive d lxfer hpc R U' e *
    tpDualStrW M xfer roots conj keep positive d lxfer hpc R r U U' xs g
  map_add' g g' := by rw [tpDualStrW_add, Matrix.mul_add]
  map_smul' c g := by rw [tpDualStrW_smul, Matrix.mul_smul]; rfl

theorem tpDualW_apply (r : ℂ) (xs : List (Cs.X pieceSort)) (e : Fin k → ℂ)
    (U U' : List (LiftObj M xfer roots conj keep positive d hpc)) (g : Matrix (Fin k × WL U') (Fin k × WL U) ℂ) :
    tpDualW M xfer roots conj keep positive d lxfer hpc R r xs e U U' g =
      wordLeft M xfer roots conj keep positive d lxfer hpc R U' e *
        tpDualStrW M xfer roots conj keep positive d lxfer hpc R r U U' xs g := rfl

/-! ### One letter -/

section Letter

variable (x : Cs.X pieceSort) (U U' : List (LiftObj M xfer roots conj keep positive d hpc))

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R x

/-- The inverse passage `R_{X′,Y}^*` vanishes off `Y ⊗_𝒩 X′^♮`: `R^* (G ⊗ 1) = R^*`. -/
theorem datumPiecePass_adjoint_mul_piece :
    (datumPiecePass (PW U') x)ᴴ * (GG ⊗ₖ (1 : Matrix (WL U') (WL U') ℂ)) = (datumPiecePass (PW U') x)ᴴ := by
  have h := (datumPiecePass_ranges (PW U') x).1
  calc (datumPiecePass (PW U') x)ᴴ * (GG ⊗ₖ (1 : Matrix (WL U') (WL U') ℂ))
      = ((GG ⊗ₖ (1 : Matrix (WL U') (WL U') ℂ))ᴴ * datumPiecePass (PW U') x)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    _ = (datumPiecePass (PW U') x)ᴴ := by
        rw [Matrix.conjTranspose_kronecker, pieceProj_herm, Matrix.conjTranspose_one, h]

/-- **On `e X^♮` the transport along the dual of `Y` is determined by `g ẽ`** ((15.tptback)): for `eG = Gẽ`,
`(L_e ⊗ 1) tp_{Y^∨}(g) = tp_{Y^∨}((L_ẽ ⊗ 1) g)`. -/
theorem tpDualLetterW_cut (r : ℂ) {e e' : Fin k → ℂ} (he' : RegAlgCentral (frobRegAlg R) e')
    (hcut : leftCut M xfer roots conj keep positive d lxfer hpc R e GG = rightCut M xfer roots conj keep positive d lxfer hpc R e' GG)
    (Z : Matrix (Fin k × WL U') (Fin k × WL U) ℂ) :
    wordLeft M xfer roots conj keep positive d lxfer hpc R U' e * tpDualLetterW M xfer roots conj keep positive d lxfer hpc R r x U U' Z =
      tpDualLetterW M xfer roots conj keep positive d lxfer hpc R r x U U'
        (wordLeft M xfer roots conj keep positive d lxfer hpc R U' e' * Z) := by
  unfold tpDualLetterW
  rw [Matrix.mul_smul, ← closeRightW_kron_mul]
  congr 2
  have hadj : (datumPiecePass (PW U') x)ᴴ *
      (numLeft M xfer roots conj keep positive d lxfer hpc R e ⊗ₖ (1 : Matrix (WL U') (WL U') ℂ)) =
      ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (WL U') (WL U') ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) *
        (datumPiecePass (PW U') x)ᴴ :=
    datumPiecePass_adjoint_intertwine_left
      (LiftDatum.ofWord M xfer roots conj keep positive d lxfer hpc R U').toTransportDatum x e
  have hG := datumPiecePass_adjoint_mul_piece M xfer roots conj keep positive d lxfer hpc R x U'
  have hN : (datumPiecePass (PW U') x)ᴴ *
      (numLeft M xfer roots conj keep positive d lxfer hpc R e ⊗ₖ (1 : Matrix (WL U') (WL U') ℂ)) =
      (datumPiecePass (PW U') x)ᴴ *
        (numRight M xfer roots conj keep positive d lxfer hpc R e' ⊗ₖ (1 : Matrix (WL U') (WL U') ℂ)) := by
    have hc : numLeft M xfer roots conj keep positive d lxfer hpc R e * GG =
        GG * numRight M xfer roots conj keep positive d lxfer hpc R e' := hcut
    rw [← hG, Matrix.mul_assoc, kronOne_mul_kronOne, ← numLeft_pieceProj_comm, hc, ← kronOne_mul_kronOne,
      ← Matrix.mul_assoc, hG]
  have hR := numRight_kron_eq_carriedPastW M xfer roots conj keep positive d lxfer hpc R U' he'
  change ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (WL U') (WL U') ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) *
      ((datumPiecePass (PW U') x)ᴴ * carriedPast M xfer roots conj keep positive d lxfer hpc R (V₀) Z *
        datumPiecePass (PW U) x) = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hadj, hN, hR, Matrix.mul_assoc ((datumPiecePass (PW U') x)ᴴ),
    ← carriedPast_mul]
  rfl

/-- **The transport along the dual of `Y` undoes the transport along `Y`** (Lemma 15.75 (T2b); the proof, *It undoes
the transport along `Y`*): for a map `h` of the calculus at a cut `e ≤ sp′` of `𝒞` and its transport `h₁` at the cut
`ẽ` reached (`R_{X′,Y}(h ⊗ 1) = (1_Y ⊗ h₁) R_{X,Y}` on `e X^♮ ⊗_𝒩 Y`), `tp_{Y^∨}(h₁) = h`, the closure of `G` from the
right being its left weight `r L_(sp′)`, `r ≠ 0`. -/
theorem tpDualLetterW_of_oneRelW {r : ℂ} (hr0 : r ≠ 0)
    (hR : SymPlGH.Evaluation.Odd.Codes.ptrR GG =
      r • leftMulR (frobRegAlg R) (leftEndProj M xfer roots conj keep positive d lxfer hpc R GG))
    {O : OuterOpening (shoreFamily M)} {e e' : Fin k → ℂ}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e')
    (hC : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O e)
    (hle : regAlgProd (frobRegAlg R) e (leftEndProj M xfer roots conj keep positive d lxfer hpc R GG) = e)
    (hcut : leftCut M xfer roots conj keep positive d lxfer hpc R e GG = rightCut M xfer roots conj keep positive d lxfer hpc R e' GG)
    {h h₁ : Matrix (Fin k × WL U') (Fin k × WL U) ℂ}
    (hh : h ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R U U' e)
    (hh₁ : h₁ ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R U U' e')
    (hrel : OneRelW M xfer roots conj keep positive d lxfer hpc R x U U' e h h₁) :
    tpDualLetterW M xfer roots conj keep positive d lxfer hpc R r x U U' h₁ = h := by
  set P := datumPiecePass (PW U) x with hPdef
  set P' := datumPiecePass (PW U') x with hP'def
  set E := (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (WL U) (WL U) ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ) with hEdef
  have hlaw := calcW_laws M xfer roots conj keep positive d lxfer hpc hper R he hh
  -- `R_{X,Y}` after the cut `e` is `(ρ(ẽ) ⊗ 1) R_{X,Y}`
  have hPE : P * E = (numRight M xfer roots conj keep positive d lxfer hpc R e' ⊗ₖ (1 : Matrix (WL U) (WL U) ℂ)) * P := by
    rw [hPdef, hEdef, wordPiecePass_mul_cut M xfer roots conj keep positive d lxfer hpc R x U hcut, ← Matrix.mul_assoc,
      kronOne_mul_kronOne, pieceProj_numRight_comm, ← kronOne_mul_kronOne, Matrix.mul_assoc,
      (datumPiecePass_ranges (PW U) x).1]
  have hcP : carriedPast M xfer roots conj keep positive d lxfer hpc R (V₀) h₁ =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (V₀) h₁ *
        (numRight M xfer roots conj keep positive d lxfer hpc R e' ⊗ₖ (1 : Matrix (WL U) (WL U) ℂ)) := by
    rw [numRight_kron_eq_carriedPastW M xfer roots conj keep positive d lxfer hpc R U he'.1, ← carriedPast_mul]
    congr 1
    exact (calcW_mul_cut M xfer roots conj keep positive d lxfer hpc hper R he' hh₁).symm
  have ha : carriedPast M xfer roots conj keep positive d lxfer hpc R (V₀) h₁ * P =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (V₀) h₁ * P * E := by
    rw [Matrix.mul_assoc, hPE, ← Matrix.mul_assoc, ← hcP]
  have hrel' : P' * (h ⊗ₖ (1 : Matrix DW DW ℂ)) * E =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (V₀) h₁ * P * E := hrel
  have hhE : (h ⊗ₖ (1 : Matrix DW DW ℂ)) * E = h ⊗ₖ (1 : Matrix DW DW ℂ) := by
    rw [hEdef, kronOne_mul_kronOne]
    congr 1
    exact calcW_mul_cut M xfer roots conj keep positive d lxfer hpc hper R he hh
  have hb : P'ᴴ * carriedPast M xfer roots conj keep positive d lxfer hpc R (V₀) h₁ * P =
      afterCarrier (R.carrierPass (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U')) GG *
        (h ⊗ₖ (1 : Matrix DW DW ℂ)) := by
    rw [Matrix.mul_assoc, ha, ← hrel', ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      (datumPiecePass_unitary (PW U') x).1, Matrix.mul_assoc, hhE]
  have hsp := (leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R GG).1
  set sp := leftEndProj M xfer roots conj keep positive d lxfer hpc R GG with hspdef
  have hW : (R.carrierPass (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U'))ᴴ *
      ((1 : Matrix (WL U') (WL U') ℂ) ⊗ₖ leftMulR (frobRegAlg R) sp) *
      R.carrierPass (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U') =
      wordRight M xfer roots conj keep positive d lxfer hpc R U' sp := by
    unfold wordRight
    rw [numberedRightAct_eq_carrierConj, hsp.1]
  have hfe : h * wordRight M xfer roots conj keep positive d lxfer hpc R U e = h := by
    rw [wordRight_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R hC U]
    exact calcW_mul_cut M xfer roots conj keep positive d lxfer hpc hper R he hh
  have hm := numberedRightAct_mul' M xfer roots conj keep positive d lxfer hpc R
    (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U) e sp
  have hfsp : h * wordRight M xfer roots conj keep positive d lxfer hpc R U sp = h := by
    calc h * wordRight M xfer roots conj keep positive d lxfer hpc R U sp
        = h * (wordRight M xfer roots conj keep positive d lxfer hpc R U e *
            wordRight M xfer roots conj keep positive d lxfer hpc R U sp) := by
          rw [← Matrix.mul_assoc, hfe]
      _ = h * wordRight M xfer roots conj keep positive d lxfer hpc R U e := by
          unfold wordRight
          rw [hm, ← regAlgProd_comm_of_central he.1, hle]
      _ = h := hfe
  unfold tpDualLetterW
  rw [← hPdef, ← hP'def, hb, closeRightW_mul_kron, closeRightW_afterCarrier, hR, Matrix.kronecker_smul,
    Matrix.mul_smul, Matrix.smul_mul, hW, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hr0, one_smul, ← hlaw.2.1, hfsp]

end Letter

/-! ### Along a string -/

section String

set_option quotPrecheck false in
set_option hygiene false in
local notation "GX" => fun (x : Cs.X pieceSort) => pieceProj M xfer roots conj keep positive d lxfer hpc R x

variable {M xfer roots conj keep positive d lxfer hpc hper R}

/-- **The transport along the dual string inverts the transport** (Lemma 15.75 (T2b)): along a chain of cuts `e` to
`ẽ = f` of a string `xs`, with every piece onto at its cut and the closure of every piece from the right `r L_(sp′)`,
`r ≠ 0`, the transport along the dual string cut by `e` carries every map `h′` of the calculus at `ẽ` to a map of the
calculus at `e` whose transport along the string is `h′`. -/
theorem tpDualW_strRelW {r : ℂ} (hr0 : r ≠ 0) {O : OuterOpening (shoreFamily M)}
    (hR : ∀ x : Cs.X pieceSort, SymPlGH.Evaluation.Odd.Codes.ptrR (GX x) =
      r • leftMulR (frobRegAlg R) (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)))
    (hsurj : OnePieceOnto M xfer roots conj keep positive d lxfer hpc hper R O)
    (U U' : List (LiftObj M xfer roots conj keep positive d hpc)) :
    ∀ (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ), IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e →
      WordChain M xfer roots conj keep positive d lxfer hpc R O xs e f →
      ∀ h' ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R U U' f,
        tpDualW M xfer roots conj keep positive d lxfer hpc R r xs e U U' h' ∈
            calcW M xfer roots conj keep positive d lxfer hpc hper R U U' e ∧
          StrRelW M xfer roots conj keep positive d lxfer hpc R xs U U' e
            (tpDualW M xfer roots conj keep positive d lxfer hpc R r xs e U U' h') h'
  | [], e, f, he, hch, h', hh' => by
    have hfe : f = e := hch
    subst hfe
    have hlaw := calcW_laws M xfer roots conj keep positive d lxfer hpc hper R he hh'
    have h0 : tpDualW M xfer roots conj keep positive d lxfer hpc R r [] f U U' h' = h' := hlaw.2.2
    rw [h0]
    exact ⟨hh', strW_nil M xfer roots conj keep positive d lxfer hpc R f h' hlaw.1⟩
  | x :: xs, e, f, he, ⟨e', he', hsp, hcut, hC, hle, hA, hA', hch⟩, h', hh' => by
    obtain ⟨hh₁, hrel'⟩ := tpDualW_strRelW hr0 hR hsurj U U' xs e' f he' hch h' hh'
    obtain ⟨h, hh, hrel⟩ := hsurj U U' x e e' hA hA' hC hle hsp hcut _ hh₁
    have heq : tpDualW M xfer roots conj keep positive d lxfer hpc R r (x :: xs) e U U' h' = h := by
      rw [tpDualW_apply]
      change wordLeft M xfer roots conj keep positive d lxfer hpc R U' e *
          tpDualLetterW M xfer roots conj keep positive d lxfer hpc R r x U U'
            (tpDualStrW M xfer roots conj keep positive d lxfer hpc R r U U' xs h') = h
      rw [tpDualLetterW_cut M xfer roots conj keep positive d lxfer hpc R x U U' r he'.1 hcut, ← tpDualW_apply]
      exact tpDualLetterW_of_oneRelW M xfer roots conj keep positive d lxfer hpc hper R x U U' hr0 (hR x) he he' hC hle
        hcut hh hh₁ hrel
    rw [heq]
    exact ⟨hh, strW_cons M xfer roots conj keep positive d lxfer hpc hper R x xs he' hcut hh₁ hrel hrel'⟩

/-- **The transport along the dual string is inverse to the transport on the words** (`InvTransportW`). -/
theorem tpDualW_invTransportW {r : ℂ} (hr0 : r ≠ 0) {O : OuterOpening (shoreFamily M)}
    (hR : ∀ x : Cs.X pieceSort, SymPlGH.Evaluation.Odd.Codes.ptrR (GX x) =
      r • leftMulR (frobRegAlg R) (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)))
    (hsurj : OnePieceOnto M xfer roots conj keep positive d lxfer hpc hper R O)
    {xs : List (Cs.X pieceSort)} {e f : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hch : WordChain M xfer roots conj keep positive d lxfer hpc R O xs e f) :
    InvTransportW M xfer roots conj keep positive d lxfer hpc hper R xs e f
      (fun U U' => tpDualW M xfer roots conj keep positive d lxfer hpc R r xs e U U') :=
  fun U U' h' hh' => (tpDualW_strRelW hr0 hR hsurj U U' xs e f he hch h' hh').2

/-- **Every inverse of the transport is the transport along the dual string** on the calculus at `ẽ` (Lemma 15.75
(T2b)): a linear map `τ` carrying the calculus at `ẽ` into that at `e`, inverse to the transport on the words, agrees
with the transport along the dual string cut by `e` on every map of the calculus at `ẽ`. -/
theorem tpDualW_eq_of_invTransportW {r : ℂ} (hr0 : r ≠ 0) {O : OuterOpening (shoreFamily M)}
    (hR : ∀ x : Cs.X pieceSort, SymPlGH.Evaluation.Odd.Codes.ptrR (GX x) =
      r • leftMulR (frobRegAlg R) (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)))
    (hone : OnePieceAll M xfer roots conj keep positive d lxfer hpc hper R O)
    (hsurj : OnePieceOnto M xfer roots conj keep positive d lxfer hpc hper R O)
    {xs : List (Cs.X pieceSort)} {e f : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hch : WordChain M xfer roots conj keep positive d lxfer hpc R O xs e f)
    (τ : ∀ U U' : List (LiftObj M xfer roots conj keep positive d hpc),
      Matrix (Fin k × WL U') (Fin k × WL U) ℂ →ₗ[ℂ] Matrix (Fin k × WL U') (Fin k × WL U) ℂ)
    (hmaps : ∀ U U' h', h' ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R U U' f →
      τ U U' h' ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R U U' e)
    (hτ : InvTransportW M xfer roots conj keep positive d lxfer hpc hper R xs e f τ)
    (U U' : List (LiftObj M xfer roots conj keep positive d hpc)) (h' : Matrix (Fin k × WL U') (Fin k × WL U) ℂ)
    (hh' : h' ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R U U' f) :
    τ U U' h' = tpDualW M xfer roots conj keep positive d lxfer hpc R r xs e U U' h' := by
  obtain ⟨hp1, hp2⟩ := tpDualW_strRelW hr0 hR hsurj U U' xs e f he hch h' hh'
  have hs := strRelW_sub M xfer roots conj keep positive d lxfer hpc R (hτ U U' h' hh') hp2
  rw [sub_self] at hs
  exact sub_eq_zero.mp (strW_snd_zero M xfer roots conj keep positive d lxfer hpc hper R (O := O)
    (fun x e e' => hone U U' x e e') xs e f he hch _ (Submodule.sub_mem _ (hmaps U U' h' hh') hp1) hs)

end String

end SymPlGH.Paper.Section15Steps
