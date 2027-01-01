module


public import SymPlGH.Paper.Section15PiecesT2_1572DualWordInverse
public import SymPlGH.Paper.Section15PiecesCalcAdjoint

/-!
# Lemma 15.75 (T2b): the transport respects composition and adjoints

At the lifts of words of bundles, through one piece and along a string of pieces:

* `oneRelW_comp`, `oneRelW_conjTranspose`: **through one piece the transport respects composition and adjoints**, the
  passages `R_{X,Y}` being partial isometries from `X^♮ ⊗_𝒩 Y` onto `Y ⊗_𝒩 X^♮`;
* `strW_decompose`: the rule along `x :: xs` splits into the rule through `x` and the rule along `xs`;
* `strW_comp`, `strW_conjTranspose`: **along a string the transport respects composition and adjoints**, letter by
  letter;
* `PassesPieces`, `oneRelW_of_passes`, `strW_of_passes`: **the transport keeps the maps passed by the pieces** (the
  lifted maps): a map `g` of the lifts of words with `R_{X′,Y}(g ⊗ 1) = (1_Y ⊗_𝒩 g) R_{X,Y}` for every piece carries
  its cut by `e` to its cut by `ẽ`.

Paper: Lemma 15.75 (T2b), (T2c); the proof, *properties* (i) (both sides satisfy the defining equation, the passages
being unitary), (iii) (the lifted maps commute with the passages through the pieces).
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

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)


set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "OW" => PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CPd" => carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "NL" => numLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => leftMulR (frobRegAlg R)

section One

variable (x : Cs.X pieceSort) {B B' B'' : List (LiftObj M xfer roots conj keep positive d hpc)} {e e' : Fin k → ℂ}

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R x

/-- **The transport through one piece respects composition.** -/
theorem oneRelW_comp (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    {h₁ h₁' : Matrix (Fin k × WL B') (Fin k × WL B) ℂ} {h₂ h₂' : Matrix (Fin k × WL B'') (Fin k × WL B') ℂ}
    (hh₁ : h₁ ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R B B' e)
    (r1 : OneRelW M xfer roots conj keep positive d lxfer hpc R x B B' e h₁ h₁')
    (r2 : OneRelW M xfer roots conj keep positive d lxfer hpc R x B' B'' e h₂ h₂') :
    OneRelW M xfer roots conj keep positive d lxfer hpc R x B B'' e (h₂ * h₁) (h₂' * h₁') := by
  unfold OneRelW at r1 r2 ⊢
  have c1 := (calcW_laws M xfer roots conj keep positive d lxfer hpc hper R he hh₁).2.2
  have k1 : h₁ ⊗ₖ (1 : Matrix DW DW ℂ) =
      ((LL e ⊗ₖ (1 : Matrix (WL B') (WL B') ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) * (h₁ ⊗ₖ (1 : Matrix DW DW ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    congr 1
    exact c1.symm
  have hm : (h₂ * h₁) ⊗ₖ (1 : Matrix DW DW ℂ) = (h₂ ⊗ₖ (1 : Matrix DW DW ℂ)) * (h₁ ⊗ₖ (1 : Matrix DW DW ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [hm, carriedPast_mul]
  calc datumPiecePass (OW B'') x * ((h₂ ⊗ₖ (1 : Matrix DW DW ℂ)) * (h₁ ⊗ₖ (1 : Matrix DW DW ℂ))) *
        ((LL e ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ))
      = datumPiecePass (OW B'') x * (h₂ ⊗ₖ (1 : Matrix DW DW ℂ)) *
          ((LL e ⊗ₖ (1 : Matrix (WL B') (WL B') ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) * (h₁ ⊗ₖ (1 : Matrix DW DW ℂ)) *
          ((LL e ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) := by
        conv_lhs => rw [k1]
        simp only [Matrix.mul_assoc]
    _ = CPd h₂' * (datumPiecePass (OW B') x * (h₁ ⊗ₖ (1 : Matrix DW DW ℂ)) *
          ((LL e ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ))) := by
        rw [r2]
        conv_rhs => rw [k1]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [r1]
        simp only [Matrix.mul_assoc]

/-- **The transport through one piece respects adjoints**: the passages are partial isometries from `X^♮ ⊗_𝒩 Y` onto
`Y ⊗_𝒩 X^♮`, the projections of both commuting with the maps of the lifts. -/
theorem oneRelW_conjTranspose (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e')
    {h h' : Matrix (Fin k × WL B') (Fin k × WL B) ℂ}
    (hh : h ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R B B' e)
    (hh' : h' ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R B B' e')
    (r : OneRelW M xfer roots conj keep positive d lxfer hpc R x B B' e h h') :
    OneRelW M xfer roots conj keep positive d lxfer hpc R x B' B e hᴴ h'ᴴ := by
  unfold OneRelW at r ⊢
  set Rp := datumPiecePass (OW B) x with hRp
  set Rp' := datumPiecePass (OW B') x with hRp'
  have hU := datumPiecePass_unitary (OW B) x
  have hRg := datumPiecePass_ranges (OW B) x
  have hRg' := datumPiecePass_ranges (OW B') x
  have hU' := datumPiecePass_unitary (OW B') x
  have hIL := datumPiecePass_intertwine_left (OW B) x e
  have hIL' := datumPiecePass_intertwine_left (OW B') x e
  have hlaw := calcW_laws M xfer roots conj keep positive d lxfer hpc hper R he hh
  have hlaw' := calcW_laws M xfer roots conj keep positive d lxfer hpc hper R he' hh'
  -- the cut on the right of `h`
  have hcut : (h ⊗ₖ (1 : Matrix DW DW ℂ)) * ((LL e ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) =
      h ⊗ₖ (1 : Matrix DW DW ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    congr 1
    exact calcW_mul_cut M xfer roots conj keep positive d lxfer hpc hper R he hh
  rw [Matrix.mul_assoc Rp', hcut, Matrix.mul_assoc _ Rp, hIL] at r
  -- `hᴴ ⊗ 1` commutes with the projections of `X^♮ ⊗_𝒩 Y`
  have hP : (hᴴ ⊗ₖ (1 : Matrix DW DW ℂ)) * afterCarrier (R.carrierPass (OW B').V) GG =
      afterCarrier (R.carrierPass (OW B).V) GG * (hᴴ ⊗ₖ (1 : Matrix DW DW ℂ)) :=
    kron_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R (OW B').V (OW B).V hᴴ
      (fun w => wordRightLinear_conjTranspose M xfer roots conj keep positive d lxfer hpc R h hlaw.2.1 w) GG
      (fun z => (numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x z).symm)
  have hl' : ∀ z, h'ᴴ * (LL z ⊗ₖ (1 : Matrix (WL B') (WL B') ℂ)) = (LL z ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ)) * h'ᴴ :=
    leftLinear_conjTranspose M xfer roots conj keep positive d lxfer hpc R h' hlaw'.1
  -- the projection of `Y ⊗_𝒩 X^♮` commutes with `1_Y ⊗_𝒩 h′ᴴ`
  have hQ : (GG ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ)) * CPd h'ᴴ = CPd h'ᴴ * (GG ⊗ₖ (1 : Matrix (WL B') (WL B') ℂ)) :=
    kron_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R _ _ GG
      (fun w => pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x w) h'ᴴ hl'
  have hL : CPd h'ᴴ * (NL e ⊗ₖ (1 : Matrix (WL B') (WL B') ℂ)) = (NL e ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ)) * CPd h'ᴴ :=
    carriedPast_leftLinear M xfer roots conj keep positive d lxfer hpc R _ h'ᴴ hl' e
  have hGN : (GG ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ)) * (NL e ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ)) =
      (NL e ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ)) * (GG ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, numLeft_pieceProj_comm]
  have hNa : (NL e ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ))ᴴ = NL e ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      numLeft_conjTranspose_of M xfer roots conj keep positive d lxfer hpc R he]
  -- the adjoint of the rule
  have ra : (hᴴ ⊗ₖ (1 : Matrix DW DW ℂ)) * Rp'ᴴ = Rpᴴ * (NL e ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ)) * CPd h'ᴴ := by
    have := congrArg Matrix.conjTranspose r
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at this
    rw [carriedPast_conjTranspose, numLeft_conjTranspose_of M xfer roots conj keep positive d lxfer hpc R he] at this
    rw [this, Matrix.mul_assoc]
  have hEE : ((LL e ⊗ₖ (1 : Matrix (WL B') (WL B') ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) *
      ((LL e ⊗ₖ (1 : Matrix (WL B') (WL B') ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) =
      (LL e ⊗ₖ (1 : Matrix (WL B') (WL B') ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    congr 1
    exact (wordLeft_mul_wordLeft M xfer roots conj keep positive d lxfer hpc R B' e e).trans (by rw [he.2.1]; rfl)
  have main : Rp * (hᴴ ⊗ₖ (1 : Matrix DW DW ℂ)) =
      CPd h'ᴴ * Rp' * ((LL e ⊗ₖ (1 : Matrix (WL B') (WL B') ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) := by
    calc Rp * (hᴴ ⊗ₖ (1 : Matrix DW DW ℂ))
        = Rp * (hᴴ ⊗ₖ (1 : Matrix DW DW ℂ)) * (Rp'ᴴ * Rp') := by
          rw [hU'.1, Matrix.mul_assoc, hP, ← Matrix.mul_assoc, hRg.2]
      _ = Rp * Rpᴴ * (NL e ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ)) * CPd h'ᴴ * Rp' := by
          rw [← Matrix.mul_assoc, Matrix.mul_assoc Rp, ra]
          simp only [Matrix.mul_assoc]
      _ = (NL e ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ)) * ((GG ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ)) * CPd h'ᴴ) * Rp' := by
          rw [hU.2, hGN]
          simp only [Matrix.mul_assoc]
      _ = CPd h'ᴴ * ((NL e ⊗ₖ (1 : Matrix (WL B') (WL B') ℂ)) * Rp') := by
          rw [hQ, ← Matrix.mul_assoc, ← hL, Matrix.mul_assoc, Matrix.mul_assoc, hRg'.1]
      _ = _ := by rw [← hIL', ← Matrix.mul_assoc]
  rw [main, Matrix.mul_assoc _ _ ((LL e ⊗ₖ _) ⊗ₖ _), hEE]

/-- **A map of the lifts of words passed by the pieces**: `R_{X′,Y}(g ⊗ 1) = (1_Y ⊗_𝒩 g) R_{X,Y}` for the piece `Y` of
every label (the lifted maps, Lemma 15.73 (T0), (15.liftyb)). -/
def PassesPieces {B B' : List (LiftObj M xfer roots conj keep positive d hpc)}
    (g : Matrix (Fin k × WL B') (Fin k × WL B) ℂ) : Prop :=
  ∀ x : Cs.X pieceSort, datumPiecePass (OW B') x * (g ⊗ₖ (1 : Matrix DW DW ℂ)) =
    CPd g * datumPiecePass (OW B) x

/-- **Through one piece the transport keeps a map passed by the pieces**: the cut `(L_e ⊗ 1) g` goes to `(L_ẽ ⊗ 1) g`. -/
theorem oneRelW_of_passes (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e')
    (hcut : leftCut M xfer roots conj keep positive d lxfer hpc R e GG = rightCut M xfer roots conj keep positive d lxfer hpc R e' GG)
    {g : Matrix (Fin k × WL B') (Fin k × WL B) ℂ}
    (hl : ∀ z, g * (LL z ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ)) = (LL z ⊗ₖ (1 : Matrix (WL B') (WL B') ℂ)) * g)
    (hp : PassesPieces M xfer roots conj keep positive d lxfer hpc R g) :
    OneRelW M xfer roots conj keep positive d lxfer hpc R x B B' e
      (wordLeft M xfer roots conj keep positive d lxfer hpc R B' e * g)
      (wordLeft M xfer roots conj keep positive d lxfer hpc R B' e' * g) := by
  unfold OneRelW wordLeft
  have hEE : LL e * LL e = LL e := by rw [← leftMulR_regAlgProd _ (frobRegAlg_assoc R), he.2.1]
  have h1 : ((LL e ⊗ₖ (1 : Matrix (WL B') (WL B') ℂ)) * g) ⊗ₖ (1 : Matrix DW DW ℂ) *
      ((LL e ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) =
      (g ⊗ₖ (1 : Matrix DW DW ℂ)) * ((LL e ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) := by
    rw [← hl e, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc,
      kronOne_mul_kronOne, hEE]
  have h2 : CPd ((LL e' ⊗ₖ (1 : Matrix (WL B') (WL B') ℂ)) * g) =
      CPd g * (numRight M xfer roots conj keep positive d lxfer hpc R e' ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ)) := by
    rw [← hl e', carriedPast_mul, ← numRight_kron_eq_carriedPastW M xfer roots conj keep positive d lxfer hpc R B he'.1]
  have hNN : numRight M xfer roots conj keep positive d lxfer hpc R e' * numRight M xfer roots conj keep positive d lxfer hpc R e' =
      numRight M xfer roots conj keep positive d lxfer hpc R e' := by
    rw [← numRight_prod, he'.2.1]
  have hRE := wordPiecePass_mul_cut M xfer roots conj keep positive d lxfer hpc R x B hcut
  have h3 : (numRight M xfer roots conj keep positive d lxfer hpc R e' ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ)) *
      datumPiecePass (OW B) x * ((LL e ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) =
      datumPiecePass (OW B) x * ((LL e ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) := by
    rw [Matrix.mul_assoc, hRE, ← Matrix.mul_assoc, ← Matrix.mul_assoc, kronOne_mul_kronOne,
      ← pieceProj_numRight_comm, ← kronOne_mul_kronOne]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (numRight M xfer roots conj keep positive d lxfer hpc R e' ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ))
      (numRight M xfer roots conj keep positive d lxfer hpc R e' ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ)), kronOne_mul_kronOne, hNN]
  rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, hp x, h2]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (numRight M xfer roots conj keep positive d lxfer hpc R e' ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ)), h3]

end One

/-! ### Along a string, letter by letter -/

section Along

set_option quotPrecheck false in
set_option hygiene false in
local notation "GX" => fun (x : Cs.X pieceSort) => pieceProj M xfer roots conj keep positive d lxfer hpc R x

set_option quotPrecheck false in
set_option hygiene false in
local notation "CW" => calcW M xfer roots conj keep positive d lxfer hpc hper R

variable {O : OuterOpening (shoreFamily M)}

/-- **The transport through every piece at every cut of the chains** (at the lifts of all words): at a cut `e` of
`𝒞` under `1` and under the left end projection of the piece, with `eG = Gẽ`, `ẽ` under its right end projection. -/
def OnePieceAll (O : OuterOpening (shoreFamily M)) : Prop :=
  ∀ (B B' : List (LiftObj M xfer roots conj keep positive d hpc)) (x : Cs.X pieceSort) (e e' : Fin k → ℂ),
    IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e →
    IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e' →
    IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O
      (frobRegAlg R).unit e →
    regAlgProd (frobRegAlg R) e (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = e →
    regAlgProd (frobRegAlg R) e' (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = e' →
    leftCut M xfer roots conj keep positive d lxfer hpc R e (GX x) = rightCut M xfer roots conj keep positive d lxfer hpc R e' (GX x) →
    OnePieceWordTransport M xfer roots conj keep positive d lxfer hpc hper R x B B' e

variable {M xfer roots conj keep positive d lxfer hpc hper R}

/-- On the empty string the transport of a map of the calculus is the map itself. -/
theorem strW_nil_eq (O : OuterOpening (shoreFamily M)) {B B' : List (LiftObj M xfer roots conj keep positive d hpc)} {e : Fin k → ℂ}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    {h h' : Matrix (Fin k × WL B') (Fin k × WL B) ℂ} (hh : h ∈ CW B B' e) (hh' : h' ∈ CW B B' e)
    (r : StrRelW M xfer roots conj keep positive d lxfer hpc R [] B B' e h h') : h' = h := by
  have hn := strW_nil M xfer roots conj keep positive d lxfer hpc R e h
    (calcW_laws M xfer roots conj keep positive d lxfer hpc hper R he hh).1
  have hs := strRelW_sub M xfer roots conj keep positive d lxfer hpc R hn r
  rw [sub_self] at hs
  exact (sub_eq_zero.mp (strW_fst_zero M xfer roots conj keep positive d lxfer hpc hper R (O := O) [] he rfl
    ((CW B B' e).sub_mem hh hh') hs)).symm

/-- **The transport of a map at `e` along a string exists**, letter by letter, from the transport through each piece
at the cuts of the chain. -/
theorem strW_exists_on (hone : OnePieceAll M xfer roots conj keep positive d lxfer hpc hper R O)
    {B B' : List (LiftObj M xfer roots conj keep positive d hpc)} :
    ∀ (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ), IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e →
      WordChain M xfer roots conj keep positive d lxfer hpc R O xs e f →
      ∀ h ∈ CW B B' e, ∃ h' ∈ CW B B' f, StrRelW M xfer roots conj keep positive d lxfer hpc R xs B B' e h h'
  | [], e, f, he, hch, h, hh => by
    have hfe : f = e := hch
    subst hfe
    exact ⟨h, hh, strW_nil M xfer roots conj keep positive d lxfer hpc R f h
      (calcW_laws M xfer roots conj keep positive d lxfer hpc hper R he hh).1⟩
  | x :: xs, e, f, he, ⟨e', he', hsp, hcut, hC, hle, hA, hA', hch⟩, h, hh => by
    obtain ⟨⟨⟨⟨h0, h0m⟩, ⟨h₁, hh₁⟩⟩, hrel⟩, hp⟩ :=
      tpGraphWFst_surjective M xfer roots conj keep positive d lxfer hpc hper R he he' hcut
        (hone B B' x e e' he he' hA hle hsp hcut) ⟨h, hh⟩
    have h0e : h0 = h := congrArg Subtype.val hp
    subst h0e
    obtain ⟨h', hh', hrel'⟩ := strW_exists_on hone xs e' f he' hch h₁ hh₁
    exact ⟨h', hh', strW_cons M xfer roots conj keep positive d lxfer hpc hper R x xs he' hcut hh₁ hrel hrel'⟩

/-- **The rule along `x :: xs` splits** into the rule through `x`, to a map at the cut `e′` reached, and the rule along
`xs`. -/
theorem strW_decompose (hone : OnePieceAll M xfer roots conj keep positive d lxfer hpc hper R O)
    {B B' : List (LiftObj M xfer roots conj keep positive d hpc)} (x : Cs.X pieceSort) (xs : List (Cs.X pieceSort))
    {e e' f : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e')
    (hA : IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O
      (frobRegAlg R).unit e)
    (hle : regAlgProd (frobRegAlg R) e (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = e)
    (hsp : regAlgProd (frobRegAlg R) e' (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = e')
    (hcut : leftCut M xfer roots conj keep positive d lxfer hpc R e (GX x) = rightCut M xfer roots conj keep positive d lxfer hpc R e' (GX x))
    (hch : WordChain M xfer roots conj keep positive d lxfer hpc R O (x :: xs) e f)
    (hch' : WordChain M xfer roots conj keep positive d lxfer hpc R O xs e' f)
    {h h' : Matrix (Fin k × WL B') (Fin k × WL B) ℂ} (hh : h ∈ CW B B' e) (hh' : h' ∈ CW B B' f)
    (r : StrRelW M xfer roots conj keep positive d lxfer hpc R (x :: xs) B B' e h h') :
    ∃ h₁ ∈ CW B B' e', OneRelW M xfer roots conj keep positive d lxfer hpc R x B B' e h h₁ ∧
      StrRelW M xfer roots conj keep positive d lxfer hpc R xs B B' e' h₁ h' := by
  obtain ⟨⟨⟨⟨h0, h0m⟩, ⟨h₁, hh₁⟩⟩, hrel⟩, hp⟩ :=
    tpGraphWFst_surjective M xfer roots conj keep positive d lxfer hpc hper R he he' hcut
      (hone B B' x e e' he he' hA hle hsp hcut) ⟨h, hh⟩
  have h0e : h0 = h := congrArg Subtype.val hp
  subst h0e
  obtain ⟨h'', hh'', hrel'⟩ := strW_exists_on hone xs e' f he' hch' h₁ hh₁
  have hcons := strW_cons M xfer roots conj keep positive d lxfer hpc hper R x xs he' hcut hh₁ hrel hrel'
  have hs := strRelW_sub M xfer roots conj keep positive d lxfer hpc R hcons r
  rw [sub_self] at hs
  have hz := strW_fst_zero M xfer roots conj keep positive d lxfer hpc hper R (x :: xs) he hch
    ((CW B B' f).sub_mem hh'' hh') hs
  have he'' : h'' = h' := sub_eq_zero.mp hz
  subst he''
  exact ⟨h₁, hh₁, hrel, hrel'⟩

/-- **A map whose transport vanishes vanishes** along a string (letter by letter). -/
theorem strW_snd_zero_on (hone : OnePieceAll M xfer roots conj keep positive d lxfer hpc hper R O)
    {B B' : List (LiftObj M xfer roots conj keep positive d hpc)} :
    ∀ (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ), IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e →
      WordChain M xfer roots conj keep positive d lxfer hpc R O xs e f →
      ∀ h ∈ CW B B' e, StrRelW M xfer roots conj keep positive d lxfer hpc R xs B B' e h 0 → h = 0
  | [], e, f, he, hch, h, hh, r => by
    have hfe : f = e := hch
    subst hfe
    exact (strW_nil_eq O he hh (CW B B' f).zero_mem r).symm
  | x :: xs, e, f, he, hch, h, hh, r => by
    obtain ⟨e', he', hsp, hcut, hC, hle, hA, hA', hch'⟩ := hch
    have hchF : WordChain M xfer roots conj keep positive d lxfer hpc R O (x :: xs) e f :=
      ⟨e', he', hsp, hcut, hC, hle, hA, hA', hch'⟩
    obtain ⟨k₁, hk₁, o1, s1⟩ := strW_decompose hone x xs he he' hA hle hsp hcut hchF hch' hh (CW B B' f).zero_mem r
    have hk0 := strW_snd_zero_on hone xs e' f he' hch' k₁ hk₁ s1
    subst hk0
    exact oneRelW_snd_zero M xfer roots conj keep positive d lxfer hpc hper R x he hC hle hh o1

/-- **Along a string the transport respects composition** (letter by letter). -/
theorem strW_comp (hone : OnePieceAll M xfer roots conj keep positive d lxfer hpc hper R O)
    {B B' B'' : List (LiftObj M xfer roots conj keep positive d hpc)} :
    ∀ (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ), IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e →
      WordChain M xfer roots conj keep positive d lxfer hpc R O xs e f →
      ∀ (h₁ h₁' : Matrix (Fin k × WL B') (Fin k × WL B) ℂ) (h₂ h₂' : Matrix (Fin k × WL B'') (Fin k × WL B') ℂ),
        h₁ ∈ CW B B' e → h₂ ∈ CW B' B'' e → h₁' ∈ CW B B' f → h₂' ∈ CW B' B'' f →
        StrRelW M xfer roots conj keep positive d lxfer hpc R xs B B' e h₁ h₁' →
        StrRelW M xfer roots conj keep positive d lxfer hpc R xs B' B'' e h₂ h₂' →
        StrRelW M xfer roots conj keep positive d lxfer hpc R xs B B'' e (h₂ * h₁) (h₂' * h₁')
  | [], e, f, he, hch, h₁, h₁', h₂, h₂', hh₁, hh₂, hh₁', hh₂', r1, r2 => by
    have hfe : f = e := hch
    subst hfe
    rw [strW_nil_eq O he hh₁ hh₁' r1, strW_nil_eq O he hh₂ hh₂' r2]
    exact strW_nil M xfer roots conj keep positive d lxfer hpc R f (h₂ * h₁)
      (calcW_laws M xfer roots conj keep positive d lxfer hpc hper R he
        (cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R he.2.1 hh₁ hh₂)).1
  | x :: xs, e, f, he, hch, h₁, h₁', h₂, h₂', hh₁, hh₂, hh₁', hh₂', r1, r2 => by
    obtain ⟨e', he', hsp, hcut, hC, hle, hA, hA', hch'⟩ := hch
    have hchF : WordChain M xfer roots conj keep positive d lxfer hpc R O (x :: xs) e f :=
      ⟨e', he', hsp, hcut, hC, hle, hA, hA', hch'⟩
    obtain ⟨k₁, hk₁, o1, s1⟩ := strW_decompose hone x xs he he' hA hle hsp hcut hchF hch' hh₁ hh₁' r1
    obtain ⟨k₂, hk₂, o2, s2⟩ := strW_decompose hone x xs he he' hA hle hsp hcut hchF hch' hh₂ hh₂' r2
    exact strW_cons M xfer roots conj keep positive d lxfer hpc hper R x xs he' hcut
      (cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R he'.2.1 hk₁ hk₂)
      (oneRelW_comp M xfer roots conj keep positive d lxfer hpc hper R x he hh₁ o1 o2)
      (strW_comp hone xs e' f he' hch' k₁ h₁' k₂ h₂' hk₁ hk₂ hh₁' hh₂' s1 s2)

/-- **Along a string the transport respects adjoints** (letter by letter). -/
theorem strW_conjTranspose (hone : OnePieceAll M xfer roots conj keep positive d lxfer hpc hper R O)
    {B B' : List (LiftObj M xfer roots conj keep positive d hpc)} :
    ∀ (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ), IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e →
      WordChain M xfer roots conj keep positive d lxfer hpc R O xs e f →
      ∀ (h h' : Matrix (Fin k × WL B') (Fin k × WL B) ℂ), h ∈ CW B B' e → h' ∈ CW B B' f →
        StrRelW M xfer roots conj keep positive d lxfer hpc R xs B B' e h h' →
        StrRelW M xfer roots conj keep positive d lxfer hpc R xs B' B e hᴴ h'ᴴ
  | [], e, f, he, hch, h, h', hh, hh', r => by
    have hfe : f = e := hch
    subst hfe
    rw [strW_nil_eq O he hh hh' r]
    exact strW_nil M xfer roots conj keep positive d lxfer hpc R f hᴴ
      (leftLinear_conjTranspose M xfer roots conj keep positive d lxfer hpc R h
        (calcW_laws M xfer roots conj keep positive d lxfer hpc hper R he hh).1)
  | x :: xs, e, f, he, hch, h, h', hh, hh', r => by
    obtain ⟨e', he', hsp, hcut, hC, hle, hA, hA', hch'⟩ := hch
    have hchF : WordChain M xfer roots conj keep positive d lxfer hpc R O (x :: xs) e f :=
      ⟨e', he', hsp, hcut, hC, hle, hA, hA', hch'⟩
    obtain ⟨k₁, hk₁, o1, s1⟩ := strW_decompose hone x xs he he' hA hle hsp hcut hchF hch' hh hh' r
    have hk₁a := cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R he'.2.2 hk₁
    exact strW_cons M xfer roots conj keep positive d lxfer hpc hper R x xs he' hcut hk₁a
      (oneRelW_conjTranspose M xfer roots conj keep positive d lxfer hpc hper R x he he' hh hk₁ o1)
      (strW_conjTranspose hone xs e' f he' hch' k₁ h' hk₁ hh' s1)

/-- **Along a string the transport keeps a map passed by the pieces**: the cut `(L_e ⊗ 1) g` of a map `g` of the lifts
of words passed by the pieces goes to its cut `(L_ẽ ⊗ 1) g` by `ẽ` (Lemma 15.75 (T2c), the lifted maps). -/
theorem strW_of_passes {B B' : List (LiftObj M xfer roots conj keep positive d hpc)}
    {g : Matrix (Fin k × WL B') (Fin k × WL B) ℂ} (hg : IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R g)
    (hp : PassesPieces M xfer roots conj keep positive d lxfer hpc R g) :
    ∀ (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ), IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e →
      WordChain M xfer roots conj keep positive d lxfer hpc R O xs e f →
      StrRelW M xfer roots conj keep positive d lxfer hpc R xs B B' e
        (wordLeft M xfer roots conj keep positive d lxfer hpc R B' e * g)
        (wordLeft M xfer roots conj keep positive d lxfer hpc R B' f * g)
  | [], e, f, he, hch => by
    have hfe : f = e := hch
    subst hfe
    exact strW_nil M xfer roots conj keep positive d lxfer hpc R f _
      (calcW_laws M xfer roots conj keep positive d lxfer hpc hper R he (Submodule.subset_span ⟨g, hg, rfl⟩)).1
  | x :: xs, e, f, he, ⟨e', he', hsp, hcut, hC, hle, hA, hA', hch⟩ =>
    strW_cons M xfer roots conj keep positive d lxfer hpc hper R x xs he' hcut (Submodule.subset_span ⟨g, hg, rfl⟩)
      (oneRelW_of_passes M xfer roots conj keep positive d lxfer hpc R x he he' hcut hg.2.1 hp)
      (strW_of_passes hg hp xs e' f he' hch)


end Along

end SymPlGH.Paper.Section15Steps
