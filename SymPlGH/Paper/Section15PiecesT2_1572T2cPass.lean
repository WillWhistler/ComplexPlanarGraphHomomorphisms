module

public import SymPlGH.Paper.Section15Lemma1575AssemblyDefs

/-!
# Lemma 15.75 (T2c): the lifted maps and the numbered summands pass the pieces

For a map `g` of left modules from `𝒩 ⊗ X̲` to `𝒩 ⊗ X̲′` passed literally by every piece,
`R_{X′,Y} (g ⊗ 1) = (1_Y ⊗_𝒩 g) R_{X,Y}`, the transport rule along every string holds with the entries of `g`
themselves, and the transport of `g` is its cut `(L_ẽ ⊗ 1) g` by the cut reached. This applies to:

* the lifts `f^♮` of the maps `f` of `𝔉₀` (`(L2)`, Lemma 15.73 (T0a));
* the numbered summands `𝔭_i` of the lift of `𝔄`: the action of the centre on `𝔄̲` is natural for the passage of `𝔄̲`
  through the strings of legs (the bundled product and the bundled inclusion of the centre are, Lemmas 15.57, 15.58),
  so that `𝔭_i` is passed by the lift through the doubled wire `(15.numpass)`, and the projections of the pieces commute
  with the right action of `𝒩`.

* `bundlePassB_natural_F0`, `bundlePassB_natural_F0_smul`: the passage of a bundle through a string of legs is natural
  for the lifts of the maps of `𝔉₀`;
* `bundlePassB_productMap_onePass`: the bundled product is natural for the passage through a string of legs;
* `centreZeroAlgActF_natural_legs`: **the action of the centre on `𝔄̲` is natural for the passage through the legs**;
* `liftDoubledPass_zeroAlgSummand`, `piecePass_zeroAlgSummand`: `(15.numpass)` at the doubled wire and at a piece;
* `piecePass_liftF0`: a piece passes the lift of a map of `𝔉₀`;
* `strRule_of_piecePass`, `tpString_of_piecePass`: the transport of a map passed literally by the pieces;
* `tpString_liftF0`, `tpString_zeroAlgSummand`: **(T2c), the lifted maps and the numbered summands**.

Paper: Lemma 15.75 (T2c); the proof, (iii), (vi) and *the numbered summands are kept* `(15.numpass)`; Lemmas 15.57,
15.58, 15.73.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (PassReaderNatural)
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
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZW" => centreWithProduct M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Vc" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

/-! ### The passage of a bundle through a string of legs -/

section Legs

include lxfer in
/-- **The passage of a bundle through a string of legs is natural for the lifted maps** (Lemma 15.57, by `(L2)`):
`R̲_{X′,T} (f^♮ ⊗ 1) = (1 ⊗ f^♮) R̲_{X,T}` for a map `f` of `𝔉₀` from `X` to `X′` with its lift `f^♮`. -/
theorem bundlePassB_natural_F0 (B B' : LiftObj M xfer roots conj keep positive d hpc)
    {f : Matrix B'.X.Xo B.X.Xo ℂ} (hf : F0Map B.X B'.X f) (fl : Matrix B'.L B.L ℂ)
    (hfl : IsLiftOf B.base B'.base f fl) (T : List Bool) :
    bundlePassB M xfer roots conj keep positive d B' T * (fl ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) =
      ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ fl) * bundlePassB M xfer roots conj keep positive d B T := by
  have hR := Corner.pair_hR M xfer roots conj keep positive
  have hC := Corner.pair_hC M xfer roots conj keep positive
  have hL2 := Corner.bothSides_rule_L2 M xfer roots conj keep positive d hR hC hpc B.base B'.base
  exact bundlePass_natural (shoreFamily_mixedLiteral (M := M)) B.base B'.base fl hfl.1 T
    (hL2.2.2 f fl hf hfl T)

include lxfer in
/-- The same for a nonzero multiple of a map of `𝔉₀`. -/
theorem bundlePassB_natural_F0_smul (B B' : LiftObj M xfer roots conj keep positive d hpc)
    {f : Matrix B'.X.Xo B.X.Xo ℂ} (hf : ∃ c : ℂ, c ≠ 0 ∧ F0Map B.X B'.X (c • f)) (fl : Matrix B'.L B.L ℂ)
    (hfl : IsLiftOf B.base B'.base f fl) (T : List Bool) :
    bundlePassB M xfer roots conj keep positive d B' T * (fl ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) =
      ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ fl) * bundlePassB M xfer roots conj keep positive d B T := by
  obtain ⟨c, hc, hcf⟩ := hf
  have k := bundlePassB_natural_F0 M xfer roots conj keep positive d lxfer hpc B B' hcf (c • fl) (hfl.smul' M c) T
  rw [Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul] at k
  exact smul_right_injective _ hc k

/-- **A map natural for two unitary passages through a string is natural for their inverses**, block by block. -/
theorem onePass_inverse_of_natural {X Y T : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype T]
    [DecidableEq T] {P : Matrix (T × X) (X × T) ℂ} {Q : Matrix (T × Y) (Y × T) ℂ} {N : Matrix Y X ℂ}
    (hP : P * Pᴴ = 1) (hQ : Qᴴ * Q = 1)
    (h : Q * (N ⊗ₖ (1 : Matrix T T ℂ)) = ((1 : Matrix T T ℂ) ⊗ₖ N) * P) :
    OnePassHom Pᴴ Qᴴ N := by
  refine (matrixCarrierNaturality_iff_block Pᴴ Qᴴ N).1 ?_
  calc Qᴴ * ((1 : Matrix T T ℂ) ⊗ₖ N) = Qᴴ * ((1 : Matrix T T ℂ) ⊗ₖ N) * (P * Pᴴ) := by rw [hP, Matrix.mul_one]
    _ = Qᴴ * (Q * (N ⊗ₖ (1 : Matrix T T ℂ))) * Pᴴ := by rw [h]; simp only [Matrix.mul_assoc]
    _ = (N ⊗ₖ (1 : Matrix T T ℂ)) * Pᴴ := by rw [← Matrix.mul_assoc, hQ, Matrix.one_mul]

include lxfer in
/-- **The bundled product is natural for the passage through a string of legs** (Lemmas 15.57, 15.58): for a product
`m` of the object of `X̲`, a nonzero multiple of a map of `𝔉₀`, with lift `m^♮`, `m̲ = m^♮ U^*` intertwines the inverse
passage `R̲_{X,T}^*` with the successive inverse passage through `X̲ ⊗ X̲`. -/
theorem bundlePassB_productMap_onePass (B : LiftObj M xfer roots conj keep positive d hpc)
    {U : Matrix (B.L × B.L) (B.juxt B).L ℂ}
    (hU : IsProductLift B.base B.base (B.juxt B).base (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ) U)
    {m : Matrix B.X.Xo (B.juxt B).X.Xo ℂ} (hm : ∃ c : ℂ, c ≠ 0 ∧ F0Map (B.juxt B).X B.X (c • m))
    {ml : Matrix B.L (B.juxt B).L ℂ} (hml : IsLiftOf (B.juxt B).base B.base m ml) (T : List Bool) :
    OnePassHom (successiveCarrierPassage (bundlePassB M xfer roots conj keep positive d B T)ᴴ
        (bundlePassB M xfer roots conj keep positive d B T)ᴴ)
      (bundlePassB M xfer roots conj keep positive d B T)ᴴ (ml * Uᴴ) := by
  set Pb := bundlePassB M xfer roots conj keep positive d B T with hPb
  obtain ⟨c, hc, hcm⟩ := hm
  have k := bundlePass_productMap M xfer roots conj keep positive d hpc lxfer B B B hU hcm (c • ml) (hml.smul' M c) T
  rw [Matrix.smul_mul, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul] at k
  have k' := smul_right_injective _ hc k
  have hP := bundlePassB_unitary M xfer roots conj keep positive d B T
  have hS := successiveCarrierPassage_unitary Pbᴴ Pbᴴ
    (by rw [Matrix.conjTranspose_conjTranspose]; exact hP.2) (by rw [Matrix.conjTranspose_conjTranspose]; exact hP.1)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact hP.2) (by rw [Matrix.conjTranspose_conjTranspose]; exact hP.1)
  have hSa : (successiveCarrierPassage Pbᴴ Pbᴴ)ᴴ = successivePass Pb Pb := by
    rw [successiveCarrierPassage_adjoint, Matrix.conjTranspose_conjTranspose, successivePass_eq_cable]
  have e := onePass_inverse_of_natural (P := successivePass Pb Pb) (Q := Pb) (N := ml * Uᴴ)
    (by rw [← hSa, Matrix.conjTranspose_conjTranspose]; exact hS.1) hP.1 k'
  rwa [← hSa, Matrix.conjTranspose_conjTranspose] at e

set_option maxHeartbeats 1600000 in
/-- **The action of the centre on `𝔄̲` is natural for the passage of `𝔄̲` through a string of legs**, with line the
passage of the bundle of the centre through the string (Lemmas 15.57, 15.58; the proof of Lemma 15.75, *the numbered
summands are kept*). -/
theorem centreZeroAlgActF_natural_legs (T : List Bool) :
    PassReaderNatural (bundlePassB M xfer roots conj keep positive d (BA) T)ᴴ
      (bundlePassB M xfer roots conj keep positive d (ZW).B T)ᴴ
      (placeSlice (centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc)) := by
  have hN : PassReaderNatural (bundlePassB M xfer roots conj keep positive d (BA) T)ᴴ
      (bundlePassB M xfer roots conj keep positive d (BA) T)ᴴ
      (placeSlice (zeroAlgCode M xfer roots conj keep positive d hpc).m) := by
    have k := passReaderNatural_of_onePassHom (C := (bundlePassB M xfer roots conj keep positive d (BA) T)ᴴ)
      (Lz := (bundlePassB M xfer roots conj keep positive d (BA) T)ᴴ)
      (N := (zeroAlgCode M xfer roots conj keep positive d hpc).m)
      (bundlePassB_productMap_onePass M xfer roots conj keep positive d lxfer hpc (BA)
        (zeroAlgU_spec M xfer roots conj keep positive d hpc) (zeroAlgBundle_mul_F0 M xfer roots conj keep positive d hpc)
        (zeroAlgMl_spec M xfer roots conj keep positive d hpc) T)
    have e : placeSlice (zeroAlgCode M xfer roots conj keep positive d hpc).m =
        fun x => Matrix.of fun y' y => (zeroAlgCode M xfer roots conj keep positive d hpc).m y' (x, y) := by
      funext x
      ext y' y
      rfl
    rw [e]
    exact k
  have hP := bundlePassB_unitary M xfer roots conj keep positive d (ZW).B T
  have hQ := bundlePassB_unitary M xfer roots conj keep positive d (BA) T
  exact passReaderNatural_through (K := (Fp).code centreSortJ) (K' := zeroAlgCode M xfer roots conj keep positive d hpc)
    hN (onePass_inverse_of_natural hP.2 hQ.1
      (bundlePassB_natural_F0_smul M xfer roots conj keep positive d lxfer hpc (ZW).B (BA)
        (zeroAlgIncl_F0 M xfer roots conj keep positive d hpc) (zeroAlgInclL M xfer roots conj keep positive d hpc)
        (zeroAlgInclL_spec M xfer roots conj keep positive d hpc) T))

end Legs

/-! ### The pieces pass the numbered summands and the lifted maps -/

section Pieces

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option maxHeartbeats 1600000 in
/-- **`(15.numpass)` at the doubled wire**: the passage of the lift of `𝔄` through `Vᵛ V` carries `𝔭_i ⊗ 1` to
`1_{Vᵛ V} ⊗_𝒩 𝔭_i`. -/
theorem liftDoubledPass_zeroAlgSummand (i : Cs.X centreSortJ) :
    liftDoubledPass M xfer roots conj keep positive d hpc (k := k) (BA) *
        (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i ⊗ₖ
          (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (Vc)
          (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i) *
        liftDoubledPass M xfer roots conj keep positive d hpc (k := k) (BA) := by
  set Pb := bundlePassB M xfer roots conj keep positive d (BA) [false, true] with hPb
  have hl : (Vc).pass centreSortJ = bundlePassB M xfer roots conj keep positive d (ZW).B [false, true] := rfl
  have hnat := centreZeroAlgActF_natural_legs M xfer roots conj keep positive d lxfer hpc [false, true]
  rw [← hl] at hnat
  have hk := liftStrandPass_mul_afterCarrier_openedProj R (Vc) centreSortJ _ Pbᴴ hnat i
  have hu := liftDoubledPass_unitary M xfer roots conj keep positive d hpc (k := k) (BA)
  have hLP : liftStrandPass (k := k) Pbᴴ = (liftDoubledPass M xfer roots conj keep positive d hpc (k := k) (BA))ᴴ := by
    unfold liftDoubledPass liftStrandPass
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  have hA : carriedPast M xfer roots conj keep positive d lxfer hpc R (Vc)
      (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i) =
      afterCarrier (R.carrierPass (Vc)) (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i) := rfl
  rw [hA]
  set Q := liftDoubledPass M xfer roots conj keep positive d hpc (k := k) (BA)
  set A := afterCarrier (R.carrierPass (Vc)) (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i)
  set G := zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i ⊗ₖ
    (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)
  have k' : Qᴴ * A = G * Qᴴ := by rw [← hLP]; exact hk
  calc Q * G = Q * G * (Qᴴ * Q) := by rw [hu.1, Matrix.mul_one]
    _ = Q * (Qᴴ * A) * Q := by rw [k']; simp only [Matrix.mul_assoc]
    _ = A * Q := by rw [← Matrix.mul_assoc, hu.2, Matrix.one_mul]

set_option maxHeartbeats 800000 in
/-- **The projection of a piece commutes with `1_{Vᵛ V} ⊗_𝒩 n`** for every map `n` of left modules: the piece
commutes with the right action of `𝒩` (Lemma 15.17(a)). -/
theorem pieceLiftProj_comm_carriedPast {B : LiftObj M xfer roots conj keep positive d hpc} (x : Cs.X pieceSort)
    (n : B.L → B.L → (Fin k → ℂ)) :
    pieceLiftProj M xfer roots conj keep positive d lxfer hpc R B x *
        carriedPast M xfer roots conj keep positive d lxfer hpc R (Vc) (rightMulMat (frobRegAlg R) n) =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (Vc) (rightMulMat (frobRegAlg R) n) *
        pieceLiftProj M xfer roots conj keep positive d lxfer hpc R B x := by
  rw [carriedPast_rightMulMat]
  unfold pieceLiftProj
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x'' _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  exact congrArg (fun Z => Z ⊗ₖ Matrix.single x' x'' (1 : ℂ))
    (pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x (n x' x''))

/-- **A piece passes the numbered summand** (`(15.numpass)` at a piece): `R_{𝔄,Y} (𝔭_i ⊗ 1) = (1_Y ⊗_𝒩 𝔭_i) R_{𝔄,Y}`. -/
theorem piecePass_zeroAlgSummand (i : Cs.X centreSortJ) (x : Cs.X pieceSort) :
    piecePass M xfer roots conj keep positive d lxfer hpc R (BA) x *
        (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i ⊗ₖ
          (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (Vc)
          (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i) *
        piecePass M xfer roots conj keep positive d lxfer hpc R (BA) x := by
  have hg := eq_rightMulMat_of_leftLinear (frobRegAlg R) (frobRegAlg_mul_unit R)
    (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i)
    (fun z => zeroAlgSummand_liftLeft M xfer roots conj keep positive d lxfer hpc R i z)
  have hc := liftDoubledPass_mul_liftPieceProj M xfer roots conj keep positive d lxfer hpc R (BA) x
  have hK := liftDoubledPass_zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i
  have hPC := pieceLiftProj_comm_carriedPast M xfer roots conj keep positive d lxfer hpc R (B := BA) x
    (fun x' x => sliceBlock (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i) x' x *ᵥ (frobRegAlg R).unit)
  rw [← hg] at hPC
  have hp : piecePass M xfer roots conj keep positive d lxfer hpc R (BA) x =
      pieceLiftProj M xfer roots conj keep positive d lxfer hpc R (BA) x *
        liftDoubledPass M xfer roots conj keep positive d hpc (k := k) (BA) := hc
  rw [hp, Matrix.mul_assoc, hK, ← Matrix.mul_assoc, hPC, Matrix.mul_assoc]

/-- `1_Y ⊗_𝒩 (1 ⊗ f)` is `1 ⊗ f`: the passage of `𝒩` through a carrier is unitary. -/
theorem carriedPast_one_kron {Y X X' : Type} [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X] [Fintype X']
    [DecidableEq X'] (V : (Fp).Carrier Y) (fl : Matrix X' X ℂ) :
    carriedPast M xfer roots conj keep positive d lxfer hpc R V ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ fl) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ fl := by
  rw [carriedPast_kron, Matrix.one_kronecker_one, Matrix.mul_one, (R.carrierPass_unitary V).1,
    Matrix.one_kronecker_one]

/-- **A piece passes the lift of a map of `𝔉₀`** (Lemma 15.73 (T0a), by `(L2)`). -/
theorem piecePass_liftF0 {B B' : LiftObj M xfer roots conj keep positive d hpc}
    {f : Matrix B'.X.Xo B.X.Xo ℂ} (hf : F0Map B.X B'.X f) (fl : Matrix B'.L B.L ℂ)
    (hfl : IsLiftOf B.base B'.base f fl) (x : Cs.X pieceSort) :
    piecePass M xfer roots conj keep positive d lxfer hpc R B' x *
        (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ fl) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (Vc) ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ fl) *
        piecePass M xfer roots conj keep positive d lxfer hpc R B x := by
  rw [carriedPast_one_kron]
  exact piecePass_natural M xfer roots conj keep positive d lxfer hpc R B hf fl hfl x

end Pieces

/-! ### The transport of a map passed by the pieces -/

section Transport

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **The transport rule with the entries of the map itself** (Lemma 15.75, letter by letter): for `g = ∑ R_{n_{x'x}} ⊗
E_{x'x}` passed literally by every piece, `R_{X′,Y} (g ⊗ 1) = (1_Y ⊗_𝒩 g) R_{X,Y}`, the rule along every string with a
chain of reached cuts holds with the entries `n`. -/
theorem strRule_of_piecePass {B B' : LiftObj M xfer roots conj keep positive d hpc} (n : B'.L → B.L → (Fin k → ℂ))
    (hP : ∀ x : Cs.X pieceSort, piecePass M xfer roots conj keep positive d lxfer hpc R B' x *
        (rightMulMat (frobRegAlg R) n ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (Vc) (rightMulMat (frobRegAlg R) n) *
        piecePass M xfer roots conj keep positive d lxfer hpc R B x) :
    ∀ (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ),
      IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e →
      CutChain M xfer roots conj keep positive d lxfer hpc R xs e f →
      StrRule M xfer roots conj keep positive d lxfer hpc R B B' xs (rightMulMat (frobRegAlg R) n) n e
  | [], e, f, he, _ => strRule_nil M xfer roots conj keep positive d lxfer hpc R B B' n e
  | x :: xs, e, f, he, hch => by
    obtain ⟨e', he', -, hc, hch'⟩ := hch
    exact strRule_cons M xfer roots conj keep positive d lxfer hpc R x xs (rightMulMat (frobRegAlg R) n) n n hc he'.1
      (by rw [hP x]) (strRule_of_piecePass n hP xs e' f he' hch')
      (stringLiftPass_leftLinear_assoc M xfer roots conj keep positive d lxfer hpc R B xs)
      (stringLiftPass_leftLinear_assoc M xfer roots conj keep positive d lxfer hpc R B' xs)
      (besideStr_leftLinear M xfer roots conj keep positive d lxfer hpc R xs.length n)

/-- The right multiplication by the entries cut by a central `ẽ` is the cut `(L_ẽ ⊗ 1)` of the right multiplication. -/
theorem rightMulMat_regAlgProd_central {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    (n : X' → X → (Fin k → ℂ)) {f : Fin k → ℂ} (hf : RegAlgCentral (frobRegAlg R) f) :
    rightMulMat (frobRegAlg R) (fun x' x => regAlgProd (frobRegAlg R) (n x' x) f) =
      (leftMulR (frobRegAlg R) f ⊗ₖ (1 : Matrix X' X' ℂ)) * rightMulMat (frobRegAlg R) n := by
  unfold rightMulMat
  simp only [Matrix.mul_sum, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun x _ => ?_
  rw [rightMulR_regAlgProd _ (frobRegAlg_assoc R), ← hf]

/-- **The transport of a map passed literally by the pieces is its cut** (Lemma 15.75 (T2c)): for a map `g` of left
modules passed by every piece, along a string with the chain of the cuts reached from `e` to the central `ẽ`,
`tp_{T₁}(g) ẽ = (L_ẽ ⊗ 1) g`. -/
theorem tpString_of_piecePass {B B' : LiftObj M xfer roots conj keep positive d hpc}
    (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ)
    (hleft : ∀ z, g * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B.L B.L ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * g)
    (hP : ∀ x : Cs.X pieceSort, piecePass M xfer roots conj keep positive d lxfer hpc R B' x *
        (g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (Vc) g *
        piecePass M xfer roots conj keep positive d lxfer hpc R B x)
    (xs : List (Cs.X pieceSort)) {e f : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hf : RegAlgCentral (frobRegAlg R) f) (hch : CutChain M xfer roots conj keep positive d lxfer hpc R xs e f) :
    tpString M xfer roots conj keep positive d lxfer hpc R B B' xs e f g =
      liftLeft M xfer roots conj keep positive d lxfer hpc R B' f * g := by
  have hg := eq_rightMulMat_of_leftLinear (frobRegAlg R) (frobRegAlg_mul_unit R) g hleft
  set n := fun x' x => sliceBlock g x' x *ᵥ (frobRegAlg R).unit with hn
  have hS : StrRule M xfer roots conj keep positive d lxfer hpc R B B' xs g n e := by
    have h := strRule_of_piecePass M xfer roots conj keep positive d lxfer hpc R n (by rw [← hg]; exact hP) xs e f he hch
    rwa [← hg] at h
  have hex : ∃ n, StrRule M xfer roots conj keep positive d lxfer hpc R B B' xs g n e := ⟨_, hS⟩
  have huniq := strRule_unique M xfer roots conj keep positive d lxfer hpc R xs _ _ _ he hch hex.choose_spec hS
  unfold tpString
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have e1 : (fun x' x => regAlgProd (frobRegAlg R) (hex.choose x' x) f) = fun x' x =>
      regAlgProd (frobRegAlg R) (n x' x) f := funext fun x' => funext fun x => huniq x' x
  rw [e1, rightMulMat_regAlgProd_central M xfer roots conj keep positive d lxfer hpc R n hf, ← hg]
  rfl

/-- **(T2c), the lifted maps** (Lemma 15.75; the proof, (iii)): along a string with the chain of the cuts reached from
`e` to the central `ẽ`, the transport of the lift `1 ⊗ f^♮` of a map `f` of `𝔉₀` is its cut `(L_ẽ ⊗ 1)(1 ⊗ f^♮)`. -/
theorem tpString_liftF0 {B B' : LiftObj M xfer roots conj keep positive d hpc}
    {f₀ : Matrix B'.X.Xo B.X.Xo ℂ} (hf₀ : F0Map B.X B'.X f₀) (fl : Matrix B'.L B.L ℂ)
    (hfl : IsLiftOf B.base B'.base f₀ fl) (xs : List (Cs.X pieceSort)) {e f : Fin k → ℂ}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e) (hf : RegAlgCentral (frobRegAlg R) f)
    (hch : CutChain M xfer roots conj keep positive d lxfer hpc R xs e f) :
    tpString M xfer roots conj keep positive d lxfer hpc R B B' xs e f ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ fl) =
      liftLeft M xfer roots conj keep positive d lxfer hpc R B' f * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ fl) :=
  tpString_of_piecePass M xfer roots conj keep positive d lxfer hpc R _
    (fun z => by rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul])
    (piecePass_liftF0 M xfer roots conj keep positive d lxfer hpc R hf₀ fl hfl) xs he hf hch

set_option maxHeartbeats 1600000 in
/-- **(T2c), the numbered summands** (Lemma 15.75; the proof, (vi) and *the numbered summands are kept*): along a
string with the chain of the cuts reached from `e` to the central `ẽ`, the transport of the numbered summand `𝔭_i` of
the lift of `𝔄` is its cut `(L_ẽ ⊗ 1) 𝔭_i`. -/
theorem tpString_zeroAlgSummand (i : Cs.X centreSortJ) (xs : List (Cs.X pieceSort)) {e f : Fin k → ℂ}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e) (hf : RegAlgCentral (frobRegAlg R) f)
    (hch : CutChain M xfer roots conj keep positive d lxfer hpc R xs e f) :
    tpString M xfer roots conj keep positive d lxfer hpc R (BA) (BA) xs e f
        (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i) =
      liftLeft M xfer roots conj keep positive d lxfer hpc R (BA) f *
        zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i :=
  tpString_of_piecePass M xfer roots conj keep positive d lxfer hpc R (B := BA) (B' := BA) _
    (fun z => zeroAlgSummand_liftLeft M xfer roots conj keep positive d lxfer hpc R i z)
    (piecePass_zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i) xs he hf hch

end Transport

end SymPlGH.Paper.Section15Steps
