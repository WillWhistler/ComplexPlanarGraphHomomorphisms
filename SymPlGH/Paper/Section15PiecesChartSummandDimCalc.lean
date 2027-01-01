module

public import SymPlGH.Paper.Section15PiecesT2_1572CalcProd
public import SymPlGH.Paper.Section15Lemma1570Printed
public import SymPlGH.Paper.Section15PiecesChartSummandDim

/-!
# The relations of Step 3 in the calculus of the lifts at a cut (Lemma 15.72, Step 8)

At the family of Lemma 15.67(a), let `μ̲` be a map of the bundles of words from `[B, B]` to `[B]` and `Ẑ̲` one from `[B]`
to itself, with `1_𝒩 ⊗ μ̲` and `1_𝒩 ⊗ Ẑ̲` maps of the lifts. Cut by a central self-adjoint idempotent `e` whose two
actions agree on the lifts, `μ = L_e (1 ⊗ μ̲)` and `Ẑ = L_e (1 ⊗ Ẑ̲)` are maps of the calculus of the lifts at `e`,
and the relations among the bundled maps hold in the calculus:

* `cutOneKron_special`: `μ̲ μ̲^* = s · 1` gives `μ μ^* = s · 1_e`;
* `cutOneKron_column`: `μ̲ (1 ⊗ Ẑ̲) μ̲^* = r · 1` gives `μ (1_e ⊗_𝒩 Ẑ) μ^* = r · 1_e`;
* `cutOneKron_mems`: the maps of the calculus that the reading of the column uses, from `μ`, `μ^*` and `Ẑ`;
* `besideOne_special`, `besideOne_column`: the two relations for a product beside the identity of the empty word
  (the form of the product `m̲` of `𝔄̲` on the words), from those of the product;
* `cutLift_blocks_k`: **in signed coordinates at `e`, every summand of a special algebra presented by `μ` and `Ẑ` has
  the dimension `d`**, when `μ̲ μ̲^* = s · 1` and `μ̲ (1 ⊗ Ẑ̲) μ̲^* = s d⁻¹ · 1`;
* `zeroMulWord_special`, `zeroMulWord_column`: the two relations for the product `m̲` of `𝔄̲` on the words, from
  those of the bundled code.

Paper: Lemma 15.72 (Step 8, *the calculus of the lifts*: the facts that Step 3 provides are relations among maps
of `𝔉₀`, and hold for the bundled maps with the numbering adjoined); Lemma 15.63 (Step 3); Lemma 15.75; rule (L2).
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
  SymPlGH.Algebra.SuperStar SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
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
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Rt" => wordRight M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LWP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

/-! ### A product beside the identity of the empty word -/

section Beside

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- A product `m : X → X ⊗ X` beside the identity of `Y`, read from `X ⊗ (X ⊗ Y)` to `X ⊗ Y`. -/
abbrev besideOne (m : Matrix X (X × X) ℂ) : Matrix (X × Y) (X × (X × Y)) ℂ :=
  (m ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix id (Equiv.prodAssoc X X Y).symm

/-- **The special relation beside the identity**: `m mᴴ = s · 1` gives the same relation beside `1_Y`. -/
theorem besideOne_special (m : Matrix X (X × X) ℂ) (s : ℂ) (h : m * mᴴ = s • 1) :
    besideOne (Y := Y) m * (besideOne (Y := Y) m)ᴴ = s • 1 := by
  unfold besideOne
  rw [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, h,
    conjTranspose_one, Matrix.mul_one, Matrix.smul_kronecker, Matrix.one_kronecker_one, Matrix.submatrix_id_id]

/-- **The column beside the identity**: `m (1 ⊗ Ẑ) mᴴ = r · 1` gives `m (1 ⊗ Ẑ ⊗ 1) mᴴ = r · 1` beside `1_Y`. -/
theorem besideOne_column (m : Matrix X (X × X) ℂ) (Zb : Matrix X X ℂ) (r : ℂ)
    (h : m * ((1 : Matrix X X ℂ) ⊗ₖ Zb) * mᴴ = r • 1) :
    besideOne (Y := Y) m * ((1 : Matrix X X ℂ) ⊗ₖ (Zb ⊗ₖ (1 : Matrix Y Y ℂ))) * (besideOne (Y := Y) m)ᴴ =
      r • 1 := by
  have e1 : ((1 : Matrix X X ℂ) ⊗ₖ (Zb ⊗ₖ (1 : Matrix Y Y ℂ))) =
      (((1 : Matrix X X ℂ) ⊗ₖ Zb) ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc X X Y).symm
        (Equiv.prodAssoc X X Y).symm := by
    ext ⟨a, b, u⟩ ⟨a', b', u'⟩
    simp [Matrix.kroneckerMap_apply, mul_assoc]
  rw [e1]
  unfold besideOne
  rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h, conjTranspose_one, Matrix.mul_one, Matrix.mul_one,
    Matrix.smul_kronecker, Matrix.one_kronecker_one, Matrix.submatrix_id_id]

end Beside

/-! ### Maps of bundles beside the identity of `𝒩`, cut by `e` -/

section Cut

variable {e : Fin k → ℂ}

/-- **The cut of a map of bundles beside the identity of `𝒩`**: `L_e (1 ⊗ X)`. -/
def cutOneKron (e : Fin k → ℂ) {U U' : List LO} (X : Matrix (WL U') (WL U) ℂ) : Matrix (LL k U') (LL k U) ℂ :=
  Lf U' e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X)

/-- **A map of bundles beside the identity of a bundle**: `1_B ⊗ X` from `[B] ++ W` to `[B] ++ W′`. -/
def pairOneKron (B : LO) {W W' : List LO} (X : Matrix (WL W') (WL W) ℂ) : Matrix (WL ([B] ++ W')) (WL ([B] ++ W)) ℂ :=
  (1 : Matrix B.L B.L ℂ) ⊗ₖ X

/-- The left action of `𝒩` commutes with a map of bundles beside the identity of `𝒩`. -/
theorem wordLeft_one_kron_comm (z : Fin k → ℂ) {U U' : List LO} (X : Matrix (WL U') (WL U) ℂ) :
    Lf U' z * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X) = ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X) * Lf U z := by
  unfold wordLeft
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one]

/-- Products of maps of bundles beside the identity of `𝒩`. -/
theorem wordOneKron_mul_wordOneKron {U U' U'' : List LO} (X : Matrix (WL U') (WL U) ℂ) (Y : Matrix (WL U'') (WL U') ℂ) :
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Y) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X) =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (Y * X) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- A scalar beside the identity of `𝒩`, cut by `e`. -/
theorem wordLeft_mul_one_kron_smul (z : Fin k → ℂ) (U : List LO) (r : ℂ) :
    Lf U z * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (r • (1 : Matrix (WL U) (WL U) ℂ))) = r • Lf U z := by
  rw [Matrix.kronecker_smul, Matrix.one_kronecker_one, Matrix.mul_smul, Matrix.mul_one]

/-- The adjoint of the left action of `𝒩` on the lifts of a word: `(L_z ⊗ 1)^* = L_{z^*} ⊗ 1`. -/
theorem wordLeft_conjTranspose' (U : List LO) (z : Fin k → ℂ) :
    (Lf U z)ᴴ = Lf U (regAlgStar (frobRegAlg R) z) := by
  unfold wordLeft
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, frobRegAlg_leftMulR_adj]

/-- The adjoint of a cut map of bundles, for a self-adjoint idempotent `e`. -/
theorem cutOneKron_conjTranspose (hs : regAlgStar (frobRegAlg R) e = e) {U U' : List LO}
    (X : Matrix (WL U') (WL U) ℂ) :
    (cutOneKron M xfer roots conj keep positive d lxfer hpc R e X)ᴴ =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Xᴴ) * Lf U' e := by
  unfold cutOneKron
  rw [Matrix.conjTranspose_mul, wordLeft_conjTranspose' M xfer roots conj keep positive d lxfer hpc R, hs, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

/-- **The special relation in the calculus at the cut** (Lemma 15.72, Step 8): `μ̲ μ̲^* = s · 1` gives
`μ μ^* = s · 1_e` for `μ = L_e (1 ⊗ μ̲)`. -/
theorem cutOneKron_special (he : regAlgProd (frobRegAlg R) e e = e) (hs : regAlgStar (frobRegAlg R) e = e)
    {U U' : List LO} (X : Matrix (WL U') (WL U) ℂ) (s : ℂ) (hX : X * Xᴴ = s • 1) :
    cutOneKron M xfer roots conj keep positive d lxfer hpc R e X *
        (cutOneKron M xfer roots conj keep positive d lxfer hpc R e X)ᴴ = s • Lf U' e := by
  rw [cutOneKron_conjTranspose M xfer roots conj keep positive d lxfer hpc R hs]
  unfold cutOneKron
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X), wordOneKron_mul_wordOneKron, hX,
    ← wordLeft_one_kron_comm, ← Matrix.mul_assoc, wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he,
    wordLeft_mul_one_kron_smul]

/-- **The product over `𝒩` of the identity at the cut with a cut map of bundles**:
`1_e ⊗_𝒩 L_e (1 ⊗ Ẑ̲) = L_e (1 ⊗ 1_B ⊗ Ẑ̲)`. -/
theorem liftWordProd_idm_cutOneKron (he : regAlgProd (frobRegAlg R) e e = e) (hc : RegAlgCentral (frobRegAlg R) e)
    (hC : ∀ W : List LO, Rt W e = Lf W e) (B : LO) {W W' : List LO} (X : Matrix (WL W') (WL W) ℂ) :
    LWP (Lf [B] e) (cutOneKron M xfer roots conj keep positive d lxfer hpc R e X) =
      cutOneKron M xfer roots conj keep positive d lxfer hpc R e (pairOneKron M xfer roots conj keep positive d hpc B X) := by
  have h := liftWordProd_cut M xfer roots conj keep positive d lxfer hpc R he hc hC
    (U := [B]) (U' := [B]) (V := W) (V' := W') (g := 1) (g' := (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X)
    (fun w => by rw [Matrix.one_mul, Matrix.mul_one])
  rw [Matrix.mul_one, liftWordProd_single_left_one_kron] at h
  exact h

/-- **The column in the calculus at the cut** (Lemma 15.72, Step 8): `μ̲ (1 ⊗ Ẑ̲) μ̲^* = r · 1` gives
`μ (1_e ⊗_𝒩 Ẑ) μ^* = r · 1_e` for `μ = L_e (1 ⊗ μ̲)` and `Ẑ = L_e (1 ⊗ Ẑ̲)`. -/
theorem cutOneKron_column (he : regAlgProd (frobRegAlg R) e e = e) (hs : regAlgStar (frobRegAlg R) e = e)
    (hc : RegAlgCentral (frobRegAlg R) e) (hC : ∀ W : List LO, Rt W e = Lf W e) (B : LO)
    (μw : Matrix (WL [B]) (WL ([B] ++ [B])) ℂ) (Zw : Matrix (WL [B]) (WL [B]) ℂ) (r : ℂ)
    (hX : μw * (pairOneKron M xfer roots conj keep positive d hpc B Zw) * μwᴴ = r • 1) :
    cutOneKron M xfer roots conj keep positive d lxfer hpc R e μw *
        LWP (Lf [B] e) (cutOneKron M xfer roots conj keep positive d lxfer hpc R e Zw) *
        (cutOneKron M xfer roots conj keep positive d lxfer hpc R e μw)ᴴ = r • Lf [B] e := by
  rw [liftWordProd_idm_cutOneKron M xfer roots conj keep positive d lxfer hpc R he hc hC B Zw,
    cutOneKron_conjTranspose M xfer roots conj keep positive d lxfer hpc R hs]
  unfold cutOneKron
  have c1 := (wordLeft_one_kron_comm M xfer roots conj keep positive d lxfer hpc R e μw).symm
  have c2 := (wordLeft_one_kron_comm M xfer roots conj keep positive d lxfer hpc R e
    (r • (1 : Matrix (WL [B]) (WL [B]) ℂ))).symm
  have hI := wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he [B]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ μw), c1, Matrix.mul_assoc (Lf [B] e),
    ← Matrix.mul_assoc (Lf [B] e) (Lf [B] e), hI, ← Matrix.mul_assoc (_ ⊗ₖ pairOneKron _ _ _ _ _ _ _ _ _ _),
    wordOneKron_mul_wordOneKron, ← Matrix.mul_assoc ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ μw), wordOneKron_mul_wordOneKron,
    ← Matrix.mul_assoc μw, hX, c2, ← Matrix.mul_assoc, hI, wordLeft_mul_one_kron_smul]

/-- **The maps of the calculus at the cut that the reading of the column uses**: `μ`, `μ^*`, `1_e`, `Ẑ`,
`1_e ⊗_𝒩 Ẑ` and `(1_e ⊗_𝒩 Ẑ) μ^*`, when `μ`, `μ^*` and `Ẑ` are. -/
theorem cutOneKron_mems (he : regAlgProd (frobRegAlg R) e e = e) (hs : regAlgStar (frobRegAlg R) e = e)
    (hc : RegAlgCentral (frobRegAlg R) e) (hC : ∀ W : List LO, Rt W e = Lf W e) (B : LO)
    (μw : Matrix (WL [B]) (WL ([B] ++ [B])) ℂ) (Zw : Matrix (WL [B]) (WL [B]) ℂ)
    (hμ : cutOneKron M xfer roots conj keep positive d lxfer hpc R e μw ∈ (CL e).maps ([B] ++ [B]) [B])
    (hμH : (cutOneKron M xfer roots conj keep positive d lxfer hpc R e μw)ᴴ ∈ (CL e).maps [B] ([B] ++ [B]))
    (hZ : cutOneKron M xfer roots conj keep positive d lxfer hpc R e Zw ∈ (CL e).maps [B] [B]) :
    cutOneKron M xfer roots conj keep positive d lxfer hpc R e μw ∈ (CL e).maps ([B] ++ [B]) [B] ∧
    (cutOneKron M xfer roots conj keep positive d lxfer hpc R e μw)ᴴ ∈ (CL e).maps [B] ([B] ++ [B]) ∧
    (CL e).idm [B] ∈ (CL e).maps [B] [B] ∧
    cutOneKron M xfer roots conj keep positive d lxfer hpc R e Zw ∈ (CL e).maps [B] [B] ∧
    LWP ((CL e).idm [B]) (cutOneKron M xfer roots conj keep positive d lxfer hpc R e Zw) ∈
      (CL e).maps ([B] ++ [B]) ([B] ++ [B]) ∧
    LWP ((CL e).idm [B]) (cutOneKron M xfer roots conj keep positive d lxfer hpc R e Zw) *
        (cutOneKron M xfer roots conj keep positive d lxfer hpc R e μw)ᴴ ∈ (CL e).maps [B] ([B] ++ [B]) := by
  have h3 := cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e [B]
  have h5 := cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R he hc hC h3 hZ
  exact ⟨hμ, hμH, h3, hZ, h5, cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R he hμH h5⟩

/-- **Every summand of a special algebra presented in signed coordinates at the cut has the dimension `d`**
(Lemma 15.72, Step 8: in the coordinates at `e` all summands have the dimension `d`): for signed coordinates `ω` of the
calculus of the lifts at `e`, an algebra `A` with `m mᴴ = 1` whose product is `c` times the reading of
`μ = L_e (1 ⊗ μ̲)` and whose separability operator is the reading of `Ẑ = L_e (1 ⊗ Ẑ̲)`, through a numbering `E`, has
all summands of the dimension `d`, when `μ`, `μ^*`, `Ẑ` are maps of the calculus, `μ̲ μ̲^* = s · 1` and
`μ̲ (1 ⊗ Ẑ̲) μ̲^* = r · 1` with `κ r = s d⁻¹`, the separability operator being `κ` times the reading of `Ẑ`. -/
theorem cutLift_blocks_k (he : regAlgProd (frobRegAlg R) e e = e) (hs : regAlgStar (frobRegAlg R) e = e)
    (hc : RegAlgCentral (frobRegAlg R) e) (hC : ∀ W : List LO, Rt W e = Lf W e) (B : LO)
    (μw : Matrix (WL [B]) (WL ([B] ++ [B])) ℂ) (Zw : Matrix (WL [B]) (WL [B]) ℂ)
    (hμ : cutOneKron M xfer roots conj keep positive d lxfer hpc R e μw ∈ (CL e).maps ([B] ++ [B]) [B])
    (hμH : (cutOneKron M xfer roots conj keep positive d lxfer hpc R e μw)ᴴ ∈ (CL e).maps [B] ([B] ++ [B]))
    (hZ : cutOneKron M xfer roots conj keep positive d lxfer hpc R e Zw ∈ (CL e).maps [B] [B])
    (s : ℂ) {g : ℕ} (hg0 : 0 < g)
    (hspec : μw * μwᴴ = s • 1) (r κ : ℂ)
    (hrel : μw * (pairOneKron M xfer roots conj keep positive d hpc B Zw) * μwᴴ = r • 1) (hr : κ * r = s * ((g : ℂ))⁻¹)
    (ω : CutSignedCoords (CL e)) {A : FinSuperStarAlgebra} (hsp : A.m * A.mᴴ = 1) (E : ω.S [B] ≃ Fin A.N) (c : ℂ)
    (hm : A.m = c • (ω.ω _ _ (cutOneKron M xfer roots conj keep positive d lxfer hpc R e μw)).submatrix E.symm
      (pairNumbering ω E).symm)
    (hsep : A.sep = κ • (ω.ω [B] [B] (cutOneKron M xfer roots conj keep positive d lxfer hpc R e Zw)).submatrix E.symm
      E.symm) :
    ∀ (Z : A.EvenBlocks) l, Z.k l = g := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    cutOneKron_mems M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC B μw Zw hμ hμH hZ
  refine presented_blocks_k ω (cutOneKron M xfer roots conj keep positive d lxfer hpc R e μw)
    (cutOneKron M xfer roots conj keep positive d lxfer hpc R e Zw) hsp E c κ r s hg0 hm hsep h1 h2 h3 h4 h5 h6
    (cutOneKron_special M xfer roots conj keep positive d lxfer hpc R he hs μw s hspec)
    (cutOneKron_column M xfer roots conj keep positive d lxfer hpc R he hs hc hC B μw Zw _ hrel) hr

end Cut

end SymPlGH.Paper.Section15Steps
