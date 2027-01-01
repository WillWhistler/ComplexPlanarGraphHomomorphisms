module

public import SymPlGH.Paper.Section15PiecesChartSignedFibreAlgCut
public import SymPlGH.Paper.Section15PiecesChartSignedFibreAlgNorm

/-!
# The fibre algebra of the grade-zero algebra at a cut (Lemma 15.72, Step 8)

At a central self-adjoint idempotent `e` of `𝒩` whose two actions agree on the lifts, with signed coordinates `ω` of the
calculus of the lifts at `e` whose splittings are coherent, the product `μ = L_e (1 ⊗ m̲)` and the unit
`η = L_e (1 ⊗ u̲)` of the bundle `𝔄̲` of the grade-zero algebra are read as a finite `*`-superalgebra on the coordinates
`S_𝔄` of `[𝔄]` (`signedFibreAlg`): the product is the reading of `μ`, the unit the reading of `η`, the parity that of
`S_𝔄`, and `m mᴴ = 1`. The relations used are those of the bundled code (Lemma 15.67), with the standard norm of its
unit (`zeroAlgCode_unitNorm`); the coordinates of the empty word are one even point (`card_S_nil`,
`par_nil_eq_zero`).

* `liftWordCross_nil_nil`, `card_S_nil`, `nilPoint`, `par_nil_eq_zero`: the empty word in signed coordinates;
* `zeroWordFrobLaws`: the relations of `m̲`, `u̲` on the words;
* `signedFibreData`, `signedFibreAlg`, `fibreE`: **the fibre algebra at `e`** and the numbering of `S_𝔄`;
* `signedFibreAlg_m`, `signedFibreAlg_mul`, `signedFibreAlg_u`, `signedFibreAlg_γ`, `signedFibreAlg_special`.

Paper: Lemma 15.72 (Step 8, *the calculus of the lifts*: in the coordinates at `e` the bundle of `𝔄` with the
numbering adjoined, cut by `e`, is a finite `*`-superalgebra, read from the Frobenius identity, with the adjoint keeping
norms); Lemma 15.63; Lemma 15.67; Theorem 13.32.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Algebra.SuperStar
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

/-- The passage of the empty word through itself is the identity. -/
theorem liftWordCross_nil_nil {k : ℕ} :
    liftWordCross M xfer roots conj keep positive d hpc (k := k) [] [] = (1 : Matrix (LL k []) (LL k []) ℂ) := by
  have : Subsingleton (WL []) := inferInstanceAs (Subsingleton Unit)
  rw [liftWordCross_eq]
  ext ⟨a, x⟩ ⟨b, y⟩
  simp [wordCross, Matrix.kroneckerMap_apply, Matrix.one_apply, eq_iff_true_of_subsingleton]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Rt" => wordRight M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "COK" => cutOneKron M xfer roots conj keep positive d lxfer hpc R

variable {e : Fin k → ℂ}

/-! ### The empty word in signed coordinates -/

section Nil

variable (ω : CutSignedCoords (CL e))

/-- **The coordinates of the empty word are one point**: the trace of `1_∅ = L_e ⊗ 1` is the trace of the cut. -/
theorem card_S_nil : Fintype.card (ω.S []) = 1 := by
  have h := ω.trace _ (cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e [])
  rw [ω.id, Matrix.trace_one] at h
  have h1 : Matrix.trace ((CL e).idm []) = (CL e).cutTrace := by
    show Matrix.trace (Lf [] e) = Matrix.trace (leftMulR (frobRegAlg R) e)
    have hW : Fintype.card (WL []) = 1 := rfl
    rw [← cutOneKron_one M xfer roots conj keep positive d lxfer hpc R [], trace_cutOneKron, Matrix.trace_one, hW,
      Nat.cast_one, mul_one]
  rw [h1] at h
  have h2 : ((Fintype.card (ω.S []) : ℕ) : ℂ) = 1 := by
    have := mul_left_cancel₀ ω.cutTrace_ne (h.symm.trans (mul_one _).symm)
    exact this
  exact_mod_cast h2

/-- The point of the coordinates of the empty word. -/
def nilPoint : ω.S [] := (Fintype.equivFinOfCardEq (card_S_nil M xfer roots conj keep positive d lxfer hpc hper R
    ω)).symm 0

theorem eq_nilPoint (s : ω.S []) : s = nilPoint M xfer roots conj keep positive d lxfer hpc hper R ω := by
  have := Fintype.card_le_one_iff_subsingleton.mp (card_S_nil M xfer roots conj keep positive d lxfer hpc hper R ω).le
  exact Subsingleton.elim _ _

/-- **The point of the empty word is even**: the crossing of the empty word with itself is the identity, read as the
signed exchange. -/
theorem par_nil_eq_zero (he : regAlgProd (frobRegAlg R) e e = e) (i : ω.S []) : ω.par [] i = 0 := by
  have hc : (CL e).cross [] [] = (CL e).idm ([] ++ []) := by
    show Lf ([] ++ []) e * liftWordCross M xfer roots conj keep positive d hpc [] [] = Lf ([] ++ []) e
    rw [liftWordCross_nil_nil, Matrix.mul_one]
  have h := ω.cross [] []
  rw [hc, ω.id] at h
  set s := (ω.split [] []).symm (i, i)
  have e1 := congrFun (congrFun h s) s
  simp only [Matrix.one_apply_eq, Matrix.submatrix_apply, s, Equiv.apply_symm_apply, superSwap, Matrix.of_apply,
    and_self, ite_true] at e1
  have hz : ∀ p : ZMod 2, p = 0 ∨ p = 1 := by decide
  rcases hz (ω.par [] i) with h0 | h1
  · exact h0
  · rw [h1] at e1
    have hv : ((1 : ZMod 2) * 1).val = 1 := rfl
    rw [hv, pow_one] at e1
    norm_num at e1

end Nil

/-! ### The relations of the product and unit of `𝔄̲` on the words -/

theorem oneKron_comm_of_isWordLiftMap {U U' : List LO} {X : Matrix (WL U') (WL U) ℂ}
    (h : ∃ b : ℂ, b ≠ 0 ∧ IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (b • X))) (w : Fin k → ℂ) :
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X) * Rt U w = Rt U' w * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X) := by
  obtain ⟨b, hb, hX⟩ := h
  have e := hX.2.2.1 w
  rw [Matrix.kronecker_smul, Matrix.smul_mul, Matrix.mul_smul] at e
  exact smul_right_injective _ hb e

/-- **The relations of the product and unit of `𝔄̲` on the words** (Lemma 15.67, with the standard norm of the
unit), and their cuts as maps of the calculus at `e`. -/
theorem zeroWordFrobLaws (e : Fin k → ℂ) :
    WordFrobLaws M xfer roots conj keep positive d lxfer hpc hper R (BA)
      (zeroMulWord M xfer roots conj keep positive d hpc) (zeroUnitCol M xfer roots conj keep positive d hpc) e := by
  have laws : SpecialDaggerFrobeniusMatrix (zeroAlgCode M xfer roots conj keep positive d hpc).m
      (zeroAlgCode M xfer roots conj keep positive d hpc).η 1 := (zeroAlgCode M xfer roots conj keep positive d
          hpc).frob
  have em : zeroMulWord M xfer roots conj keep positive d hpc =
      codeMulWord M xfer roots conj keep positive d hpc (BA) (zeroAlgCode M xfer roots conj keep positive d hpc).m :=
          rfl
  have eη : zeroUnitCol M xfer roots conj keep positive d hpc =
      codeUnitWord M xfer roots conj keep positive d hpc (BA) (zeroAlgCode M xfer roots conj keep positive d hpc).η
          := rfl
  refine ⟨zeroMulWord_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e,
    zeroUnitCol_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e,
    oneKron_comm_of_isWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
      (zeroMulWord_isWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R),
    oneKron_comm_of_isWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
      (zeroUnitCol_isWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R),
    oneKron_comm_of_isWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb, h⟩ := zeroMulWord_isWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
    refine ⟨star b, star_ne_zero.mpr hb, ?_⟩
    have h' := isWordLiftMap_conjTranspose M xfer roots conj keep positive d lxfer hpc hper R h
    rwa [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_smul] at h'
  · rw [em, eη]; exact codeWord_unitL M xfer roots conj keep positive d hpc (BA) laws
  · rw [em, eη]; exact codeWord_unitR M xfer roots conj keep positive d hpc (BA) laws
  · rw [em]; exact codeWord_assoc M xfer roots conj keep positive d hpc (BA) laws
  · rw [em]; exact codeWord_special M xfer roots conj keep positive d hpc (BA) laws
  · rw [em]; exact codeWord_frob M xfer roots conj keep positive d hpc (BA) laws
  · rw [eη]; exact codeWord_norm M xfer roots conj keep positive d hpc (BA)
      (zeroAlgCode_unitNorm M xfer roots conj keep positive d hpc lxfer)

/-! ### The fibre algebra at the cut -/

section Fibre

variable (he : regAlgProd (frobRegAlg R) e e = e) (hs : regAlgStar (frobRegAlg R) e = e)
  (hc : RegAlgCentral (frobRegAlg R) e) (hC : ∀ W : List LO, Rt W e = Lf W e)
  (ω : CutSignedCoords (CL e))

/-- **The special dagger Frobenius algebra of `𝔄̲` at the cut, with its readings.** -/
def signedFibreData : SignedFrobData ω [BA] [] :=
  cutFrobData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC
    (zeroWordFrobLaws M xfer roots conj keep positive d lxfer hpc hper R e)
    (CutSignedCoords.splitCoherent_refl ω (BA))
    (nilPoint M xfer roots conj keep positive d lxfer hpc hper R ω)
    (eq_nilPoint M xfer roots conj keep positive d lxfer hpc hper R ω)
    (par_nil_eq_zero M xfer roots conj keep positive d lxfer hpc hper R ω he)

/-- **The fibre algebra of `𝔄` at the cut `e`** (Lemma 15.72, Step 8): the finite `*`-superalgebra on the signed
coordinates of `[𝔄]` with the product read from `μ = L_e (1 ⊗ m̲)` and the unit from `η = L_e (1 ⊗ u̲)`. -/
def signedFibreAlg : FinSuperStarAlgebra :=
  (signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).fibreAlgebra

/-- **The numbering of the signed coordinates of `[𝔄]`** by those of the fibre algebra. -/
def fibreE : ω.S [BA] ≃ Fin (signedFibreAlg M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).N :=
  (signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).fibreAlgebraE

/-- **The product of the fibre algebra is the reading of `μ`.** -/
theorem signedFibreAlg_m :
    (signedFibreAlg M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).m =
      (ω.ω _ _ (COK e (zeroMulWord M xfer roots conj keep positive d hpc))).submatrix
        (fibreE M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).symm
        (pairNumbering ω (fibreE M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω)).symm :=
  ((signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).fibreAlgebra_m).trans
    (one_smul _ _)

/-- **The product of the fibre algebra on vectors.** -/
theorem signedFibreAlg_mul (x y : Fin (signedFibreAlg M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC
    ω).N → ℂ) :
    (signedFibreAlg M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).mul x y =
      (ω.ω _ _ (COK e (zeroMulWord M xfer roots conj keep positive d hpc))).submatrix
        (fibreE M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).symm
        (pairNumbering ω (fibreE M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω)).symm *ᵥ
        SymPlGH.Algebra.SuperStar.vecTensor x y :=
  congrArg (fun A => A *ᵥ SymPlGH.Algebra.SuperStar.vecTensor x y) (signedFibreAlg_m M xfer roots conj keep positive
      d lxfer hpc hper R he hs hc hC
    ω)

/-- **The unit of the fibre algebra is the reading of `η`** at the point of the empty word. -/
theorem signedFibreAlg_u :
    (signedFibreAlg M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).u =
      fun i => ω.ω [] [BA] (COK e (zeroUnitCol M xfer roots conj keep positive d hpc))
        ((fibreE M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).symm i)
        (nilPoint M xfer roots conj keep positive d lxfer hpc hper R ω) := by
  have hc1 : (signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).c = 1 := rfl
  refine ((signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω
      ).fibreAlgebra_u).trans ?_
  rw [hc1, inv_one, one_smul]
  rfl

/-- **The parity of the fibre algebra is that of the signed coordinates of `[𝔄]`.** -/
theorem signedFibreAlg_γ :
    (signedFibreAlg M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).γ =
      (parityOpS (ω.par [BA])).submatrix (fibreE M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω
          ).symm
        (fibreE M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).symm :=
  (signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).fibreAlgebra_γ

/-- **The fibre algebra is special**: `m mᴴ = 1`. -/
theorem signedFibreAlg_special :
    (signedFibreAlg M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).m *
      (signedFibreAlg M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).mᴴ = 1 :=
  (signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).fibreAlgebra_special

end Fibre

end SymPlGH.Paper.Section15Steps
