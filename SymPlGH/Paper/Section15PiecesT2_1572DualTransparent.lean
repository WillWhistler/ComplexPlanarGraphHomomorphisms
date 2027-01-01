module

public import SymPlGH.Paper.Section15Lemma1575AssemblyDefs
public import SymPlGH.Paper.Section15PiecesChartStringIdem

/-!
# Lemma 15.75 (T2d): strings with a transparent map

At the family of Lemma 15.67(a):

* `stringLiftPass_mul_conjTranspose`: **the passage of a lift along a string is a partial isometry onto
  `T ⊗_𝒩 X^♮`**: `R_{X,T} R_{X,T}^* = (projection of T) ⊗ 1`;
* `numRightString_conjTranspose`: the right action on a string respects adjoints;
* `t2d_of_t2a`: **(T2d)**: when `ẽ = e` and a map `ξ` from `𝒩` into the string commutes with the two actions, is passed
  unchanged by every lift and does not vanish on the cut `e` of `𝒞`, the transport along the string is the identity of
  the maps of the lifts at `e`.

Paper: Lemma 15.75 (T2d); the proof, *strings with a transparent map*.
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

set_option quotPrecheck false in
set_option hygiene false in
local notation "DWn" => fun (n : ℕ) => strType q (doubledWord n)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-! ### The passage along a string is a partial isometry -/

/-- **The passage of a lift along a string is a partial isometry onto `T ⊗_𝒩 X^♮`** (Lemma 15.73 (T0a), letter by
letter): `R_{X,T} R_{X,T}^* = G_T ⊗ 1`, `G_T` the projection of the string. -/
theorem stringLiftPass_mul_conjTranspose (B : LiftObj M xfer roots conj keep positive d hpc) :
    ∀ xs : List (Cs.X pieceSort),
      stringLiftPass M xfer roots conj keep positive d lxfer hpc R B xs *
          (stringLiftPass M xfer roots conj keep positive d lxfer hpc R B xs)ᴴ =
        pieceString M xfer roots conj keep positive d lxfer hpc R xs ⊗ₖ (1 : Matrix B.L B.L ℂ)
  | [] => by
    ext ⟨⟨i, ⟨⟩⟩, b⟩ ⟨⟨j, ⟨⟩⟩, b'⟩
    simp [stringLiftPass, pieceString, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_and,
      Matrix.kroneckerMap_apply, eq_comm]
    have hc : (Fintype.card (strType q (doubledWord 0)) : ℂ) = 1 := by
      change ((Fintype.card Unit : ℕ) : ℂ) = 1
      simp
    by_cases hb : b = b' <;> by_cases hi : i = j <;> simp [hb, hi, hc]
  | x :: xs => by
    have ih := stringLiftPass_mul_conjTranspose B xs
    set G := pieceProj M xfer roots conj keep positive d lxfer hpc R x with hG
    set K := (stringLiftPass M xfer roots conj keep positive d lxfer hpc R B xs).submatrix
      (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm with hK
    set Pe := (piecePass M xfer roots conj keep positive d lxfer hpc R B x ⊗ₖ
      (1 : Matrix ((DWn) xs.length) ((DWn) xs.length) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id with hPe
    have hGr : ∀ w, G * SymPlGH.Paper.numberedRightAct (frobRegAlg R)
        (frobRefPass R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) w =
        SymPlGH.Paper.numberedRightAct (frobRegAlg R)
          (frobRefPass R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) w * G := fun w =>
      pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x w
    have hKl := stringLiftPass_leftLinear_assoc M xfer roots conj keep positive d lxfer hpc R B xs
    have hU : piecePass M xfer roots conj keep positive d lxfer hpc R B x *
        (piecePass M xfer roots conj keep positive d lxfer hpc R B x)ᴴ = G ⊗ₖ (1 : Matrix B.L B.L ℂ) :=
      (piecePass_unitary M xfer roots conj keep positive d lxfer hpc R B x).2
    have hPP : Pe * Peᴴ = G ⊗ₖ (1 : Matrix (B.L × (DWn) xs.length) (B.L × (DWn) xs.length) ℂ) := by
      rw [hPe, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        submatrix_rows_mul_cols, kronOne_mul_kronOne, hU, kron_assoc_symm_submatrix, Matrix.one_kronecker_one]
    have hKK : K * Kᴴ = (pieceString M xfer roots conj keep positive d lxfer hpc R xs ⊗ₖ
        (1 : Matrix B.L B.L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
      rw [hK, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, ih]
    have hA : carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) K *
        Pe * (carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) K * Pe)ᴴ =
        (((G ⊗ₖ (1 : Matrix ((DWn) xs.length) ((DWn) xs.length) ℂ)) *
          afterDoubled M xfer roots conj keep positive d lxfer hpc R
            (pieceString M xfer roots conj keep positive d lxfer hpc R xs)) ⊗ₖ (1 : Matrix B.L B.L ℂ)).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
      rw [Matrix.conjTranspose_mul, carriedPast_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Pe, hPP,
        ← Matrix.mul_assoc,
        ← kron_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R _ _ G hGr K hKl, Matrix.mul_assoc,
        ← carriedPast_mul, hKK, carriedPast_kron_assoc, ← kronOne_mul_kronOne]
      rw [show (G ⊗ₖ (1 : Matrix ((DWn) xs.length × B.L) ((DWn) xs.length × B.L) ℂ)) =
          ((G ⊗ₖ (1 : Matrix ((DWn) xs.length) ((DWn) xs.length) ℂ)) ⊗ₖ (1 : Matrix B.L B.L ℂ)).submatrix
            (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm by
          rw [kron_assoc_symm_submatrix, Matrix.one_kronecker_one],
        Matrix.submatrix_mul_equiv]
      rfl
    rw [stringLiftPass.eq_2, Matrix.conjTranspose_submatrix]
    erw [Matrix.submatrix_mul_equiv]
    rw [hA]
    ext ⟨⟨i, a, b, t⟩, u⟩ ⟨⟨j, a', b', t'⟩, u'⟩
    rfl

/-! ### The right action on a string respects adjoints -/

/-- **The right action of `𝒩` on a string respects adjoints**: `ρ_T(z)^* = ρ_T(z^♯)`. -/
theorem numRightString_conjTranspose : ∀ (N : ℕ) (z : Fin k → ℂ),
    (numRightString M xfer roots conj keep positive d lxfer hpc R N z)ᴴ =
      numRightString M xfer roots conj keep positive d lxfer hpc R N (rightStar (frobRegAlg R) z)
  | 0, z => by
    have hF : ∀ a b c d, ∑ t, star ((frobRegAlg R).mul t (a, b)) * (frobRegAlg R).mul t (c, d) =
        ∑ q, (frobRegAlg R).mul a (c, q) * star ((frobRegAlg R).mul d (q, b)) :=
      frobMatrix_entry (Cs.compMul R.ι) R.frobenius.frobenius
    have hR := rightMulR_conjTranspose_star (frobRegAlg R) hF (frobRegAlg_mul_unit R) z
    simp only [numRightString]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hR]
    rfl
  | N + 1, z => by
    rw [numRightString_succ, numRightString_succ, Matrix.conjTranspose_submatrix, ← numRightString_conjTranspose N z]
    congr 1
    unfold afterDoubled
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_one, Matrix.conjTranspose_submatrix, Matrix.mul_assoc]

/-! ### Helpers on the empty string -/

theorem kron_unitOne_cancel {X Y : Type} (A A' : Matrix X Y ℂ)
    (h : A ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ) = A' ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)) : A = A' := by
  ext i j
  have := congrFun (congrFun h (i, ())) (j, ())
  simpa [Matrix.kroneckerMap_apply] using this

theorem trace_submatrix_equivSelf {X Y : Type} [Fintype X] [Fintype Y] (A : Matrix Y Y ℂ) (e : X ≃ Y) :
    (A.submatrix e e).trace = A.trace := by
  unfold Matrix.trace
  exact Fintype.sum_equiv e _ _ fun x => rfl

/-- The passage through the empty string carries `A ⊗ 1` across the bundle. -/
theorem stringLiftPass_nil_comm (B : LiftObj M xfer roots conj keep positive d hpc) (A : Matrix (Fin k) (Fin k) ℂ) :
    ((A ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)) ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
        stringLiftPass M xfer roots conj keep positive d lxfer hpc R B [] =
      stringLiftPass M xfer roots conj keep positive d lxfer hpc R B [] *
        ((A ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)) := by
  ext ⟨⟨i, ⟨⟩⟩, b⟩ ⟨⟨j, b'⟩, ⟨⟩⟩
  simp [stringLiftPass, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Matrix.kroneckerMap_apply, ite_and]

theorem stringLiftPass_nil_mul_conjTranspose (B : LiftObj M xfer roots conj keep positive d hpc) :
    stringLiftPass M xfer roots conj keep positive d lxfer hpc R B [] *
      (stringLiftPass M xfer roots conj keep positive d lxfer hpc R B [])ᴴ = 1 := by
  rw [stringLiftPass_mul_conjTranspose]
  simp only [pieceString]
  rw [Matrix.one_kronecker_one]

/-! ### The Gram of a transparent map lies in `𝒞` -/

/-- **The Gram `ξ^* ξ` of a transparent map is the multiplication by an element of `𝒞`** (Lemma 15.75, the proof,
*strings with a transparent map*): it commutes with the two actions of `𝒩`, so it is `L_w` for a central `w`; and its
two actions agree on every lift, `ξ` being passed unchanged, so `w ∈ 𝒞`. -/
theorem transparent_gram_mem {O : OuterOpening (shoreFamily M)} {xs : List (Cs.X pieceSort)} {e : Fin k → ℂ}
    {ξ : Matrix (Fin k × (DWn) xs.length) (Fin k × (DWn) 0) ℂ}
    (hT : TransparentAt M xfer roots conj keep positive d lxfer hpc R xs e ξ) :
    ∃ w, ξᴴ * ξ = leftMulR (frobRegAlg R) w ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ) ∧
      InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O w := by
  obtain ⟨hξl, hξr, hξp, -⟩ := hT
  set Z := ξᴴ * ξ with hZ
  set ι : Fin k → Fin k × (DWn) 0 := fun i => (i, ()) with hι
  set Z0 := Z.submatrix ι ι with hZ0
  have hZk : Z = Z0 ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ) := by
    ext ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
    simp [hZ0, hι, Matrix.kroneckerMap_apply]
  have hsub : ∀ X Y : Matrix (Fin k × (DWn) 0) (Fin k × (DWn) 0) ℂ,
      (X * Y).submatrix ι ι = X.submatrix ι ι * Y.submatrix ι ι := by
    intro X Y
    ext i j
    simp only [hι, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply]
    change ∑ x, ∑ y : Unit, _ = _
    simp
  have hsubk : ∀ A : Matrix (Fin k) (Fin k) ℂ, (A ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)).submatrix ι ι = A := by
    intro A; ext i j; simp [hι, Matrix.kroneckerMap_apply]
  have hξl' := leftLinear_conjTranspose M xfer roots conj keep positive d lxfer hpc R ξ hξl
  have hξr' : ∀ z, ξᴴ * numRightString M xfer roots conj keep positive d lxfer hpc R xs.length z =
      numRightString M xfer roots conj keep positive d lxfer hpc R 0 z * ξᴴ := by
    intro z
    have e1 : ∀ N, numRightString M xfer roots conj keep positive d lxfer hpc R N z =
        (numRightString M xfer roots conj keep positive d lxfer hpc R N (rightStar (frobRegAlg R) z))ᴴ := by
      intro N
      rw [← numRightString_conjTranspose, Matrix.conjTranspose_conjTranspose]
    rw [e1 xs.length, e1 0, ← Matrix.conjTranspose_mul, ← hξr, Matrix.conjTranspose_mul]
  have hL : ∀ z, Z0 * leftMulR (frobRegAlg R) z = leftMulR (frobRegAlg R) z * Z0 := by
    intro z
    have : Z * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)) =
        (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)) * Z := by
      rw [hZ, Matrix.mul_assoc, hξl, ← Matrix.mul_assoc, hξl', Matrix.mul_assoc]
    have h2 := congrArg (fun X => X.submatrix ι ι) this
    simp only [hsub, hsubk] at h2
    exact h2
  have hR : ∀ z, Z0 * rightMulR (frobRegAlg R) z = rightMulR (frobRegAlg R) z * Z0 := by
    intro z
    have : Z * numRightString M xfer roots conj keep positive d lxfer hpc R 0 z =
        numRightString M xfer roots conj keep positive d lxfer hpc R 0 z * Z := by
      rw [hZ, Matrix.mul_assoc, hξr, ← Matrix.mul_assoc, hξr', Matrix.mul_assoc]
    have h2 := congrArg (fun X => X.submatrix ι ι) this
    simp only [numRightString, hsub, hsubk] at h2
    exact h2
  set w := Z0 *ᵥ (frobRegAlg R).unit with hw
  have hwc : RegAlgCentral (frobRegAlg R) w := central_of_comm_both (frobRegAlg_mul_unit R) hR hL
  have hZ0w : Z0 = leftMulR (frobRegAlg R) w := eq_leftMulR_of_comm_rightMulR hR
  refine ⟨w, by rw [hZk, hZ0w], ?_⟩
  refine (inNumberedC_iff M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O w).2
    ⟨hwc, fun B => ?_⟩
  -- the two actions of `w` agree on the lift of `B`
  set Sx := stringLiftPass M xfer roots conj keep positive d lxfer hpc R B xs with hSx
  set S0 := stringLiftPass M xfer roots conj keep positive d lxfer hpc R B [] with hS0
  set Xi := carriedPast M xfer roots conj keep positive d lxfer hpc R
    (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B) ξ with hXi
  have hp : Sx * Xi = (ξ ⊗ₖ (1 : Matrix B.L B.L ℂ)) * S0 := hξp B
  have hPS := stringLiftPass_mul_conjTranspose M xfer roots conj keep positive d lxfer hpc R B xs
  set Pm := pieceString M xfer roots conj keep positive d lxfer hpc R xs ⊗ₖ (1 : Matrix B.L B.L ℂ) with hPm
  have hPi : Pm * Pm = Pm := by
    rw [hPm, kronOne_mul_kronOne, chart_pieceString_idem]
  have hPh : Pmᴴ = Pm := by rw [← hPS, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hPSx : Pm * Sx = Sx := by
    have hY : (Sx - Pm * Sx) * (Sx - Pm * Sx)ᴴ = 0 := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hPh, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        hPS, ← Matrix.mul_assoc, hPS, Matrix.mul_assoc Pm Sx, hPS, Matrix.mul_assoc Pm, ← Matrix.mul_assoc Sx, hPS,
        hPi, hPi]
      abel
    have := Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp (by rw [hY, Matrix.trace_zero])
    exact (sub_eq_zero.mp this).symm
  set Pi := Sxᴴ * Sx with hPidef
  have hPih : Piᴴ = Pi := by rw [hPidef, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hPii : Pi * Pi = Pi := by
    rw [hPidef, Matrix.mul_assoc, ← Matrix.mul_assoc Sx, hPS, hPSx]
  -- `Xi^* Π Xi = S0^* (Z ⊗ 1) S0`
  have hS0u : S0 * S0ᴴ = 1 := stringLiftPass_nil_mul_conjTranspose M xfer roots conj keep positive d lxfer hpc R B
  have hS0u' : S0ᴴ * S0 = 1 := stringLiftPass_nil_iso M xfer roots conj keep positive d lxfer hpc R B
  have hXPX : Xiᴴ * Pi * Xi = S0ᴴ * (Z ⊗ₖ (1 : Matrix B.L B.L ℂ)) * S0 := by
    rw [hPidef, ← Matrix.mul_assoc, Matrix.mul_assoc _ Sx, hp, ← Matrix.conjTranspose_mul, hp, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc _ (ξ ⊗ₖ _), Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      kronOne_mul_kronOne, ← hZ, Matrix.mul_assoc]
  have hXX : Xiᴴ * Xi = carriedPast M xfer roots conj keep positive d lxfer hpc R
      (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B) Z := by
    rw [hXi, carriedPast_conjTranspose, ← carriedPast_mul, hZ]
  -- the traces of the two agree, so `Π Xi = Xi`
  have hc := (R.carrierPass_unitary (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B)).2
  have htrX : (Xiᴴ * Xi).trace = (Fintype.card B.L : ℂ) * Z.trace := by
    rw [hXX]
    unfold carriedPast
    rw [Matrix.trace_mul_cycle, ← Matrix.mul_kronecker_mul, hc, Matrix.one_mul, Matrix.one_kronecker_one,
      Matrix.one_mul, trace_submatrix_equivSelf, Matrix.trace_kronecker, Matrix.trace_one]
  have htrP : (Xiᴴ * Pi * Xi).trace = (Fintype.card B.L : ℂ) * Z.trace := by
    rw [hXPX, Matrix.trace_mul_cycle, hS0u, Matrix.one_mul, Matrix.trace_kronecker, Matrix.trace_one, mul_comm]
  have hV : Xi - Pi * Xi = 0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    have e1 : (Xi - Pi * Xi)ᴴ * (Xi - Pi * Xi) = Xiᴴ * Xi - Xiᴴ * Pi * Xi := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hPih, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Pi Pi Xi, hPii]
      abel
    rw [e1, Matrix.trace_sub, htrX, htrP, sub_self]
  have hPX : Pi * Xi = Xi := (sub_eq_zero.mp hV).symm
  -- so `1_X ⊗_𝒩 Z = Z ⊗ 1_X`
  have hagree : carriedPast M xfer roots conj keep positive d lxfer hpc R
      (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B) Z =
      S0ᴴ * (Z ⊗ₖ (1 : Matrix B.L B.L ℂ)) * S0 := by
    rw [← hXX, ← hXPX, Matrix.mul_assoc, hPX]
  rw [hZk, hZ0w, show leftMulR (frobRegAlg R) w = rightMulR (frobRegAlg R) w from hwc, carriedPast_rightMulR_kron,
    ← show leftMulR (frobRegAlg R) w = rightMulR (frobRegAlg R) w from hwc,
    Matrix.mul_assoc, stringLiftPass_nil_comm M xfer roots conj keep positive d lxfer hpc R B, ← Matrix.mul_assoc, hS0u',
    Matrix.one_mul] at hagree
  have hag := kron_unitOne_cancel _ _ hagree
  -- `numberedRightAct w = L_w ⊗ 1` is the naturality of the passage for `L_w`
  unfold MatrixPassNatural
  rw [← hag, numberedRightAct_eq_carrierConj R, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.one_mul,
    ← show leftMulR (frobRegAlg R) w = rightMulR (frobRegAlg R) w from hwc]


/-! ### (T2d) -/

/-- The transport cut by a central `ẽ`: `∑ R_{n ẽ} ⊗ E = (∑ R_n ⊗ E)(L_ẽ ⊗ 1)`. -/
theorem rightMulMat_cut {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    (n : X' → X → (Fin k → ℂ)) {e : Fin k → ℂ} (he : RegAlgCentral (frobRegAlg R) e) :
    rightMulMat (frobRegAlg R) (fun x' x => regAlgProd (frobRegAlg R) (n x' x) e) =
      rightMulMat (frobRegAlg R) n * (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix X X ℂ)) := by
  unfold rightMulMat
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, rightMulR_regAlgProd _ (frobRegAlg_assoc R), ← he,
    leftMulR_rightMulR_comm (frobRegAlg R) (frobRegAlg_assoc R)]

/-- **(T2d)** (Lemma 15.75; the proof, *strings with a transparent map*): at a cut `e` of `𝒞` reached by the string
itself, `ẽ = e`, a transparent map `ξ` not vanishing on `e` makes the transport along the string the identity of the maps
of the lifts at `e`: with `ξ^* ξ = L_w`, `w ∈ 𝒞`, `w e = λ e` with `λ ≠ 0`, and `ξ ⊗ tp(g) = ξ ⊗ g` on `e X^♮`. -/
theorem t2d_of_t2a {O : OuterOpening (shoreFamily M)} (xs : List (Cs.X pieceSort)) {kk e f : Fin k → ℂ}
    (he : IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
      R O kk e)
    (h2a : T2a M xfer roots conj keep positive d lxfer hpc hper R xs e f) :
    T2d M xfer roots conj keep positive d lxfer hpc hper R xs e f := by
  rintro rfl ⟨ξ, hT⟩ B B' g hg
  obtain ⟨w, hZ, hwC⟩ := transparent_gram_mem M xfer roots conj keep positive d lxfer hpc R (O := O) hT
  obtain ⟨hξl, hξr, hξp, hξe⟩ := hT
  have hwc : RegAlgCentral (frobRegAlg R) w := hwC.1
  have hec : RegAlgCentral (frobRegAlg R) f := he.1.1
  -- `w` is a scalar on the cut
  have hu := (inNumberedC_algebra M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
    R O).1
  have hp := isRegCentralProj_unit (frobRegAlg_mul_unit R)
  obtain ⟨Sset, hS, -, -, hsc⟩ := numbered_cuts_under M xfer roots conj keep positive d lxfer
    (partCFamily M xfer roots conj keep positive d hpc) R O hu hp.2.2 hp.2.1
  have he1 : IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
      R O (frobRegAlg R).unit f :=
    ⟨he.1, he.2.1, he.2.2.1, regAlgProd_unit_right (frobRegAlg_mul_unit R) f, he.2.2.2.2⟩
  obtain ⟨c, hc⟩ := hsc f ((hS f).2 he1) w hwC
  have hwe : leftMulR (frobRegAlg R) w * leftMulR (frobRegAlg R) f = c • leftMulR (frobRegAlg R) f := by
    rw [← leftMulR_regAlgProd _ (frobRegAlg_assoc R), regAlgProd_comm_of_central hwc, hc, leftMulR_smul']
  have hc0 : c ≠ 0 := by
    intro hc0
    apply hξe
    have hz : (ξ * (leftMulR (frobRegAlg R) f ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)))ᴴ *
        (ξ * (leftMulR (frobRegAlg R) f ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ))) = 0 := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ξᴴ, hZ, kronOne_mul_kronOne, hwe, hc0,
        zero_smul, Matrix.zero_kronecker, Matrix.mul_zero]
    exact Matrix.conjTranspose_mul_self_eq_zero.mp hz
  -- the transport rule applied to `1_X ⊗ ξ`
  obtain ⟨⟨n, hn, -, htp⟩, -⟩ := h2a B B' g hg
  rw [htp, rightMulMat_cut M xfer roots conj keep positive d lxfer hpc R n hec]
  unfold StrRule at hn
  set Xi := fun (Bx : LiftObj M xfer roots conj keep positive d hpc) => carriedPast M xfer roots conj keep positive d lxfer hpc R
    (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) Bx) ξ with hXi
  have hgX : (g ⊗ₖ (1 : Matrix ((DWn) xs.length) ((DWn) xs.length) ℂ)) * Xi B =
      Xi B' * (g ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)) :=
    kron_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R _ _ g (fun w => hg.2.2.1 w) ξ hξl
  have hLX : ((leftMulR (frobRegAlg R) f ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix ((DWn) xs.length) ((DWn) xs.length) ℂ)) *
      Xi B = Xi B * ((leftMulR (frobRegAlg R) f ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)) :=
    kron_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R _ _ _
      (fun w => leftMul_comm_numberedRightAct M xfer roots conj keep positive d lxfer hpc R _ f w) ξ hξl
  have hbes : besideStr M xfer roots conj keep positive d lxfer hpc R xs.length n * (ξ ⊗ₖ (1 : Matrix B.L B.L ℂ)) =
      (ξ ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * besideStr M xfer roots conj keep positive d lxfer hpc R 0 n := by
    unfold besideStr
    rw [Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, ← hξr]
  have hnil := strRule_nil M xfer roots conj keep positive d lxfer hpc R B B' n f
  unfold StrRule at hnil
  set S' := stringLiftPass M xfer roots conj keep positive d lxfer hpc R B' xs with hS'
  set S := stringLiftPass M xfer roots conj keep positive d lxfer hpc R B xs with hSd
  set S0' := stringLiftPass M xfer roots conj keep positive d lxfer hpc R B' [] with hS0'
  set S0 := stringLiftPass M xfer roots conj keep positive d lxfer hpc R B [] with hS0d
  set LeN := (leftMulR (frobRegAlg R) f ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ
    (1 : Matrix ((DWn) xs.length) ((DWn) xs.length) ℂ) with hLeN
  set Le0 := (leftMulR (frobRegAlg R) f ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ) with hLe0
  have hLHS : S' * (g ⊗ₖ (1 : Matrix ((DWn) xs.length) ((DWn) xs.length) ℂ)) * LeN * Xi B =
      (ξ ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * S0' * ((g ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)) * Le0) := by
    calc S' * (g ⊗ₖ (1 : Matrix ((DWn) xs.length) ((DWn) xs.length) ℂ)) * LeN * Xi B
        = S' * (g ⊗ₖ (1 : Matrix ((DWn) xs.length) ((DWn) xs.length) ℂ)) * (LeN * Xi B) := by
          simp only [Matrix.mul_assoc]
      _ = S' * ((g ⊗ₖ (1 : Matrix ((DWn) xs.length) ((DWn) xs.length) ℂ)) * Xi B) * Le0 := by
          rw [hLX]; simp only [Matrix.mul_assoc]
      _ = (S' * Xi B') * ((g ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)) * Le0) := by
          rw [hgX]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hξp B']
  have hRHS : besideStr M xfer roots conj keep positive d lxfer hpc R xs.length n * S * LeN * Xi B =
      (ξ ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) *
        (besideStr M xfer roots conj keep positive d lxfer hpc R 0 n * S0 * Le0) := by
    calc besideStr M xfer roots conj keep positive d lxfer hpc R xs.length n * S * LeN * Xi B
        = besideStr M xfer roots conj keep positive d lxfer hpc R xs.length n * S * (LeN * Xi B) := by
          simp only [Matrix.mul_assoc]
      _ = besideStr M xfer roots conj keep positive d lxfer hpc R xs.length n * (S * Xi B) * Le0 := by
          rw [hLX]; simp only [Matrix.mul_assoc]
      _ = besideStr M xfer roots conj keep positive d lxfer hpc R xs.length n * (ξ ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
            S0 * Le0 := by
          rw [hξp B]; simp only [Matrix.mul_assoc, hS0d]
      _ = _ := by rw [hbes]; simp only [Matrix.mul_assoc]
  have hE : (ξ ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * S0' * ((g ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)) * Le0) =
      (ξ ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * S0' * ((rightMulMat (frobRegAlg R) n ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)) * Le0) := by
    simp only [List.length_nil] at hnil
    rw [← hLHS, hn, hRHS, ← hnil]
    simp only [Matrix.mul_assoc]
  -- cancel `ξ`: apply `ξ^* ⊗ 1`, `ξ^* ξ = L_w`, and the unitary passage through the empty string
  have hcan : ∀ X Y : Matrix ((Fin k × B'.L) × (DWn) 0) ((Fin k × B.L) × (DWn) 0) ℂ,
      (ξ ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * S0' * X = (ξ ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * S0' * Y →
      ((leftMulR (frobRegAlg R) w ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)) * X =
        ((leftMulR (frobRegAlg R) w ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)) * Y := by
    intro X Y hXY
    have h1 := congrArg (fun Z => S0'ᴴ * ((ξᴴ ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * Z)) hXY
    simp only at h1
    have h2 : ∀ Z : Matrix ((Fin k × B'.L) × (DWn) 0) ((Fin k × B.L) × (DWn) 0) ℂ,
        S0'ᴴ * ((ξᴴ ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * ((ξ ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * S0' * Z)) =
          ((leftMulR (frobRegAlg R) w ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)) * Z := by
      intro Z
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc S0'ᴴ (ξᴴ ⊗ₖ _) (ξ ⊗ₖ _), kronOne_mul_kronOne, hZ, Matrix.mul_assoc S0'ᴴ,
        stringLiftPass_nil_comm M xfer roots conj keep positive d lxfer hpc R B', ← Matrix.mul_assoc, hS0',
        stringLiftPass_nil_iso, Matrix.one_mul]
    rw [h2, h2] at h1
    exact h1
  have hE2 := hcan _ _ hE
  simp only [← Matrix.mul_assoc, kronOne_mul_kronOne, hLe0] at hE2
  have hE3 := kron_unitOne_cancel _ _ hE2
  -- `L_w` acts as `λ` after the cut
  have hgl : ∀ z, g * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B.L B.L ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * g := hg.2.1
  have hnl := rightMulMat_leftLinear M xfer roots conj keep positive d lxfer hpc R n
  have hwf : (leftMulR (frobRegAlg R) w ⊗ₖ (1 : Matrix B.L B.L ℂ)) * (leftMulR (frobRegAlg R) f ⊗ₖ (1 : Matrix B.L B.L ℂ)) =
      c • (leftMulR (frobRegAlg R) f ⊗ₖ (1 : Matrix B.L B.L ℂ)) := by
    rw [kronOne_mul_kronOne, hwe, Matrix.smul_kronecker]
  rw [← hgl, ← hnl, Matrix.mul_assoc, Matrix.mul_assoc, hwf, Matrix.mul_smul, Matrix.mul_smul] at hE3
  change _ = (leftMulR (frobRegAlg R) f ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * g
  rw [← hgl f]
  exact (smul_right_injective _ hc0 hE3).symm


end SymPlGH.Paper.Section15Steps
