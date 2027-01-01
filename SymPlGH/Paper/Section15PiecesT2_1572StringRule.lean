module

public import SymPlGH.Paper.Section15PiecesT2_1572StringPass

/-!
# Lemma 15.75 (T2a): the transport along a string of pieces, letter by letter

* `carriedPast_kron_assoc`: an operator `f ⊗ E` carried past a carrier is `(1_Y ⊗_𝒩 f) ⊗ E`.
* `carriedPast_leftLinear`: **carrying past a carrier keeps the maps of left modules**.

Paper: Lemma 15.75 (T2a); the proof, *properties*.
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

/-- **An operator of left-multiplication type is a sum `∑ E_{y'y} ⊗ L_{w_{y'y}}`.** -/
theorem leftType_eq_sum {Λ Y : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y] (A : RegAlgebra Λ ℂ)
    (K : Matrix (Y × Λ) (Y × Λ) ℂ) (w : Y → Y → Λ → ℂ)
    (hw : ∀ y' v y s, K (y', v) (y, s) = ∑ t, w y' y t * A.mul v (t, s)) :
    K = ∑ y', ∑ y, Matrix.single y' y (1 : ℂ) ⊗ₖ leftMulR A (w y' y) := by
  ext ⟨y', v⟩ ⟨y, s⟩
  rw [hw]
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, leftMulR, Matrix.of_apply, ite_mul,
    one_mul, zero_mul, ite_and]
  rw [Finset.sum_eq_single y' (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- `g ⊗ 1` on the string of `N + 1` doubled wires, read on the split coordinates. -/
theorem kron_one_string_split {q k : ℕ} {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] (N : ℕ)
    (g : Matrix (Fin k × X') (Fin k × X) ℂ) :
    g ⊗ₖ (1 : Matrix (strType q (doubledWord (N + 1))) (strType q (doubledWord (N + 1))) ℂ) =
      ((g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ⊗ₖ
        (1 : Matrix (strType q (doubledWord N)) (strType q (doubledWord N)) ℂ)).submatrix
        (liftStringSrcSplit (k := k) X' N) (liftStringSrcSplit (k := k) X N) := by
  ext ⟨p, a, b, t⟩ ⟨p', a', b', t'⟩
  change g p p' * (1 : Matrix (strType q (doubledWord (N + 1))) (strType q (doubledWord (N + 1))) ℂ) (a, b, t) (a', b', t') =
    g p p' * (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) (a, b, ()) (a', b', ()) *
      (1 : Matrix (strType q (doubledWord N)) (strType q (doubledWord N)) ℂ) t t'
  rw [mul_assoc]
  congr 1
  have e1 : (1 : Matrix (strType q (doubledWord (N + 1))) (strType q (doubledWord (N + 1))) ℂ) =
      (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ
        (1 : Matrix (strType q (doubledWord N)) (strType q (doubledWord N)) ℂ)) := by
    rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  have e2 : (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) =
      (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
    rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  rw [e1, e2]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
  exact (mul_assoc _ _ _).symm


/-- `W ⊗ 1` on `𝒩 ⊗ (Vᵛ V)^{N+1}`, read on `(𝒩 ⊗ Vᵛ V) ⊗ (Vᵛ V)^N`. -/
theorem kron_one_dwSplit {q k : ℕ} (N : ℕ) (W : Matrix (Fin k) (Fin k) ℂ) :
    W ⊗ₖ (1 : Matrix (strType q (doubledWord (N + 1))) (strType q (doubledWord (N + 1))) ℂ) =
      ((W ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ⊗ₖ
        (1 : Matrix (strType q (doubledWord N)) (strType q (doubledWord N)) ℂ)).submatrix (doubledSplit N) (doubledSplit N) := by
  ext ⟨p, a, b, t⟩ ⟨p', a', b', t'⟩
  change W p p' * (1 : Matrix (strType q (doubledWord (N + 1))) (strType q (doubledWord (N + 1))) ℂ) (a, b, t) (a', b', t') =
    W p p' * (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) (a, b, ()) (a', b', ()) *
      (1 : Matrix (strType q (doubledWord N)) (strType q (doubledWord N)) ℂ) t t'
  rw [mul_assoc]
  congr 1
  have e1 : (1 : Matrix (strType q (doubledWord (N + 1))) (strType q (doubledWord (N + 1))) ℂ) =
      (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ
        (1 : Matrix (strType q (doubledWord N)) (strType q (doubledWord N)) ℂ)) := by
    rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  have e2 : (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) =
      (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
    rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  rw [e1, e2]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
  exact (mul_assoc _ _ _).symm

/-- A reindexing of the rows commutes with a product on the right. -/
theorem submatrixRows_mul {I J J' K : Type} [Fintype K] (A : Matrix J' K ℂ) (Bm : Matrix K J ℂ) (r : I → J') :
    A.submatrix r id * Bm = (A * Bm).submatrix r id := by
  ext i j; simp [Matrix.mul_apply]

/-- The Kronecker product reassociated back: `((X ⊗ Y) ⊗ Z)` read on `A × (B × C)` is `X ⊗ (Y ⊗ Z)`. -/
theorem kron_assoc_symm_submatrix {A B C' A' B' C'' : Type} (X : Matrix A A' ℂ) (Y : Matrix B B' ℂ)
    (Z : Matrix C' C'' ℂ) :
    ((X ⊗ₖ Y) ⊗ₖ Z).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm = X ⊗ₖ (Y ⊗ₖ Z) := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp [Matrix.kroneckerMap_apply, mul_assoc]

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

section Carry

variable {Y A A' W W' : Type} [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']

/-- **An operator `f ⊗ E` carried past a carrier** is `(1_Y ⊗_𝒩 f) ⊗ E`. -/
theorem carriedPast_kron_assoc (V : (Fp).Carrier Y) (f : Matrix (Fin k × A') (Fin k × A) ℂ) (E : Matrix W' W ℂ) :
    carriedPast M xfer roots conj keep positive d lxfer hpc R V
        ((f ⊗ₖ E).submatrix (Equiv.prodAssoc (Fin k) A' W').symm (Equiv.prodAssoc (Fin k) A W).symm) =
      (carriedPast M xfer roots conj keep positive d lxfer hpc R V f ⊗ₖ E).submatrix
        (Equiv.prodAssoc (Fin k × Y) A' W').symm (Equiv.prodAssoc (Fin k × Y) A W).symm := by
  have h1 : ((R.carrierPass V)ᴴ ⊗ₖ (1 : Matrix (A' × W') (A' × W') ℂ)) =
      (((R.carrierPass V)ᴴ ⊗ₖ (1 : Matrix A' A' ℂ)) ⊗ₖ (1 : Matrix W' W' ℂ)).submatrix
        (Equiv.prodAssoc (Fin k × Y) A' W').symm (Equiv.prodAssoc (Y × Fin k) A' W').symm := by
    ext ⟨p, a, w⟩ ⟨p', a₂, w₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Matrix.one_apply, Equiv.prodAssoc_symm_apply,
      Prod.mk.injEq, ite_and]
    split_ifs <;> simp
  have h3 : (R.carrierPass V ⊗ₖ (1 : Matrix (A × W) (A × W) ℂ)) =
      ((R.carrierPass V ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix W W ℂ)).submatrix
        (Equiv.prodAssoc (Y × Fin k) A W).symm (Equiv.prodAssoc (Fin k × Y) A W).symm := by
    ext ⟨p, a, w⟩ ⟨p', a₂, w₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Matrix.one_apply, Equiv.prodAssoc_symm_apply,
      Prod.mk.injEq, ite_and]
    split_ifs <;> simp
  have h2 : ((1 : Matrix Y Y ℂ) ⊗ₖ ((f ⊗ₖ E).submatrix (Equiv.prodAssoc (Fin k) A' W').symm
        (Equiv.prodAssoc (Fin k) A W).symm)).submatrix (Equiv.prodAssoc Y (Fin k) (A' × W'))
        (Equiv.prodAssoc Y (Fin k) (A × W)) =
      ((((1 : Matrix Y Y ℂ) ⊗ₖ f).submatrix (Equiv.prodAssoc Y (Fin k) A') (Equiv.prodAssoc Y (Fin k) A)) ⊗ₖ E).submatrix
        (Equiv.prodAssoc (Y × Fin k) A' W').symm (Equiv.prodAssoc (Y × Fin k) A W).symm := by
    ext ⟨⟨y, i⟩, a, w⟩ ⟨⟨y₂, i₂⟩, a₂, w₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply]
    ring
  unfold carriedPast
  rw [h1, h2, h3, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- **Carrying past a carrier keeps the maps of left modules**: for `X` commuting with the left multiplications,
`1_Y ⊗_𝒩 X` commutes with the left multiplications `(L_z ⊗ 1) ⊗ 1` of `𝒩 ⊗ Y ⊗ …` (the passage of `𝒩` through `Y`
carries `L_z ⊗ 1` to an operator of left-multiplication type). -/
theorem carriedPast_leftLinear (V : (Fp).Carrier Y) (X : Matrix (Fin k × A') (Fin k × A) ℂ)
    (hX : ∀ z, X * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix A A ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix A' A' ℂ)) * X) (z : Fin k → ℂ) :
    carriedPast M xfer roots conj keep positive d lxfer hpc R V X *
        ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix A A ℂ)) =
      ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix A' A' ℂ)) *
        carriedPast M xfer roots conj keep positive d lxfer hpc R V X := by
  obtain ⟨K, ⟨w, hw⟩, hc⟩ := passLeft_of_passMul (frobRegAlg R) (frobRefPass R V) (frobRefPass_productLaw R V) z
  change R.carrierPass V * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix Y Y ℂ)) = K * R.carrierPass V at hc
  have hU := R.carrierPass_unitary V
  have hK := leftType_eq_sum (frobRegAlg R) K w hw
  have hcK : (R.carrierPass V)ᴴ * K = (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix Y Y ℂ)) * (R.carrierPass V)ᴴ := by
    calc (R.carrierPass V)ᴴ * K = (R.carrierPass V)ᴴ * K * (R.carrierPass V * (R.carrierPass V)ᴴ) := by
          rw [hU.2, Matrix.mul_one]
      _ = (R.carrierPass V)ᴴ * (R.carrierPass V) * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix Y Y ℂ)) *
            (R.carrierPass V)ᴴ := by rw [Matrix.mul_assoc _ K, ← Matrix.mul_assoc K, ← hc]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU.1, Matrix.one_mul]
  have hmid : ((1 : Matrix Y Y ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc Y (Fin k) A') (Equiv.prodAssoc Y (Fin k) A) *
        (K ⊗ₖ (1 : Matrix A A ℂ)) =
      (K ⊗ₖ (1 : Matrix A' A' ℂ)) *
        ((1 : Matrix Y Y ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc Y (Fin k) A') (Equiv.prodAssoc Y (Fin k) A) := by
    rw [hK, sum_kronecker', sum_kronecker', Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [sum_kronecker', sum_kronecker', Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← kron_assoc_submatrix, ← kron_assoc_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hX, Matrix.one_mul, Matrix.mul_one]
  unfold carriedPast
  have e1 : (R.carrierPass V ⊗ₖ (1 : Matrix A A ℂ)) *
      ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix A A ℂ)) =
      (K ⊗ₖ (1 : Matrix A A ℂ)) * (R.carrierPass V ⊗ₖ (1 : Matrix A A ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, hc, Matrix.mul_kronecker_mul]
  have e2 : ((R.carrierPass V)ᴴ ⊗ₖ (1 : Matrix A' A' ℂ)) * (K ⊗ₖ (1 : Matrix A' A' ℂ)) =
      ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix A' A' ℂ)) *
        ((R.carrierPass V)ᴴ ⊗ₖ (1 : Matrix A' A' ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, hcK, Matrix.mul_kronecker_mul]
  rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (K ⊗ₖ (1 : Matrix A A ℂ)), hmid,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, e2]
  simp only [Matrix.mul_assoc]

end Carry

/-! ### The transport along a string, letter by letter -/

section StringRule

/-- **The operator `1_T ⊗_𝒩 n` beside a string of `N` doubled wires**: `∑ ρ_T(n_{x'x}) ⊗ E_{x'x}`, `ρ_T` the right action
of `𝒩` on the string (`numRightString`). -/
def besideStr {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] (N : ℕ)
    (n : X' → X → (Fin k → ℂ)) :
    Matrix ((Fin k × strType q (doubledWord N)) × X') ((Fin k × strType q (doubledWord N)) × X) ℂ :=
  ∑ x', ∑ x, numRightString M xfer roots conj keep positive d lxfer hpc R N (n x' x) ⊗ₖ Matrix.single x' x (1 : ℂ)

/-- **The transport rule along a string** (Lemma 15.75 (T2a)): `R_{X′,T} (g ⊗ 1) = (1_T ⊗ n) R_{X,T}` on `e X^♮ ⊗_𝒩 T`. -/
def StrRule (B B' : LiftObj M xfer roots conj keep positive d hpc) (xs : List (Cs.X pieceSort))
    (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ) (n : B'.L → B.L → (Fin k → ℂ)) (e : Fin k → ℂ) : Prop :=
  stringLiftPass M xfer roots conj keep positive d lxfer hpc R B' xs *
      (g ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) *
      ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ
        (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) =
    besideStr M xfer roots conj keep positive d lxfer hpc R xs.length n *
      stringLiftPass M xfer roots conj keep positive d lxfer hpc R B xs *
      ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ
        (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ))

/-- The right multiplications of `𝒩 ⊗ X̲` commute with the left multiplications. -/
theorem rightMulMat_leftLinear {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    (n : X' → X → (Fin k → ℂ)) (z : Fin k → ℂ) :
    rightMulMat (frobRegAlg R) n * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X X ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X' X' ℂ)) * rightMulMat (frobRegAlg R) n := by
  unfold rightMulMat
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    StepsBimoduleMaps.leftMulR_mul_rightMulR _ (frobRegAlg_assoc R)]

/-- **`1_T ⊗_𝒩 n` on the string of `N + 1` doubled wires** is `1_{Vᵛ V} ⊗_𝒩 (1_{T′} ⊗_𝒩 n)`, read on the split
coordinates. -/
theorem besideStr_succ {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] (N : ℕ)
    (n : X' → X → (Fin k → ℂ)) :
    besideStr M xfer roots conj keep positive d lxfer hpc R (N + 1) n =
      (carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
        ((besideStr M xfer roots conj keep positive d lxfer hpc R N n).submatrix (Equiv.prodAssoc _ _ _).symm
          (Equiv.prodAssoc _ _ _).symm)).submatrix
        (liftStringTgtSplit (k := k) X' N) (liftStringTgtSplit (k := k) X N) := by
  unfold besideStr
  have hs : ∀ {I J I' J' : Type} [Fintype I] [Fintype J] (f : I' → I) (g' : J' → J) {ι : Type} (s : Finset ι)
      (A : ι → Matrix I J ℂ), (∑ i ∈ s, A i).submatrix f g' = ∑ i ∈ s, (A i).submatrix f g' := by
    intro I J I' J' _ _ f g' ι s A; ext; simp [Matrix.sum_apply]
  rw [hs, carriedPast_sum, hs]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [hs, carriedPast_sum, hs]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [carriedPast_kron_assoc, numRightString_succ]
  ext ⟨⟨i, t⟩, y⟩ ⟨⟨j, t'⟩, y'⟩
  rfl

/-- **The right action on a string commutes with the left action.** -/
theorem numRightString_leftLinear : ∀ (N : ℕ) (w z : Fin k → ℂ),
    numRightString M xfer roots conj keep positive d lxfer hpc R N w *
        (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord N)) (strType q (doubledWord N)) ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord N)) (strType q (doubledWord N)) ℂ)) *
        numRightString M xfer roots conj keep positive d lxfer hpc R N w
  | 0, w, z => by
    simp only [numRightString]
    rw [kronOne_mul_kronOne, kronOne_mul_kronOne, StepsBimoduleMaps.leftMulR_mul_rightMulR _ (frobRegAlg_assoc R)]
  | N + 1, w, z => by
    rw [numRightString_succ, kron_one_dwSplit, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    congr 1
    exact carriedPast_leftLinear M xfer roots conj keep positive d lxfer hpc R _ _
      (fun z' => numRightString_leftLinear N w z') z

/-- **`1_T ⊗_𝒩 n` commutes with the left action**, read on the reassociated coordinates. -/
theorem besideStr_leftLinear {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] (N : ℕ)
    (n : X' → X → (Fin k → ℂ)) (z : Fin k → ℂ) :
    (besideStr M xfer roots conj keep positive d lxfer hpc R N n).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm *
        (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord N) × X) (strType q (doubledWord N) × X) ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord N) × X') (strType q (doubledWord N) × X') ℂ)) *
        (besideStr M xfer roots conj keep positive d lxfer hpc R N n).submatrix (Equiv.prodAssoc _ _ _).symm
          (Equiv.prodAssoc _ _ _).symm := by
  rw [← Matrix.one_kronecker_one, ← Matrix.one_kronecker_one (m := strType q (doubledWord N)) (n := X'),
    ← kron_assoc_symm_submatrix, ← kron_assoc_symm_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  congr 1
  unfold besideStr
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    numRightString_leftLinear]

/-- `(W ⊗ 1_{T_{N+1}}) ⊗ 1_X` read on `(𝒩 ⊗ Vᵛ V) ⊗ (T_N ⊗ X)`. -/
theorem kron_one_tgtSplit {X : Type} [Fintype X] [DecidableEq X] (N : ℕ) (W : Matrix (Fin k) (Fin k) ℂ) :
    (W ⊗ₖ (1 : Matrix (strType q (doubledWord (N + 1))) (strType q (doubledWord (N + 1))) ℂ)) ⊗ₖ (1 : Matrix X X ℂ) =
      ((W ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ⊗ₖ
        (1 : Matrix (strType q (doubledWord N) × X) (strType q (doubledWord N) × X) ℂ)).submatrix
        (liftStringTgtSplit (k := k) X N) (liftStringTgtSplit (k := k) X N) := by
  rw [kron_one_dwSplit, ← Matrix.one_kronecker_one (m := strType q (doubledWord N)) (n := X)]
  ext ⟨⟨p, t⟩, y⟩ ⟨⟨p', t'⟩, y'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, liftStringTgtSplit, doubledSplit, Equiv.trans_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id_eq, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply]
  ring

/-- **The passage of a lift through a string commutes with the left action** (Lemma 15.73 (T0a), letter by letter). -/
theorem stringLiftPass_leftLinear (B : LiftObj M xfer roots conj keep positive d hpc) :
    ∀ (xs : List (Cs.X pieceSort)) (z : Fin k → ℂ),
      stringLiftPass M xfer roots conj keep positive d lxfer hpc R B xs *
          ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ
            (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) =
        ((leftMulR (frobRegAlg R) z ⊗ₖ
            (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) ⊗ₖ
          (1 : Matrix B.L B.L ℂ)) * stringLiftPass M xfer roots conj keep positive d lxfer hpc R B xs
  | [], z => by
    ext ⟨⟨i, u⟩, b⟩ ⟨⟨j, b'⟩, u'⟩
    simp only [stringLiftPass, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq', ite_and]
  | x :: xs, z => by
    have ih := stringLiftPass_leftLinear B xs
    have hKl : ∀ z', (stringLiftPass M xfer roots conj keep positive d lxfer hpc R B xs).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
        (leftMulR (frobRegAlg R) z' ⊗ₖ
          (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ)) =
        (leftMulR (frobRegAlg R) z' ⊗ₖ
          (1 : Matrix (strType q (doubledWord xs.length) × B.L) (strType q (doubledWord xs.length) × B.L) ℂ)) *
        (stringLiftPass M xfer roots conj keep positive d lxfer hpc R B xs).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
      intro z'
      rw [← Matrix.one_kronecker_one (m := B.L), ← Matrix.one_kronecker_one (m := strType q (doubledWord xs.length)),
        ← kron_assoc_symm_submatrix, ← kron_assoc_symm_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
        ih z']
    have i1 : piecePass M xfer roots conj keep positive d lxfer hpc R B x *
        ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) =
        ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ⊗ₖ
          (1 : Matrix B.L B.L ℂ)) * piecePass M xfer roots conj keep positive d lxfer hpc R B x :=
      piecePass_intertwine_left M xfer roots conj keep positive d lxfer hpc R B x z
    have e1 : (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix (strType q (doubledWord (x :: xs).length)) (strType q (doubledWord (x :: xs).length)) ℂ) =
        (((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ⊗ₖ
          (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix
          (liftStringSrcSplit (k := k) B.L xs.length) (liftStringSrcSplit (k := k) B.L xs.length) :=
      kron_one_string_split xs.length _
    have e2 : (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord (x :: xs).length)) (strType q (doubledWord (x :: xs).length)) ℂ)) ⊗ₖ (1 : Matrix B.L B.L ℂ) =
        ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ⊗ₖ
          (1 : Matrix (strType q (doubledWord xs.length) × B.L) (strType q (doubledWord xs.length) × B.L) ℂ)).submatrix
          (liftStringTgtSplit (k := k) B.L xs.length) (liftStringTgtSplit (k := k) B.L xs.length) :=
      kron_one_tgtSplit xs.length _
    rw [e1, e2, stringLiftPass.eq_2]
    erw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    congr 1
    rw [Matrix.mul_assoc, submatrixRows_mul, kronOne_mul_kronOne, i1, ← kronOne_mul_kronOne,
      ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc _ _ _).symm, kron_assoc_symm_submatrix, Matrix.one_kronecker_one,
      ← Matrix.mul_assoc, carriedPast_leftLinear M xfer roots conj keep positive d lxfer hpc R _ _ hKl z, Matrix.mul_assoc]

section ConsSplit

variable (x : Cs.X pieceSort) (xs : List (Cs.X pieceSort)) {B B' : LiftObj M xfer roots conj keep positive d hpc}

/-- **The transport rule along `x :: xs`, read on the split coordinates** (Lemma 15.75 (T2a), letter by letter): from
the rule through the first letter at the cut `e` (with the transport `n₁`), `eG = Gẽ`, and the rule along the rest at
the cut `ẽ` for the transport `n₁` (with the transport `n₂`), the rule along the whole string holds for `n₂`. -/
theorem strRule_cons_split (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ) (n1 n2 : B'.L → B.L → (Fin k → ℂ))
    {e e' : Fin k → ℂ}
    (hcut : leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      rightCut M xfer roots conj keep positive d lxfer hpc R e' (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
    (he' : RegAlgCentral (frobRegAlg R) e')
    (h1 : piecePass M xfer roots conj keep positive d lxfer hpc R B' x *
        (g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) *
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
          (rightMulMat (frobRegAlg R) n1) * piecePass M xfer roots conj keep positive d lxfer hpc R B x *
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)))
    (h2 : StrRule M xfer roots conj keep positive d lxfer hpc R B B' xs (rightMulMat (frobRegAlg R) n1) n2 e')
    (hK : ∀ z, (stringLiftPass M xfer roots conj keep positive d lxfer hpc R B xs).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm * (leftMulR (frobRegAlg R) z ⊗ₖ
          (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B.L) (strType q (doubledWord xs.length) × B.L) ℂ)) *
        (stringLiftPass M xfer roots conj keep positive d lxfer hpc R B xs).submatrix (Equiv.prodAssoc _ _ _).symm
          (Equiv.prodAssoc _ _ _).symm)
    (hK' : ∀ z, (stringLiftPass M xfer roots conj keep positive d lxfer hpc R B' xs).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm * (leftMulR (frobRegAlg R) z ⊗ₖ
          (1 : Matrix (B'.L × strType q (doubledWord xs.length)) (B'.L × strType q (doubledWord xs.length)) ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.L) (strType q (doubledWord xs.length) × B'.L) ℂ)) *
        (stringLiftPass M xfer roots conj keep positive d lxfer hpc R B' xs).submatrix (Equiv.prodAssoc _ _ _).symm
          (Equiv.prodAssoc _ _ _).symm)
    (hBes : ∀ z, (besideStr M xfer roots conj keep positive d lxfer hpc R xs.length n2).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B.L) (strType q (doubledWord xs.length) × B.L) ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.L) (strType q (doubledWord xs.length) × B'.L) ℂ)) * (besideStr M xfer roots conj keep positive d lxfer hpc R xs.length n2).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) :
    carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) ((stringLiftPass M xfer roots conj keep positive d lxfer hpc R B' xs).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) *
        (piecePass M xfer roots conj keep positive d lxfer hpc R B' x ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
        ((g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) *
        (((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) ((besideStr M xfer roots conj keep positive d lxfer hpc R xs.length n2).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) *
        carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) ((stringLiftPass M xfer roots conj keep positive d lxfer hpc R B xs).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) *
        (piecePass M xfer roots conj keep positive d lxfer hpc R B x ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
        (((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) := by
  set G := pieceProj M xfer roots conj keep positive d lxfer hpc R x with hG
  set P := piecePass M xfer roots conj keep positive d lxfer hpc R B x with hPdef
  set P' := piecePass M xfer roots conj keep positive d lxfer hpc R B' x with hP'def
  set K := (stringLiftPass M xfer roots conj keep positive d lxfer hpc R B xs).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm with hKdef
  set K' := (stringLiftPass M xfer roots conj keep positive d lxfer hpc R B' xs).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm with hK'def
  set Bs := (besideStr M xfer roots conj keep positive d lxfer hpc R xs.length n2).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm with hBsdef
  set N1 := (rightMulMat (frobRegAlg R) n1 ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
    (Equiv.prodAssoc _ _ _).symm with hN1
  -- the passage through the first letter, after the cut `e`
  have hP : P * ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) =
      (G ⊗ₖ (1 : Matrix B.L B.L ℂ)) * ((numRight M xfer roots conj keep positive d lxfer hpc R e' ⊗ₖ (1 : Matrix B.L B.L ℂ)) * P) := by
    have i1 : P * ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) =
        (numLeft M xfer roots conj keep positive d lxfer hpc R e ⊗ₖ (1 : Matrix B.L B.L ℂ)) * P :=
      piecePass_intertwine_left M xfer roots conj keep positive d lxfer hpc R B x e
    have r1 : (G ⊗ₖ (1 : Matrix B.L B.L ℂ)) * P = P :=
      (piecePass_ranges M xfer roots conj keep positive d lxfer hpc R B x).1
    rw [i1]
    conv_lhs => rw [← r1, ← Matrix.mul_assoc, kronOne_mul_kronOne]
    have hc : numLeft M xfer roots conj keep positive d lxfer hpc R e * G = G * numRight M xfer roots conj keep positive d lxfer hpc R e' := hcut
    rw [hc, ← kronOne_mul_kronOne, Matrix.mul_assoc]
  have eA : ∀ {Bx By : LiftObj M xfer roots conj keep positive d hpc}
      (Pm : Matrix ((Fin k × strType q [false, true]) × Bx.L) ((Fin k × By.L) × strType q [false, true]) ℂ) (Y : Matrix ((Fin k × By.L) × strType q [false, true]) ((Fin k × B.L) × strType q [false, true]) ℂ),
      (Pm ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id * (Y ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) =
        ((Pm * Y) ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id := by
    intro Bx By Pm Y; rw [submatrixRows_mul, kronOne_mul_kronOne]
  have eB : ∀ {Bx By : LiftObj M xfer roots conj keep positive d hpc}
      (X : Matrix ((Fin k × strType q [false, true]) × Bx.L) ((Fin k × strType q [false, true]) × By.L) ℂ) (Y : Matrix ((Fin k × strType q [false, true]) × By.L) ((Fin k × B.L) × strType q [false, true]) ℂ),
      ((X * Y) ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id =
        (X ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
          (Y ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id := by
    intro Bx By X Y
    rw [Matrix.submatrix_mul_equiv, kronOne_mul_kronOne]
  have hC_N1 : (carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) (rightMulMat (frobRegAlg R) n1) ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix
      (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm = carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) N1 :=
    (carriedPast_kron_assoc M xfer roots conj keep positive d lxfer hpc R _ _ _).symm
  have hG1 : ((G ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
      (Equiv.prodAssoc _ _ _).symm = G ⊗ₖ (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ) := by
    rw [kron_assoc_symm_submatrix, Matrix.one_kronecker_one]
  have hR1 : ((numRight M xfer roots conj keep positive d lxfer hpc R e' ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ
      (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ)) := by
    rw [kron_assoc_symm_submatrix, Matrix.one_kronecker_one, he', carriedPast_rightMulR_kron]
    rfl
  have hGr : ∀ w, G * SymPlGH.Paper.numberedRightAct (frobRegAlg R)
      (frobRefPass R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) w =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R)
        (frobRefPass R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) w * G := fun w =>
    pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x w
  have hLe : ∀ (Bx : LiftObj M xfer roots conj keep positive d hpc) (z : Fin k → ℂ),
      ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix Bx.L Bx.L ℂ)) ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm =
      leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (Bx.L × strType q (doubledWord xs.length)) (Bx.L × strType q (doubledWord xs.length)) ℂ) := fun Bx z => by
    rw [kron_assoc_symm_submatrix, Matrix.one_kronecker_one]
  have hNl : ∀ z, N1 * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (B'.L × strType q (doubledWord xs.length)) (B'.L × strType q (doubledWord xs.length)) ℂ)) * N1 := by
    intro z
    rw [← hLe B z, ← hLe B' z, hN1, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, kronOne_mul_kronOne,
      kronOne_mul_kronOne, rightMulMat_leftLinear]
  have hKN : ∀ z, (K' * N1) * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.L) (strType q (doubledWord xs.length) × B'.L) ℂ)) * (K' * N1) := by
    intro z
    rw [Matrix.mul_assoc, hNl, ← Matrix.mul_assoc, hK' z, Matrix.mul_assoc]
  have h2' : K' * N1 * (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ)) =
      Bs * K * (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ)) := by
    have := congrArg (fun Mx => Mx.submatrix (Equiv.prodAssoc (Fin k) (strType q (doubledWord xs.length)) B'.L).symm
      (Equiv.prodAssoc (Fin k) B.L (strType q (doubledWord xs.length))).symm) h2
    rw [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (Fin k) B.L (strType q (doubledWord xs.length))).symm,
      ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (Fin k) B'.L (strType q (doubledWord xs.length))).symm,
      ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (Fin k) B.L (strType q (doubledWord xs.length))).symm,
      ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (Fin k) (strType q (doubledWord xs.length)) B.L).symm, hLe B e'] at this
    exact this
  calc carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) K' * (P' ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
        ((g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) *
        (((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ))
      = carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) K' * ((P' * (g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) *
          ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ))) ⊗ₖ
            (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, kronOne_mul_kronOne, eA, Matrix.mul_assoc]
    _ = carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) K' * (carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) N1 * ((G ⊗ₖ (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ)) *
          (carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ)) *
            (P ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id))) := by
        rw [h1, Matrix.mul_assoc, hP, eB, eB, eB, hC_N1, hG1, hR1]
    _ = (G ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.L) (strType q (doubledWord xs.length) × B'.L) ℂ)) *
          carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) (K' * N1 * (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ))) *
          (P ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id := by
        rw [carriedPast_mul, carriedPast_mul, ← Matrix.mul_assoc (carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) K'), ← carriedPast_mul,
          ← Matrix.mul_assoc, ← kron_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R _ _ G hGr _ hKN]
        simp only [Matrix.mul_assoc]
    _ = (G ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.L) (strType q (doubledWord xs.length) × B'.L) ℂ)) * carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) Bs * carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) K *
          carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ)) *
          (P ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id := by
        rw [h2', carriedPast_mul, carriedPast_mul]
        simp only [Matrix.mul_assoc]
    _ = carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) Bs * carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) K * (((G ⊗ₖ (1 : Matrix B.L B.L ℂ)) * ((numRight M xfer roots conj keep positive d lxfer hpc R e' ⊗ₖ
          (1 : Matrix B.L B.L ℂ)) * P)) ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id := by
        rw [kron_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R _ _ G hGr _ hBes,
          Matrix.mul_assoc (carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) Bs), kron_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R _ _ G hGr _ hK, eB, eB, hG1, hR1]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← hP, ← eA]
        simp only [Matrix.mul_assoc]

/-- **The transport rule along `x :: xs`** (Lemma 15.75 (T2a), letter by letter): from the rule through the first
letter at the cut `e` (the transport `n₁`), `eG = Gẽ`, and the rule along `xs` at the cut `ẽ` for the transport `n₁`
(the transport `n₂`), the rule along `x :: xs` holds at `e` with the transport `n₂`. -/
theorem strRule_cons (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ) (n1 n2 : B'.L → B.L → (Fin k → ℂ))
    {e e' : Fin k → ℂ}
    (hcut : leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      rightCut M xfer roots conj keep positive d lxfer hpc R e' (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
    (he' : RegAlgCentral (frobRegAlg R) e')
    (h1 : piecePass M xfer roots conj keep positive d lxfer hpc R B' x *
        (g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) *
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
          (rightMulMat (frobRegAlg R) n1) * piecePass M xfer roots conj keep positive d lxfer hpc R B x *
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)))
    (h2 : StrRule M xfer roots conj keep positive d lxfer hpc R B B' xs (rightMulMat (frobRegAlg R) n1) n2 e')
    (hK : ∀ z, (stringLiftPass M xfer roots conj keep positive d lxfer hpc R B xs).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm * (leftMulR (frobRegAlg R) z ⊗ₖ
          (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B.L) (strType q (doubledWord xs.length) × B.L) ℂ)) *
        (stringLiftPass M xfer roots conj keep positive d lxfer hpc R B xs).submatrix (Equiv.prodAssoc _ _ _).symm
          (Equiv.prodAssoc _ _ _).symm) (hK' : ∀ z, (stringLiftPass M xfer roots conj keep positive d lxfer hpc R B' xs).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm * (leftMulR (frobRegAlg R) z ⊗ₖ
          (1 : Matrix (B'.L × strType q (doubledWord xs.length)) (B'.L × strType q (doubledWord xs.length)) ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.L) (strType q (doubledWord xs.length) × B'.L) ℂ)) *
        (stringLiftPass M xfer roots conj keep positive d lxfer hpc R B' xs).submatrix (Equiv.prodAssoc _ _ _).symm
          (Equiv.prodAssoc _ _ _).symm) (hBes : ∀ z, (besideStr M xfer roots conj keep positive d lxfer hpc R xs.length n2).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B.L) (strType q (doubledWord xs.length) × B.L) ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.L) (strType q (doubledWord xs.length) × B'.L) ℂ)) * (besideStr M xfer roots conj keep positive d lxfer hpc R xs.length n2).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) :
    StrRule M xfer roots conj keep positive d lxfer hpc R B B' (x :: xs) g n2 e := by
  unfold StrRule
  have e1 : g ⊗ₖ (1 : Matrix (strType q (doubledWord (x :: xs).length)) (strType q (doubledWord (x :: xs).length)) ℂ) =
      ((g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ⊗ₖ
        (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix
        (liftStringSrcSplit (k := k) B'.L xs.length) (liftStringSrcSplit (k := k) B.L xs.length) :=
    kron_one_string_split xs.length g
  have e2 : (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix (strType q (doubledWord (x :: xs).length)) (strType q (doubledWord (x :: xs).length)) ℂ) =
      (((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ⊗ₖ
        (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix
        (liftStringSrcSplit (k := k) B.L xs.length) (liftStringSrcSplit (k := k) B.L xs.length) :=
    kron_one_string_split xs.length _
  have e3 : besideStr M xfer roots conj keep positive d lxfer hpc R (x :: xs).length n2 =
      (carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
        ((besideStr M xfer roots conj keep positive d lxfer hpc R xs.length n2).submatrix (Equiv.prodAssoc _ _ _).symm
          (Equiv.prodAssoc _ _ _).symm)).submatrix
        (liftStringTgtSplit (k := k) B'.L xs.length) (liftStringTgtSplit (k := k) B.L xs.length) :=
    besideStr_succ M xfer roots conj keep positive d lxfer hpc R xs.length n2
  rw [e1, e2, e3]
  rw [stringLiftPass.eq_2, stringLiftPass.eq_2]
  erw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  congr 1
  simp only [Matrix.mul_assoc]
  have := strRule_cons_split M xfer roots conj keep positive d lxfer hpc R x xs g n1 n2 hcut he' h1 h2 hK hK' hBes
  simp only [Matrix.mul_assoc] at this
  exact this

end ConsSplit

end StringRule

end SymPlGH.Paper.Section15Steps
