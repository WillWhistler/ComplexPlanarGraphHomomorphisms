module

public import SymPlGH.Problem.Native.NativeCarriedProduct
public import SymPlGH.Problem.Native.NativeCurrentProductOwn

/-!
# The own-passage square on the carried current charts

Two successive own passages move the physical diagonal across the
product, in order. The isometric right lift of the product detects
the full equation on the two unbalanced input currents.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition Matrix
open scoped Matrix Kronecker Classical

private def pairVector {U V : Type} (u : U → ℂ) (v : V → ℂ) : U × V → ℂ :=
  fun (g,h) => u g * v h

private theorem pairVector_kronecker_mulVec {A B U V : Type} [Fintype A] [Fintype B]
    (P : Matrix U A ℂ) (Q : Matrix V B ℂ) (u : A → ℂ) (v : B → ℂ) :
    (P ⊗ₖ Q) *ᵥ pairVector u v = pairVector (P *ᵥ u) (Q *ᵥ v) := by
  funext ⟨a,b⟩
  simp only [pairVector, Matrix.mulVec_apply, dotProduct, Matrix.row, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j i => P a i * u i * (Q b j * v j))]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

local notation "μ" => (matrixHostProductMatrix : Matrix (I × I) ((I × I) × (I × I)) ℂ)

private def diagonalUnit (x : I) : Matrix I I ℂ := Matrix.diagonal (Pi.single x 1)

private def chartMatrix (J : Matrix (I × I) G ℂ) : (G → ℂ) →ₗ[ℂ] Matrix I I ℂ where
  toFun u := Matrix.of fun a b => (J *ᵥ u) (a,b)
  map_add' u v := by ext a b; simp [Matrix.mulVec_add]
  map_smul' s u := by ext a b; simp [Matrix.mulVec_smul]

private def chartProduct (R : Matrix G (G × G) ℂ) : (G → ℂ) →ₗ[ℂ] (G → ℂ) →ₗ[ℂ] (G → ℂ) where
  toFun u :=
    { toFun v := R *ᵥ pairVector u v
      map_add' v w := by
        rw [← Matrix.mulVec_add]
        congr 1
        funext ⟨g,h⟩
        simp [pairVector, mul_add]
      map_smul' s v := by
        change R *ᵥ pairVector u (s • v) = s • (R *ᵥ pairVector u v)
        rw [← Matrix.mulVec_smul]
        congr 1
        funext ⟨g,h⟩
        simp [pairVector, mul_left_comm] }
  map_add' u v := by
    apply LinearMap.ext
    intro w
    change R *ᵥ pairVector (u + v) w = R *ᵥ pairVector u w + R *ᵥ pairVector v w
    rw [← Matrix.mulVec_add]
    congr 1
    funext ⟨a,b⟩
    simp [pairVector, add_mul]
  map_smul' s u := by
    apply LinearMap.ext
    intro v
    change R *ᵥ pairVector (s • u) v = s • (R *ᵥ pairVector u v)
    rw [← Matrix.mulVec_smul]
    congr 1
    funext ⟨a,b⟩
    simp [pairVector, mul_assoc]

omit [DecidableEq G] in
private theorem chartMatrix_diagonal_sum (J : Matrix (I × I) G ℂ) (f : I → G → ℂ) (a b : I) :
    (∑ z, chartMatrix J (f z) * diagonalUnit z) a b = (J *ᵥ f b) (a,b) := by
  simp [Matrix.sum_apply, diagonalUnit, Matrix.mul_diagonal, Pi.single_apply, chartMatrix, mul_ite]

omit [DecidableEq G] in
private theorem chartOwn_block (scale : ℂ) (live : scale ≠ 0) (J : Matrix (I × I) G ℂ)
    (P : Matrix (G × I) (I × G) ℂ)
    (chart : checkerboardCurrentRightChart scale J * P = checkerboardCurrentLeftChart scale J)
    (x : I) (u : G → ℂ) :
    diagonalUnit x * chartMatrix J u = ∑ z, chartMatrix J (passageBlock P z x *ᵥ u) * diagonalUnit z := by
  let input : I × G → ℂ := fun (y,g) => if y = x then u g else 0
  have fromBlock (z : I) (g : G) : (P *ᵥ input) (g,z) = (passageBlock P z x *ᵥ u) g := by
    simp [Matrix.mulVec_apply, dotProduct, Matrix.row, Fintype.sum_prod_type, input,
      mul_ite, Finset.sum_ite_irrel, passageBlock]
  ext a b
  rw [chartMatrix_diagonal_sum]
  apply mul_left_cancel₀ live
  have equation := congrArg (fun T : Matrix (I × I) (I × G) ℂ => (T *ᵥ input) (a,b)) chart
  rw [← Matrix.mulVec_mulVec, checkerboardCurrentRightChart_read, checkerboardCurrentLeftChart_read] at equation
  simp only [fromBlock] at equation
  have slice : (fun g => input (a,g)) = if a = x then u else 0 := by
    funext g
    by_cases same : a = x <;> simp [input, same]
  rw [slice] at equation
  simp only [diagonalUnit, Matrix.diagonal_mul, Pi.single_apply, chartMatrix, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  by_cases same : a = x
  · rw [ite_eq_left same] at equation ⊢
    exact equation.symm
  · rw [ite_eq_right same, Matrix.mulVec_zero, Pi.zero_apply, mul_zero] at equation
    rw [ite_eq_right same, mul_zero]
    exact equation.symm

private theorem chartRight_faithful (scale : ℂ) (J : Matrix (I × I) G ℂ)
    (iso : (checkerboardCurrentRightChart scale J)ᴴ * checkerboardCurrentRightChart scale J = 1) :
    Function.Injective (fun f : I → G → ℂ => ∑ z, chartMatrix J (f z) * diagonalUnit z) := by
  intro f g eq
  let R := checkerboardCurrentRightChart scale J
  let pack (h : I → G → ℂ) : G × I → ℂ := fun (a,b) => h b a
  have h : R *ᵥ pack f = R *ᵥ pack g := by
    funext ⟨a,b⟩
    have h := congrFun (congrFun eq a) b
    change (∑ z, chartMatrix J (f z) * diagonalUnit z) a b =
      (∑ z, chartMatrix J (g z) * diagonalUnit z) a b at h
    rw [chartMatrix_diagonal_sum, chartMatrix_diagonal_sum] at h
    change (checkerboardCurrentRightChart scale J *ᵥ pack f) (a,b) =
      (checkerboardCurrentRightChart scale J *ᵥ pack g) (a,b)
    simp only [checkerboardCurrentRightChart_read, pack, h]
  have same := congrArg (Rᴴ *ᵥ ·) h
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, show Rᴴ * R = 1 from iso,
    Matrix.one_mulVec, Matrix.one_mulVec] at same
  funext b a
  exact congrFun same (a,b)

omit [DecidableEq G] in
private theorem chartMatrixProduct_of_matrixRead (J K L : Matrix (I × I) G ℂ)
    (R : Matrix G (G × G) ℂ) (s : ℂ)
    (read : (s • μ) * (J ⊗ₖ K) = L * R)
    (u v : G → ℂ) : chartMatrix L (chartProduct R u v) = s • (chartMatrix J u * chartMatrix K v) := by
  have pair : (J ⊗ₖ K) *ᵥ pairVector u v = matrixHostPairEntries (chartMatrix J u) (chartMatrix K v) := by
    rw [pairVector_kronecker_mulVec]
    rfl
  have out := congrArg (fun T : Matrix (I × I) (G × G) ℂ => T *ᵥ pairVector u v) read
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pair, Matrix.smul_mulVec, matrixHostProductMatrix_mulVec] at out
  ext a b
  exact congrFun out.symm (a,b)

/-- A normalized product on three current charts moves the original
physical diagonal through both factors before restriction. -/
theorem currentOwnProduct_matrixSquare
    (J K L : Matrix (I × I) G ℂ) (R : Matrix G (G × G) ℂ) (s scale : ℂ) (live : scale ≠ 0)
    (read : (s • μ) * (J ⊗ₖ K) = L * R)
    (P Q T : Matrix (G × I) (I × G) ℂ)
    (first : checkerboardCurrentRightChart scale J * P = checkerboardCurrentLeftChart scale J)
    (second : checkerboardCurrentRightChart scale K * Q = checkerboardCurrentLeftChart scale K)
    (output : checkerboardCurrentRightChart scale L * T = checkerboardCurrentLeftChart scale L)
    (isometry : (checkerboardCurrentRightChart scale L)ᴴ * checkerboardCurrentRightChart scale L = 1) :
    T * ((1 : Matrix I I ℂ) ⊗ₖ R) = (R ⊗ₖ (1 : Matrix I I ℂ)) * successiveCarrierPassage P Q := by
  apply (matrixCarrierNaturality_iff_block _ _ _).mpr
  intro z x
  ext g ⟨a,b⟩
  let u : G → ℂ := Pi.single a 1
  let v : G → ℂ := Pi.single b 1
  have eval := currentProduct_ownBlock diagonalUnit (chartMatrix J) (chartMatrix K) (chartMatrix L)
    (fun z x => (passageBlock P z x).mulVecLin) (fun z x => (passageBlock Q z x).mulVecLin)
    (fun z x => (passageBlock T z x).mulVecLin) (chartProduct R) s
    (chartMatrixProduct_of_matrixRead J K L R s read) (chartOwn_block scale live J P first)
    (chartOwn_block scale live K Q second) (chartOwn_block scale live L T output)
    (chartRight_faithful scale L isometry) x z u v
  change passageBlock T z x *ᵥ (R *ᵥ pairVector u v) =
    ∑ t, R *ᵥ pairVector (passageBlock P t x *ᵥ u) (passageBlock Q z t *ᵥ v) at eval
  have input : pairVector u v = Pi.single (a,b) 1 := by
    funext ⟨i,j⟩
    by_cases hi : i = a <;> by_cases hj : j = b <;> simp [pairVector, u, v, hi, hj]
  change ((passageBlock T z x * R).col (a,b)) g =
    ((R * passageBlock (successiveCarrierPassage P Q) z x).col (a,b)) g
  simp only [← Matrix.mulVec_single_one, ← input, ← Matrix.mulVec_mulVec,
    passageBlock_successiveCarrierPassage, Matrix.sum_mulVec, Matrix.mulVec_sum, pairVector_kronecker_mulVec]
  exact congrFun eval g

omit [Fintype G] [DecidableEq G] in
/-- The adjoint intertwines the reverse comparison of two
unitary passages. -/
theorem carrierMap_adjoint {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (source : Matrix (U × I) (I × U) ℂ) (target : Matrix (V × I) (I × V) ℂ)
    (R : Matrix V U ℂ)
    (natural : target * ((1 : Matrix I I ℂ) ⊗ₖ R) = (R ⊗ₖ (1 : Matrix I I ℂ)) * source)
    (sourceCoiso : source * sourceᴴ = 1) (targetIso : targetᴴ * target = 1) :
    source * ((1 : Matrix I I ℂ) ⊗ₖ Rᴴ) = (Rᴴ ⊗ₖ (1 : Matrix I I ℂ)) * target := by
  have inverse := matrixCarrierNaturality_inverse source target R natural sourceCoiso targetIso
  unfold MatrixPassNatural at inverse
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose] using (congrArg Matrix.conjTranspose inverse).symm

namespace NativeUniformCodeModel

open SymPlGH SymPlGH.Core SymPlGH.TwoSorted.MarkedRectangularOperator

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} [Nonempty I]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "A" => C.split.codeAtom
local notation "Id" => (1 : Matrix I I ℂ)

omit [Fintype G] [DecidableEq G] in
/-- The native product and its adjoint both intertwine the canonical own
passages. The product uses the permutation of the second current. -/
theorem carriedCurrentProduct_own
    (root : Atom) (finite : (ResidueBoundaryGadget.rays R (neutralChannelWord side)).Finite)
    (V W : Matrix I I ℂ) (vIso : Vᴴ * V = 1) (wIso : Wᴴ * W = 1)
    (vAtom wAtom : Equiv.Perm Atom)
    (vAtoms : ∀ a, V * A a * Vᴴ = A (vAtom a)) (wAtoms : ∀ a, W * A a * Wᴴ = A (wAtom a))
    (classes : Setoid I) (size : ℕ) (live : 0 < size)
    (sizes : ∀ i, (matrixAverageClass classes i).card = size)
    (average : A root = (matrixClassAverage classes).map Complex.ofReal)
    (vClass wClass : Equiv.Perm (Quotient classes))
    (vComponents : ∀ i j, Quotient.mk classes i ≠ vClass (Quotient.mk classes j) → V i j = 0)
    (wComponents : ∀ i j, Quotient.mk classes i ≠ wClass (Quotient.mk classes j) → W i j = 0) :
    let scale : ℂ := Real.sqrt (Fintype.card I : ℝ)
    let first := checkerboardCurrentOppositePassage scale (C.carriedAtomProbeChart V root)
    let second := checkerboardCurrentOppositePassage scale (C.carriedAtomProbeChart W root)
    let product := checkerboardCurrentOppositePassage scale (C.carriedAtomProbeChart (V * W) root)
    let mult := permutedAtomProduct wAtom
    product * (Id ⊗ₖ mult) = (mult ⊗ₖ Id) * successiveCarrierPassage first second ∧
      successiveCarrierPassage first second * (Id ⊗ₖ multᴴ) = (multᴴ ⊗ₖ Id) * product := by
  intro scale first second product mult
  have vwIso : (V * W)ᴴ * (V * W) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Wᴴ, ← Matrix.mul_assoc Vᴴ V, vIso, Matrix.one_mul, wIso]
  have vwAtoms (a : Atom) : (V * W) * A a * (V * W)ᴴ = A ((vAtom * wAtom) a) := by
    calc
      _ = V * (W * A a * Wᴴ) * Vᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [wAtoms]; exact vAtoms (wAtom a)
  have vwComponents (i j : I) (off : Quotient.mk classes i ≠ (vClass * wClass) (Quotient.mk classes j)) :
      (V * W) i j = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro h _
    by_cases same : Quotient.mk classes h = wClass (Quotient.mk classes j)
    · have different : Quotient.mk classes i ≠ vClass (Quotient.mk classes h) := by
        rw [same]
        exact off
      rw [vComponents i h different, zero_mul]
    · rw [wComponents h j same, mul_zero]
  let J := C.carriedAtomProbeChart V root
  let K := C.carriedAtomProbeChart W root
  let L := C.carriedAtomProbeChart (V * W) root
  obtain ⟨vRight, vLeft, vRange⟩ := C.carriedAtomProbeChart_sameLiftRange_of_components root finite
    V vIso vAtom vAtoms classes size live sizes average vClass vComponents
  obtain ⟨wRight, wLeft, wRange⟩ := C.carriedAtomProbeChart_sameLiftRange_of_components root finite
    W wIso wAtom wAtoms classes size live sizes average wClass wComponents
  obtain ⟨vwRight, vwLeft, vwRange⟩ := C.carriedAtomProbeChart_sameLiftRange_of_components root finite
    (V * W) vwIso (vAtom * wAtom) vwAtoms classes size live sizes average (vClass * wClass) vwComponents
  have scaleLive : scale ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  have forward := currentOwnProduct_matrixSquare J K L mult _ scale scaleLive
    (C.carriedCurrentProduct_coordinates root V W wAtom wIso wAtoms) first second product
    (checkerboardCurrentOppositePassage_chart scale J vRight vRange)
    (checkerboardCurrentOppositePassage_chart scale K wRight wRange)
    (checkerboardCurrentOppositePassage_chart scale L vwRight vwRange) vwRight
  have vUnit := checkerboardCurrentOppositePassage_unitary scale J vLeft vRight vRange
  have wUnit := checkerboardCurrentOppositePassage_unitary scale K wLeft wRight wRange
  have vwUnit := checkerboardCurrentOppositePassage_unitary scale L vwLeft vwRight vwRange
  have pair := successiveCarrierPassage_unitary first second vUnit.1 vUnit.2 wUnit.1 wUnit.2
  exact ⟨forward, carrierMap_adjoint _ _ mult forward pair.2 vwUnit.1⟩

end NativeUniformCodeModel
end SymPlGH.TwoSorted
