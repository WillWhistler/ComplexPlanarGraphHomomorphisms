module

public import SymPlGH.Paper.Section15Lemma1572WholeListCarriers
public import SymPlGH.Paper.Section15CutsLongerListCentral
public import SymPlGH.Paper.Section15CutsNumberingAlgebra
public import SymPlGH.Paper.Section13StepsBimoduleMaps
public import SymPlGH.Paper.Section15Lemma1572WholeListCuts
public import SymPlGH.Paper.Section15Lemma1570Printed

/-!
# Lemma 15.72(iii), clause (CU): the finite test with the numbering of the whole family adjoined

Let `𝒩` be the algebra of numberings of the joint family of Lemma 15.67 (the coarse label wires and the bundles with
products `W`), at any coordinates and any resolution of its regular frame, and `z` a central element of `𝒩`. The two
actions of `z` on the numbered bundle `𝒩 ⊗ B̲` of an object `B` of grade zero at the place of `𝒪` are the left
action `L_z ⊗ 1` and the right action carried through the passage of `𝒩`; by Lemma 15.67 the numbered bundle is the
sum of the lifts of the object at the places of the coarse numbering (the ranges of the parts `Θ_c`).

* `lemma_15_72_iii_wholeBundle`: **a central element of `𝒩` acts alike on every numbered bundle as soon as it acts
  alike on the numbered bundles of the parts of grade zero of the two-letter strings `F_L F_L` and `F_R F_R`**;
* `lemma_15_72_iii_places`: **the same at every place**: the two actions of `z` agree on the lift at every place of
  every object of grade zero as soon as they agree on the lifts at every place of the two-letter parts;
* `InNumberedC`, `inNumberedC_iff`, `inNumberedC_algebra`: the set `𝒞`, read on the passages; it is a commutative
  algebra closed under the adjoint `z^* = L_z^* 1` of `𝒩` (`leftMulR_conjTranspose_star`), and the two actions of
  each of its elements agree on every numbered bundle;
* `lemma_15_72_iii_partC`: **Lemma 15.72(iii)** (the finite test, the algebra `𝒞`, the agreement on `𝒩 ⊗ X`) at the
  family of Lemma 15.67(a).

Paper: Lemma 15.72(iii) (clause (CU), step 15.p.9.cuts); Lemmas 15.44(iii), 15.57, 15.58, 15.67; Lemma 13.19.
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (FrobCodeFamily)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section RegAlg

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The Frobenius law `m^* m = (m ⊗ 1)(1 ⊗ m^*)` on the entries. -/
theorem frobMatrix_entry (m : Matrix X (X × X) ℂ)
    (h : mᴴ * m = multiplyFirstPair m * ((1 : Matrix X X ℂ) ⊗ₖ m)ᴴ) (a b c d : X) :
    ∑ t, star (m t (a, b)) * m t (c, d) = ∑ q, m a (c, q) * star (m d (q, b)) := by
  have e := congrFun (congrFun h (a, b)) (c, d)
  simp only [Matrix.mul_apply, multiplyFirstPair, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, id] at e
  rw [e]
  simp [mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', star_ite]

/-- **The adjoint of a left multiplication is the left multiplication by the adjoint** in a special dagger
Frobenius algebra: `L_x^* = L_{x^*}`, `x^* = L_x^* 1`. -/
theorem leftMulR_conjTranspose_star (A : RegAlgebra X ℂ)
    (hF : ∀ a b c d, ∑ t, star (A.mul t (a, b)) * A.mul t (c, d) = ∑ q, A.mul a (c, q) * star (A.mul d (q, b)))
    (x : X → ℂ) : (leftMulR A x)ᴴ = leftMulR A (regAlgStar A x) := by
  have F2 : ∀ e i c b, ∑ q, star (A.mul c (e, q)) * A.mul i (q, b) = ∑ t, star (A.mul t (e, i)) * A.mul t (c, b) := by
    intro e i c b
    have k := congrArg star (hF c b e i)
    simp only [star_sum, star_mul', star_star] at k
    rw [← k]
    exact Finset.sum_congr rfl fun _ _ => by ring
  ext i b
  simp only [Matrix.conjTranspose_apply, leftMulR, regAlgStar, Matrix.of_apply, Matrix.mulVec, dotProduct,
    star_sum, star_mul']
  calc ∑ a, star (A.mul b (a, i)) * star (x a)
      = ∑ e, star (x e) * ∑ t, star (A.mul t (e, i)) * ∑ c, A.unit c * A.mul t (c, b) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        have hu : ∀ t, ∑ c, A.unit c * A.mul t (c, b) = if t = b then 1 else 0 := fun t => A.unit_mul t b
        simp only [hu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
    _ = ∑ e, star (x e) * ∑ c, A.unit c * ∑ q, star (A.mul c (e, q)) * A.mul i (q, b) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        congr 1
        simp only [F2, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a, A.mul i (a, b) * ∑ c, (∑ e, star (A.mul c (e, a)) * star (x e)) * A.unit c := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => rw [Finset.sum_comm]; arg 2; ext c; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The adjoint of a right multiplication is a right multiplication**: `R_x^* = R_{R_x^* 1}`. -/
theorem rightMulR_conjTranspose_star (A : RegAlgebra X ℂ)
    (hF : ∀ a b c d, ∑ t, star (A.mul t (a, b)) * A.mul t (c, d) = ∑ q, A.mul a (c, q) * star (A.mul d (q, b)))
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (x : X → ℂ) : (rightMulR A x)ᴴ = rightMulR A ((rightMulR A x)ᴴ *ᵥ A.unit) := by
  ext i a
  simp only [Matrix.conjTranspose_apply, rightMulR, Matrix.of_apply, Matrix.mulVec, dotProduct,
    star_sum, star_mul']
  calc ∑ b, star (A.mul a (i, b)) * star (x b)
      = ∑ e, star (x e) * ∑ t, star (A.mul t (i, e)) * ∑ c, A.unit c * A.mul t (a, c) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [hmu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
    _ = ∑ e, star (x e) * ∑ c, A.unit c * ∑ b, A.mul i (a, b) * star (A.mul c (b, e)) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        congr 1
        simp only [← hF, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ b, A.mul i (a, b) * ∑ c, (∑ e, star (A.mul c (b, e)) * star (x e)) * A.unit c := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => rw [Finset.sum_comm]; arg 2; ext c; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `L_{z z'} = L_z L_{z'}`. -/
theorem leftMulR_regAlgProd (A : RegAlgebra X ℂ) (hA : A.Assoc) (z z' : X → ℂ) :
    leftMulR A (regAlgProd A z z') = leftMulR A z * leftMulR A z' := by
  ext i c
  simp only [leftMulR, regAlgProd, Matrix.of_apply, Matrix.mul_apply]
  calc ∑ t, A.mul i (t, c) * ∑ a, ∑ b, A.mul t (a, b) * z a * z' b
      = ∑ a, ∑ b, ∑ t, z a * z' b * (A.mul i (t, c) * A.mul t (a, b)) := by
        simp only [Finset.mul_sum]
        refine (SymPlGH.Evaluation.Odd.Record.sum_rot3 (α := X) (β := X) (γ := X) (𝕜 := ℂ) (fun a b t => A.mul i (t, c) * (A.mul t (a, b) * z a * z' b))).symm.trans ?_
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ a, ∑ b, ∑ t, z a * z' b * (A.mul i (a, t) * A.mul t (b, c)) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [← Finset.mul_sum]
        rw [hA i a b c]
    _ = _ := by
        refine (SymPlGH.Evaluation.Odd.Record.sum_rot3 (α := X) (β := X) (γ := X) (𝕜 := ℂ) _).trans (Finset.sum_congr rfl fun t _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring

/-- `R_{z z'} = R_{z'} R_z`. -/
theorem rightMulR_regAlgProd (A : RegAlgebra X ℂ) (hA : A.Assoc) (z z' : X → ℂ) :
    rightMulR A (regAlgProd A z z') = rightMulR A z' * rightMulR A z := by
  ext i a
  simp only [rightMulR, regAlgProd, Matrix.of_apply, Matrix.mul_apply]
  calc ∑ b, A.mul i (a, b) * ∑ c, ∑ d, A.mul b (c, d) * z c * z' d
      = ∑ c, ∑ d, ∑ t, z c * z' d * (A.mul i (a, t) * A.mul t (c, d)) := by
        simp only [Finset.mul_sum]
        refine (SymPlGH.Evaluation.Odd.Record.sum_rot3 (α := X) (β := X) (γ := X) (𝕜 := ℂ) (fun c d t => A.mul i (a, t) * (A.mul t (c, d) * z c * z' d))).symm.trans ?_
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ c, ∑ d, ∑ t, z c * z' d * (A.mul i (t, d) * A.mul t (a, c)) := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        simp only [← Finset.mul_sum]
        rw [hA i a c d]
    _ = _ := by
        refine (SymPlGH.Evaluation.Odd.Record.sum_rot3 (α := X) (β := X) (γ := X) (𝕜 := ℂ) _).trans (Finset.sum_congr rfl fun t _ => (Finset.sum_comm).trans ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring

theorem leftMulR_add' (A : RegAlgebra X ℂ) (z z' : X → ℂ) : leftMulR A (z + z') = leftMulR A z + leftMulR A z' := by
  ext i b
  simp [leftMulR, mul_add, Finset.sum_add_distrib]

theorem rightMulR_add' (A : RegAlgebra X ℂ) (z z' : X → ℂ) :
    rightMulR A (z + z') = rightMulR A z + rightMulR A z' := by
  ext i b
  simp [rightMulR, mul_add, Finset.sum_add_distrib]

theorem leftMulR_smul' (A : RegAlgebra X ℂ) (c : ℂ) (z : X → ℂ) : leftMulR A (c • z) = c • leftMulR A z := by
  ext i b
  simp only [leftMulR, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem rightMulR_smul' (A : RegAlgebra X ℂ) (c : ℂ) (z : X → ℂ) : rightMulR A (c • z) = c • rightMulR A z := by
  ext i b
  simp only [rightMulR, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem leftMulR_zero' (A : RegAlgebra X ℂ) : leftMulR A 0 = 0 := by
  ext i b
  simp [leftMulR]

theorem rightMulR_zero' (A : RegAlgebra X ℂ) : rightMulR A 0 = 0 := by
  ext i b
  simp [rightMulR]

theorem leftMulR_unit' (A : RegAlgebra X ℂ) : leftMulR A A.unit = 1 := by
  ext i b
  simp only [leftMulR, Matrix.of_apply, Matrix.one_apply]
  rw [← A.unit_mul i b]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem rightMulR_unit' (A : RegAlgebra X ℂ) (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0) :
    rightMulR A A.unit = 1 := by
  ext i a
  simp only [rightMulR, Matrix.of_apply, Matrix.one_apply]
  rw [← hmu i a]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem regAlgProd_eq_leftMulR (A : RegAlgebra X ℂ) (z z' : X → ℂ) : regAlgProd A z z' = leftMulR A z *ᵥ z' := by
  funext i
  simp only [regAlgProd, leftMulR, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

end RegAlg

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc)

/-- **Lemma 15.72(iii), clause (CU), on the numbered bundles**: for a central element `z` of the algebra `𝒩` of
numberings of the joint family, the right action of `z` on the numbered bundle `𝒩 ⊗ B̲`, carried through the passage
of `𝒩`, is its left action `L_z ⊗ 1` for every object `B` of grade zero at the place of `𝒪` as soon as this holds for
the parts of grade zero of the two-letter strings. -/
theorem lemma_15_72_iii_wholeBundle {Cs : (jointFamily lxfer W).Coords} {k : ℕ} (R : Cs.FrameResolution k)
    (z : Fin k → ℂ) (hz : leftMulR (frobRegAlg R) z = rightMulR (frobRegAlg R) z) :
    (∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) hpc,
        SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (bundleJointCarrier lxfer W B)) z =
          leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B.L B.L ℂ)) ↔
      (∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) hpc, IsTwoLetterPart B.X →
        SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (bundleJointCarrier lxfer W B)) z =
          leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B.L B.L ℂ)) := by
  simp only [agree_iff_passNatural R _ z hz]
  exact wholeBundle_criterion M xfer roots conj keep positive d lxfer W R _

/-- **Lemma 15.72(iii), clause (CU), at the places**: for a central element `z` of `𝒩` and an opening `O` of the
coarse classes, the two actions of `z` agree on the part `Θ_c` of the numbered bundle at every place `c` (the lift of
the object at `c`, Lemma 15.67), for every object of grade zero at the place of `𝒪`, as soon as they agree there for
the parts of grade zero of the two-letter strings. -/
theorem lemma_15_72_iii_places {Cs : (jointFamily lxfer W).Coords} {k : ℕ} (R : Cs.FrameResolution k)
    (O : OuterOpening (shoreFamily M)) (z : Fin k → ℂ)
    (hz : leftMulR (frobRegAlg R) z = rightMulR (frobRegAlg R) z) :
    (∀ (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) hpc) l r, O.sort l = false → O.sort r = true →
        (SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (bundleJointCarrier lxfer W B)) z -
            leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
          (Codes.FrameChain.frameChainOf (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs O R).realizeMat
            (numTheta O.res (partBim M xfer roots conj keep positive d B) l r) = 0) ↔
      (∀ (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) hpc), IsTwoLetterPart B.X → ∀ l r, O.sort l = false → O.sort r = true →
        (SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (bundleJointCarrier lxfer W B)) z -
            leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
          (Codes.FrameChain.frameChainOf (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs O R).realizeMat
            (numTheta O.res (partBim M xfer roots conj keep positive d B) l r) = 0) := by
  have e := fun B => (bundle_agree_iff_places lxfer W Cs R O B z hz).symm
  have k := wholeBundle_criterion M xfer roots conj keep positive d lxfer W R (leftMulR (frobRegAlg R) z)
  constructor
  · intro h B _
    exact h B
  · intro h B
    exact (e B).2 (k.2 (fun B' hB' => (e B').1 (h B' hB')) B)

/-- **The set `𝒞` of Lemma 15.72(iii)** with the numbering of the whole family adjoined: the central elements `z` of
the algebra `𝒩` of numberings whose two actions agree on the lift, at every place `c` of the coarse numbering, of every
object of grade zero at the place of `𝒪` (the part `Θ_c` of its numbered bundle, Lemma 15.67). -/
def InNumberedC {Cs : (jointFamily lxfer W).Coords} {k : ℕ} (R : Cs.FrameResolution k)
    (O : OuterOpening (shoreFamily M)) (z : Fin k → ℂ) : Prop :=
  RegAlgCentral (frobRegAlg R) z ∧
    ∀ (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) hpc) l r, O.sort l = false → O.sort r = true →
      (SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (bundleJointCarrier lxfer W B)) z -
          leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
        (Codes.FrameChain.frameChainOf (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs O R).realizeMat
          (numTheta O.res (partBim M xfer roots conj keep positive d B) l r) = 0

/-- `𝒞` read on the passages: a central element lies in `𝒞` exactly when the passage of `𝒩` through every numbered
bundle is natural for its left multiplication. -/
theorem inNumberedC_iff {Cs : (jointFamily lxfer W).Coords} {k : ℕ} (R : Cs.FrameResolution k)
    (O : OuterOpening (shoreFamily M)) (z : Fin k → ℂ) :
    InNumberedC M xfer roots conj keep positive d lxfer W R O z ↔
      RegAlgCentral (frobRegAlg R) z ∧
        ∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
          (positive := positive) (d := d) hpc,
          MatrixPassNatural (R.carrierPass (bundleJointCarrier lxfer W B)) (R.carrierPass (bundleJointCarrier lxfer W B))
            (leftMulR (frobRegAlg R) z) :=
  ⟨fun ⟨hz, h⟩ => ⟨hz, fun B => (bundle_agree_iff_places lxfer W Cs R O B z hz).2 (h B)⟩,
    fun ⟨hz, h⟩ => ⟨hz, fun B => (bundle_agree_iff_places lxfer W Cs R O B z hz).1 (h B)⟩⟩

/-- **`𝒞` is a commutative algebra closed under adjoints** (Lemma 15.72(iii)): it contains `1` and `0`, is closed
under sums, scalar multiples, products and the adjoint `z^* = L_z^* 1` of `𝒩`, and any two of its elements commute;
and the two actions of each of its elements agree on the numbered bundle `𝒩 ⊗ X̲` of every object `X` of grade zero
at the place of `𝒪`. -/
theorem inNumberedC_algebra {Cs : (jointFamily lxfer W).Coords} {k : ℕ} (R : Cs.FrameResolution k)
    (O : OuterOpening (shoreFamily M)) :
    InNumberedC M xfer roots conj keep positive d lxfer W R O (frobRegAlg R).unit ∧
    InNumberedC M xfer roots conj keep positive d lxfer W R O 0 ∧
    (∀ z z', InNumberedC M xfer roots conj keep positive d lxfer W R O z →
      InNumberedC M xfer roots conj keep positive d lxfer W R O z' →
      InNumberedC M xfer roots conj keep positive d lxfer W R O (z + z')) ∧
    (∀ (c : ℂ) z, InNumberedC M xfer roots conj keep positive d lxfer W R O z →
      InNumberedC M xfer roots conj keep positive d lxfer W R O (c • z)) ∧
    (∀ z z', InNumberedC M xfer roots conj keep positive d lxfer W R O z →
      InNumberedC M xfer roots conj keep positive d lxfer W R O z' →
      InNumberedC M xfer roots conj keep positive d lxfer W R O (regAlgProd (frobRegAlg R) z z')) ∧
    (∀ z, InNumberedC M xfer roots conj keep positive d lxfer W R O z →
      InNumberedC M xfer roots conj keep positive d lxfer W R O (regAlgStar (frobRegAlg R) z) ∧
        leftMulR (frobRegAlg R) (regAlgStar (frobRegAlg R) z) = (leftMulR (frobRegAlg R) z)ᴴ) ∧
    (∀ z z', InNumberedC M xfer roots conj keep positive d lxfer W R O z →
      InNumberedC M xfer roots conj keep positive d lxfer W R O z' →
      regAlgProd (frobRegAlg R) z z' = regAlgProd (frobRegAlg R) z' z) ∧
    (∀ z, InNumberedC M xfer roots conj keep positive d lxfer W R O z →
      ∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) hpc,
        SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (bundleJointCarrier lxfer W B)) z =
          leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B.L B.L ℂ)) := by
  have hA := frobRegAlg_assoc R
  have hmu := frobRegAlg_mul_unit R
  have hF : ∀ a b c d, ∑ t, star ((frobRegAlg R).mul t (a, b)) * (frobRegAlg R).mul t (c, d) =
      ∑ q, (frobRegAlg R).mul a (c, q) * star ((frobRegAlg R).mul d (q, b)) :=
    frobMatrix_entry (Cs.compMul R.ι) R.frobenius.frobenius
  have hU := fun B => R.carrierPass_unitary (bundleJointCarrier lxfer W B)
  simp only [inNumberedC_iff, RegAlgCentral]
  refine ⟨⟨by rw [leftMulR_unit', rightMulR_unit' _ hmu], fun B => by
      rw [leftMulR_unit']; exact MatrixPassNatural.one _⟩,
    ⟨by rw [leftMulR_zero', rightMulR_zero'], fun B => by rw [leftMulR_zero']; exact MatrixPassNatural.zero⟩,
    fun z z' ⟨hz, h⟩ ⟨hz', h'⟩ => ⟨by rw [leftMulR_add', rightMulR_add', hz, hz'], fun B => by
      rw [leftMulR_add']; exact (h B).add (h' B)⟩,
    fun c z ⟨hz, h⟩ => ⟨by rw [leftMulR_smul', rightMulR_smul', hz], fun B => by
      rw [leftMulR_smul']; exact (h B).smul c⟩,
    fun z z' ⟨hz, h⟩ ⟨hz', h'⟩ => ⟨?_, fun B => by rw [leftMulR_regAlgProd _ hA]; exact (h B).mul (h' B)⟩,
    fun z ⟨hz, h⟩ => ?_,
    fun z z' ⟨hz, h⟩ ⟨hz', h'⟩ => ?_,
    fun z ⟨hz, h⟩ B => (agree_iff_passNatural R (bundleJointCarrier lxfer W B) z hz).2 (h B)⟩
  · rw [leftMulR_regAlgProd _ hA, rightMulR_regAlgProd _ hA, ← hz', ← hz]
    conv_lhs => rw [hz']
    rw [StepsBimoduleMaps.leftMulR_mul_rightMulR _ hA, ← hz']
  · have hL := leftMulR_conjTranspose_star (frobRegAlg R) hF z
    have hR := rightMulR_conjTranspose_star (frobRegAlg R) hF hmu z
    have hs : (rightMulR (frobRegAlg R) z)ᴴ *ᵥ (frobRegAlg R).unit = regAlgStar (frobRegAlg R) z := by
      rw [regAlgStar, hz]
    rw [hs] at hR
    refine ⟨⟨by rw [← hL, ← hR, hz], fun B => ?_⟩, hL.symm⟩
    rw [← hL]
    exact (h B).adjoint (hU B).2 (hU B).1
  · rw [regAlgProd_eq_leftMulR, regAlgProd_eq_leftMulR, leftMulR_mulVec_eq, hz']

/-- **A cut under a projection `k` of `𝒞`** (Lemma 15.72(iii)): a minimal nonzero projection of `𝒞` below `k`. -/
def IsNumberedCutUnder {Cs : (jointFamily lxfer W).Coords} {k : ℕ} (R : Cs.FrameResolution k)
    (O : OuterOpening (shoreFamily M)) (kk e : Fin k → ℂ) : Prop :=
  InNumberedC M xfer roots conj keep positive d lxfer W R O e ∧ regAlgStar (frobRegAlg R) e = e ∧
    regAlgProd (frobRegAlg R) e e = e ∧ regAlgProd (frobRegAlg R) e kk = e ∧ e ≠ 0 ∧
    ∀ f, InNumberedC M xfer roots conj keep positive d lxfer W R O f → regAlgStar (frobRegAlg R) f = f →
      regAlgProd (frobRegAlg R) f f = f → regAlgProd (frobRegAlg R) f e = f → f = 0 ∨ f = e

/-- **The cuts under a projection `k` of `𝒞`** (Lemma 15.72(iii)): the minimal projections of `𝒞` below `k` are
finitely many orthogonal central projections with the sum `k`, each in `𝒞`, and every element of `𝒞` is a scalar on
each of them. -/
theorem numbered_cuts_under {Cs : (jointFamily lxfer W).Coords} {k : ℕ} (R : Cs.FrameResolution k)
    (O : OuterOpening (shoreFamily M)) {kk : Fin k → ℂ}
    (hk : InNumberedC M xfer roots conj keep positive d lxfer W R O kk) (hks : regAlgStar (frobRegAlg R) kk = kk)
    (hkk : regAlgProd (frobRegAlg R) kk kk = kk) :
    ∃ S : Finset (Fin k → ℂ), (∀ e, e ∈ S ↔ IsNumberedCutUnder M xfer roots conj keep positive d lxfer W R O kk e) ∧
      kk = ∑ e ∈ S, e ∧ (∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → regAlgProd (frobRegAlg R) e e' = 0) ∧
      (∀ e ∈ S, ∀ z, InNumberedC M xfer roots conj keep positive d lxfer W R O z →
        ∃ c : ℂ, regAlgProd (frobRegAlg R) e z = c • e) := by
  classical
  set A := frobRegAlg R
  set Cc := InNumberedC M xfer roots conj keep positive d lxfer W R O
  have hA := frobRegAlg_assoc R
  have hmu := frobRegAlg_mul_unit R
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := inNumberedC_algebra M xfer roots conj keep positive d lxfer W R O
  have hinv : ∀ z, leftMulR A z *ᵥ A.unit = z := fun z => StepsBimoduleMaps.leftMulR_mulVec_unit A hmu z
  have hinj : ∀ z z', leftMulR A z = leftMulR A z' → z = z' := fun z z' h => by
    rw [← hinv z, ← hinv z', h]
  set 𝒜 : Set (Matrix (Fin k) (Fin k) ℂ) := {T | ∃ z, Cc z ∧ leftMulR A z = T}
  have h𝒜 : StarCommAlg 𝒜 :=
    { one_mem := ⟨A.unit, h1, leftMulR_unit' A⟩
      add_mem := fun _ _ ⟨z, hz, hz'⟩ ⟨z', hw, hw'⟩ => ⟨z + z', h3 z z' hz hw, by rw [leftMulR_add', hz', hw']⟩
      smul_mem := fun c _ ⟨z, hz, hz'⟩ => ⟨c • z, h4 c z hz, by rw [leftMulR_smul', hz']⟩
      mul_mem := fun _ _ ⟨z, hz, hz'⟩ ⟨z', hw, hw'⟩ => ⟨regAlgProd A z z', h5 z z' hz hw,
        by rw [leftMulR_regAlgProd A hA, hz', hw']⟩
      star_mem := fun _ ⟨z, hz, hz'⟩ => ⟨regAlgStar A z, (h6 z hz).1, by rw [(h6 z hz).2, hz']⟩
      comm := fun _ _ ⟨z, hz, hz'⟩ ⟨z', hw, hw'⟩ => by
        rw [← hz', ← hw', ← leftMulR_regAlgProd A hA, ← leftMulR_regAlgProd A hA, h7 z z' hz hw] }
  have hproj : ∀ z, Cc z → (IsProjM (leftMulR A z) ↔ regAlgStar A z = z ∧ regAlgProd A z z = z) := by
    intro z hz
    rw [IsProjM, ← (h6 z hz).2, ← leftMulR_regAlgProd A hA]
    exact ⟨fun ⟨a, b⟩ => ⟨hinj _ _ a, hinj _ _ b⟩, fun ⟨a, b⟩ => ⟨by rw [a], by rw [b]⟩⟩
  have hle : ∀ f e, leftMulR A f * leftMulR A e = leftMulR A f ↔ regAlgProd A f e = f := fun f e => by
    rw [← leftMulR_regAlgProd A hA]; exact ⟨hinj _ _, fun h => by rw [h]⟩
  have hcut : ∀ e, Cc e → (IsCutUnderM 𝒜 (leftMulR A kk) (leftMulR A e) ↔
      IsNumberedCutUnder M xfer roots conj keep positive d lxfer W R O kk e) := by
    intro e he
    constructor
    · rintro ⟨-, hp, hek, h0, hmin⟩
      obtain ⟨hs, hp'⟩ := (hproj e he).1 hp
      refine ⟨he, hs, hp', (hle e kk).1 hek, fun h => h0 (by rw [h, leftMulR_zero']), fun f hf hfs hff hfe => ?_⟩
      rcases hmin _ ⟨f, hf, rfl⟩ ((hproj f hf).2 ⟨hfs, hff⟩) ((hle f e).2 hfe) with h | h
      · exact Or.inl (hinj _ _ (by rw [h, leftMulR_zero']))
      · exact Or.inr (hinj _ _ h)
    · rintro ⟨-, hs, hp', hek, h0, hmin⟩
      refine ⟨⟨e, he, rfl⟩, (hproj e he).2 ⟨hs, hp'⟩, (hle e kk).2 hek,
        fun h => h0 (hinj _ _ (by rw [h, leftMulR_zero'])), ?_⟩
      rintro _ ⟨f, hf, rfl⟩ hfp hfe
      obtain ⟨hfs, hff⟩ := (hproj f hf).1 hfp
      rcases hmin f hf hfs hff ((hle f e).1 hfe) with h | h
      · exact Or.inl (by rw [h, leftMulR_zero'])
      · exact Or.inr (by rw [h])
  obtain ⟨SM, hSM, hsum, horth, hscal⟩ := h𝒜.cuts_under ⟨kk, hk, rfl⟩ ((hproj kk hk).2 ⟨hks, hkk⟩)
  have hSM𝒜 : ∀ T ∈ SM, Cc (T *ᵥ A.unit) ∧ leftMulR A (T *ᵥ A.unit) = T := by
    intro T hT
    obtain ⟨z, hz, rfl⟩ := ((hSM T).1 hT).1
    rw [hinv]; exact ⟨hz, rfl⟩
  refine ⟨SM.image (· *ᵥ A.unit), fun e => ?_, ?_, ?_, ?_⟩
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨T, hT, rfl⟩
      have h := (hSM T).1 hT
      rw [← (hSM𝒜 T hT).2] at h
      exact (hcut _ (hSM𝒜 T hT).1).1 h
    · intro he
      exact ⟨leftMulR A e, (hSM _).2 ((hcut e he.1).2 he), hinv e⟩
  · rw [Finset.sum_image (fun T hT T' hT' h => by rw [← (hSM𝒜 T hT).2, ← (hSM𝒜 T' hT').2, h]),
      ← Matrix.sum_mulVec, ← hsum, hinv]
  · intro e he e' he' hne
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨T', hT', rfl⟩ := Finset.mem_image.1 he'
    have hTT : T ≠ T' := fun h => hne (by rw [h])
    rw [← hinv (regAlgProd A _ _), leftMulR_regAlgProd A hA, (hSM𝒜 T hT).2, (hSM𝒜 T' hT').2,
      horth T hT T' hT' hTT, Matrix.zero_mulVec]
  · intro e he z hz
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨c, hc⟩ := hscal T hT (leftMulR A z) ⟨z, hz, rfl⟩
    refine ⟨c, ?_⟩
    rw [← hinv (regAlgProd A _ _), leftMulR_regAlgProd A hA, (hSM𝒜 T hT).2, hc, Matrix.smul_mulVec]

/-- **The closed diagrams of the lifts lie in `𝒞`** (Lemma 15.72(iii); step 15.p.8.calc): a map `T` of `𝒩` to itself
that commutes with the two actions of `𝒩` is the multiplication by the central element `z = T 1`; if it commutes with
the passage of `𝒩` through the numbered bundles of the parts of grade zero of the two-letter strings, then `z` lies in
`𝒞`. -/
theorem closedDiagram_inNumberedC {Cs : (jointFamily lxfer W).Coords} {k : ℕ} (R : Cs.FrameResolution k)
    (O : OuterOpening (shoreFamily M)) (T : Matrix (Fin k) (Fin k) ℂ)
    (hl : ∀ a, T * leftMulR (frobRegAlg R) a = leftMulR (frobRegAlg R) a * T)
    (hr : ∀ a, T * rightMulR (frobRegAlg R) a = rightMulR (frobRegAlg R) a * T)
    (hpass : ∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) hpc, IsTwoLetterPart B.X →
        MatrixPassNatural (R.carrierPass (bundleJointCarrier lxfer W B)) (R.carrierPass (bundleJointCarrier lxfer W B)) T) :
    T = leftMulR (frobRegAlg R) (T *ᵥ (frobRegAlg R).unit) ∧
      InNumberedC M xfer roots conj keep positive d lxfer W R O (T *ᵥ (frobRegAlg R).unit) := by
  obtain ⟨hT, hc⟩ := NumberingAlgebra.eq_nlmul_of_commute (frobNumberingAlgebra_laws R) (M := T) hl hr
  have hT' : T = leftMulR (frobRegAlg R) (T *ᵥ (frobRegAlg R).unit) := hT
  refine ⟨hT', (inNumberedC_iff M xfer roots conj keep positive d lxfer W R O _).2 ⟨?_, ?_⟩⟩
  · show leftMulR (frobRegAlg R) _ = rightMulR (frobRegAlg R) _
    rw [← frobNumberingAlgebra_nlmul, ← frobNumberingAlgebra_nrmul]
    exact NumberingAlgebra.matrix_ext_mulVec fun b => by
      rw [NumberingAlgebra.nlmul_mulVec, NumberingAlgebra.nrmul_mulVec]; exact hc b
  · rw [← hT']
    exact (wholeBundle_criterion M xfer roots conj keep positive d lxfer W R T).2 hpass

/-- **A central element of `𝒩` lies in `𝒞` as soon as its multiplication, extended to the lists by the restriction
(11e), commutes with the passages of the lists of the family through the numbered bundles of the two-letter parts**
(Lemma 15.72(iii); Lemma 15.60: the projection onto the numberings is carried across every passage). -/
theorem inNumberedC_of_framePass {Cs : (jointFamily lxfer W).Coords} {k : ℕ} (R : Cs.FrameResolution k)
    (O : OuterOpening (shoreFamily M)) (z : Fin k → ℂ) (hz : RegAlgCentral (frobRegAlg R) z)
    (hE : ∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) hpc, IsTwoLetterPart B.X →
        MatrixPassNatural (Cs.framePass (bundleJointCarrier lxfer W B)) (Cs.framePass (bundleJointCarrier lxfer W B))
          (R.ι * leftMulR (frobRegAlg R) z * R.ιᴴ)) :
    InNumberedC M xfer roots conj keep positive d lxfer W R O z := by
  refine (inNumberedC_iff M xfer roots conj keep positive d lxfer W R O z).2 ⟨hz,
    (wholeBundle_criterion M xfer roots conj keep positive d lxfer W R _).2 fun B hB => ?_⟩
  have h := Codes.passCompress_natural R.iso R.iso (R.framePass_range (bundleJointCarrier lxfer W B))
    (R.framePass_range (bundleJointCarrier lxfer W B)) (hE B hB)
  have e : R.ιᴴ * (R.ι * leftMulR (frobRegAlg R) z * R.ιᴴ) * R.ι = leftMulR (frobRegAlg R) z := by
    simp only [← Matrix.mul_assoc]; rw [R.iso, Matrix.one_mul, Matrix.mul_assoc, R.iso, Matrix.mul_one]
  rw [e] at h
  exact h

/-- **Lemma 15.72(iii) at the family of Lemma 15.67(a)** (the label wires of the grades, the centre, `J` and `J′`,
with the coarse label wires; the algebra `𝒩` of numberings of this family, at every coordinates, every resolution
of its regular frame and every opening of the coarse classes), over `ℂ`:

* **clause (CU), the finite test**: a central element of `𝒩` lies in `𝒞` (its two actions agree on the lift, at
  every place, of every object of grade zero) as soon as its two actions agree on the lift, at every place, of the
  parts of grade zero of the two strings `F_L F_L` and `F_R F_R`;
* `𝒞` is a commutative algebra closed under adjoints;
* the two actions of each element of `𝒞` agree on `𝒩 ⊗ X` for every object `X` of grade zero (the numbered bundle,
  the sum of the lifts at the places, Lemma 15.67);
* `𝒞` contains the closed diagrams of the lifts (the maps of `𝒩` commuting with its two actions and with the
  passages);
* for a projection `k` of `𝒞` the cuts under `k`, the minimal projections of `𝒞` below `k`, are finitely many
  orthogonal central projections with the sum `k`, each in `𝒞`, and every element of `𝒞` is a scalar on each. -/
theorem lemma_15_72_iii_partC {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (R : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M)) :
    -- the finite test
    (∀ z : Fin k → ℂ, RegAlgCentral (frobRegAlg R) z →
      (InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O z ↔
        ∀ (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
          (positive := positive) (d := d) hpc), IsTwoLetterPart B.X → ∀ l r, O.sort l = false → O.sort r = true →
          (SymPlGH.Paper.numberedRightAct (frobRegAlg R)
              (frobRefPass R (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B)) z -
              leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
            (Codes.FrameChain.frameChainOf (shoreFamily M)
              (bundleFamily lxfer (partCFamily M xfer roots conj keep positive d hpc))
              (bundleMixed lxfer (partCFamily M xfer roots conj keep positive d hpc)) Cs O R).realizeMat
              (numTheta O.res (partBim M xfer roots conj keep positive d B) l r) = 0)) ∧
    -- a commutative algebra closed under adjoints
    (InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O
        (frobRegAlg R).unit ∧
      InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O 0 ∧
      (∀ z z', InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
          R O z →
        InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O z' →
        InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O
          (z + z')) ∧
      (∀ (c : ℂ) z, InNumberedC M xfer roots conj keep positive d lxfer
          (partCFamily M xfer roots conj keep positive d hpc) R O z →
        InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O
          (c • z)) ∧
      (∀ z z', InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
          R O z →
        InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O z' →
        InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O
          (regAlgProd (frobRegAlg R) z z')) ∧
      (∀ z, InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
          R O z →
        InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O
          (regAlgStar (frobRegAlg R) z) ∧
          leftMulR (frobRegAlg R) (regAlgStar (frobRegAlg R) z) = (leftMulR (frobRegAlg R) z)ᴴ) ∧
      (∀ z z', InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
          R O z →
        InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O z' →
        regAlgProd (frobRegAlg R) z z' = regAlgProd (frobRegAlg R) z' z)) ∧
    -- the two actions agree on `𝒩 ⊗ X`
    (∀ z, InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
        R O z →
      ∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) hpc,
        SymPlGH.Paper.numberedRightAct (frobRegAlg R)
            (frobRefPass R (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B)) z =
          leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B.L B.L ℂ)) ∧
    -- the closed diagrams of the lifts
    (∀ T : Matrix (Fin k) (Fin k) ℂ, (∀ a, T * leftMulR (frobRegAlg R) a = leftMulR (frobRegAlg R) a * T) →
      (∀ a, T * rightMulR (frobRegAlg R) a = rightMulR (frobRegAlg R) a * T) →
      (∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) hpc, IsTwoLetterPart B.X →
        MatrixPassNatural (R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B))
          (R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B)) T) →
      T = leftMulR (frobRegAlg R) (T *ᵥ (frobRegAlg R).unit) ∧
        InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O (T *ᵥ (frobRegAlg R).unit)) ∧
    -- the cuts under a projection of `𝒞`
    (∀ kk : Fin k → ℂ, InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O kk →
      regAlgStar (frobRegAlg R) kk = kk → regAlgProd (frobRegAlg R) kk kk = kk →
      ∃ S : Finset (Fin k → ℂ), (∀ e, e ∈ S ↔ IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O kk e) ∧
        kk = ∑ e ∈ S, e ∧ (∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → regAlgProd (frobRegAlg R) e e' = 0) ∧
        (∀ e ∈ S, ∀ z, InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O z →
          ∃ c : ℂ, regAlgProd (frobRegAlg R) e z = c • e)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := inNumberedC_algebra M xfer roots conj keep positive d lxfer
    (partCFamily M xfer roots conj keep positive d hpc) R O
  refine ⟨fun z hz => ?_, ⟨h1, h2, h3, h4, h5, h6, h7⟩, h8,
    fun T hl hr hp => closedDiagram_inNumberedC M xfer roots conj keep positive d lxfer _ R O T hl hr hp,
    fun kk hk hks hkk => numbered_cuts_under M xfer roots conj keep positive d lxfer _ R O hk hks hkk⟩
  unfold InNumberedC
  rw [lemma_15_72_iii_places M xfer roots conj keep positive d lxfer _ R O z hz]
  exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩

end SymPlGH.Paper.Section15Steps
