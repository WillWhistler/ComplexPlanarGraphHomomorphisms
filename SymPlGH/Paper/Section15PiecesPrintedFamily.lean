module

public import SymPlGH.Paper.Section15Lemma1572IIIPrinted
public import SymPlGH.Paper.Section15BundlesLabelsActDef
public import SymPlGH.Paper.Section13CompletionActions
public import SymPlGH.Paper.Section15BundlesGradeLabelObjects

/-!
# The pieces at the family of Lemma 15.67(a)

At the family of the label wires of the grades, the centre, `J` and `J′` with the coarse label wires
(`partCFamily`), with one numbering `𝒩` of the whole family adjoined (coordinates `Cs` and a resolution `R` of the
regular frame), over `ℂ`.

* `doubledCarrier`: the doubled wire `Vᵛ V` as a carrier of the family; `pieceSort`, the sort of the bundle of `J`;
  `pieceAction`, the action `υ_J` of the bundle of `J` on the doubled wire.
* `pieceProj R x`: **the projection `G = Θ_x` of a piece**, the opened projection of the numbered label `x` of `J` on
  `𝒩 ⊗ Vᵛ V`; the piece `Y` is its range.
* `numLeft R z`, `numRight R z`: the left and the right action of `z ∈ 𝒩` on `𝒩 ⊗ Vᵛ V`; `leftCut R z G = zG` and
  `rightCut R z G = Gz`, the cuts of `G` by `z` at the left and at the right end.
* `IsNumCentralProj`: a central projection of `𝒩`; `IsLeftEndProj`, `IsRightEndProj`: **the end projections** of a
  piece, the central projections of `𝒩` onto the simple summands that occur at its two ends, that is, the least
  central projections fixing it on that side (`leftEndProj` = `sp′`, `rightEndProj` = `sp`).
* `pieceAlgebra R G`: **the algebra of a piece**, the operators on the piece that commute with the right action;
  `cutPieceAlgebra R e G`, the algebra of the cut piece `eY`.
* `doubledWord n`, `pieceString R xs`: **a string of pieces**, the tensor product of the pieces `x₁, …, x_N`, one on
  each doubled wire of the string `(Vᵛ V)^N`, balanced over `𝒩` by the passage of `𝒩` through the doubled wire.

Paper: Section 15.4 (pieces, strings of pieces, the end projections and the algebra of a piece, after Lemma 15.17);
Lemma 15.72; Lemma 15.67.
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

/-! ### Least central projections in a regular algebra -/

section Least

variable {X : Type} [Fintype X] [DecidableEq X] (A : RegAlgebra X ℂ)

/-- A central projection of a regular algebra: a central self-adjoint idempotent. -/
def IsRegCentralProj (z : X → ℂ) : Prop :=
  RegAlgCentral A z ∧ regAlgProd A z z = z ∧ regAlgStar A z = z

variable {A}

theorem leftMulR_sub' (z z' : X → ℂ) : leftMulR A (z - z') = leftMulR A z - leftMulR A z' := by
  ext i b
  simp [leftMulR, mul_sub, Finset.sum_sub_distrib]

theorem rightMulR_sub' (z z' : X → ℂ) : rightMulR A (z - z') = rightMulR A z - rightMulR A z' := by
  ext i b
  simp [rightMulR, mul_sub, Finset.sum_sub_distrib]

theorem regAlgProd_eq_rightMulR (z z' : X → ℂ) : regAlgProd A z z' = rightMulR A z' *ᵥ z := by
  funext i
  simp only [regAlgProd, rightMulR, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem regAlgProd_unit_right (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (z : X → ℂ) : regAlgProd A z A.unit = z := by
  rw [regAlgProd_eq_rightMulR, rightMulR_unit' A hmu, Matrix.one_mulVec]

theorem eq_leftMulR_mulVec_unit (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (z : X → ℂ) : leftMulR A z *ᵥ A.unit = z := by
  rw [← regAlgProd_eq_leftMulR, regAlgProd_unit_right hmu]

theorem regAlgProd_comm_of_central {z y : X → ℂ} (hy : RegAlgCentral A y) :
    regAlgProd A y z = regAlgProd A z y := by
  rw [regAlgProd_eq_leftMulR, hy, ← regAlgProd_eq_rightMulR]

/-- The unit is a central projection. -/
theorem isRegCentralProj_unit (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0) :
    IsRegCentralProj A A.unit :=
  ⟨by unfold RegAlgCentral; rw [leftMulR_unit', rightMulR_unit' A hmu], regAlgProd_unit_right hmu _, by
    unfold regAlgStar; rw [leftMulR_unit', Matrix.conjTranspose_one, Matrix.one_mulVec]⟩

/-- **A least central projection** with a property closed under removing an annihilating part: for an additive cut
`c` with `c 1 = G`, there is a central projection `e` with `c e = G` below which every nonzero central projection
`y` has `c y ≠ 0`. It is chosen of least rank of `L_e`. -/
theorem exists_least_centralProj (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (hadj : ∀ x, (leftMulR A x)ᴴ = leftMulR A (regAlgStar A x))
    {n : Type} [Fintype n] [DecidableEq n] (c : (X → ℂ) → Matrix n n ℂ) (G : Matrix n n ℂ)
    (hsub : ∀ e y, c (e - y) = c e - c y) (hu : c A.unit = G) :
    ∃ e, IsRegCentralProj A e ∧ c e = G ∧
      ∀ y, IsRegCentralProj A y → regAlgProd A y e = y → c y = 0 → y = 0 := by
  classical
  let rk : (X → ℂ) → ℕ := fun e => Module.finrank ℂ (LinearMap.range (Matrix.toLin' (leftMulR A e)))
  have hex : ∃ m, ∃ e, IsRegCentralProj A e ∧ c e = G ∧ rk e = m :=
    ⟨_, A.unit, isRegCentralProj_unit hmu, hu, rfl⟩
  obtain ⟨e, he, hce, hrk⟩ := Nat.find_spec hex
  refine ⟨e, he, hce, fun y hy hye hcy => ?_⟩
  by_contra hy0
  have hL : ∀ x y, leftMulR A (regAlgProd A x y) = leftMulR A x * leftMulR A y :=
    fun x y => leftMulR_regAlgProd A hA x y
  have hproj : ∀ x, IsRegCentralProj A x → IsProjM (leftMulR A x) := fun x hx =>
    ⟨by rw [hadj, hx.2.2], by rw [← hL, hx.2.1]⟩
  have h1 : leftMulR A y * leftMulR A e = leftMulR A y := by rw [← hL, hye]
  have h2 : leftMulR A e * leftMulR A y = leftMulR A y := by
    rw [← hL, ← regAlgProd_comm_of_central hy.1, hye]
  have hee := (hproj e he).2
  have hyy := (hproj y hy).2
  set x := e - y with hx
  have hLx : leftMulR A x = leftMulR A e - leftMulR A y := leftMulR_sub' e y
  have hxx : leftMulR A x * leftMulR A x = leftMulR A x := by
    rw [hLx, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hee, h1, h2, hyy]
    abel
  have hxc : IsRegCentralProj A x := by
    refine ⟨?_, ?_, ?_⟩
    · unfold RegAlgCentral
      rw [hLx, rightMulR_sub', he.1, hy.1]
    · rw [← eq_leftMulR_mulVec_unit hmu (regAlgProd A x x), hL, hxx, eq_leftMulR_mulVec_unit hmu]
    · unfold regAlgStar
      rw [hLx, Matrix.conjTranspose_sub, (hproj e he).1, (hproj y hy).1, ← hLx, eq_leftMulR_mulVec_unit hmu]
  have hcx : c x = G := by rw [hx, hsub, hce, hcy, sub_zero]
  have hlt : rk x < rk e := by
    refine rank_lt_of_proj (hproj e he) (hproj x hxc) ?_ ?_ ?_
    · rw [hLx, Matrix.sub_mul, Matrix.mul_sub, hee, h1, h2]
    · rw [hLx, Matrix.sub_mul, hee, h1]
    · intro h
      apply hy0
      have : leftMulR A y = 0 := by
        have := congrArg (fun T => leftMulR A e - T) h
        simp only [hLx, sub_sub_cancel, sub_self] at this
        exact this
      rw [← eq_leftMulR_mulVec_unit hmu y, this, Matrix.zero_mulVec]
  have hmin := Nat.find_min hex (show rk x < Nat.find hex by rw [← hrk]; exact hlt)
  exact hmin ⟨x, hxc, hcx, rfl⟩

section Laws

variable (hA : A.Assoc) (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
  (hadj : ∀ x, (leftMulR A x)ᴴ = leftMulR A (regAlgStar A x))
include hA hmu hadj

/-- The left multiplication by a central projection is a projection. -/
theorem isProjM_leftMulR_of {x : X → ℂ} (hx : IsRegCentralProj A x) : IsProjM (leftMulR A x) :=
  ⟨by rw [hadj, hx.2.2], by rw [← leftMulR_regAlgProd A hA, hx.2.1]⟩

/-- A central element is determined by its left multiplication, and an element whose left multiplication is a
central projection's is a central projection: the criterion used below. -/
theorem isRegCentralProj_of_leftMulR {x : X → ℂ} (hc : leftMulR A x = rightMulR A x)
    (hxx : leftMulR A x * leftMulR A x = leftMulR A x) (hxs : (leftMulR A x)ᴴ = leftMulR A x) :
    IsRegCentralProj A x := by
  refine ⟨hc, ?_, ?_⟩
  · rw [← eq_leftMulR_mulVec_unit hmu (regAlgProd A x x), leftMulR_regAlgProd A hA, hxx, eq_leftMulR_mulVec_unit hmu]
  · unfold regAlgStar
    rw [hxs, eq_leftMulR_mulVec_unit hmu]

/-- The left multiplications by two central elements commute. -/
theorem leftMulR_comm_of_central {x y : X → ℂ} (hy : RegAlgCentral A y) :
    leftMulR A x * leftMulR A y = leftMulR A y * leftMulR A x := by
  rw [← leftMulR_regAlgProd A hA, ← leftMulR_regAlgProd A hA, regAlgProd_comm_of_central hy]

/-- **The difference of two central projections `y ≤ e` is a central projection.** -/
theorem isRegCentralProj_sub {e y : X → ℂ} (he : IsRegCentralProj A e) (hy : IsRegCentralProj A y)
    (hye : regAlgProd A y e = y) : IsRegCentralProj A (e - y) := by
  have h1 : leftMulR A y * leftMulR A e = leftMulR A y := by rw [← leftMulR_regAlgProd A hA, hye]
  have h2 : leftMulR A e * leftMulR A y = leftMulR A y := by
    rw [leftMulR_comm_of_central hA hmu hadj hy.1, h1]
  have hee := (isProjM_leftMulR_of hA hmu hadj he).2
  have hyy := (isProjM_leftMulR_of hA hmu hadj hy).2
  refine isRegCentralProj_of_leftMulR hA hmu hadj ?_ ?_ ?_
  · rw [leftMulR_sub', rightMulR_sub', he.1, hy.1]
  · rw [leftMulR_sub', Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hee, h1, h2, hyy]
    abel
  · rw [leftMulR_sub', Matrix.conjTranspose_sub, (isProjM_leftMulR_of hA hmu hadj he).1,
      (isProjM_leftMulR_of hA hmu hadj hy).1]

/-- **The product of two central projections is a central projection.** -/
theorem isRegCentralProj_prod {e e' : X → ℂ} (he : IsRegCentralProj A e) (he' : IsRegCentralProj A e') :
    IsRegCentralProj A (regAlgProd A e e') := by
  have hc := leftMulR_comm_of_central hA hmu hadj (x := e) he'.1
  have hee := (isProjM_leftMulR_of hA hmu hadj he).2
  have he'e' := (isProjM_leftMulR_of hA hmu hadj he').2
  refine isRegCentralProj_of_leftMulR hA hmu hadj ?_ ?_ ?_
  · rw [leftMulR_regAlgProd A hA, rightMulR_regAlgProd A hA, ← he.1, ← he'.1, hc]
  · rw [leftMulR_regAlgProd A hA, Matrix.mul_assoc, ← Matrix.mul_assoc (leftMulR A e'), ← hc, Matrix.mul_assoc,
      he'e', ← Matrix.mul_assoc, hee]
  · rw [leftMulR_regAlgProd A hA, Matrix.conjTranspose_mul, (isProjM_leftMulR_of hA hmu hadj he).1,
      (isProjM_leftMulR_of hA hmu hadj he').1, hc]

/-- **A least central projection is unique**, for a cut closed under products of the projections fixing `G`. -/
theorem least_centralProj_unique {n : Type} [Fintype n] [DecidableEq n] (c : (X → ℂ) → Matrix n n ℂ)
    (G : Matrix n n ℂ) (hsub : ∀ e y, c (e - y) = c e - c y)
    (hprod : ∀ e e', IsRegCentralProj A e → IsRegCentralProj A e' → c e = G → c e' = G → c (regAlgProd A e e') = G)
    {e e' : X → ℂ}
    (he : IsRegCentralProj A e ∧ c e = G ∧ ∀ y, IsRegCentralProj A y → regAlgProd A y e = y → c y = 0 → y = 0)
    (he' : IsRegCentralProj A e' ∧ c e' = G ∧ ∀ y, IsRegCentralProj A y → regAlgProd A y e' = y → c y = 0 → y = 0) :
    e = e' := by
  have key : ∀ {a b : X → ℂ},
      (IsRegCentralProj A a ∧ c a = G ∧ ∀ y, IsRegCentralProj A y → regAlgProd A y a = y → c y = 0 → y = 0) →
      (IsRegCentralProj A b ∧ c b = G) → a = regAlgProd A a b := by
    intro a b ha hb
    have hab := isRegCentralProj_prod hA hmu hadj ha.1 hb.1
    have hle : regAlgProd A (regAlgProd A a b) a = regAlgProd A a b := by
      rw [← eq_leftMulR_mulVec_unit hmu (regAlgProd A (regAlgProd A a b) a), leftMulR_regAlgProd A hA,
        leftMulR_regAlgProd A hA, Matrix.mul_assoc, leftMulR_comm_of_central hA hmu hadj (x := b) ha.1.1,
        ← Matrix.mul_assoc, (isProjM_leftMulR_of hA hmu hadj ha.1).2, ← leftMulR_regAlgProd A hA,
        eq_leftMulR_mulVec_unit hmu]
    have hy := isRegCentralProj_sub hA hmu hadj ha.1 hab hle
    have hya : regAlgProd A (a - regAlgProd A a b) a = a - regAlgProd A a b := by
      rw [← eq_leftMulR_mulVec_unit hmu (regAlgProd A (a - regAlgProd A a b) a), leftMulR_regAlgProd A hA,
        leftMulR_sub', Matrix.sub_mul, (isProjM_leftMulR_of hA hmu hadj ha.1).2, ← leftMulR_regAlgProd A hA, hle,
        ← leftMulR_sub', eq_leftMulR_mulVec_unit hmu]
    have h0 := ha.2.2 _ hy hya (by rw [hsub, ha.2.1, hprod a b ha.1 hb.1 ha.2.1 hb.2, sub_self])
    exact (sub_eq_zero.mp h0)
  have e1 := key he ⟨he'.1, he'.2.1⟩
  have e2 := key he' ⟨he.1, he.2.1⟩
  rw [e1]
  conv_rhs => rw [e2]
  exact (regAlgProd_comm_of_central he'.1.1).symm

end Laws

end Least

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

/-! ### The doubled wire and the action of `J` -/

/-- The sort of the bundle of `J` in the family of Lemma 15.67(a). -/
abbrev pieceSort : Bool ⊕ PartCIndex := Sum.inr (Sum.inr (Sum.inr true))

/-- **The doubled wire `Vᵛ V` as a carrier of the family** (Lemma 15.67): the coarse label wires pass it by their
passages through the legs and the bundles by `R̲_{X,Vᵛ V}`. -/
abbrev doubledCarrier : (Fp).Carrier (strType q [false, true]) :=
  jointLegCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) [false, true]

/-- **The action `υ_J` of the bundle of `J` on the doubled wire** (Lemma 15.68), read on the string of legs
`Vᵛ V`. -/
abbrev pieceAction :
    Matrix (strType q [false, true]) (((Fp).code pieceSort).H × strType q [false, true]) ℂ :=
  (bundlePairAct M xfer roots conj keep positive d hpc true).submatrix (fun p => (p.1, p.2.1))
    (Prod.map id fun p => (p.1, p.2.1))

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **The projection `G = Θ_x` of a piece** (Section 15.4; Lemma 15.17(a)): the opened projection, on
`𝒩 ⊗ Vᵛ V`, of the numbered label `x` of the bundle of `J`. The piece is its range. -/
def pieceProj (x : Cs.X pieceSort) :
    Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ :=
  R.openedProj pieceSort (pieceAction M xfer roots conj keep positive d lxfer hpc) x

/-! ### The two actions of `𝒩` and the cuts -/

/-- **The left action of `z ∈ 𝒩`** on `𝒩 ⊗ Vᵛ V`: `L_z ⊗ 1`. -/
def numLeft (z : Fin k → ℂ) :
    Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ :=
  leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)

/-- **The right action of `z ∈ 𝒩`** on `𝒩 ⊗ Vᵛ V`, through the passage of `𝒩` through the doubled wire. -/
def numRight (z : Fin k → ℂ) :
    Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ :=
  SymPlGH.Paper.numberedRightAct (frobRegAlg R)
    (frobRefPass R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) z

/-- **The cut `zG` of an operator by `z` at its left end.** -/
def leftCut (z : Fin k → ℂ)
    (G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ) :
    Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ :=
  numLeft M xfer roots conj keep positive d lxfer hpc R z * G

/-- **The cut `Gz` of an operator by `z` at its right end.** -/
def rightCut (z : Fin k → ℂ)
    (G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ) :
    Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ :=
  G * numRight M xfer roots conj keep positive d lxfer hpc R z

/-! ### The end projections -/

/-- **A central projection of `𝒩`**: a central self-adjoint idempotent. -/
def IsNumCentralProj (z : Fin k → ℂ) : Prop :=
  RegAlgCentral (frobRegAlg R) z ∧ regAlgProd (frobRegAlg R) z z = z ∧ regAlgStar (frobRegAlg R) z = z

/-- **The left end projection** `sp′` of a piece with the projection `G`: a central projection `e` of `𝒩` with
`eG = G`, below which no nonzero central projection annihilates `G` from the left: the projection onto the simple
summands of `𝒩` that occur at the left end. -/
def IsLeftEndProj (G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ)
    (e : Fin k → ℂ) : Prop :=
  IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e ∧
    leftCut M xfer roots conj keep positive d lxfer hpc R e G = G ∧
    ∀ y, IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R y → regAlgProd (frobRegAlg R) y e = y →
      leftCut M xfer roots conj keep positive d lxfer hpc R y G = 0 → y = 0

/-- **The right end projection** `sp` of a piece with the projection `G`: a central projection `e` of `𝒩` with
`Ge = G`, below which no nonzero central projection annihilates `G` from the right. -/
def IsRightEndProj (G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ)
    (e : Fin k → ℂ) : Prop :=
  IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e ∧
    rightCut M xfer roots conj keep positive d lxfer hpc R e G = G ∧
    ∀ y, IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R y → regAlgProd (frobRegAlg R) y e = y →
      rightCut M xfer roots conj keep positive d lxfer hpc R y G = 0 → y = 0

theorem numLeft_sub (e y : Fin k → ℂ) :
    numLeft M xfer roots conj keep positive d lxfer hpc R (e - y) = numLeft M xfer roots conj keep positive d lxfer hpc R e - numLeft M xfer roots conj keep positive d lxfer hpc R y := by
  unfold numLeft
  rw [leftMulR_sub']
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.kronecker_apply, sub_mul]

theorem numLeft_unit : numLeft M xfer roots conj keep positive d lxfer hpc R (frobRegAlg R).unit = 1 := by
  unfold numLeft
  rw [leftMulR_unit', Matrix.one_kronecker_one]

theorem numRight_sub (e y : Fin k → ℂ) :
    numRight M xfer roots conj keep positive d lxfer hpc R (e - y) = numRight M xfer roots conj keep positive d lxfer hpc R e - numRight M xfer roots conj keep positive d lxfer hpc R y := by
  ext p r
  simp [numRight, SymPlGH.Paper.numberedRightAct, mul_sub, Finset.sum_sub_distrib]

theorem numRight_unit : numRight M xfer roots conj keep positive d lxfer hpc R (frobRegAlg R).unit = 1 := by
  have hU := SymPlGH.Paper.cinv_mul_unitColsRight (frobRegAlg R)
    (frobRefPass R (doubledCarrier M xfer roots conj keep positive d lxfer hpc))
    (frobRefPass_unit R (doubledCarrier M xfer roots conj keep positive d lxfer hpc))
  ext ⟨i, y⟩ ⟨j, y'⟩
  have h : ∀ s, ∑ t, (frobRefPass R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)).cinv (s, y)
      (y', t) * (frobRegAlg R).unit t = if y = y' then (frobRegAlg R).unit s else 0 := by
    intro s
    have := congrFun (congrFun hU (s, y)) y'
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, SymPlGH.Paper.unitColsRight, SymPlGH.Paper.unitCols,
      Matrix.of_apply] at this
    simp only [mul_ite, mul_zero] at this
    rw [← this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp
  simp only [numRight, SymPlGH.Paper.numberedRightAct, Matrix.of_apply, h, Matrix.one_apply, Prod.mk.injEq]
  by_cases hy : y = y'
  · simp only [hy, ite_true, and_true]
    have := frobRegAlg_mul_unit R i j
    rw [← this]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp [hy]

/-- **The left end projection exists** (it is unique: `isLeftEndProj_unique`). -/
theorem exists_leftEndProj
    (G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ) :
    ∃ e, IsLeftEndProj M xfer roots conj keep positive d lxfer hpc R G e :=
  exists_least_centralProj (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) (frobRegAlg_leftMulR_adj R)
    (fun e => leftCut M xfer roots conj keep positive d lxfer hpc R e G) G
    (fun e y => by simp only [leftCut, numLeft_sub, Matrix.sub_mul])
    (by simp only [leftCut, numLeft_unit, Matrix.one_mul])

/-- **The right end projection exists** (it is unique: `isRightEndProj_unique`). -/
theorem exists_rightEndProj
    (G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ) :
    ∃ e, IsRightEndProj M xfer roots conj keep positive d lxfer hpc R G e :=
  exists_least_centralProj (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) (frobRegAlg_leftMulR_adj R)
    (fun e => rightCut M xfer roots conj keep positive d lxfer hpc R e G) G
    (fun e y => by simp only [rightCut, numRight_sub, Matrix.mul_sub])
    (by simp only [rightCut, numRight_unit, Matrix.mul_one])

/-- **The left end projection `sp′`** of a piece with the projection `G`. -/
def leftEndProj (G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ) :
    Fin k → ℂ :=
  Classical.choose (exists_leftEndProj M xfer roots conj keep positive d lxfer hpc R G)

/-- **The right end projection `sp`** of a piece with the projection `G`. -/
def rightEndProj (G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ) :
    Fin k → ℂ :=
  Classical.choose (exists_rightEndProj M xfer roots conj keep positive d lxfer hpc R G)

theorem leftEndProj_spec (G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ) :
    IsLeftEndProj M xfer roots conj keep positive d lxfer hpc R G (leftEndProj M xfer roots conj keep positive d lxfer hpc R G) :=
  Classical.choose_spec (exists_leftEndProj M xfer roots conj keep positive d lxfer hpc R G)

theorem rightEndProj_spec (G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ) :
    IsRightEndProj M xfer roots conj keep positive d lxfer hpc R G (rightEndProj M xfer roots conj keep positive d lxfer hpc R G) :=
  Classical.choose_spec (exists_rightEndProj M xfer roots conj keep positive d lxfer hpc R G)

theorem numRight_prod (z z' : Fin k → ℂ) :
    numRight M xfer roots conj keep positive d lxfer hpc R (regAlgProd (frobRegAlg R) z z') = numRight M xfer roots conj keep positive d lxfer hpc R z' * numRight M xfer roots conj keep positive d lxfer hpc R z := by
  have hP := frobRefPass_productLaw R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hU := frobRefPass_unit R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hL := passLeft_of_passMul (frobRegAlg R) _ hP
  have e := fun z => SymPlGH.Paper.passRightAct_eq_numbered (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R)
    _ hL hU z
  simp only [numRight, ← e]
  unfold SymPlGH.Evaluation.Odd.Record.passRightAct
  rw [rightMulR_regAlgProd _ (frobRegAlg_assoc R)]
  set Pp := frobRefPass R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hc : Pp.c * Pp.cinv = 1 := Pp.c_cinv
  have h1 : (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ
      (rightMulR (frobRegAlg R) z' * rightMulR (frobRegAlg R) z) =
      ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ rightMulR (frobRegAlg R) z') *
        ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ rightMulR (frobRegAlg R) z) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [h1]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Pp.c Pp.cinv, hc, Matrix.one_mul]

theorem numLeft_prod (z z' : Fin k → ℂ) :
    numLeft M xfer roots conj keep positive d lxfer hpc R (regAlgProd (frobRegAlg R) z z') = numLeft M xfer roots conj keep positive d lxfer hpc R z * numLeft M xfer roots conj keep positive d lxfer hpc R z' := by
  unfold numLeft
  rw [leftMulR_regAlgProd _ (frobRegAlg_assoc R), ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- **The left end projection is unique.** -/
theorem isLeftEndProj_unique
    {G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ} {e e' : Fin k → ℂ}
    (he : IsLeftEndProj M xfer roots conj keep positive d lxfer hpc R G e) (he' : IsLeftEndProj M xfer roots conj keep positive d lxfer hpc R G e') : e = e' :=
  least_centralProj_unique (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) (frobRegAlg_leftMulR_adj R)
    (fun e => leftCut M xfer roots conj keep positive d lxfer hpc R e G) G (fun e y => by simp only [leftCut, numLeft_sub, Matrix.sub_mul])
    (fun e e' _ _ h h' => by
      simp only [leftCut] at h h' ⊢
      rw [numLeft_prod, Matrix.mul_assoc, h', h]) he he'

/-- **The right end projection is unique.** -/
theorem isRightEndProj_unique
    {G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ} {e e' : Fin k → ℂ}
    (he : IsRightEndProj M xfer roots conj keep positive d lxfer hpc R G e) (he' : IsRightEndProj M xfer roots conj keep positive d lxfer hpc R G e') : e = e' :=
  least_centralProj_unique (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) (frobRegAlg_leftMulR_adj R)
    (fun e => rightCut M xfer roots conj keep positive d lxfer hpc R e G) G (fun e y => by simp only [rightCut, numRight_sub, Matrix.mul_sub])
    (fun e e' _ _ h h' => by
      simp only [rightCut] at h h' ⊢
      rw [numRight_prod, ← Matrix.mul_assoc, h', h]) he he'

theorem eq_leftEndProj
    {G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ} {e : Fin k → ℂ}
    (he : IsLeftEndProj M xfer roots conj keep positive d lxfer hpc R G e) : e = leftEndProj M xfer roots conj keep positive d lxfer hpc R G :=
  isLeftEndProj_unique M xfer roots conj keep positive d lxfer hpc R he (leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R G)

theorem eq_rightEndProj
    {G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ} {e : Fin k → ℂ}
    (he : IsRightEndProj M xfer roots conj keep positive d lxfer hpc R G e) : e = rightEndProj M xfer roots conj keep positive d lxfer hpc R G :=
  isRightEndProj_unique M xfer roots conj keep positive d lxfer hpc R he (rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R G)

/-! ### The algebra of a piece -/

/-- **The algebra of a piece** with the projection `G`: the operators on the piece (`GT = T = TG`) that commute with
the right action of `𝒩`. -/
def pieceAlgebra (G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ) :
    Set (Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ) :=
  {T | G * T = T ∧ T * G = T ∧
    ∀ z, T * numRight M xfer roots conj keep positive d lxfer hpc R z =
      numRight M xfer roots conj keep positive d lxfer hpc R z * T}

/-- **The algebra of the cut piece `eY`**: the algebra of the piece with the projection `eG`. -/
def cutPieceAlgebra (e : Fin k → ℂ)
    (G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ) :
    Set (Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ) :=
  pieceAlgebra M xfer roots conj keep positive d lxfer hpc R
    (leftCut M xfer roots conj keep positive d lxfer hpc R e G)

/-! ### Strings of pieces -/

/-- The string `(Vᵛ V)^n` of `n` doubled wires. -/
def doubledWord : ℕ → List Bool
  | 0 => []
  | n + 1 => [false, true] ++ doubledWord n

/-- The coordinates of `𝒩 ⊗ (Vᵛ V)^(n+1)` as `(𝒩 ⊗ Vᵛ V) ⊗ (Vᵛ V)^n`. -/
def doubledSplit (n : ℕ) :
    Fin k × strType q (doubledWord (n + 1)) ≃ (Fin k × strType q [false, true]) × strType q (doubledWord n) :=
  (Equiv.prodCongr (Equiv.refl _) (strAppendEquiv [false, true] (doubledWord n))).trans (Equiv.prodAssoc _ _ _).symm

/-- **An operator on `𝒩 ⊗ T` placed after a doubled wire**: carried past `Vᵛ V` by the passage `c` of `𝒩` through
the doubled wire, `(c^* ⊗ 1)(1 ⊗ X)(c ⊗ 1)` on `(𝒩 ⊗ Vᵛ V) ⊗ T`. -/
def afterDoubled {T : Type} [Fintype T] [DecidableEq T] (X : Matrix (Fin k × T) (Fin k × T) ℂ) :
    Matrix ((Fin k × strType q [false, true]) × T) ((Fin k × strType q [false, true]) × T) ℂ :=
  ((R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ ⊗ₖ (1 : Matrix T T ℂ)) *
    ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _)
      (Equiv.prodAssoc _ _ _) *
    (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) ⊗ₖ (1 : Matrix T T ℂ))

/-- **A string of pieces** (Section 15.4): the tensor product of the pieces with the labels `x₁, …, x_N`, one on each
doubled wire of `(Vᵛ V)^N`, balanced over `𝒩`: `G_{x₁} ⊗_𝒩 (G_{x₂} ⊗_𝒩 ⋯)`. -/
def pieceString : (xs : List (Cs.X pieceSort)) →
    Matrix (Fin k × strType q (doubledWord xs.length)) (Fin k × strType q (doubledWord xs.length)) ℂ
  | [] => 1
  | x :: xs =>
    ((pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ
        (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) *
      afterDoubled M xfer roots conj keep positive d lxfer hpc R (pieceString xs)).submatrix
      (doubledSplit xs.length) (doubledSplit xs.length)

/-! ### The chart of a piece -/

/-- **The bundle of `𝖠₀ = 𝔄 ⊗ 𝔄`** (Lemma 15.71): the juxtaposition of the bundle of the grade-zero algebra with
itself, an object on the string `𝖢 𝖢`. -/
abbrev zeroAlgPairBundle :
    BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d)
      hpc :=
  (gradeZeroAlgBundle M xfer roots conj keep positive d hpc).juxt (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)

/-- **The action of the lift of `𝖠₀` on the doubled wire** (Lemma 15.71), read on `Vᵛ V`: a coordinate
`w₁ ⊗ w₂` of `𝖢 𝖢` acts by `ŵ₁` on `Vᵛ` from the right and by `ŵ₂` on `V` from the left (the two actions of the
two summands on the two legs), carried by the lift as for `J` (`liftPairAct`). -/
abbrev chartAction :
    Matrix (strType q [false, true]) ((zeroAlgPairBundle M xfer roots conj keep positive d hpc).L ×
      strType q [false, true]) ℂ :=
  (liftPairAct (zeroAlgPairBundle M xfer roots conj keep positive d hpc).base
    (pairHatAct d true (zeroAlgPairBundle M xfer roots conj keep positive d hpc).X.incl)).submatrix
    (fun p => (p.1, p.2.1)) (Prod.map id fun p => (p.1, p.2.1))

/-- **The chart `ch` of a piece** (Lemma 15.71): for a piece with the projection `G` and a central projection `e`,
an element `a` of `𝒩 ⊗ 𝖠₀^♮` acts on the cut piece `eY` by the action of the lift of `𝖠₀`, with `𝒩` acting from
the left: `ch(a) = (eG) (Σ_{i,l} a_(i,l) (L_(e_i) ⊗ 1)(1 ⊗ act_l)) G`. -/
def pieceChart (e : Fin k → ℂ)
    (G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ)
    (a : Fin k × (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ) :
    Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ :=
  leftCut M xfer roots conj keep positive d lxfer hpc R e G *
    (∑ i, ∑ l, a (i, l) • (numLeft M xfer roots conj keep positive d lxfer hpc R (Pi.single i 1) *
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
        SymPlGH.Evaluation.Odd.Codes.placeSlice (chartAction M xfer roots conj keep positive d hpc) l))) * G

end SymPlGH.Paper.Section15Steps
