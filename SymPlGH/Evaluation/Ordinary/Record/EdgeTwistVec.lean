module

public import SymPlGH.Evaluation.Ordinary.EdgeOddGen
public import SymPlGH.Evaluation.Ordinary.FibreActSquare
public import SymPlGH.Evaluation.Ordinary.FibreStarAction
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionLines

/-!
# The image of the odd generator under the edge

See Lemma 17.20 and its proof.

Let an edge `E` of a graded module letter `Y` be even and unitary up to a nonzero scalar on the range of the read
projection `P`, and carry the right multiplication by the odd central generator `u` (`u ⋆ u = e`) to the left
multiplication by `v` after the grading: `E R_u = L_v Γ E`. When the left action of the strand on the rows of `Y` is
faithful, `v` is odd (`edgeImage_odd`: conjugating by `Γ`) and squares to minus the unit (`edgeImage_sq`: applying the
relation twice, `R_u R_u = R_e = P`). When moreover `E` carries the right multiplications by a family of homogeneous
elements `y_k` to the left multiplications by `z_k` after the grading to their degree, `L_v` commutes with every
`L_{z_k}` on the range of `P` (`edgeImage_comm`, when `u` commutes with the `y_k`), so `v` commutes with the span of the
products of the `z_k` with central block units; on a subset of the strand at a label that they span, `v` is central
(`edgeImage_central`; Lemma 17.20: `Ψ` is onto every receiving block). On the other side, `E
L_u = R_{v'} Γ E`, the same holds for `v'` with the right action faithful on the columns (`edgeImage'_odd`,
`edgeImage'_sq`, `edgeImage'_comm`, `edgeImage'_central`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Algebra.Super (gradingOp)
open scoped Matrix Kronecker

/-- **Cancelling an edge unitary up to a nonzero scalar on the range of a projection.** -/
theorem cancel_edge {n : Type} [Fintype n] [DecidableEq n] {E P X : Matrix n n ℂ} {κ : ℂ} (hκ : κ ≠ 0)
    (hEE : E * Eᴴ = κ • P) (h : X * E = 0) : X * P = 0 := by
  have h1 : X * (E * Eᴴ) = 0 := by rw [← Matrix.mul_assoc, h, Matrix.zero_mul]
  rw [hEE, Matrix.mul_smul] at h1
  exact (smul_eq_zero.mp h1).resolve_left hκ

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  {N Y : Word L} (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N) (Pr : F.homSpan Y Y)
  (hμ : μ.1 * (μ.1 ⊗ₖ (1 : Mat F.dim N N)) =
    μ.1 * ((1 : Mat F.dim N N) ⊗ₖ μ.1) * ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)))
  (act : F.homSpan (.tensor N Y) Y)
  (hact : act.1 * (μ.1 ⊗ₖ (1 : Mat F.dim Y Y)) =
    act.1 * ((1 : Mat F.dim N N) ⊗ₖ act.1) * ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim Y)))
  (hηP : act.1 * (η.1 ⊗ₖ (1 : Mat F.dim Y Y)) = Pr.1 * ofEquiv (Equiv.uniqueProd (Index F.dim Y) Unit))
  (ν : F.homSpan (.tensor Y N) Y)
  (hν : ν.1 * ((1 : Mat F.dim Y Y) ⊗ₖ μ.1) =
    ν.1 * (ν.1 ⊗ₖ (1 : Mat F.dim N N)) * (ofEquiv (Equiv.prodAssoc (Index F.dim Y) (Index F.dim N) (Index F.dim N)))ᴴ)
  (hηPν : ν.1 * ((1 : Mat F.dim Y Y) ⊗ₖ η.1) = Pr.1 * ofEquiv (Equiv.prodUnique (Index F.dim Y) Unit))
  (par : ∀ W a b, R.Idx W a b → ZMod 2)
  (hparMap : ∀ {X Y : Word L} (f : F.homSpan X Y) (a b : Lab),
    R.map f a b * gradingOp (par X a b) = gradingOp (par Y a b) * R.map f a b)
  (hparJ : ∀ (X Y : Word L) (a c b : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) (s t : ℂ),
    gradingOp (par X a b) *ᵥ x = s • x → gradingOp (par Y b c) *ᵥ y = t • y →
      gradingOp (par (.tensor X Y) a c) *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) =
        (s * t) • (R.J X Y a c *ᵥ relTensorVec b x y))
  (E : ∀ a c : Lab, Matrix (R.Idx Y a c) (R.Idx Y a c) ℂ) (κ : Lab → Lab → ℂ) (hκ : ∀ a c, κ a c ≠ 0)
  (hEE : ∀ a c, E a c * (E a c)ᴴ = κ a c • R.map Pr a c)
  (hEΓ : ∀ a c, gradingOp (par Y a c) * E a c = E a c * gradingOp (par Y a c))
  (u v : ∀ a : Lab, R.Idx N a a → ℂ) (hu : ∀ a, gradingOp (par N a a) *ᵥ u a = -u a)
  (hlaw : ∀ a c, E a c * R.rightMulMat ν (u c) a = R.leftMulMat act (v a) c * gradingOp (par Y a c) * E a c)
  (hfaith : ∀ a (w : R.Idx N a a → ℂ), (∀ c, R.leftMulMat act w c * R.map Pr a c = 0) → w = 0)

/-- The matrix of right multiplication by `-x` is the negated matrix. -/
theorem rightMulMat_neg {A : Word L} (ν' : F.homSpan (.tensor A N) A) {b : Lab} (x : R.Idx N b b → ℂ) (a : Lab) :
    R.rightMulMat ν' (-x) a = -R.rightMulMat ν' x a := by
  ext i j
  simp only [rightMulMat, rightMul, Matrix.of_apply, Matrix.neg_apply]
  rw [show -x = (-1 : ℂ) • x from (neg_one_smul ℂ x).symm, RegularFermionFibre.relTensorVec_smul_right, mulVec_smul,
    mulVec_smul, Pi.smul_apply, smul_eq_mul, neg_one_mul]

include hparMap hparJ in
/-- **The right multiplications of a graded fibre are graded** (`Γ R_x Γ = R_(Γ x)`). -/
theorem rightMulMat_grading {A : Word L} (ν' : F.homSpan (.tensor A N) A) {b : Lab} (x : R.Idx N b b → ℂ)
    (a : Lab) :
    gradingOp (par A a b) * R.rightMulMat ν' x a * gradingOp (par A a b) =
      R.rightMulMat ν' (gradingOp (par N b b) *ᵥ x) a := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, R.rightMulMat_mulVec, R.rightMulMat_mulVec, rightMul, rightMul,
    mulVec_mulVec (M := gradingOp (par A a b)), ← hparMap, ← mulVec_mulVec, R.gradingOp_J par hparJ,
    mulVec_mulVec (M := gradingOp (par A a b)) (N := gradingOp (par A a b)),
    SymPlGH.Algebra.Super.gradingOp_mul_self, one_mulVec]

include hparMap hparJ hκ hEE hEΓ hu hlaw hfaith in
/-- **The image of the odd generator under the edge is odd.** -/
theorem edgeImage_odd (a : Lab) : gradingOp (par N a a) *ᵥ v a = -v a := by
  have hz : gradingOp (par N a a) *ᵥ v a + v a = 0 := by
    refine hfaith a _ fun c => ?_
    set G := gradingOp (par Y a c)
    have hGG : G * G = 1 := SymPlGH.Algebra.Super.gradingOp_mul_self
    have hRu : G * R.rightMulMat ν (u c) a * G = -R.rightMulMat ν (u c) a := by
      rw [R.rightMulMat_grading par hparMap hparJ, hu c, R.rightMulMat_neg]
    have hLv : G * R.leftMulMat act (v a) c * G = R.leftMulMat act (gradingOp (par N a a) *ᵥ v a) c :=
      R.leftMulMat_grading par hparMap hparJ act (v a) c
    have hEG : E a c * G = G * E a c := (hEΓ a c).symm
    have hGP : G * R.map Pr a c = R.map Pr a c * G := (hparMap Pr a c).symm
    have h1 : -(E a c * R.rightMulMat ν (u c) a) =
        R.leftMulMat act (gradingOp (par N a a) *ᵥ v a) c * G * E a c := by
      calc -(E a c * R.rightMulMat ν (u c) a) = E a c * (G * R.rightMulMat ν (u c) a * G) := by
            rw [hRu, Matrix.mul_neg]
        _ = G * (E a c * R.rightMulMat ν (u c) a) * G := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hEG]; simp only [Matrix.mul_assoc]
        _ = (G * R.leftMulMat act (v a) c * G) * (E a c * G) := by
            rw [hlaw a c]; simp only [Matrix.mul_assoc]; rfl
        _ = _ := by rw [hLv, hEG, Matrix.mul_assoc]
    have h2 : (R.leftMulMat act (gradingOp (par N a a) *ᵥ v a) c + R.leftMulMat act (v a) c) * (G * E a c) = 0 := by
      rw [Matrix.add_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h1, ← hlaw a c, neg_add_cancel]
    have h3 := cancel_edge (hκ a c) (show (G * E a c) * (G * E a c)ᴴ = κ a c • R.map Pr a c by
      rw [Matrix.conjTranspose_mul, SymPlGH.Algebra.Super.gradingOp_herm, Matrix.mul_assoc,
        ← Matrix.mul_assoc (E a c), hEE, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hGP,
        Matrix.mul_assoc, hGG, Matrix.mul_one]) h2
    rw [R.leftMulMat_add]
    exact h3
  rw [add_eq_zero_iff_eq_neg] at hz
  exact hz

/-- The left multiplication by a difference is the difference of the left multiplications. -/
theorem leftMulMat_sub' {A : Word L} (μ' : F.homSpan (.tensor N A) A) {a : Lab} (x y : R.Idx N a a → ℂ) (b : Lab) :
    R.leftMulMat μ' (x - y) b = R.leftMulMat μ' x b - R.leftMulMat μ' y b := by
  rw [sub_eq_add_neg, R.leftMulMat_add, show -y = (-1 : ℂ) • y from (neg_one_smul ℂ y).symm, R.leftMulMat_smul,
    neg_one_smul, ← sub_eq_add_neg]

variable (hPE : ∀ a c, R.map Pr a c * E a c = E a c) (hEP : ∀ a c, E a c * R.map Pr a c = E a c)
  {Nu : ∀ a, (R.Idx N a a → ℂ) → Prop} (hcenU : ∀ a w, Nu a w → R.leftMul μ (u a) a w = R.leftMul μ w a (u a))
  (huu : ∀ a, R.leftMul μ (u a) a (u a) = R.unitVec η a)

include hparMap hparJ hEΓ hlaw in
/-- The left multiplication by the image passes the edge as the right multiplication by the generator after the
grading. -/
theorem edgeImage_pass (a c : Lab) :
    R.leftMulMat act (v a) c * E a c = E a c * R.rightMulMat ν (u c) a * gradingOp (par Y a c) := by
  have hGG : gradingOp (par Y a c) * gradingOp (par Y a c) = 1 := SymPlGH.Algebra.Super.gradingOp_mul_self
  rw [hlaw a c, Matrix.mul_assoc _ (E a c), ← hEΓ a c, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (gradingOp _),
    hGG, Matrix.mul_one]

include hparMap hparJ hκ hEE hEΓ hu hlaw hfaith hμ hν hηPν hact hηP hPE hEP huu in
/-- **The image of the odd generator under the edge squares to minus the unit.** -/
theorem edgeImage_sq (a : Lab) : R.leftMul μ (v a) a (v a) = -R.unitVec η a := by
  have hz : R.leftMul μ (v a) a (v a) + R.unitVec η a = 0 := by
    refine hfaith a _ fun c => ?_
    have hodd := R.edgeImage_odd Pr act ν par hparMap hparJ E κ hκ hEE hEΓ u v hu hlaw hfaith a
    have hGG : gradingOp (par Y a c) * gradingOp (par Y a c) = 1 := SymPlGH.Algebra.Super.gradingOp_mul_self
    have hLv : gradingOp (par Y a c) * R.leftMulMat act (v a) c * gradingOp (par Y a c) =
        -R.leftMulMat act (v a) c := by
      rw [R.leftMulMat_grading par hparMap hparJ act (v a) c, hodd,
        show -v a = (-1 : ℂ) • v a from (neg_one_smul ℂ (v a)).symm, R.leftMulMat_smul, neg_one_smul]
    have hRR : R.rightMulMat ν (u c) a * R.rightMulMat ν (u c) a = R.map Pr a c := by
      rw [R.rightMulMat_act_mul μ ν hν, huu c, R.rightMulMat_act_unit_proj η Pr ν hηPν a c]
    have h1 : E a c = -(R.leftMulMat act (v a) c * R.leftMulMat act (v a) c * E a c) := by
      calc E a c = E a c * (R.rightMulMat ν (u c) a * R.rightMulMat ν (u c) a) := by rw [hRR, hEP]
        _ = R.leftMulMat act (v a) c * (gradingOp (par Y a c) * R.leftMulMat act (v a) c *
              gradingOp (par Y a c)) * E a c := by
            rw [← Matrix.mul_assoc, hlaw a c, Matrix.mul_assoc _ (E a c), hlaw a c]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hLv, Matrix.mul_neg, Matrix.neg_mul]
    have h2 : (R.leftMulMat act (v a) c * R.leftMulMat act (v a) c + R.map Pr a c) * E a c = 0 := by
      rw [Matrix.add_mul, hPE, ← neg_neg (E a c)]
      nth_rewrite 2 [h1]
      rw [neg_neg, neg_neg, add_neg_cancel]
    have h3 := cancel_edge (hκ a c) (hEE a c) h2
    rw [R.leftMulMat_add, ← R.leftMulMat_act_mul μ act hact, R.leftMulMat_act_unit_proj η Pr act hηP a c]
    exact h3
  exact eq_neg_of_add_eq_zero_left hz

section Mirror

variable (v' : ∀ a : Lab, R.Idx N a a → ℂ)
  (hlaw' : ∀ a c, E a c * R.leftMulMat act (u a) c = R.rightMulMat ν (v' c) a * gradingOp (par Y a c) * E a c)
  (hfaith' : ∀ c (w : R.Idx N c c → ℂ), (∀ a, R.rightMulMat ν w a * R.map Pr a c = 0) → w = 0)

include hparMap hparJ hκ hEE hEΓ hu hlaw' hfaith' in
/-- **The image of the odd generator under the edge on the other side is odd.** -/
theorem edgeImage'_odd (c : Lab) : gradingOp (par N c c) *ᵥ v' c = -v' c := by
  have hz : gradingOp (par N c c) *ᵥ v' c + v' c = 0 := by
    refine hfaith' c _ fun a => ?_
    set G := gradingOp (par Y a c)
    have hGG : G * G = 1 := SymPlGH.Algebra.Super.gradingOp_mul_self
    have hLu : G * R.leftMulMat act (u a) c * G = -R.leftMulMat act (u a) c := by
      rw [R.leftMulMat_grading par hparMap hparJ act (u a) c, hu a,
        show -u a = (-1 : ℂ) • u a from (neg_one_smul ℂ (u a)).symm, R.leftMulMat_smul, neg_one_smul]
    have hRv : G * R.rightMulMat ν (v' c) a * G = R.rightMulMat ν (gradingOp (par N c c) *ᵥ v' c) a :=
      R.rightMulMat_grading par hparMap hparJ ν (v' c) a
    have hEG : E a c * G = G * E a c := (hEΓ a c).symm
    have hGP : G * R.map Pr a c = R.map Pr a c * G := (hparMap Pr a c).symm
    have h1 : -(E a c * R.leftMulMat act (u a) c) =
        R.rightMulMat ν (gradingOp (par N c c) *ᵥ v' c) a * G * E a c := by
      calc -(E a c * R.leftMulMat act (u a) c) = E a c * (G * R.leftMulMat act (u a) c * G) := by
            rw [hLu, Matrix.mul_neg]
        _ = G * (E a c * R.leftMulMat act (u a) c) * G := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hEG]; simp only [Matrix.mul_assoc]
        _ = (G * R.rightMulMat ν (v' c) a * G) * (E a c * G) := by
            rw [hlaw' a c]; simp only [Matrix.mul_assoc]; rfl
        _ = _ := by rw [hRv, hEG, Matrix.mul_assoc]
    have h2 : (R.rightMulMat ν (gradingOp (par N c c) *ᵥ v' c) a + R.rightMulMat ν (v' c) a) * (G * E a c) = 0 := by
      rw [Matrix.add_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h1, ← hlaw' a c, neg_add_cancel]
    have h3 := cancel_edge (hκ a c) (show (G * E a c) * (G * E a c)ᴴ = κ a c • R.map Pr a c by
      rw [Matrix.conjTranspose_mul, SymPlGH.Algebra.Super.gradingOp_herm, Matrix.mul_assoc,
        ← Matrix.mul_assoc (E a c), hEE, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hGP,
        Matrix.mul_assoc, hGG, Matrix.mul_one]) h2
    rw [TypedRecord.rightMulMat_add' R ν]
    exact h3
  rw [add_eq_zero_iff_eq_neg] at hz
  exact hz

include hparMap hparJ hEΓ hlaw' in
/-- The right multiplication by the image passes the edge as the left multiplication by the generator after the
grading. -/
theorem edgeImage'_pass (a c : Lab) :
    R.rightMulMat ν (v' c) a * E a c = E a c * R.leftMulMat act (u a) c * gradingOp (par Y a c) := by
  have hGG : gradingOp (par Y a c) * gradingOp (par Y a c) = 1 := SymPlGH.Algebra.Super.gradingOp_mul_self
  rw [hlaw' a c, Matrix.mul_assoc _ (E a c), ← hEΓ a c, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (gradingOp _),
    hGG, Matrix.mul_one]

include hparMap hparJ hκ hEE hEΓ hu hlaw' hfaith' hμ hν hηP hact hηPν hPE hEP huu in
/-- **The image of the odd generator under the edge on the other side squares to minus the unit.** -/
theorem edgeImage'_sq (c : Lab) : R.leftMul μ (v' c) c (v' c) = -R.unitVec η c := by
  have hz : R.leftMul μ (v' c) c (v' c) + R.unitVec η c = 0 := by
    refine hfaith' c _ fun a => ?_
    have hodd := R.edgeImage'_odd (Pr := Pr) (act := act) (ν := ν) (par := par) (hparMap := hparMap)
      (hparJ := hparJ) (E := E) (κ := κ) (hκ := hκ) (hEE := hEE) (hEΓ := hEΓ) (u := u) (hu := hu) (v' := v')
      (hlaw' := hlaw') (hfaith' := hfaith') c
    have hRv : gradingOp (par Y a c) * R.rightMulMat ν (v' c) a * gradingOp (par Y a c) =
        -R.rightMulMat ν (v' c) a := by
      rw [R.rightMulMat_grading par hparMap hparJ ν (v' c) a, hodd, R.rightMulMat_neg]
    have hLL : R.leftMulMat act (u a) c * R.leftMulMat act (u a) c = R.map Pr a c := by
      rw [R.leftMulMat_act_mul μ act hact, huu a, R.leftMulMat_act_unit_proj η Pr act hηP a c]
    have h1 : E a c = -(R.rightMulMat ν (v' c) a * R.rightMulMat ν (v' c) a * E a c) := by
      calc E a c = E a c * (R.leftMulMat act (u a) c * R.leftMulMat act (u a) c) := by rw [hLL, hEP]
        _ = R.rightMulMat ν (v' c) a * (gradingOp (par Y a c) * R.rightMulMat ν (v' c) a *
              gradingOp (par Y a c)) * E a c := by
            rw [← Matrix.mul_assoc, hlaw' a c, Matrix.mul_assoc _ (E a c), hlaw' a c]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hRv, Matrix.mul_neg, Matrix.neg_mul]
    have h2 : (R.rightMulMat ν (v' c) a * R.rightMulMat ν (v' c) a + R.map Pr a c) * E a c = 0 := by
      rw [Matrix.add_mul, hPE, ← neg_neg (E a c)]
      nth_rewrite 2 [h1]
      rw [neg_neg, neg_neg, add_neg_cancel]
    have h3 := cancel_edge (hκ a c) (hEE a c) h2
    rw [TypedRecord.rightMulMat_add' R ν, ← R.rightMulMat_act_mul μ ν hν, R.rightMulMat_act_unit_proj η Pr ν hηPν a c]
    exact h3
  exact eq_neg_of_add_eq_zero_left hz

end Mirror

section Family

variable {K : Type} (y z : K → ∀ a : Lab, R.Idx N a a → ℂ) (b : K → Bool)
  (hfam : ∀ k a c, E a c * R.rightMulMat ν (y k c) a =
    R.leftMulMat act (z k a) c * (if b k then gradingOp (par Y a c) else 1) * E a c)
  (hyp : ∀ k c, gradingOp (par N c c) *ᵥ y k c = if b k then -y k c else y k c) (hyN : ∀ k c, Nu c (y k c))

include hparMap hparJ hκ hEE hEΓ hu hlaw hfaith hμ hν hcenU hfam hyp hyN in
/-- **The left multiplication by the image of the generator commutes with the images of the family** on the range
of the read projection. -/
theorem edgeImage_comm (k : K) (a c : Lab) :
    R.leftMulMat act (v a) c * R.leftMulMat act (z k a) c * R.map Pr a c =
      R.leftMulMat act (z k a) c * R.leftMulMat act (v a) c * R.map Pr a c := by
  have hodd := R.edgeImage_odd Pr act ν par hparMap hparJ E κ hκ hEE hEΓ u v hu hlaw hfaith a
  have hpass := R.edgeImage_pass act ν par hparMap hparJ E hEΓ u v hlaw a c
  set G := gradingOp (par Y a c)
  have hGG : G * G = 1 := SymPlGH.Algebra.Super.gradingOp_mul_self
  have hGP : G * R.map Pr a c = R.map Pr a c * G := (hparMap Pr a c).symm
  have hEG : E a c * G = G * E a c := (hEΓ a c).symm
  have hRuy : R.rightMulMat ν (u c) a * R.rightMulMat ν (y k c) a =
      R.rightMulMat ν (y k c) a * R.rightMulMat ν (u c) a := by
    rw [R.rightMulMat_act_mul μ ν hν, R.rightMulMat_act_mul μ ν hν, hcenU c (y k c) (hyN k c)]
  have hGy : G * R.rightMulMat ν (y k c) a * G = if b k then -R.rightMulMat ν (y k c) a
      else R.rightMulMat ν (y k c) a := by
    rw [R.rightMulMat_grading par hparMap hparJ, hyp k c]
    split_ifs
    · exact R.rightMulMat_neg ν (y k c) a
    · rfl
  have hLvG : R.leftMulMat act (v a) c * G = -(G * R.leftMulMat act (v a) c) := by
    have h := R.leftMulMat_grading par hparMap hparJ act (v a) c
    rw [hodd, show -v a = (-1 : ℂ) • v a from (neg_one_smul ℂ (v a)).symm, R.leftMulMat_smul, neg_one_smul] at h
    calc R.leftMulMat act (v a) c * G = G * (G * R.leftMulMat act (v a) c * G) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hGG, Matrix.one_mul]
      _ = _ := by rw [h, Matrix.mul_neg]
  set Gb : Matrix _ _ ℂ := if b k then G else 1 with hGb
  have hGbGb : Gb * Gb = 1 := by rw [hGb]; split_ifs <;> simp [hGG]
  have hGbE : Gb * E a c = E a c * Gb := by rw [hGb]; split_ifs <;> simp [hEG]
  have hGbP : Gb * R.map Pr a c = R.map Pr a c * Gb := by rw [hGb]; split_ifs <;> simp [hGP]
  have hLvGb : R.leftMulMat act (v a) c * Gb = (if b k then -1 else 1 : ℂ) • (Gb * R.leftMulMat act (v a) c) := by
    rw [hGb]; split_ifs <;> simp [hLvG]
  have hGbRy : Gb * R.rightMulMat ν (y k c) a = (if b k then -1 else 1 : ℂ) • (R.rightMulMat ν (y k c) a * Gb) := by
    rw [hGb]
    split_ifs with hb
    · rw [hb] at hGy
      calc G * R.rightMulMat ν (y k c) a = G * R.rightMulMat ν (y k c) a * G * G := by
            rw [Matrix.mul_assoc _ G G, hGG, Matrix.mul_one]
        _ = _ := by simp only [hGy, ite_true, neg_one_smul, Matrix.neg_mul]
    · simp
  have hlawk : R.leftMulMat act (z k a) c * (Gb * E a c) = E a c * R.rightMulMat ν (y k c) a := by
    rw [hfam k a c, hGb, Matrix.mul_assoc]
  have hX : (R.leftMulMat act (v a) c * R.leftMulMat act (z k a) c -
      R.leftMulMat act (z k a) c * R.leftMulMat act (v a) c) * (Gb * E a c) = 0 := by
    have e1 : R.leftMulMat act (v a) c * R.leftMulMat act (z k a) c * (Gb * E a c) =
        E a c * R.rightMulMat ν (u c) a * G * R.rightMulMat ν (y k c) a := by
      rw [Matrix.mul_assoc, hlawk, ← Matrix.mul_assoc, hpass]
    have e2 : R.leftMulMat act (z k a) c * R.leftMulMat act (v a) c * (Gb * E a c) =
        (if b k then -1 else 1 : ℂ) • (E a c * R.rightMulMat ν (y k c) a * R.rightMulMat ν (u c) a * G) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ Gb, hLvGb, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc Gb,
        hpass]
      refine congrArg (HSMul.hSMul _) ?_
      calc R.leftMulMat act (z k a) c * (Gb * (E a c * R.rightMulMat ν (u c) a * G)) =
          R.leftMulMat act (z k a) c * (Gb * E a c) * R.rightMulMat ν (u c) a * G := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hlawk]
    have e3 : E a c * R.rightMulMat ν (u c) a * G * R.rightMulMat ν (y k c) a =
        (if b k then -1 else 1 : ℂ) • (E a c * R.rightMulMat ν (y k c) a * R.rightMulMat ν (u c) a * G) := by
      have hGy' : G * R.rightMulMat ν (y k c) a =
          (if b k then -1 else 1 : ℂ) • (R.rightMulMat ν (y k c) a * G) := by
        calc G * R.rightMulMat ν (y k c) a = G * R.rightMulMat ν (y k c) a * G * G := by
              rw [Matrix.mul_assoc _ G G, hGG, Matrix.mul_one]
          _ = _ := by rw [hGy]; split_ifs <;> simp
      rw [Matrix.mul_assoc _ G, hGy', Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_assoc (E a c), hRuy]
      simp only [Matrix.mul_assoc]
    rw [Matrix.sub_mul, e1, e2, e3, sub_self]
  have hXc := cancel_edge (hκ a c) (show (Gb * E a c) * (Gb * E a c)ᴴ = κ a c • R.map Pr a c by
    have hGbh : Gbᴴ = Gb := by rw [hGb]; split_ifs <;> simp [G, SymPlGH.Algebra.Super.gradingOp_herm]
    rw [Matrix.conjTranspose_mul, hGbh, Matrix.mul_assoc, ← Matrix.mul_assoc (E a c), hEE, Matrix.smul_mul,
      Matrix.mul_smul, ← Matrix.mul_assoc, hGbP, Matrix.mul_assoc, hGbGb, Matrix.mul_one]) hX
  rw [Matrix.sub_mul, sub_eq_zero] at hXc
  exact hXc

include hparMap hparJ hκ hEE hEΓ hu hlaw hfaith hμ hν hcenU hfam hyp hyN hact in
/-- **The image of the odd generator is central on the vectors of a subset of the strand at a label spanned by the
images of the family multiplied by central block units.** -/
theorem edgeImage_central (a : Lab) {Kz : Type} (zm : Kz → Matrix (R.Idx N a a) (R.Idx N a a) ℂ)
    (zb : Kz → R.Idx N a a → ℂ)
    (hZ : ∀ l c (x : R.Idx N a a → ℂ),
      R.leftMulMat act (zm l *ᵥ x) c = R.leftMulMat act x c * R.leftMulMat act (zb l) c)
    (hzc : ∀ l c (x : R.Idx N a a → ℂ), Nu a x →
      R.leftMulMat act (zb l) c * R.leftMulMat act x c = R.leftMulMat act x c * R.leftMulMat act (zb l) c)
    (hzN : ∀ k, Nu a (z k a)) (hvN : Nu a (v a))
    (hspan : ∀ w : R.Idx N a a → ℂ, Nu a w →
      w ∈ Submodule.span ℂ (Set.range fun p : K × Kz => zm p.2 *ᵥ z p.1 a))
    (x : R.Idx N a a → ℂ) (hx : Nu a x) : R.leftMul μ (v a) a x = R.leftMul μ x a (v a) := by
  have hC : ∀ w ∈ Submodule.span ℂ (Set.range fun p : K × Kz => zm p.2 *ᵥ z p.1 a), ∀ c,
      R.leftMulMat act (v a) c * R.leftMulMat act w c * R.map Pr a c =
        R.leftMulMat act w c * R.leftMulMat act (v a) c * R.map Pr a c := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨k, l⟩, rfl⟩ := hw
      intro c
      have hk := R.edgeImage_comm (μ := μ) (hμ := hμ) (act := act) (Pr := Pr) (ν := ν) (hν := hν) (par := par)
        (hparMap := hparMap) (hparJ := hparJ) (E := E) (κ := κ) (hκ := hκ) (hEE := hEE) (hEΓ := hEΓ) (u := u)
        (v := v) (hu := hu) (hlaw := hlaw) (hfaith := hfaith) (hcenU := hcenU) (y := y) (z := z) (b := b)
        (hfam := hfam) (hyp := hyp) (hyN := hyN) k a c
      simp only
      rw [hZ]
      calc R.leftMulMat act (v a) c * (R.leftMulMat act (z k a) c * R.leftMulMat act (zb l) c) * R.map Pr a c =
               R.leftMulMat act (zb l) c * (R.leftMulMat act (v a) c * R.leftMulMat act (z k a) c * R.map Pr a c) := by
            rw [← hzc l c (z k a) (hzN k),
              ← mul_assoc (R.leftMulMat act (v a) c) (R.leftMulMat act (zb l) c) (R.leftMulMat act (z k a) c),
              ← hzc l c (v a) hvN]
            simp only [Matrix.mul_assoc]
        _ = R.leftMulMat act (zb l) c * (R.leftMulMat act (z k a) c * R.leftMulMat act (v a) c * R.map Pr a c)
                   := by rw [hk]
        _ = R.leftMulMat act (z k a) c * R.leftMulMat act (zb l) c * R.leftMulMat act (v a) c * R.map Pr a c := by
            rw [
              ← mul_assoc (R.leftMulMat act (zb l) c)
                (R.leftMulMat act (z k a) c * R.leftMulMat act (v a) c) (R.map Pr a c),
              ← mul_assoc (R.leftMulMat act (zb l) c) (R.leftMulMat act (z k a) c) (R.leftMulMat act (v a) c),
              hzc l c (z k a) (hzN k)]
    | zero => intro c; simp [R.leftMulMat_zero]
    | add w₁ w₂ _ _ h₁ h₂ =>
      intro c
      simp only [R.leftMulMat_add, Matrix.mul_add, Matrix.add_mul, h₁ c, h₂ c]
    | smul r w _ h =>
      intro c
      simp only [R.leftMulMat_smul, Matrix.mul_smul, Matrix.smul_mul, h c]
  have hz : R.leftMul μ (v a) a x - R.leftMul μ x a (v a) = 0 := by
    refine hfaith a _ fun c => ?_
    rw [R.leftMulMat_sub', ← R.leftMulMat_act_mul μ act hact, ← R.leftMulMat_act_mul μ act hact, Matrix.sub_mul,
      hC x (hspan x hx) c, sub_self]
  exact sub_eq_zero.mp hz

end Family

section MirrorFamily

variable (v' : ∀ a : Lab, R.Idx N a a → ℂ)
  (hlaw' : ∀ a c, E a c * R.leftMulMat act (u a) c = R.rightMulMat ν (v' c) a * gradingOp (par Y a c) * E a c)
  (hfaith' : ∀ c (w : R.Idx N c c → ℂ), (∀ a, R.rightMulMat ν w a * R.map Pr a c = 0) → w = 0)
  {K : Type} (y z : K → ∀ a : Lab, R.Idx N a a → ℂ) (b : K → Bool)
  (hfam' : ∀ k a c, E a c * R.leftMulMat act (y k a) c =
    R.rightMulMat ν (z k c) a * (if b k then gradingOp (par Y a c) else 1) * E a c)
  (hyp : ∀ k a, gradingOp (par N a a) *ᵥ y k a = if b k then -y k a else y k a) (hyN : ∀ k a, Nu a (y k a))

/-- The matrix of right multiplication is additive over differences. -/
theorem rightMulMat_sub'' {A : Word L} (ν' : F.homSpan (.tensor A N) A) {c : Lab} (x w : R.Idx N c c → ℂ) (a : Lab) :
    R.rightMulMat ν' (x - w) a = R.rightMulMat ν' x a - R.rightMulMat ν' w a := by
  rw [sub_eq_add_neg, TypedRecord.rightMulMat_add' R ν', R.rightMulMat_neg, ← sub_eq_add_neg]

include hparMap hparJ hκ hEE hEΓ hu hlaw' hfaith' hμ hact hcenU hfam' hyp hyN in
/-- **The right multiplication by the image of the generator on the other side commutes with the images of the
family** on the range of the read projection. -/
theorem edgeImage'_comm (k : K) (a c : Lab) :
    R.rightMulMat ν (v' c) a * R.rightMulMat ν (z k c) a * R.map Pr a c =
      R.rightMulMat ν (z k c) a * R.rightMulMat ν (v' c) a * R.map Pr a c := by
  have hodd := R.edgeImage'_odd (Pr := Pr) (act := act) (ν := ν) (par := par) (hparMap := hparMap)
    (hparJ := hparJ) (E := E) (κ := κ) (hκ := hκ) (hEE := hEE) (hEΓ := hEΓ) (u := u) (hu := hu) (v' := v')
    (hlaw' := hlaw') (hfaith' := hfaith') c
  have hpass := R.edgeImage'_pass act ν par hparMap hparJ E hEΓ u v' hlaw' a c
  set G := gradingOp (par Y a c)
  have hGG : G * G = 1 := SymPlGH.Algebra.Super.gradingOp_mul_self
  have hGP : G * R.map Pr a c = R.map Pr a c * G := (hparMap Pr a c).symm
  have hEG : E a c * G = G * E a c := (hEΓ a c).symm
  have hLuy : R.leftMulMat act (u a) c * R.leftMulMat act (y k a) c =
      R.leftMulMat act (y k a) c * R.leftMulMat act (u a) c := by
    rw [R.leftMulMat_act_mul μ act hact, R.leftMulMat_act_mul μ act hact, hcenU a (y k a) (hyN k a)]
  have hGy : G * R.leftMulMat act (y k a) c * G = if b k then -R.leftMulMat act (y k a) c
      else R.leftMulMat act (y k a) c := by
    rw [R.leftMulMat_grading par hparMap hparJ act (y k a) c, hyp k a]
    split_ifs
    · rw [show -y k a = (-1 : ℂ) • y k a from (neg_one_smul ℂ (y k a)).symm, R.leftMulMat_smul, neg_one_smul]
    · rfl
  have hRvG : R.rightMulMat ν (v' c) a * G = -(G * R.rightMulMat ν (v' c) a) := by
    have h := R.rightMulMat_grading par hparMap hparJ ν (v' c) a
    rw [hodd, R.rightMulMat_neg] at h
    calc R.rightMulMat ν (v' c) a * G = G * (G * R.rightMulMat ν (v' c) a * G) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hGG, Matrix.one_mul]
      _ = _ := by rw [h, Matrix.mul_neg]
  set Gb : Matrix _ _ ℂ := if b k then G else 1 with hGb
  have hGbGb : Gb * Gb = 1 := by rw [hGb]; split_ifs <;> simp [hGG]
  have hGbP : Gb * R.map Pr a c = R.map Pr a c * Gb := by rw [hGb]; split_ifs <;> simp [hGP]
  have hRvGb : R.rightMulMat ν (v' c) a * Gb = (if b k then -1 else 1 : ℂ) • (Gb * R.rightMulMat ν (v' c) a) := by
    rw [hGb]; split_ifs <;> simp [hRvG]
  have hlawk : R.rightMulMat ν (z k c) a * (Gb * E a c) = E a c * R.leftMulMat act (y k a) c := by
    rw [hfam' k a c, hGb, Matrix.mul_assoc]
  have hX : (R.rightMulMat ν (v' c) a * R.rightMulMat ν (z k c) a -
      R.rightMulMat ν (z k c) a * R.rightMulMat ν (v' c) a) * (Gb * E a c) = 0 := by
    have e1 : R.rightMulMat ν (v' c) a * R.rightMulMat ν (z k c) a * (Gb * E a c) =
        E a c * R.leftMulMat act (u a) c * G * R.leftMulMat act (y k a) c := by
      rw [Matrix.mul_assoc, hlawk, ← Matrix.mul_assoc, hpass]
    have e2 : R.rightMulMat ν (z k c) a * R.rightMulMat ν (v' c) a * (Gb * E a c) =
        (if b k then -1 else 1 : ℂ) • (E a c * R.leftMulMat act (y k a) c * R.leftMulMat act (u a) c * G) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ Gb, hRvGb, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc Gb,
        hpass]
      refine congrArg (HSMul.hSMul _) ?_
      calc R.rightMulMat ν (z k c) a * (Gb * (E a c * R.leftMulMat act (u a) c * G)) =
          R.rightMulMat ν (z k c) a * (Gb * E a c) * R.leftMulMat act (u a) c * G := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hlawk]
    have e3 : E a c * R.leftMulMat act (u a) c * G * R.leftMulMat act (y k a) c =
        (if b k then -1 else 1 : ℂ) • (E a c * R.leftMulMat act (y k a) c * R.leftMulMat act (u a) c * G) := by
      have hGy' : G * R.leftMulMat act (y k a) c =
          (if b k then -1 else 1 : ℂ) • (R.leftMulMat act (y k a) c * G) := by
        calc G * R.leftMulMat act (y k a) c = G * R.leftMulMat act (y k a) c * G * G := by
              rw [Matrix.mul_assoc _ G G, hGG, Matrix.mul_one]
          _ = _ := by rw [hGy]; split_ifs <;> simp
      rw [Matrix.mul_assoc _ G, hGy', Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_assoc (E a c), hLuy]
      simp only [Matrix.mul_assoc]
    rw [Matrix.sub_mul, e1, e2, e3, sub_self]
  have hXc := cancel_edge (hκ a c) (show (Gb * E a c) * (Gb * E a c)ᴴ = κ a c • R.map Pr a c by
    have hGbh : Gbᴴ = Gb := by rw [hGb]; split_ifs <;> simp [G, SymPlGH.Algebra.Super.gradingOp_herm]
    rw [Matrix.conjTranspose_mul, hGbh, Matrix.mul_assoc, ← Matrix.mul_assoc (E a c), hEE, Matrix.smul_mul,
      Matrix.mul_smul, ← Matrix.mul_assoc, hGbP, Matrix.mul_assoc, hGbGb, Matrix.mul_one]) hX
  rw [Matrix.sub_mul, sub_eq_zero] at hXc
  exact hXc

include hparMap hparJ hκ hEE hEΓ hu hlaw' hfaith' hμ hν hact hcenU hfam' hyp hyN in
/-- **The image of the odd generator on the other side is central on the vectors of a subset of the strand at a label
spanned by the images of the family multiplied by central block units.** -/
theorem edgeImage'_central (c : Lab) {Kz : Type} (zm : Kz → Matrix (R.Idx N c c) (R.Idx N c c) ℂ)
    (zb : Kz → R.Idx N c c → ℂ)
    (hZ : ∀ l a (x : R.Idx N c c → ℂ), Nu c x →
      R.rightMulMat ν (zm l *ᵥ x) a = R.rightMulMat ν x a * R.rightMulMat ν (zb l) a)
    (hzc : ∀ l a (x : R.Idx N c c → ℂ), Nu c x →
      R.rightMulMat ν (zb l) a * R.rightMulMat ν x a = R.rightMulMat ν x a * R.rightMulMat ν (zb l) a)
    (hzN : ∀ k, Nu c (z k c)) (hvN : Nu c (v' c))
    (hspan : ∀ w : R.Idx N c c → ℂ, Nu c w →
      w ∈ Submodule.span ℂ (Set.range fun p : K × Kz => zm p.2 *ᵥ z p.1 c))
    (x : R.Idx N c c → ℂ) (hx : Nu c x) : R.leftMul μ (v' c) c x = R.leftMul μ x c (v' c) := by
  have hC : ∀ w ∈ Submodule.span ℂ (Set.range fun p : K × Kz => zm p.2 *ᵥ z p.1 c), ∀ a,
      R.rightMulMat ν (v' c) a * R.rightMulMat ν w a * R.map Pr a c =
        R.rightMulMat ν w a * R.rightMulMat ν (v' c) a * R.map Pr a c := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨k, l⟩, rfl⟩ := hw
      intro a
      have hk := R.edgeImage'_comm (μ := μ) (hμ := hμ) (act := act) (hact := hact) (Pr := Pr) (ν := ν)
        (par := par) (hparMap := hparMap) (hparJ := hparJ) (E := E) (κ := κ) (hκ := hκ) (hEE := hEE) (hEΓ := hEΓ)
        (u := u) (hu := hu) (hcenU := hcenU) (v' := v') (hlaw' := hlaw') (hfaith' := hfaith') (y := y) (z := z)
        (b := b) (hfam' := hfam') (hyp := hyp) (hyN := hyN) k a c
      simp only
      rw [hZ l a (z k c) (hzN k)]
      calc R.rightMulMat ν (v' c) a * (R.rightMulMat ν (z k c) a * R.rightMulMat ν (zb l) a) * R.map Pr a c =
               R.rightMulMat ν (zb l) a * (R.rightMulMat ν (v' c) a * R.rightMulMat ν (z k c) a * R.map Pr a c) := by
            rw [← hzc l a (z k c) (hzN k),
              ← mul_assoc (R.rightMulMat ν (v' c) a) (R.rightMulMat ν (zb l) a) (R.rightMulMat ν (z k c) a),
              ← hzc l a (v' c) hvN]
            simp only [Matrix.mul_assoc]
        _ = R.rightMulMat ν (zb l) a * (R.rightMulMat ν (z k c) a * R.rightMulMat ν (v' c) a * R.map Pr a c)
                   := by rw [hk]
        _ = R.rightMulMat ν (z k c) a * R.rightMulMat ν (zb l) a * R.rightMulMat ν (v' c) a * R.map Pr a c := by
            rw [
              ← mul_assoc (R.rightMulMat ν (zb l) a)
                (R.rightMulMat ν (z k c) a * R.rightMulMat ν (v' c) a) (R.map Pr a c),
              ← mul_assoc (R.rightMulMat ν (zb l) a) (R.rightMulMat ν (z k c) a) (R.rightMulMat ν (v' c) a),
              hzc l a (z k c) (hzN k)]
    | zero =>
      intro a
      rw [show (0 : R.Idx N c c → ℂ) = (0 : ℂ) • (0 : R.Idx N c c → ℂ) from (zero_smul ℂ _).symm,
        TypedRecord.rightMulMat_smul' R ν]
      simp
    | add w₁ w₂ _ _ h₁ h₂ =>
      intro a
      simp only [TypedRecord.rightMulMat_add' R ν, Matrix.mul_add, Matrix.add_mul, h₁ a, h₂ a]
    | smul r w _ h =>
      intro a
      simp only [TypedRecord.rightMulMat_smul' R ν, Matrix.mul_smul, Matrix.smul_mul, h a]
  have hz : R.leftMul μ x c (v' c) - R.leftMul μ (v' c) c x = 0 := by
    refine hfaith' c _ fun a => ?_
    rw [R.rightMulMat_sub'' ν, ← R.rightMulMat_act_mul μ ν hν, ← R.rightMulMat_act_mul μ ν hν, Matrix.sub_mul,
      hC x (hspan x hx) a, sub_self]
  exact (sub_eq_zero.mp hz).symm

end MirrorFamily

end RegularFibre

end SymPlGH.Evaluation.Ordinary
