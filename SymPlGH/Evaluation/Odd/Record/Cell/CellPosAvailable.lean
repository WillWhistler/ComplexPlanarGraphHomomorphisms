module

public import SymPlGH.Evaluation.Odd.Record.FrobFusedRoot
public import SymPlGH.Evaluation.Odd.Record.FrobFrameCups
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreRanges
public import SymPlGH.Evaluation.Odd.Record.FrobRangesSum

/-!
# The copied-point pattern of the extended frame is an available projection

Lemma 13.19 (the regular frame: the function algebra on all tuples, the squared norm of `1_K` counting the
regular lists; opened points: the images `γ_x(e_h)` of the points of a code at its slots), Lemma 13.27 (`α_g γ_i =
γ_(g i)`), Lemma 15.17 (the index `c` records the chosen slots, the cuts by `z` the positions of the
distinguished points; available projections), Theorem 15.1.

At a resolution `R` of the regular frame of a family of Frobenius codes, the image of a point `h` of the code of a sort
`s` at a place `x` (`FrameResolution.copyImage`) is the compression of the slot state `γ_x(e_h)`
(`copyImage_eq`). Hence:

* the compressed product of two compressions is the compression of the regular product (`vecProd_compress_frame`);
* the images of two points at two places commute when the crossing of their codes passes the pair of points as the
  literal exchange (`vecProd_copyImage_comm`), the slot embeddings commuting through the crossings Lemma 13.19;
* the image of a point of a COPY code is idempotent (`vecProd_copyImage_self`), the slot embedding being
  multiplicative;
* the images of one point at all the places of its sort sum to the unit (`sum_copyImage_places`), the slot
  permutations move them (`FrameResolution.α_mulVec_copyImage`) and act by injective algebra automorphisms
  (`frame_α_mulVec_vecProd`, `frame_α_mulVec_injective`); so every image of a point of a COPY code is nonzero
  (`copyImage_ne_zero`) and so is the product of the images of two points at two places of different sorts
  (`vecProd_copyImage_ne_zero`): a nonzero term of the sum over the places of the second sort is carried to any other
  place by a slot permutation of that sort alone;
* the product of two commuting idempotents is idempotent (`vecProd_idem_of_comm`), from the associativity of the
  frame (`vecProd_assoc_of`).

For a family placed by ranges, the image of a point whose state is a member at the chart of its code is an actual
element of the frame (`CodeRanges.copyImage_rangeFrameAct`): the slot embedding of the point in the full frame is a
member (`CodeRanges.gmatFull_mem`).

At a placement of the new codes, the copied points of the two outer codes have member states
(`FrobNewCodes.Placement.familyRanges_refPoint_mem`), and the copied-point pattern at a place of each outer sort
(`FrobNewCodes.copiedPointPattern`, the product of the images of the copied points of `O_L` and `O_R`) is idempotent,
zero or
actual, nonzero, with algebraic entries in algebraic coordinates; it is an available projection of the frame when it
is central (`FrobNewCodes.Placement.copiedPointPattern_frameAvailable`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Record.Direct (copyProduct emptyChart)
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Odd.Typed SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open SymPlGH.Evaluation.Frames (ResolvedFrame)
open scoped Matrix Kronecker

/-! ### Point states -/

/-- **The state of a point of a code**: the indicator column of the point. -/
def pointCol (K : FrobCode) (h : K.H) : Matrix K.H Unit ℂ := Matrix.of fun d _ => if d = h then 1 else 0

/-- **A column of a matrix is the matrix applied to the state of the point.** -/
theorem colAt_eq_mul_pointCol {I : Type} [Fintype I] {K : FrobCode} (N : Matrix I K.H ℂ) (h : K.H) :
    colAt N h = N * pointCol K h := by
  ext i u
  simp [colAt, pointCol, Matrix.mul_apply]

/-- **A crossing passing a pair of points as the literal exchange** carries the tensor of their states to the
exchanged tensor. -/
theorem mul_pointCol_kronecker {K K' : FrobCode} {T : Matrix (K'.H × K.H) (K.H × K'.H) ℂ} {h : K.H} {h' : K'.H}
    (hT : ∀ p, T p (h, h') = if p = (h', h) then 1 else 0) :
    T * (pointCol K h ⊗ₖ pointCol K' h') = pointCol K' h' ⊗ₖ pointCol K h := by
  ext ⟨p₁, p₂⟩ ⟨u₁, u₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single h (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [pointCol, ha])
    (fun hh => absurd (Finset.mem_univ h) hh)]
  rw [Finset.sum_eq_single h' (fun b _ hb => by simp [pointCol, hb]) (fun hh => absurd (Finset.mem_univ h') hh)]
  simp only [pointCol, Matrix.kroneckerMap_apply, Matrix.of_apply, hT]
  by_cases h1 : p₁ = h' <;> by_cases h2 : p₂ = h <;> simp [h1, h2]

/-- **The COPY product of a point state with itself is the point state.** -/
theorem copyProduct_mul_pointCol {X : Type} [Fintype X] [DecidableEq X] (h : X) :
    copyProduct X * ((Matrix.of fun d (_ : Unit) => if d = h then (1 : ℂ) else 0) ⊗ₖ
      (Matrix.of fun d (_ : Unit) => if d = h then (1 : ℂ) else 0)) =
      Matrix.of fun d (_ : Unit × Unit) => if d = h then (1 : ℂ) else 0 := by
  ext x u
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single h (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [ha])
    (fun hh => absurd (Finset.mem_univ h) hh)]
  rw [Finset.sum_eq_single h (fun b _ hb => by simp [hb]) (fun hh => absurd (Finset.mem_univ h) hh)]
  by_cases hx : h = x
  · subst hx; simp [copyProduct]
  · simp [copyProduct, hx, Ne.symm hx]

/-! ### Products on vectors -/

/-- **A product on vectors is the left multiplication applied to the second factor.** -/
theorem vecProd_eq_leftMulM_mulVec {k : ℕ} (m : Matrix (Fin k) (Fin k × Fin k) ℂ) (a b : Fin k → ℂ) :
    vecProd m a b = leftMulM m a *ᵥ b := by
  funext i
  simp only [vecProd, leftMulM, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- **The left multiplication by a product is the product of the left multiplications**, for an associative product.
-/
theorem leftMulM_vecProd_of {k : ℕ} {m : Matrix (Fin k) (Fin k × Fin k) ℂ}
    (hm : ∀ i a b c, ∑ t, m i (t, c) * m t (a, b) = ∑ t, m i (a, t) * m t (b, c)) (x y : Fin k → ℂ) :
    leftMulM m (vecProd m x y) = leftMulM m x * leftMulM m y := by
  ext i c
  have lhs : leftMulM m (vecProd m x y) i c = ∑ a, ∑ b, (∑ t, m i (t, c) * m t (a, b)) * x a * y b := by
    calc leftMulM m (vecProd m x y) i c
        = ∑ t, ∑ a, ∑ b, m i (t, c) * (m t (a, b) * x a * y b) := by
          simp only [leftMulM, vecProd, Matrix.of_apply, Finset.mul_sum]
      _ = ∑ a, ∑ t, ∑ b, m i (t, c) * (m t (a, b) * x a * y b) := Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ t, m i (t, c) * (m t (a, b) * x a * y b) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a, ∑ b, (∑ t, m i (t, c) * m t (a, b)) * x a * y b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ => by ring
  have rhs : (leftMulM m x * leftMulM m y) i c = ∑ a, ∑ b, (∑ t, m i (a, t) * m t (b, c)) * x a * y b := by
    calc (leftMulM m x * leftMulM m y) i c
        = ∑ t, ∑ a, ∑ b, m i (a, t) * x a * (m t (b, c) * y b) := by
          simp only [leftMulM, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul_sum]
      _ = ∑ a, ∑ t, ∑ b, m i (a, t) * x a * (m t (b, c) * y b) := Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ t, m i (a, t) * x a * (m t (b, c) * y b) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a, ∑ b, (∑ t, m i (a, t) * m t (b, c)) * x a * y b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ => by ring
  rw [lhs, rhs]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hm i a b c]

/-- **An associative product is associative on vectors.** -/
theorem vecProd_assoc_of {k : ℕ} {m : Matrix (Fin k) (Fin k × Fin k) ℂ}
    (hm : ∀ i a b c, ∑ t, m i (t, c) * m t (a, b) = ∑ t, m i (a, t) * m t (b, c)) (x y z : Fin k → ℂ) :
    vecProd m (vecProd m x y) z = vecProd m x (vecProd m y z) := by
  rw [vecProd_eq_leftMulM_mulVec, leftMulM_vecProd_of hm, ← Matrix.mulVec_mulVec, ← vecProd_eq_leftMulM_mulVec,
    ← vecProd_eq_leftMulM_mulVec]

/-- **The product of two commuting idempotents is idempotent**, for an associative product. -/
theorem vecProd_idem_of_comm {k : ℕ} {m : Matrix (Fin k) (Fin k × Fin k) ℂ}
    (hm : ∀ i a b c, ∑ t, m i (t, c) * m t (a, b) = ∑ t, m i (a, t) * m t (b, c)) {a b : Fin k → ℂ}
    (ha : vecProd m a a = a) (hb : vecProd m b b = b) (hab : vecProd m a b = vecProd m b a) :
    vecProd m (vecProd m a b) (vecProd m a b) = vecProd m a b := by
  have e1 : vecProd m b (vecProd m a b) = vecProd m a b := by
    rw [← vecProd_assoc_of hm, ← hab, vecProd_assoc_of hm, hb]
  rw [vecProd_assoc_of hm, e1, ← vecProd_assoc_of hm, ha]

/-- **A product on vectors is additive in its second factor.** -/
theorem vecProd_sum_right {k : ℕ} {ι : Type} (m : Matrix (Fin k) (Fin k × Fin k) ℂ) (a : Fin k → ℂ)
    (s : Finset ι) (b : ι → Fin k → ℂ) : vecProd m a (∑ j ∈ s, b j) = ∑ j ∈ s, vecProd m a (b j) := by
  funext i
  have hb : ∀ y : Fin k, (∑ j ∈ s, b j) y = ∑ j ∈ s, b j y := fun y => Finset.sum_apply y s b
  calc vecProd m a (∑ j ∈ s, b j) i = ∑ x, ∑ y, ∑ j ∈ s, m i (x, y) * a x * b j y := by
        simp only [vecProd, hb, Finset.mul_sum]
    _ = ∑ x, ∑ j ∈ s, ∑ y, m i (x, y) * a x * b j y := Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ j ∈ s, ∑ x, ∑ y, m i (x, y) * a x * b j y := Finset.sum_comm
    _ = (∑ j ∈ s, vecProd m a (b j)) i := by rw [Finset.sum_apply]; rfl

section ResolvedVec

variable {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ] {k : ℕ} (Fr : ResolvedFrame Γ k)

/-- **The unit of a resolved frame is a left unit on vectors.** -/
theorem frame_vecProd_unit_left (w : Fin k → ℂ) : vecProd Fr.mul Fr.unit w = w := by
  funext i
  have e : vecProd Fr.mul Fr.unit w i = ∑ b, (∑ a, Fr.unit a * Fr.mul i (a, b)) * w b := by
    simp only [vecProd, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  rw [e]
  simp only [Fr.unit_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The unit of a resolved frame is a right unit on vectors.** -/
theorem frame_vecProd_unit_right (w : Fin k → ℂ) : vecProd Fr.mul w Fr.unit = w := by
  funext i
  have e : vecProd Fr.mul w Fr.unit i = ∑ a, (∑ b, Fr.unit b * Fr.mul i (a, b)) * w a := by
    simp only [vecProd, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [e]
  simp only [Fr.mul_unit, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **Vectors whose right multiplications sum to the identity sum to the unit.** -/
theorem frame_sum_eq_unit_of_rightMulM {ι : Type} (s : Finset ι) (w : ι → Fin k → ℂ)
    (h : ∑ j ∈ s, rightMulM Fr.mul (w j) = 1) : ∑ j ∈ s, w j = Fr.unit := by
  have e : ∀ v : Fin k → ℂ, rightMulM Fr.mul v *ᵥ Fr.unit = v := by
    intro v
    conv_rhs => rw [← frame_vecProd_unit_left Fr v]
    funext i
    simp only [rightMulM, vecProd, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hs : rightMulM Fr.mul (∑ j ∈ s, w j) = ∑ j ∈ s, rightMulM Fr.mul (w j) := by
    ext i b
    simp only [rightMulM, Matrix.of_apply, Matrix.sum_apply, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [← e (∑ j ∈ s, w j), hs, h, Matrix.one_mulVec]

/-- **The slot permutations act on vectors by algebra automorphisms** (Lemma 13.27). -/
theorem frame_α_mulVec_vecProd (g : Γ) (x y : Fin k → ℂ) :
    Fr.α g *ᵥ vecProd Fr.mul x y = vecProd Fr.mul (Fr.α g *ᵥ x) (Fr.α g *ᵥ y) := by
  funext i
  calc (Fr.α g *ᵥ vecProd Fr.mul x y) i
      = ∑ a, ∑ b, ∑ t, Fr.α g i t * Fr.mul t (a, b) * x a * y b := by
        simp only [Matrix.mulVec, dotProduct, vecProd, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ a, ∑ b, ∑ s, ∑ s', Fr.mul i (s, s') * Fr.α g s a * Fr.α g s' b * x a * y b := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have e := Fr.α_mul_hom g i a b
        calc ∑ t, Fr.α g i t * Fr.mul t (a, b) * x a * y b
            = (∑ t, Fr.α g i t * Fr.mul t (a, b)) * x a * y b := by
              rw [Finset.sum_mul, Finset.sum_mul]
          _ = (∑ s, ∑ s', Fr.mul i (s, s') * Fr.α g s a * Fr.α g s' b) * x a * y b := by rw [e]
          _ = _ := by
              rw [Finset.sum_mul, Finset.sum_mul]
              exact Finset.sum_congr rfl fun s _ => by rw [Finset.sum_mul, Finset.sum_mul]
    _ = ∑ a, ∑ s, ∑ b, ∑ s', Fr.mul i (s, s') * Fr.α g s a * Fr.α g s' b * x a * y b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ s, ∑ a, ∑ b, ∑ s', Fr.mul i (s, s') * Fr.α g s a * Fr.α g s' b * x a * y b := Finset.sum_comm
    _ = ∑ s, ∑ a, ∑ s', ∑ b, Fr.mul i (s, s') * Fr.α g s a * Fr.α g s' b * x a * y b :=
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ s, ∑ s', ∑ a, ∑ b, Fr.mul i (s, s') * Fr.α g s a * Fr.α g s' b * x a * y b :=
        Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = vecProd Fr.mul (Fr.α g *ᵥ x) (Fr.α g *ᵥ y) i := by
        simp only [vecProd, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
        conv_rhs => rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring

/-- **The slot permutations act injectively on vectors.** -/
theorem frame_α_mulVec_injective (g : Γ) : Function.Injective (Fr.α g *ᵥ ·) := by
  intro v w hvw
  have hu : Fr.α g⁻¹ * Fr.α g = 1 := by rw [← Fr.α_mul, inv_mul_cancel, Fr.α_one]
  have e := congrArg (Fr.α g⁻¹ *ᵥ ·) hvw
  simp only [Matrix.mulVec_mulVec, hu, Matrix.one_mulVec] at e
  exact e

end ResolvedVec

/-! ### The images of the points -/

section Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k)

/-- **The slot state of a point** of the code of a sort at a place of the sort, in the regular frame (Lemma 13.19,
`γ_x(e_h)`). -/
def frameSlotState (C : F.Coords) (s : σ) (x : C.X s) (h : (F.code s).H) : C.frameCode.H → ℂ :=
  fun t => (C.gmat s x * pointCol (F.code s) h) t ()

/-- **The image of a point at a slot is the compression of its slot state.** -/
theorem copyImage_eq (s : σ) (i : Fin (Fintype.card (C.X s))) (h : (F.code s).H) :
    R.copyImage s i h = R.ιᴴ *ᵥ frameSlotState C s ((Fintype.equivFin (C.X s)).symm i) h := by
  funext t
  simp only [FrobCodeFamily.Coords.FrameResolution.copyImage, R.image_mk, colAt_eq_mul_pointCol, frameSlotState,
    Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- **The compressed product of two compressions is the compression of the regular product** (Lemma 13.19: the regular
projection is central for the full product). -/
theorem vecProd_compress_frame (w w' : C.frameCode.H → ℂ) :
    vecProd R.toSlotFrame.mul (R.ιᴴ *ᵥ w) (R.ιᴴ *ᵥ w') = R.ιᴴ *ᵥ (C.frameCode.m *ᵥ fun tt => w tt.1 * w' tt.2) := by
  have e : R.toSlotFrame.mul = R.ιᴴ * C.fullMul * (R.ι ⊗ₖ R.ι) := R.compMul_eq_fullMul
  rw [e, vecProd_compress R.iso R.fullMul_mul_range_kronecker_one R.fullMul_mul_one_kronecker_range w w',
    C.m_eq_P_mul_fullMul, ← Matrix.mulVec_mulVec]
  conv_rhs => rw [Matrix.mulVec_mulVec, R.conjTranspose_ι_mul_P]

/-- **The slot states of two points commute** when the crossing of their codes passes the pair of points as the literal
exchange (Lemma 13.19, the slot embeddings commute through the crossings). -/
theorem frameMul_frameSlotState_comm {s t : σ} (x : C.X s) (y : C.X t) {h : (F.code s).H} {h' : (F.code t).H}
    (hT : ∀ p, F.T s t p (h, h') = if p = (h', h) then 1 else 0) :
    C.frameCode.m *ᵥ (fun tt => frameSlotState C s x h tt.1 * frameSlotState C t y h' tt.2) =
      C.frameCode.m *ᵥ (fun tt => frameSlotState C t y h' tt.1 * frameSlotState C s x h tt.2) := by
  have key := congrArg (· * (pointCol (F.code s) h ⊗ₖ pointCol (F.code t) h')) (C.mul_kronecker_gmat_mul_T s t x y)
  simp only [Matrix.mul_assoc] at key
  rw [mul_pointCol_kronecker hT, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul] at key
  funext r
  have e := congrFun (congrFun key r) ((), ())
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type] at e
  simp only [Matrix.mulVec, dotProduct, frameSlotState, Fintype.sum_prod_type]
  exact e.symm

/-- **The slot state of a point of a COPY code is idempotent** (Lemma 13.19: the slot embedding is multiplicative). -/
theorem frameMul_frameSlotState_self {s : σ} (hs : (F.code s).IsCopy) (x : C.X s) (h : (F.code s).H) :
    C.frameCode.m *ᵥ (fun tt => frameSlotState C s x h tt.1 * frameSlotState C s x h tt.2) =
      frameSlotState C s x h := by
  have key := congrArg (· * (pointCol (F.code s) h ⊗ₖ pointCol (F.code s) h)) (C.gmat_mul_mul s x)
  simp only [Matrix.mul_assoc] at key
  rw [← Matrix.mul_kronecker_mul, hs.2.1] at key
  have hc := copyProduct_mul_pointCol (X := (F.code s).H) h
  rw [show pointCol (F.code s) h = Matrix.of fun d (_ : Unit) => if d = h then (1 : ℂ) else 0 from rfl, hc] at key
  funext r
  have e := congrFun (congrFun key r) ((), ())
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.of_apply] at e
  simp only [Matrix.mulVec, dotProduct, frameSlotState, Matrix.mul_apply, pointCol, Matrix.of_apply,
    Fintype.sum_prod_type]
  exact e.symm

/-- **The images of two points at two places commute** when the crossing of their codes passes the pair of points as
the literal exchange. -/
theorem vecProd_copyImage_comm {s t : σ} (i : Fin (Fintype.card (C.X s))) (j : Fin (Fintype.card (C.X t)))
    {h : (F.code s).H} {h' : (F.code t).H} (hT : ∀ p, F.T s t p (h, h') = if p = (h', h) then 1 else 0) :
    vecProd R.toSlotFrame.mul (R.copyImage s i h) (R.copyImage t j h') =
      vecProd R.toSlotFrame.mul (R.copyImage t j h') (R.copyImage s i h) := by
  rw [copyImage_eq, copyImage_eq, vecProd_compress_frame, vecProd_compress_frame, frameMul_frameSlotState_comm _ _ hT]

/-- **The image of a point of a COPY code is idempotent.** -/
theorem vecProd_copyImage_self {s : σ} (hs : (F.code s).IsCopy) (i : Fin (Fintype.card (C.X s)))
    (h : (F.code s).H) :
    vecProd R.toSlotFrame.mul (R.copyImage s i h) (R.copyImage s i h) = R.copyImage s i h := by
  rw [copyImage_eq, vecProd_compress_frame, frameMul_frameSlotState_self hs]

/-- **The images of a point at all the places of its sort sum to the unit** (Lemma 13.19, the completeness over the
places). -/
theorem sum_copyImage_places {s : σ} (hs : (F.code s).IsCopy) (h : (F.code s).H) :
    ∑ i, R.copyImage s i h = R.toSlotFrame.unit :=
  frame_sum_eq_unit_of_rightMulM R.toSlotFrame _ _ ((R.copyPoints s hs).sum h)

/-- **Every image of a point of a COPY code is nonzero**: the images at the places of the sort sum to the nonzero unit,
and a slot permutation of the sort carries a nonzero one to any place. -/
theorem copyImage_ne_zero {s : σ} (hs : (F.code s).IsCopy) (i : Fin (Fintype.card (C.X s))) (h : (F.code s).H) :
    R.copyImage s i h ≠ 0 := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_copyImage_places R hs h).trans_ne (R.toSlotFrame.unit_ne_zero R.pos))
  let g : SymPlGH.Evaluation.Frames.SlotPerm fun s => Fintype.card (C.X s) := Pi.mulSingle s (Equiv.swap i₀ i)
  have hg : g s i₀ = i := by simp [g]
  have e := R.α_mulVec_copyImage g s i₀ h
  rw [hg] at e
  intro h0
  rw [h0] at e
  apply hi₀
  exact frame_α_mulVec_injective R.toSlotFrame g (e.trans (Matrix.mulVec_zero _).symm)

/-- **The product of the images of two points at places of two different sorts is nonzero**: the images of the
second point at the places of its sort sum to the unit, so one term of the product with the image of the first point
is nonzero, and a slot permutation of the second sort alone carries it to any place, fixing the first image. -/
theorem vecProd_copyImage_ne_zero {s t : σ} (hst : s ≠ t) (hs : (F.code s).IsCopy) (ht : (F.code t).IsCopy)
    (i : Fin (Fintype.card (C.X s))) (j : Fin (Fintype.card (C.X t))) (h : (F.code s).H) (h' : (F.code t).H) :
    vecProd R.toSlotFrame.mul (R.copyImage s i h) (R.copyImage t j h') ≠ 0 := by
  have hsum : ∑ j', vecProd R.toSlotFrame.mul (R.copyImage s i h) (R.copyImage t j' h') = R.copyImage s i h := by
    rw [← vecProd_sum_right, sum_copyImage_places R ht h', frame_vecProd_unit_right]
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne (copyImage_ne_zero R hs i h))
  let g : SymPlGH.Evaluation.Frames.SlotPerm fun s => Fintype.card (C.X s) := Pi.mulSingle t (Equiv.swap j₀ j)
  have hgt : g t j₀ = j := by simp [g]
  have hgs : g s i = i := by simp [g, Pi.mulSingle_eq_of_ne hst]
  have e := frame_α_mulVec_vecProd R.toSlotFrame g (R.copyImage s i h) (R.copyImage t j₀ h')
  rw [R.α_mulVec_copyImage, R.α_mulVec_copyImage, hgt, hgs] at e
  intro h0
  rw [h0] at e
  apply hj₀
  exact frame_α_mulVec_injective R.toSlotFrame g (e.trans (Matrix.mulVec_zero _).symm)

/-- The compression of a slot state is the compression of the slot state in the full frame. -/
theorem conjTranspose_ι_mulVec_frameSlotState (s : σ) (x : C.X s) (h : (F.code s).H) :
    R.ιᴴ *ᵥ frameSlotState C s x h = R.ιᴴ *ᵥ fun t => (C.gmatFull s x * pointCol (F.code s) h) t () := by
  have e1 : ∀ M : Matrix C.frameCode.H (F.code s).H ℂ,
      (R.ιᴴ *ᵥ fun t => (M * pointCol (F.code s) h) t ()) = fun r => (R.ιᴴ * M * pointCol (F.code s) h) r () := by
    intro M
    funext r
    rw [Matrix.mul_assoc]
    rfl
  show (R.ιᴴ *ᵥ fun t => (C.gmat s x * pointCol (F.code s) h) t ()) = _
  rw [e1, e1, R.conjTranspose_ι_mul_gmat]

end Frame

/-! ### Actual images at a family placed by ranges -/

section Ranges

open SymPlGH.TwoSorted

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {τ : Type} [Fintype τ] [DecidableEq τ] {F : FrobCodeFamily τ} {V W : ℕ → F.Carrier (Fin q)}
  (Cr : CodeRanges D period F V W)

/-- **The chart of a code is an isometry.** -/
theorem CodeRanges.codeChart_iso (t : τ) : (Cr.codeChart t)ᴴ * Cr.codeChart t = 1 := by
  rw [CodeRanges.codeChart, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Cr.ambChart t)ᴴ,
    Cr.ambIso, Matrix.one_mul, Cr.embIso]

/-- **The image of a point with a member state is an actual element of the frame** (Lemmas 13.19 and 15.17): the slot
embedding of the point in the full frame is a member, so is its composite with the state, and the image is its
compression. -/
theorem CodeRanges.copyImage_rangeFrameAct (ew : CodeRanges.EmptyWire D period) (Cd : F.Coords) {k : ℕ}
    (R : Cd.FrameResolution k) (s : τ) (i : Fin (Fintype.card (Cd.X s))) (h : (F.code s).H)
    (hpt : pointCol (F.code s) h ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period)))) (shores (Cr.amb s))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period)))) (currents (Cr.amb s))
      (emptyChart q) (Cr.codeChart s)) :
    Cr.rangeFrameAct Cd R (R.copyImage s i h) := by
  refine ⟨fun t => (Cd.gmatFull s ((Fintype.equivFin (Cd.X s)).symm i) * pointCol (F.code s) h) t (), ?_, ?_⟩
  · refine ResiduePalette.scaledMem_of_mem ?_
    have hm := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_series
      (by convert Cr.codeChart_iso s) hpt (Cr.gmatFull_mem ew Cd s ((Fintype.equivFin (Cd.X s)).symm i))
    convert hm using 1
    ext t ⟨⟩
    rfl
  · rw [copyImage_eq, conjTranspose_ι_mulVec_frameSlotState]
    rfl

end Ranges

/-! ### The copied-point pattern of the extended family -/

section Pattern

open SymPlGH.TwoSorted

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

namespace FrobNewCodes

variable (N : FrobNewCodes S)

/-- **The crossing of the two outer codes in the extended family is the literal exchange** (Section 15). -/
theorem family_T_outer (h : (N.family.code (Sum.inl false)).H) (h' : (N.family.code (Sum.inl true)).H) :
    ∀ p, N.family.T (Sum.inl false) (Sum.inl true) p (h, h') = if p = (h', h) then 1 else 0 := by
  intro p
  have e : N.family.T (Sum.inl false) (Sum.inl true) = coordinateCodeExchange := rfl
  rw [e]
  obtain ⟨p₁, p₂⟩ := p
  simp only [coordinateCodeExchange, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, id_eq,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : p₂ = h <;> by_cases h2 : p₁ = h' <;> simp [h1, h2]

/-- **The copied-point pattern at a place of each outer sort** (Lemma 15.17): the product of the images of the copied
point of `O_L` at the place `l₀'` and of the copied point of `O_R` at the place `r₀'`. -/
def copiedPointPattern {Cd : N.family.Coords} {k : ℕ} (R : Cd.FrameResolution k)
    (l₀' : Fin (Fintype.card (Cd.X (Sum.inl false)))) (r₀' : Fin (Fintype.card (Cd.X (Sum.inl true)))) :
    Fin k → ℂ :=
  vecProd R.toSlotFrame.mul (R.copyImage (Sum.inl false) l₀' (oneSlotRefPt S).1)
    (R.copyImage (Sum.inl true) r₀' (oneSlotRefPt S).2)

variable {Cd : N.family.Coords} {k : ℕ} (R : Cd.FrameResolution k)
  (l₀' : Fin (Fintype.card (Cd.X (Sum.inl false)))) (r₀' : Fin (Fintype.card (Cd.X (Sum.inl true))))

/-- **The copied-point pattern is idempotent**: the images of the two copied points are idempotent and commute, the
outer codes crossing by the literal exchange. -/
theorem copiedPointPattern_idem :
    vecProd R.toSlotFrame.mul (N.copiedPointPattern R l₀' r₀') (N.copiedPointPattern R l₀' r₀') =
      N.copiedPointPattern R l₀' r₀' :=
  vecProd_idem_of_comm R.toSlotFrame.mul_assoc
    (vecProd_copyImage_self R (s := Sum.inl false) (FrobCode.copy_isCopy _) _ _)
    (vecProd_copyImage_self R (s := Sum.inl true) (FrobCode.copy_isCopy _) _ _)
    (vecProd_copyImage_comm R _ _ (N.family_T_outer _ _))

/-- **The copied-point pattern is nonzero** (Lemma 13.19: the regular lists with the copied points at the two places
exist). -/
theorem copiedPointPattern_ne_zero : N.copiedPointPattern R l₀' r₀' ≠ 0 :=
  vecProd_copyImage_ne_zero R (s := Sum.inl false) (t := Sum.inl true) (by simp) (FrobCode.copy_isCopy _)
    (FrobCode.copy_isCopy _) _ _ _ _

/-- **The copied-point pattern has algebraic entries** in algebraic coordinates (Section 15). -/
theorem copiedPointPattern_algebraic (hι : ∀ t i, IsAlgebraic ℚ (R.ι t i)) :
    ∀ i, IsAlgebraic ℚ (N.copiedPointPattern R l₀' r₀' i) := by
  intro i
  have hFr := R.toSlotFrame_algebraic N.family_algebraic hι
  simp only [copiedPointPattern, vecProd]
  exact SymPlGH.AlgEntries.sum _ _ fun x _ => SymPlGH.AlgEntries.sum _ _ fun y _ =>
    ((hFr.mul i (x, y)).mul (R.copyImage_algebraic N.family_algebraic hι _ _ _ x)).mul
      (R.copyImage_algebraic N.family_algebraic hι _ _ _ y)

namespace Placement

variable {N} (Np : N.Placement)
  {Y : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Y.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Y.palette.rightOrder}
  (xfer : FineToLocal D period Y hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (C : FramedCyclicPresentation D period) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (finite : C.HasFiniteRawType)

include finite in
/-- **The copied point of `O_L` has a member state at the chart of its code in the extended family**
(Corollary 15.10, Theorem 15.11 and Lemma 15.8). -/
theorem familyRanges_refPointL_mem :
    pointCol (N.family.code (Sum.inl false)) (oneSlotRefPt S).1 ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores ((Np.familyRanges xfer roots C conj keep).amb (Sum.inl false)))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents ((Np.familyRanges xfer roots C conj keep).amb (Sum.inl false))) (emptyChart q)
      ((Np.familyRanges xfer roots C conj keep).codeChart (Sum.inl false)) := by
  have hchart : (Np.familyRanges xfer roots C conj keep).codeChart (Sum.inl false) = outerCodeChart S.charts false :=
    Matrix.mul_one _
  rw [hchart]
  exact outerCode_pointLeft xfer S.charts C finite roots

include finite in
/-- **The copied point of `O_R` has a member state at the chart of its code in the extended family**
(Corollary 15.10, Theorem 15.11 and Lemma 15.8). -/
theorem familyRanges_refPointR_mem :
    pointCol (N.family.code (Sum.inl true)) (oneSlotRefPt S).2 ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores ((Np.familyRanges xfer roots C conj keep).amb (Sum.inl true)))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents ((Np.familyRanges xfer roots C conj keep).amb (Sum.inl true))) (emptyChart q)
      ((Np.familyRanges xfer roots C conj keep).codeChart (Sum.inl true)) := by
  have hchart : (Np.familyRanges xfer roots C conj keep).codeChart (Sum.inl true) = outerCodeChart S.charts true :=
    Matrix.mul_one _
  rw [hchart]
  exact outerCode_pointRight xfer S.charts C finite roots

include finite in
/-- **The copied-point pattern is zero or actual** (Section 15): the images of the two copied points are actual, and
the compressed product of two actual elements is zero or actual. -/
theorem copiedPointPattern_actual {Cd : N.family.Coords} {k : ℕ} (R : Cd.FrameResolution k)
    (l₀' : Fin (Fintype.card (Cd.X (Sum.inl false)))) (r₀' : Fin (Fintype.card (Cd.X (Sum.inl true)))) :
    N.copiedPointPattern R l₀' r₀' = 0 ∨
      (Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R (N.copiedPointPattern R l₀' r₀') :=
  (Np.familyRanges xfer roots C conj keep).rangeFrameAct_prod Cd R (local_emptyWire xfer S.charts roots C conj keep)
    _ _
    ((Np.familyRanges xfer roots C conj keep).copyImage_rangeFrameAct (local_emptyWire xfer S.charts roots C conj keep)
      Cd R _ _ _ (Np.familyRanges_refPointL_mem xfer roots C conj keep finite))
    ((Np.familyRanges xfer roots C conj keep).copyImage_rangeFrameAct (local_emptyWire xfer S.charts roots C conj keep)
      Cd R _ _ _ (Np.familyRanges_refPointR_mem xfer roots C conj keep finite))

include finite in
/-- **The copied-point pattern is an available projection of the frame when it is central**
(Section 15): it is idempotent and zero or actual. -/
theorem copiedPointPattern_frameAvailable {Cd : N.family.Coords} {k : ℕ} (R : Cd.FrameResolution k)
    (l₀' : Fin (Fintype.card (Cd.X (Sum.inl false)))) (r₀' : Fin (Fintype.card (Cd.X (Sum.inl true))))
    (hcen : leftMulM R.toSlotFrame.mul (N.copiedPointPattern R l₀' r₀') =
      rightMulM R.toSlotFrame.mul (N.copiedPointPattern R l₀' r₀')) :
    frameAvailable R.toSlotFrame.mul ((Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R)
      (N.copiedPointPattern R l₀' r₀') :=
  ⟨hcen, N.copiedPointPattern_idem R l₀' r₀', Np.copiedPointPattern_actual xfer roots C conj keep finite R l₀' r₀'⟩

end Placement

end FrobNewCodes

end Pattern

end SymPlGH.Evaluation.Odd.Record
