module

public import SymPlGH.Paper.Section14StepsSquareClassPassages
public import SymPlGH.Evaluation.Frames.Transport

/-!
# The passage of the right colour through the wire of the square classes: matrices (Lemma 14.25(iii))

Let `R_{y'y}` be an array of orthogonal projections on `ℂ^Cl` with sum `1` in every row and column (the passage
`R = R^{(1)}` of the right colour through `𝕎`, in the basis `e^{(-1)}_J`), matched: `R_{y'y} e_{j(y)} = [y' = y]
e_{j(y)}`. The map `θ : e_J ↦ θ_J`, `θ_J` the projection onto `ℂ e_J`, is the copying matrix (`copyMatrix`), and
`θ θ^*` is the projection onto the diagonal matrices. Write `R̂` for the induced passage on the matrices.

* `rangeTransport_theta`: the hypotheses of Lemma 13.3 for `R̂`, the projection `θ θ^*` and the vector `I`.
* `transported_eq_theta`: at finitely many lines of the powers of the transported projection, it is `θ θ^*`
  (each `θ_J` lies in its range, by `R̂_{ŷy}(θ_J) = [ŷ = y] θ_J` for `y` in `J`, and the ranks agree).
* `induced_comm_theta`: then every `R̂_{ŷy}` commutes with `θ θ^*`.
* `RD ŷ y = θ^* R̂_{ŷy} θ`: an array of orthogonal projections with sum `1` in every row and column (`RD_passageArray`),
  with `RD_{ŷy} e_{j(y)} = [ŷ = y] e_{j(y)}` (`RD_matched`), `RD_{ŷy} ∑_J e_J = [ŷ = y] ∑_J e_J` (`RD_ones`), and
  `RD_{ŷy}(ψ ⋅ χ) = ∑_{y'} (RD_{y'y} ψ) ⋅ (RD_{ŷy'} χ)` for the entrywise product (`RD_prod`, (14.gprod)).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsSquareClassRight

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsFiveWire SymPlGH.Paper.StepsSquareRange
  SymPlGH.Evaluation.Frames SymPlGH.CopyPartition
open scoped Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Cl : Type} [Fintype Cl] [DecidableEq Cl]

/-- A checkerboard array of block projections is an array of orthogonal projections. -/
theorem passageArray_of_blocks {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    {f : Matrix (X × A) (A × X) ℂ} (hb : CheckerboardBlockProjections f) : PassageArray (passageBlock f) :=
  ⟨fun a x => (hb.hermitian a x).eq, hb.rowProduct, fun a c x => hb.columnProduct x a c, hb.rowSum, hb.columnSum⟩

/-- The passage with the given blocks. -/
def blockPass (R : ι → ι → Matrix Cl Cl ℂ) : Matrix (Cl × ι) (ι × Cl) ℂ := Matrix.of fun p r => R p.2 r.1 p.1 r.2

theorem passageBlock_blockPass (R : ι → ι → Matrix Cl Cl ℂ) (z x : ι) : passageBlock (blockPass R) z x = R z x := rfl

variable {R : ι → ι → Matrix Cl Cl ℂ} (hR : PassageArray R)

include hR in
theorem induced_blocks' : CheckerboardBlockProjections (inducedPass R) :=
  induced_blocks (f := blockPass R) (blocksOfArray (passageBlock_blockPass R) hR)

include hR in
theorem induced_passageArray : PassageArray (induced R) :=
  passageArray_of_blocks (induced_blocks' hR)

/-- The vector of the identity matrix. -/
def vecOne : Cl × Cl → ℂ := StepsFiveWire.vec (1 : Matrix Cl Cl ℂ)

include hR in
theorem inducedOp_one (z x : ι) : inducedOp R z x 1 = if z = x then 1 else 0 := by
  simp only [inducedOp, Matrix.mul_one]
  simp_rw [hR.row]
  by_cases h : x = z
  · subst h; simp only [if_true]; exact hR.colSum x
  · simp [h, Ne.symm h]

include hR in
theorem anchor (v : ι → ℂ) : inducedPass R *ᵥ tensorVec v vecOne = tensorVec vecOne v := by
  funext ⟨m, z⟩
  have e : ∀ x, induced R z x *ᵥ vecOne = if z = x then (vecOne : Cl × Cl → ℂ) else 0 := fun x => by
    rw [vecOne, induced_mulVec, inducedOp_one hR]
    split_ifs <;> rfl
  have : (inducedPass R *ᵥ tensorVec v vecOne) (m, z) = ∑ x, v x * (induced R z x *ᵥ vecOne) m := by
    simp only [mulVec, dotProduct, inducedPass, tensorVec, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [this]
  simp only [e]
  rw [Finset.sum_eq_single z (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp [tensorVec, mul_comm]

/-- The projection `θ θ^*` onto the diagonal matrices. -/
def Ptheta : Matrix (Cl × Cl) (Cl × Cl) ℂ := copyMatrix Cl * (copyMatrix Cl)ᴴ

theorem copyM_iso : (copyMatrix Cl)ᴴ * copyMatrix Cl = 1 := by
  ext J J'
  simp only [Matrix.mul_apply, conjTranspose_apply, copyMatrix, Fintype.sum_prod_type, Matrix.one_apply]
  rw [Finset.sum_eq_single J (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single J (fun b _ hb => by simp [hb]) (by simp)]
  by_cases h : J = J' <;> simp [h]


theorem Ptheta_proj : IsOrthProjection (Ptheta (Cl := Cl)) :=
  ⟨by rw [Ptheta, Matrix.mul_assoc, ← Matrix.mul_assoc (copyMatrix Cl)ᴴ, copyM_iso, Matrix.one_mul],
    by rw [Ptheta, conjTranspose_mul, conjTranspose_conjTranspose]⟩

theorem copy_ones : copyMatrix Cl *ᵥ (fun _ => (1 : ℂ)) = (vecOne : Cl × Cl → ℂ) := by
  funext ⟨a, b⟩
  simp only [mulVec, dotProduct, copyMatrix, vecOne, StepsFiveWire.vec, Matrix.one_apply, mul_one]
  rw [Finset.sum_eq_single a (fun J _ hJ => by simp [Ne.symm hJ]) (by simp)]
  by_cases h : a = b
  · simp [h]
  · simp [h, Ne.symm h]

theorem copyAdj_vecOne : (copyMatrix Cl)ᴴ *ᵥ (vecOne : Cl × Cl → ℂ) = fun _ => 1 := by
  rw [← copy_ones, mulVec_mulVec, copyM_iso, one_mulVec]

theorem Ptheta_fix : Ptheta *ᵥ (vecOne : Cl × Cl → ℂ) = vecOne := by
  rw [Ptheta, ← mulVec_mulVec, copyAdj_vecOne, copy_ones]

theorem transportedRange_eq {X A B : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (h : Matrix (B × X) (X × A) ℂ) (P : Matrix A A ℂ) :
    transportedRange h P = h * ((1 : Matrix X X ℂ) ⊗ₖ P) * hᴴ := rfl

include hR in
theorem rangeTransport_theta : RangeTransport (inducedPass R) vecOne vecOne (Ptheta (Cl := Cl)) :=
  ⟨(blocks_unitary (induced_blocks' hR)).2, (blocks_unitary (induced_blocks' hR)).1, anchor hR, Ptheta_proj,
    Ptheta_fix⟩

theorem vecOne_ne [Nonempty Cl] : (vecOne : Cl × Cl → ℂ) ≠ 0 := by
  obtain ⟨J⟩ := ‹Nonempty Cl›
  intro h
  have := congrFun h (J, J)
  simp [vecOne, StepsFiveWire.vec] at this

variable (cl : ι → Cl)
  (matched : ∀ y' y, R y' y *ᵥ Pi.single (cl y) 1 = if y' = y then Pi.single (cl y) 1 else 0)

include hR matched in
theorem matched_second (y yh : ι) : R y yh *ᵥ Pi.single (cl y) 1 = if yh = y then Pi.single (cl y) 1 else 0 := by
  have e := matched y y
  rw [if_pos rfl] at e
  calc R y yh *ᵥ Pi.single (cl y) 1 = R y yh *ᵥ (R y y *ᵥ Pi.single (cl y) 1) := by rw [e]
    _ = _ := by
      rw [mulVec_mulVec, hR.row y yh y]
      split_ifs with h
      · rw [h, e]
      · rw [Matrix.zero_mulVec]

theorem single_vecMul_herm {M : Matrix Cl Cl ℂ} (hM : Mᴴ = M) (J : Cl) :
    Pi.single J 1 ᵥ* M = star (M *ᵥ Pi.single J 1) := by
  funext a
  simp only [vecMul, dotProduct, Pi.star_apply, mulVec, star_sum, star_mul']
  refine Finset.sum_congr rfl fun b _ => ?_
  have := congrFun (congrFun hM a) b
  simp only [conjTranspose_apply] at this
  rw [← this, star_star]
  by_cases h : b = J
  · subst h; simp [mul_comm]
  · simp [Pi.single_apply, h]

include hR matched in
/-- `R̂_{ŷy}(θ_J) = [ŷ = y] θ_J` for `y` in the class `J`. -/
theorem inducedOp_theta (yh y : ι) :
    inducedOp R yh y (vecMulVec (Pi.single (cl y) 1) (Pi.single (cl y) 1)) =
      if yh = y then vecMulVec (Pi.single (cl y) 1) (Pi.single (cl y) 1) else 0 := by
  simp only [inducedOp]
  have left : ∀ y', R y' y * vecMulVec (Pi.single (cl y) 1) (Pi.single (cl y) 1) =
      if y' = y then vecMulVec (Pi.single (cl y) 1) (Pi.single (cl y) 1) else 0 := fun y' => by
    rw [Matrix.mul_vecMulVec, matched y' y]
    split_ifs <;> simp
  simp only [left, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Matrix.vecMulVec_mul, single_vecMul_herm (hR.herm y yh), matched_second hR cl matched y yh]
  split_ifs <;> simp

theorem single_pair (J : Cl) :
    (Pi.single (J, J) (1 : ℂ) : Cl × Cl → ℂ) = StepsFiveWire.vec (vecMulVec (Pi.single J 1) (Pi.single J 1)) := by
  funext ⟨a, b⟩
  simp only [StepsFiveWire.vec, vecMulVec_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases ha : a = J <;> by_cases hb : b = J <;> simp [ha, hb]

include hR matched in
theorem pass_theta (y : ι) :
    inducedPass R *ᵥ tensorVec (Pi.single y 1) (Pi.single (cl y, cl y) 1) =
      tensorVec (Pi.single (cl y, cl y) 1) (Pi.single y 1) := by
  funext ⟨m, yh⟩
  have e : (inducedPass R *ᵥ tensorVec (Pi.single y 1) (Pi.single (cl y, cl y) 1)) (m, yh) =
      (induced R yh y *ᵥ Pi.single (cl y, cl y) 1) m := by
    simp only [mulVec, dotProduct, inducedPass, tensorVec, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single y (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
    simp
  rw [e, single_pair, induced_mulVec, inducedOp_theta hR cl matched]
  simp only [tensorVec]
  by_cases h : yh = y
  · subst h; simp
  · rw [if_neg h, Pi.single_apply, if_neg h]; simp [StepsFiveWire.vec]

theorem posSemidef_zero_of_trace {Q : Matrix (Cl × Cl) (Cl × Cl) ℂ} (hQ : IsOrthProjection Q) (tr : trace Q = 0) :
    Q = 0 := by
  have : trace (Qᴴ * Q) = 0 := by rw [hQ.hermitian, hQ.idempotent, tr]
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp this

include hR matched in
/-- **The transported projection is `θ θ^*`** (Lemma 13.3 applied with `θ θ^*` and `I`). -/
theorem transported_eq_theta [Nonempty ι] [Nonempty Cl] (surj : ∀ J, ∃ y, cl y = J)
    (finite : FinitePowerRays (transportedProjection (inducedPass R) (Ptheta (Cl := Cl)))) :
    transportedProjection (inducedPass R) (Ptheta (Cl := Cl)) = Ptheta := by
  set T := rangeTransport_theta hR
  set P' := transportedProjection (inducedPass R) (Ptheta (Cl := Cl))
  have hZ := T.range_eq_kronecker vecOne_ne finite
  have hP' := T.projection_isOrthProjection vecOne_ne finite
  -- every `θ_J` lies in the range of `P'`
  have fixJ : ∀ J, P' *ᵥ Pi.single (J, J) 1 = Pi.single (J, J) 1 := by
    intro J
    obtain ⟨y, rfl⟩ := surj J
    have hp := pass_theta hR cl matched y
    have back : (inducedPass R)ᴴ *ᵥ tensorVec (Pi.single (cl y, cl y) 1) (Pi.single y 1) =
        tensorVec (Pi.single y 1) (Pi.single (cl y, cl y) 1) := by
      rw [← hp, mulVec_mulVec, (blocks_unitary (induced_blocks' hR)).2, one_mulVec]
    have Pfix : Ptheta *ᵥ (Pi.single (cl y, cl y) 1 : Cl × Cl → ℂ) = Pi.single (cl y, cl y) 1 := by
      rw [Ptheta, ← mulVec_mulVec, copyMatrix_conjTranspose_mulVec_single, copyMatrix_mulVec_single]
    have Zv : transportedRange (inducedPass R) Ptheta *ᵥ tensorVec (Pi.single (cl y, cl y) 1) (Pi.single y 1) =
        tensorVec (Pi.single (cl y, cl y) 1) (Pi.single y 1) := by
      rw [transportedRange_eq, ← mulVec_mulVec, ← mulVec_mulVec, back, kronecker_mulVec_tensorVec, one_mulVec, Pfix, hp]
    rw [hZ, kronecker_mulVec_tensorVec, one_mulVec] at Zv
    funext m
    have := congrFun Zv (m, y)
    simpa [tensorVec] using this
  have PC : P' * copyMatrix Cl = copyMatrix Cl := by
    ext m J
    have := congrFun (fixJ J) m
    rw [← copyMatrix_mulVec_single] at this
    simpa [mulVec_mulVec, mulVec, dotProduct, Pi.single_apply, Matrix.mul_apply] using this
  have PP : P' * Ptheta = Ptheta := by rw [Ptheta, ← Matrix.mul_assoc, PC]
  have PP' : Ptheta * P' = Ptheta := by
    have := congrArg conjTranspose PP
    rwa [conjTranspose_mul, hP'.hermitian, Ptheta_proj.hermitian] at this
  have hQ : IsOrthProjection (P' - Ptheta) := by
    refine ⟨?_, ?_⟩
    · rw [sub_mul, mul_sub, mul_sub, hP'.idempotent, PP, PP', Ptheta_proj.idempotent]; abel
    · rw [conjTranspose_sub, hP'.hermitian, Ptheta_proj.hermitian]
  have tr : trace (P' - Ptheta) = 0 := by rw [trace_sub, T.trace_projection_eq, sub_self]
  exact sub_eq_zero.mp (posSemidef_zero_of_trace hQ tr)

include hR matched in
/-- **Every `R̂_{ŷy}` commutes with `θ θ^*`**: the induced passage maps the diagonal matrices into themselves. -/
theorem induced_comm_theta [Nonempty ι] [Nonempty Cl] (surj : ∀ J, ∃ y, cl y = J)
    (finite : FinitePowerRays (transportedProjection (inducedPass R) (Ptheta (Cl := Cl)))) (yh y : ι) :
    Ptheta * induced R yh y = induced R yh y * Ptheta := by
  set T := rangeTransport_theta hR
  have hZ := T.range_eq_kronecker vecOne_ne finite
  rw [transported_eq_theta hR cl matched surj finite] at hZ
  have hU := blocks_unitary (induced_blocks' hR)
  have comp : ∀ (v : Cl × Cl → ℂ) (m : Cl × Cl) (yh : ι),
      (inducedPass R *ᵥ tensorVec (Pi.single y 1) v) (m, yh) = (induced R yh y *ᵥ v) m := by
    intro v m yh
    simp only [mulVec, dotProduct, inducedPass, tensorVec, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single y (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
    simp
  have inv : ∀ u : Cl × Cl → ℂ, Ptheta *ᵥ (induced R yh y *ᵥ (Ptheta *ᵥ u)) = induced R yh y *ᵥ (Ptheta *ᵥ u) := by
    intro u
    set w := inducedPass R *ᵥ tensorVec (Pi.single y 1) (Ptheta *ᵥ u)
    have Zw : transportedRange (inducedPass R) Ptheta *ᵥ w = w := by
      rw [transportedRange_eq, ← mulVec_mulVec, ← mulVec_mulVec]
      simp only [w]
      rw [mulVec_mulVec _ (inducedPass R)ᴴ (inducedPass R), hU.2, one_mulVec, kronecker_mulVec_tensorVec,
        one_mulVec, mulVec_mulVec, Ptheta_proj.idempotent]
    rw [hZ] at Zw
    funext m
    have e := congrFun Zw (m, yh)
    rw [← comp (Ptheta *ᵥ u) m yh]
    refine Eq.trans ?_ e
    have r : ((Ptheta ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ w) (m, yh) = ∑ a, Ptheta m a * w (a, yh) := by
      rw [mulVec, dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [r]
    rw [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact congrArg (Ptheta m a * ·) (comp (Ptheta *ᵥ u) a yh).symm
  have PMP : Ptheta * induced R yh y * Ptheta = induced R yh y * Ptheta := by
    ext m m'
    have := congrFun (inv (Pi.single m' 1)) m
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_single_one, mulVec_single_one] at this
    simpa [Matrix.mul_assoc] using this
  have herm : (induced R yh y)ᴴ = induced R yh y := (induced_passageArray hR).herm yh y
  have PMP' := congrArg conjTranspose PMP
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, herm, Ptheta_proj.hermitian] at PMP'
  calc Ptheta * induced R yh y = Ptheta * (induced R yh y * Ptheta) := PMP'.symm
    _ = Ptheta * induced R yh y * Ptheta := (Matrix.mul_assoc _ _ _).symm
    _ = induced R yh y * Ptheta := PMP


/-- **The passage `R^𝔻 = θ^* R̂ θ`** of the right colour through the wire of the square classes. -/
def RD (R : ι → ι → Matrix Cl Cl ℂ) (yh y : ι) : Matrix Cl Cl ℂ := (copyMatrix Cl)ᴴ * induced R yh y * copyMatrix Cl

theorem RD_apply (yh y : ι) (J' J : Cl) : RD R yh y J' J = ∑ y', R y' y J' J * R y' yh J J' := by
  simp only [RD, Matrix.mul_apply, conjTranspose_apply, copyMatrix, induced, Matrix.of_apply, Fintype.sum_prod_type,
    apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

include hR in
theorem RD_swap (yh y : ι) (J J' : Cl) : star (RD R y yh J J') = RD R yh y J J' := by
  rw [RD_apply, RD_apply, star_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  have h1 := congrFun (congrFun (hR.herm y' yh) J') J
  have h2 := congrFun (congrFun (hR.herm y' y) J) J'
  simp only [conjTranspose_apply] at h1 h2
  rw [star_mul', h1, h2, mul_comm]

variable (comm : ∀ yh y, Ptheta * induced R yh y = induced R yh y * Ptheta)

include hR comm in
/-- `R^𝔻` is an array of orthogonal projections with sum `1` in every row and column. -/
theorem RD_passageArray : PassageArray (RD R) :=
  (induced_passageArray hR).compress (copyMatrix Cl) copyM_iso fun i j => comm i j

include hR matched in
/-- `R^𝔻_{ŷy} e_{j(y)} = [ŷ = y] e_{j(y)}` (14.gmatched). -/
theorem RD_matched (yh y : ι) :
    RD R yh y *ᵥ Pi.single (cl y) 1 = if yh = y then Pi.single (cl y) 1 else 0 := by
  rw [RD, ← mulVec_mulVec, ← mulVec_mulVec, copyMatrix_mulVec_single, single_pair, induced_mulVec,
    inducedOp_theta hR cl matched]
  split_ifs
  · rw [← single_pair, copyMatrix_conjTranspose_mulVec_single]
  · have : StepsFiveWire.vec (0 : Matrix Cl Cl ℂ) = 0 := rfl
    rw [this, mulVec_zero]

include hR in
/-- `R^𝔻_{ŷy} ∑_J e_J = [ŷ = y] ∑_J e_J`. -/
theorem RD_ones (yh y : ι) :
    RD R yh y *ᵥ (fun _ => (1 : ℂ)) = if yh = y then (fun _ : Cl => (1 : ℂ)) else fun _ => 0 := by
  rw [RD, ← mulVec_mulVec, ← mulVec_mulVec, copy_ones, vecOne, induced_mulVec, inducedOp_one hR]
  split_ifs
  · rw [← vecOne, copyAdj_vecOne]
  · have : StepsFiveWire.vec (0 : Matrix Cl Cl ℂ) = 0 := rfl
    rw [this, mulVec_zero]; rfl

theorem copy_mulVec (φ : Cl → ℂ) : copyMatrix Cl *ᵥ φ = StepsFiveWire.vec (diagonal φ) := by
  funext ⟨a, b⟩
  simp only [mulVec, dotProduct, copyMatrix, StepsFiveWire.vec, diagonal_apply]
  rw [Finset.sum_eq_single a (fun J _ hJ => by simp [Ne.symm hJ]) (by simp)]
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]

include comm in
theorem inducedOp_diagonal (yh y : ι) (φ : Cl → ℂ) :
    inducedOp R yh y (diagonal φ) = diagonal (RD R yh y *ᵥ φ) := by
  apply StepsFiveWire.vec_injective
  rw [← induced_mulVec, ← copy_mulVec, ← copy_mulVec, RD]
  have fix : Ptheta *ᵥ (copyMatrix Cl *ᵥ φ) = copyMatrix Cl *ᵥ φ := by
    rw [Ptheta, mulVec_mulVec, Matrix.mul_assoc, copyM_iso, Matrix.mul_one]
  conv_lhs => rw [← fix]
  rw [mulVec_mulVec, ← comm, ← mulVec_mulVec, Ptheta, ← mulVec_mulVec]
  simp only [mulVec_mulVec, Matrix.mul_assoc]

include hR in
/-- (14.hatprod): `R̂_{ŷy}(X Y) = ∑_{y'} R̂_{y'y}(X) R̂_{ŷy'}(Y)`. -/
theorem inducedOp_mul (yh y : ι) (X Y : Matrix Cl Cl ℂ) :
    inducedOp R yh y (X * Y) = ∑ y', inducedOp R y' y X * inducedOp R yh y' Y := by
  have key : ∀ a b, ∑ y', R a y * X * R a y' * (R b y' * Y * R b yh) =
      if a = b then R a y * X * Y * R a yh else 0 := by
    intro a b
    have e : ∀ y', R a y * X * R a y' * (R b y' * Y * R b yh) = R a y * X * (R a y' * R b y') * Y * R b yh :=
      fun y' => by simp only [Matrix.mul_assoc]
    rw [Finset.sum_congr rfl fun y' _ => e y']
    simp_rw [hR.col a b]
    by_cases h : a = b
    · subst h
      simp only [if_true]
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hR.rowSum a, Matrix.mul_one]
    · simp only [h, if_false, Matrix.mul_zero, Matrix.zero_mul, Finset.sum_const_zero]
  simp only [inducedOp]
  rw [show (∑ y', (∑ a, R a y * X * R a y') * (∑ b, R b y' * Y * R b yh)) =
      ∑ b, ∑ a, ∑ y', R a y * X * R a y' * (R b y' * Y * R b yh) from by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]]
  simp only [key, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Matrix.mul_assoc]


include hR comm in
/-- (14.gprod): `R^𝔻_{ŷy}(ψ ⋅ χ) = ∑_{y'} (R^𝔻_{y'y} ψ) ⋅ (R^𝔻_{ŷy'} χ)`. -/
theorem RD_prod (yh y : ι) (ψ χ : Cl → ℂ) :
    RD R yh y *ᵥ (ψ * χ) = ∑ y', (RD R y' y *ᵥ ψ) * (RD R yh y' *ᵥ χ) := by
  apply Matrix.diagonal_injective
  rw [← inducedOp_diagonal comm, show diagonal (ψ * χ) = diagonal ψ * diagonal χ from
    (Matrix.diagonal_mul_diagonal ψ χ).symm, inducedOp_mul hR]
  simp only [inducedOp_diagonal comm, Matrix.diagonal_mul_diagonal]
  ext a b
  simp [Matrix.sum_apply, Matrix.diagonal_apply, Finset.sum_apply, apply_ite]
  split_ifs <;> tauto

end SymPlGH.Paper.StepsSquareClassRight
