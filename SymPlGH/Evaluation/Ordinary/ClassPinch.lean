module

public import SymPlGH.Evaluation.Ordinary.ClassLineCharge

@[expose] public section

attribute [local simp] Function.swap

/-!
# The pinching onto the code atoms

See Section 17. The pinching
`E_D(X) = Σ_a P_a X P_a` by the atoms of the code (`pinchChannel`, Kraus operators `P_a`) has as
channel matrix the code projection read on its realigned ports:
`E_D((i, i'), (j, j')) = d · P_K((j', i'), (j, i))` (`pinchChannel_apply`, using that every atom is
self-adjoint). The realignment is the mirror image of the boundary of the placed `P_K` followed by
a rotation (`pinchPlace`): no cup, cap or crossing is added, so the placement stays plane. The
pinching is unital and trace preserving, fixes `η η*` in both directions and has the identity in
the span of its Kraus operators (`pinch_forward`, `pinch_backward`, `pinch_uniform`,
`pinch_uniform_adj`, `pinchKraus_identity`).
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix ChannelProjection
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ} (C : CodeAtoms (Fin n))

/-- The Kraus family of the pinching: `adjacentKraus (pinchKraus C) a = P_a`. -/
def pinchKraus : Matrix (Fin n × Fin n) C.A ℂ := fun p a => C.P a p.2 p.1

/-- **The pinching onto the code atoms**, `E_D(X) = Σ_a P_a X P_a`. -/
def pinchChannel : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := normalizedGramChannel (pinchKraus C) 1

/-- The Kraus operators of the pinching are the code atoms. -/
theorem pinchKraus_apply (a : C.A) : adjacentKraus (pinchKraus C) a = C.P a := by
  ext i j
  rfl

/-- Each code atom is self-adjoint, written entrywise. -/
theorem atom_conj (a : C.A) (i j : Fin n) : star (C.P a i j) = C.P a j i := by
  have := congrFun (congrFun (C.herm a) j) i
  simpa [Matrix.conjTranspose_apply] using this

/-- **The pinching is the realigned code projection.** -/
theorem pinchChannel_apply (i i' j j' : Fin n) :
    pinchChannel C (i, i') (j, j') = (C.d : ℂ) * codePK C (j', i') (j, i) := by
  simp only [pinchChannel, normalizedGramChannel, adjacentChoiOperator, Matrix.smul_apply,
    Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, pinchKraus, codePK, codeIso,
    Nat.cast_one, inv_one, one_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hd : (C.d : ℂ) ≠ 0 := C.d_ne_zero
  have hs : ((Real.sqrt C.d : ℝ) : ℂ) * ((Real.sqrt C.d : ℝ) : ℂ) = C.d := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  rw [atom_conj, star_div₀, atom_conj, Complex.star_def, Complex.conj_ofReal, one_mul,
    div_mul_div_comm, hs]
  field_simp

/-- The pinching channel fixes the identity. -/
theorem pinch_forward : pinchChannel C *ᵥ entries (1 : Matrix (Fin n) (Fin n) ℂ) = entries 1 := by
  apply normalizedGramChannel_identity _ one_pos
  simp only [pinchKraus_apply, Nat.cast_one, one_smul]
  rw [← C.total]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [C.herm, C.idem]

/-- The adjoint of the pinching channel fixes the identity. -/
theorem pinch_backward :
    (pinchChannel C)ᴴ *ᵥ entries (1 : Matrix (Fin n) (Fin n) ℂ) = entries 1 := by
  apply normalizedGramChannel_adjoint_identity _ one_pos
  simp only [pinchKraus_apply, Nat.cast_one, one_smul]
  rw [← C.total]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [C.herm, C.idem]


/-- The all-ones vector lies in the vacuum atom and is killed by every other atom. -/
theorem atom_mulVec_one (a : C.A) :
    C.P a *ᵥ (fun _ => 1) = if a = C.vac then (fun _ : Fin n => (1 : ℂ)) else 0 := by
  split_ifs with h
  · subst h
    exact C.unit
  · rw [← C.unit, Matrix.mulVec_mulVec, C.orth h, Matrix.zero_mulVec]

/-- The pinching channel fixes the all-ones vector. -/
theorem pinch_uniform : pinchChannel C *ᵥ (fun _ => 1) = fun _ => 1 := by
  have hJ : (fun _ : Fin n × Fin n => (1 : ℂ)) =
      entries (Matrix.of fun _ _ => (1 : ℂ) : Matrix (Fin n) (Fin n) ℂ) := rfl
  rw [hJ, pinchChannel, normalizedGramChannel_kraus]
  funext p
  obtain ⟨i, i'⟩ := p
  simp only [entries, Matrix.of_apply, Nat.cast_one, inv_one, one_smul, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, pinchKraus_apply, one_mul]
  have e : ∀ a : C.A, ∑ j, C.P a i j * ∑ j', star (C.P a i' j') =
      (C.P a *ᵥ fun _ => 1) i * star ((C.P a *ᵥ fun _ => 1) i') := fun a => by
    simp only [Matrix.mulVec, dotProduct, mul_one, star_sum, Finset.sum_mul]
  simp only [e, atom_mulVec_one]
  rw [Finset.sum_eq_single C.vac]
  · simp
  · intro a _ h
    simp [h]
  · simp

/-- The adjoint of the pinching channel fixes the all-ones vector. -/
theorem pinch_uniform_adj : (pinchChannel C)ᴴ *ᵥ (fun _ => 1) = fun _ => 1 := by
  have hJ : (fun _ : Fin n × Fin n => (1 : ℂ)) =
      entries (Matrix.of fun _ _ => (1 : ℂ) : Matrix (Fin n) (Fin n) ℂ) := rfl
  rw [hJ, pinchChannel, normalizedGramChannel_adjoint, normalizedGramChannel_kraus]
  funext p
  obtain ⟨j, j'⟩ := p
  simp only [entries, Matrix.of_apply, Nat.cast_one, inv_one, one_smul, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, adjacentKraus_adjointAdjacentFactor,
    pinchKraus_apply, one_mul, star_star]
  have e : ∀ a : C.A, ∑ i, star (C.P a i j) * ∑ i', C.P a i' j' =
      (C.P a *ᵥ fun _ => 1) j * star ((C.P a *ᵥ fun _ => 1) j') := fun a => by
    simp only [Matrix.mulVec, dotProduct, mul_one, star_sum, Finset.sum_mul, atom_conj]
  simp only [e, atom_mulVec_one]
  rw [Finset.sum_eq_single C.vac]
  · simp
  · intro a _ h
    simp [h]
  · simp

section Placement

open SymPlGH.TwoSorted (operatorContour)

variable {Lib : OrderedTensorLibrary (Fin n) ℂ}

local notation "PR" => PlacedRectangular Lib (RingHom.id ℂ)

theorem pinch_ports (x y : Fin 2 → Fin n) :
    ((operatorContour x y ∘ (finAddFlip : Fin (1 + 3) ≃ Fin (3 + 1))) ∘ Fin.rev) =
      operatorContour ![x 0, y 0] ![x 1, y 1] := by
  funext i
  fin_cases i <;> rfl

/-- **The pinching is placed** wherever the code projection is: the mirror image of the boundary of
`P_K` rotated by one port (no cup, cap or crossing is added). -/
def pinchPlace (F : PR (rectOf n (X := pair) (Y := pair) (codePK C))) :
    PR ((pinchChannel C).submatrix (finTwoArrowEquiv (Fin n)) (finTwoArrowEquiv (Fin n))) := by
  let first := ordinaryRectangularTensor (a := 2) (b := 2) F.table
  have firstActual : first ∈ Lib.values 4 := F.actual
  let result (p : Fin 4 → Fin n) :=
    first ((p ∘ (finAddFlip : Fin (1 + 3) ≃ Fin (3 + 1))) ∘ Fin.rev)
  have actual : result ∈ Lib.values 4 :=
    Lib.rotateBlocks (a := 1) (b := 3) (Lib.reflect firstActual)
  have hd : (C.d : ℂ) ≠ 0 := C.d_ne_zero
  refine ⟨ordinaryRectangularTable (a := 2) (b := 2) result,
    Lib.rectangular_of_boundary (a := 2) (b := 2) result actual,
    F.scale / C.d, div_ne_zero F.nonzero hd, ?_⟩
  ext y x
  change first ((operatorContour x y ∘ (finAddFlip : Fin (1 + 3) ≃ Fin (3 + 1))) ∘ Fin.rev) =
    (F.scale / C.d) * pinchChannel C (y 0, y 1) (x 0, x 1)
  rw [pinch_ports x y]
  dsimp only [first]
  erw [ordinaryRectangularTensor_contour]
  have firstRead := congrArg (fun M : Matrix (Fin 2 → Fin n) (Fin 2 → Fin n) ℂ =>
    M ![x 1, y 1] ![x 0, y 0]) F.read
  change F.table _ _ = F.scale * codePK C (x 1, y 1) (x 0, y 0) at firstRead
  rw [firstRead, pinchChannel_apply]
  field_simp

end Placement

section Expectation

variable {Lib : OrderedTensorLibrary (Fin n) ℂ}

local notation "PR" => PlacedRectangular Lib (RingHom.id ℂ)

end Expectation

end SymPlGH.Evaluation.Ordinary
