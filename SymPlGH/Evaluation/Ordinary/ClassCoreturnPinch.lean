module

public import SymPlGH.Evaluation.Ordinary.ClassReturnPinch

@[expose] public section

attribute [local simp] Function.swap

/-!
# The coreturn of a passage through the pinching

See Section 17. The other composite, `Ψ' = Φ E_D Φ*`
(`coreturnPinch`), is the channel of the family `W_y P_a W_z*` (`coreturnPinch_eq`). It is placed,
unital and trace preserving, fixes `η η*` in both directions, and has the identity in the span of
its Kraus operators (`Σ_{y, a} W_y P_a W_y* = Σ_y W_y W_y* = I`). So it is an anchored expectation
(`coreturnPinch_mem`), and maximality puts every `W_y P_a W_z*` in the code
(`coreturnPinch_kraus_mem_code`).
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix ChannelProjection
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))

/-- The Kraus family of the coreturn: `W_y P_a W_z*`. -/
def coreturnKraus (t : Fin n × Fin n → ℂ) :
    (Fin n × Fin n) × (C.A × (Fin n × Fin n)) → Matrix (Fin n) (Fin n) ℂ :=
  fun p => stateBlock D t p.1 * (C.P p.2.1 * (stateBlock D t p.2.2)ᴴ)

/-- **The coreturn of the passage of `t` through the pinching.** -/
def coreturnPinch (t : Fin n × Fin n → ℂ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  krausChannel (coreturnKraus D C t)

/-- The coreturn through the pinching is the state channel after the pinching after the adjoint
    state channel. -/
theorem coreturnPinch_eq (t : Fin n × Fin n → ℂ) :
    coreturnPinch D C t = stateChannel D t * (pinchChannel C * (stateChannel D t)ᴴ) := by
  rw [stateChannel_eq_kraus, pinchChannel_eq_kraus, krausChannel_conjTranspose, krausChannel_mul,
    krausChannel_mul]
  rfl

/-- For a unit state `t`, the state blocks form a unital Kraus family. -/
theorem stateBlock_unital {t : Fin n × Fin n → ℂ} (ht : ∑ x, star (t x) * t x = 1) :
    ∑ y, stateBlock D t y * (stateBlock D t y)ᴴ = 1 := by
  ext e₁ e₂
  have h := stateW_unital D ht e₁ e₂
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, stateBlock,
    Matrix.of_apply, Matrix.one_apply]
  rw [← h]

/-- For a unit state, the identity lies in the span of the Kraus operators of the coreturn. -/
theorem coreturnKraus_identity {t : Fin n × Fin n → ℂ} (ht : ∑ x, star (t x) * t x = 1) :
    (1 : Matrix (Fin n) (Fin n) ℂ) ∈
      Submodule.span ℂ (Set.range (adjacentKraus (krausMat (coreturnKraus D C t)))) := by
  have e : (1 : Matrix (Fin n) (Fin n) ℂ) =
      ∑ y, ∑ a, adjacentKraus (krausMat (coreturnKraus D C t)) (y, (a, y)) := by
    simp only [krausMat_adjacent, coreturnKraus]
    rw [← stateBlock_unital D ht]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Matrix.mul_sum, ← Finset.sum_mul, C.total, Matrix.one_mul]
  rw [e]
  exact Submodule.sum_mem _ fun y _ => Submodule.sum_mem _ fun a _ =>
    Submodule.subset_span ⟨_, rfl⟩

/-- For a unit state, the coreturn fixes the identity. -/
theorem coreturnPinch_forward {t : Fin n × Fin n → ℂ} (ht : ∑ x, star (t x) * t x = 1) :
    coreturnPinch D C t *ᵥ entries (1 : Matrix (Fin n) (Fin n) ℂ) = entries 1 := by
  rw [coreturnPinch_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    stateChannel_backward D ht, pinch_forward, stateChannel_forward D ht]

/-- For a unit state, the adjoint coreturn fixes the identity. -/
theorem coreturnPinch_backward {t : Fin n × Fin n → ℂ} (ht : ∑ x, star (t x) * t x = 1) :
    (coreturnPinch D C t)ᴴ *ᵥ entries (1 : Matrix (Fin n) (Fin n) ℂ) = entries 1 := by
  rw [coreturnPinch_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    stateChannel_backward D ht, pinch_backward, stateChannel_forward D ht]

/-- For a unit state, the coreturn fixes the all-ones vector. -/
theorem coreturnPinch_uniform {t : Fin n × Fin n → ℂ} (ht : ∑ x, star (t x) * t x = 1) :
    coreturnPinch D C t *ᵥ (fun _ => 1) = fun _ => 1 := by
  rw [coreturnPinch_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    stateChannel_uniform_adj D ht, pinch_uniform, stateChannel_uniform D ht]

/-- For a unit state, the adjoint coreturn fixes the all-ones vector. -/
theorem coreturnPinch_uniform_adj {t : Fin n × Fin n → ℂ} (ht : ∑ x, star (t x) * t x = 1) :
    (coreturnPinch D C t)ᴴ *ᵥ (fun _ => 1) = fun _ => 1 := by
  rw [coreturnPinch_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    stateChannel_uniform_adj D ht, pinch_uniform_adj, stateChannel_uniform D ht]

section Expectation

variable {Lib : OrderedTensorLibrary (Fin n) ℂ}

local notation "PR" => PlacedRectangular Lib (RingHom.id ℂ)
local notation "Ast" => (Word.letter () : Word Unit)

/-- **The coreturn through the pinching is placed**: the placed trace dual of the channel, then the
placed pinching, then the placed channel. -/
def coreturnPinchPlace (hstar : ∀ m f, f ∈ Lib.values m → (fun y => star (f y)) ∈ Lib.values m)
    (t : Fin n × Fin n → ℂ)
    (F : PR (rectOf n (X := Ast) (Y := .tensor (.tensor Ast Ast) Ast) (stateW D t)))
    (FK : PR (rectOf n (X := pair) (Y := pair) (codePK C))) :
    PR ((coreturnPinch D C t).submatrix (finTwoArrowEquiv (Fin n)) (finTwoArrowEquiv (Fin n))) := by
  let e := finTwoArrowEquiv (Fin n)
  let A := stateChannel D t
  let P := stateChannelPlace D t F (conjPlace hstar F)
  let E := pinchPlace C FK
  let adjoint : PR (Aᴴ.submatrix e e) :=
    ((conjPlace hstar P).transpose).congr (by
      rw [← Matrix.conjTranspose_submatrix]
      ext i j
      rfl)
  let PE := (adjoint.series E).congr (Matrix.submatrix_mul_equiv (pinchChannel C) Aᴴ e e e)
  refine (PE.series P).congr ?_
  rw [Matrix.submatrix_mul_equiv, coreturnPinch_eq]

/-- **The coreturn through the pinching is an anchored expectation of the library.** -/
theorem coreturnPinch_mem [NeZero n]
    (hstar : ∀ m f, f ∈ Lib.values m → (fun y => star (f y)) ∈ Lib.values m)
    {t : Fin n × Fin n → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (F : PR (rectOf n (X := Ast) (Y := .tensor (.tensor Ast Ast) Ast) (stateW D t)))
    (FK : PR (rectOf n (X := pair) (Y := pair) (codePK C)))
    (finite : (projectiveRay ℂ '' Lib.values 4).Finite) :
    coreturnPinch D C t ∈ PlacedAnchoredChannel.expectationFamily Lib (RingHom.id ℂ) := by
  let e := finTwoArrowEquiv (Fin n)
  let A := coreturnPinch D C t
  let P := coreturnPinchPlace D C hstar t F FK
  let adjoint : PR (Aᴴ.submatrix e e) :=
    ((conjPlace hstar P).transpose).congr (by
      rw [← Matrix.conjTranspose_submatrix]
      ext i j
      rfl)
  let returnPlacement := (P.series adjoint).congr (Matrix.submatrix_mul_equiv Aᴴ A e e e)
  have rays := returnPlacement.finite_pairPowerRays (Aᴴ * A) finite
  have forward := coreturnPinch_forward D C ht
  have backward := coreturnPinch_backward D C ht
  have anchor := coreturnPinch_uniform D C ht
  have anchorAdj := coreturnPinch_uniform_adj D C ht
  have live : (fun _ : Fin n × Fin n => (1 : ℂ)) ≠ 0 := by
    intro zero
    exact one_ne_zero (congrFun zero (0, 0))
  have init := (channel_returns_of_finite_fixed_powerRays A _ _ live anchor anchorAdj rays).1
  have identity := coreturnKraus_identity D C ht
  have same : A = Aᴴ * A :=
    normalizedGramChannel_eq_return_of_identity_in_krausSpan (krausMat (coreturnKraus D C t))
      one_pos forward backward init identity
  have hermitian := Matrix.isHermitian_conjTranspose_mul_self A
  rw [← same] at hermitian init
  exact ⟨⟨PlacedRectangular.toPairPlacement_of_uniform A P anchor,
    ⟨_, inferInstance, krausMat (coreturnKraus D C t), 1, one_pos, rfl⟩, forward, backward, anchor⟩,
    hermitian, init⟩

end Expectation

section Lift

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **The coreturns of the passage of a state through the pinching lie in the code**:
`W_y P_a W_z* ∈ D`. -/
theorem coreturnPinch_kraus_mem_code (hdiag : ∀ a, L.core a a = 1)
    (S : PlacedUniformCodeModel (classLibrary L) (RingHom.id ℂ))
    {t : Fin L.order × Fin L.order → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (member : coreturnPinch (triangleDataOfLift L hdiag) (codeAtomsOf S) t ∈
      PlacedAnchoredChannel.expectationFamily (classLibrary L) (RingHom.id ℂ))
    (p : (Fin L.order × Fin L.order) × ((codeAtomsOf S).A × (Fin L.order × Fin L.order))) :
    coreturnKraus (triangleDataOfLift L hdiag) (codeAtomsOf S) t p ∈ (codeAtomsOf S).code := by
  rw [← krausMat_adjacent (coreturnKraus (triangleDataOfLift L hdiag) (codeAtomsOf S) t) p]
  apply mem_code_of_fixed
  apply S.split.commutantChannel_fixes_of_commutes
  intro Y hY
  have fixF : coreturnPinch (triangleDataOfLift L hdiag) (codeAtomsOf S) t *ᵥ
      ChannelProjection.entries Y = ChannelProjection.entries Y := by
    obtain ⟨_, h2⟩ := S.common _ member
    rw [← hY, Matrix.mulVec_mulVec, h2]
  exact ((normalizedGramChannel_fixed_iff_commutes_of_identities
    (krausMat (coreturnKraus (triangleDataOfLift L hdiag) (codeAtomsOf S) t)) one_pos
    (coreturnPinch_forward _ _ ht) (coreturnPinch_backward _ _ ht) Y).mp fixF p).1

end Lift

end SymPlGH.Evaluation.Ordinary
