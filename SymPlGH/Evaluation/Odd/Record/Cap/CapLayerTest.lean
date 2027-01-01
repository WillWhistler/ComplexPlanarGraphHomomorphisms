module

public import SymPlGH.Evaluation.Odd.Record.PerimeterCaps
public import SymPlGH.Evaluation.Odd.Record.SelectedTransport

/-!
# The cap layer on a state is tested by the reduced operator of the passed state

See Section 15. The layer `1_l ⊗ X ⊗ 1_r` acts at the unit as
`growOp l r X`. It kills a state `v` on `F(l u r)` exactly when `(1 ⊗ X ⊗ 1)` kills, read in `ℂ`, the
state `v` passed through the letters of `l` (`passedState`), so exactly when
`Tr(M Xᴴ X) = 0` for the reduced operator `M` of the passed state on `R × Y_u`
(`growOp_mulVec_eq_zero_iff`, `growOp_mulVec_eq_zero_iff_trace`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.States SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- **The state passed through the letters of `l`**, read in `ℂ`: the vector
`(c_l ⊗ I_u) v(·, z)` on `Y_l × (R × Y_u)` at every position `z` of `r`. -/
def passedState (l u r : List (Fin R.letters))
    (v : R.Reg × WordIdx R.letterDim ((l ++ u) ++ r) → L.K) :
    WordIdx R.letterDim l × (R.Reg × WordIdx R.letterDim u) × WordIdx R.letterDim r → ℂ :=
  fun p => L.complexEmbedding
    ((passFirst (wordPassage (R.refPassage laws) l) (WordIdx R.letterDim u) *ᵥ
      fun q => v (q.1, (appendEquiv R.letterDim (l ++ u) r).symm
        ((appendEquiv R.letterDim l u).symm q.2, p.2.2))) (p.1, p.2.1))

/-- A matrix reindexed by bijections kills a reindexed vector iff the matrix kills the vector. -/
theorem mulVec_submatrix_equiv_eq_zero_iff {m n m' n' : Type} [Fintype n] [Fintype n']
    (A : Matrix m n L.K) (e₁ : m' ≃ m) (e₂ : n' ≃ n) (v : n' → L.K) :
    A.submatrix e₁ e₂ *ᵥ v = 0 ↔ A *ᵥ (v ∘ e₂.symm) = 0 := by
  rw [Matrix.submatrix_mulVec_equiv]
  constructor
  · intro h
    funext i
    have := congrFun h (e₁.symm i)
    simpa using this
  · intro h
    rw [h]
    rfl

/-- **The layer `1_l ⊗ X ⊗ 1_r` kills a state exactly when `1 ⊗ X ⊗ 1` kills the passed state.** -/
theorem growOp_mulVec_eq_zero_iff (l r : List (Fin R.letters)) {u V : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim V) (R.Reg × WordIdx R.letterDim u) L.K)
    (v : R.Reg × WordIdx R.letterDim ((l ++ u) ++ r) → L.K) :
    R.growOp laws l r X *ᵥ v = 0 ↔
      midApply (X.map L.complexEmbedding) (R.passedState laws l u r v) = 0 := by
  rw [growOp, mulVec_submatrix_equiv_eq_zero_iff, extendRight_mulVec_eq_zero_iff]
  simp only [mulVec_submatrix_equiv_eq_zero_iff, loopMap_mulVec_eq_zero_iff]
  exact onSecond_slices_eq_zero_iff R X (fun z => passFirst (wordPassage (R.refPassage laws) l)
    (WordIdx R.letterDim u) *ᵥ fun q => v (q.1, (appendEquiv R.letterDim (l ++ u) r).symm
      ((appendEquiv R.letterDim l u).symm q.2, z)))

/-- **The passed state vanishes exactly when the state does**: `c_l` is invertible. -/
theorem passedState_eq_zero_iff (l u r : List (Fin R.letters))
    (v : R.Reg × WordIdx R.letterDim ((l ++ u) ++ r) → L.K) :
    R.passedState laws l u r v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hz : ∀ z, (passFirst (wordPassage (R.refPassage laws) l) (WordIdx R.letterDim u) *ᵥ
        fun q => v (q.1, (appendEquiv R.letterDim (l ++ u) r).symm
          ((appendEquiv R.letterDim l u).symm q.2, z))) = 0 := by
      intro z
      funext p
      have := congrFun h (p.1, p.2, z)
      exact (map_eq_zero_iff _ L.complexEmbedding.injective).mp this
    have hz' : ∀ z, (fun q : R.Reg × (WordIdx R.letterDim l × WordIdx R.letterDim u) =>
        v (q.1, (appendEquiv R.letterDim (l ++ u) r).symm
          ((appendEquiv R.letterDim l u).symm q.2, z))) = 0 := by
      intro z
      have e := congrArg (fun w => passFirstInv (wordPassage (R.refPassage laws) l)
        (WordIdx R.letterDim u) *ᵥ w) (hz z)
      simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at e
      rwa [passFirstInv_mul, Matrix.one_mulVec] at e
    funext q
    obtain ⟨s, x⟩ := q
    have := congrFun (hz' ((appendEquiv R.letterDim (l ++ u) r) x).2)
      (s, appendEquiv R.letterDim l u ((appendEquiv R.letterDim (l ++ u) r) x).1)
    simpa using this
  · rintro rfl
    funext p
    simp only [passedState, Pi.zero_apply]
    rw [show (fun _ : R.Reg × (WordIdx R.letterDim l × WordIdx R.letterDim u) => (0 : L.K)) = 0
      from rfl, Matrix.mulVec_zero]
    simp

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
