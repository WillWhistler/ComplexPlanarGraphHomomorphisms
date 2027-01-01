module

public import SymPlGH.Evaluation.Ordinary.Palette.StateXSplit

/-!
# The left action of the strand on an odd strand

Lemmas 17.7, 17.9 and 17.20 and Theorem 17.23 (the balanced actions `A ⊗ X → X` and `X ⊗ A → X` and their
adjoints; `T` intertwines the passages for the oriented dual of `X`, by the genuine mate). The left action of the
strand on an odd strand (`leftActDiag`) is, on `X`, the product on the first strand of its pair between the read
projections and, on the oriented dual, the generated left action of the odd extras. Both expand to COPY's product on
the class strand between the charts (`stateExp_leftActDiag`). So the left action is a unital associative left action
with the Frobenius law relative to the read projection (`leftUnit_route`, `leftTwice_route`, `leftFrob_route`), and it
commutes with the right action through the split (`leftSplit_route`), each checked in host coordinates.

At every reading the left action of a state (`leftActX`) inherits these laws: the unit acts as the read projection
(`leftActX_unit`), actions compose as the reversed product of the states (`leftActX_comp`), the adjoint of an action
is the action of the involution through the left of the cup (`leftActX_adjoint`), and left actions commute with right
actions through the split (`leftActX_comm_splitActX`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-- **The left action of the strand on an odd strand**, `A ⊗ X → X`: on `X` the product on the first strand of the
pair between the read projections, on its dual the generated left action. -/
def leftActDiag : (o : Bool) →
    Diagram (statePalette P words).Gen (.tensor αA (.letter (some (CompiledLetter.odd o))))
      (.letter (some (CompiledLetter.odd o)))
  | true => .comp (.tensor (.id αA) (.gen (pairOpenG P words true)))
      (.comp (.adjoint (.assoc αA αA αA)) (.comp (.tensor (.gen (mulAGen P words)) (.id αA))
        (.gen (pairCloseG P words true))))
  | false => .gen (leftActDualG P words)

/-- The class left action is the adjoint of the class copy. -/
theorem classLeftAct_eq {n : ℕ} : classLeftAct (n := n) = (classCopy (n := n))ᴴ := by
  ext C p
  simp [classLeftAct, classCopy, conjTranspose_apply]

/-- **The product on the first strand of the pair between the read projections** is the compression of COPY's
product, in host coordinates. -/
theorem leftPair_host {n : ℕ} (J : Matrix (Fin n × Fin n) (Fin n) ℂ)
    (hc : Jᴴ * leftActTilde (n := n) * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J) = classLeftAct (n := n)) :
    (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) * (J * Jᴴ) *
            ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
          (((1 : Matrix (Fin n) (Fin n) ℂ) * (classCopy (n := n))ᴴ *
              ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) ⊗ₖ
            (1 : Matrix (Fin n) (Fin n) ℂ)) *
        (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) *
          (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ
            (1 : Matrix (Fin n) (Fin n) ℂ)))ᴴ *
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        (J * Jᴴ) * (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ))) =
    J * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J)ᴴ := by
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.one_kronecker_one]
  have hT : ((classCopy (n := n))ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))ᴴ = leftActTilde (n := n) :=
    leftActTilde_eq.symm
  have hk : (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (J * Jᴴ) =
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J) * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J)ᴴ := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((classCopy (n := n))ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)), hT, hk,
    ← Matrix.mul_assoc (leftActTilde (n := n)), ← Matrix.mul_assoc Jᴴ, ← Matrix.mul_assoc Jᴴ, hc, classLeftAct_eq,
    ← Matrix.mul_assoc]

/-- The state expansion of the left action diagram is the odd chart composed with the class copy
    formula. -/
theorem stateExp_leftActDiag (o : Bool) :
    stateExp P words ((statePalette P words).read' (leftActDiag P words o)) =
      oddChartOf P o * (classCopy (n := L.order))ᴴ *
        ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ oddChartOf P o)ᴴ := by
  cases o
  · simp only [leftActDiag, stateExp_read'_gen, stateRange_tensor, stateRange_even, stateRange_odd,
      Matrix.one_mul, Matrix.one_kronecker_one]
    rw [← classLeftAct_eq]
    exact (Matrix.mul_one _).trans rfl
  · simp only [leftActDiag, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
      stateExp_read'_assoc, stateExp_read'_gen, stateRange_tensor, stateRange_even, stateRange_odd, mulAGen_val,
      pairOpenG_val', pairCloseG_val']
    exact leftPair_host (oddChartOf P true) (leftAct_compress P.tri P.φ₀_norm)

/-! ## The module laws of the left action in host coordinates -/

/-- The snake law of COPY on the class strand with its unit, on the left. -/
theorem classCopy_snakeL {n : ℕ} :
    ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (classCopy (n := n))ᴴ) * ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) *
        ((classCopy (n := n) * unitMatrix (n := n)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (ofEquiv (Equiv.uniqueProd (Fin n) Unit))ᴴ = classCopy (n := n) := by
  have hF : ∀ {k : Type} (Y : Matrix (Fin n × Fin n) k ℂ),
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (classCopy (n := n))ᴴ) *
          (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) *
            ((classCopy (n := n) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * Y)) =
        classCopy (n := n) * ((classCopy (n := n))ᴴ * Y) := by
    intro k Y
    have h : ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (classCopy (n := n))ᴴ) *
        (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) * (classCopy (n := n) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) =
        classCopy (n := n) * (classCopy (n := n))ᴴ := by
      have h0 := congrArg Matrix.conjTranspose (copy_coassoc (ι := Fin n))
      simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
        ofEquiv_adj, Equiv.symm_symm, Matrix.mul_assoc] at h0
      exact h0
    have h' := congrArg (· * Y) h
    simp only [Matrix.mul_assoc] at h'
    exact h'
  have hU : (classCopy (n := n))ᴴ * (unitMatrix (n := n) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) =
      ofEquiv (Equiv.uniqueProd (Fin n) Unit) :=
    copy_unit_left
  have hk : (classCopy (n := n) * unitMatrix (n := n)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) =
      (classCopy (n := n) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        (unitMatrix (n := n) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  rw [hk]
  simp only [Matrix.mul_assoc]
  rw [hF, ← Matrix.mul_assoc (classCopy (n := n))ᴴ, hU, mul_ofEquiv_adj, Matrix.mul_one]

/-- The adjoint of the compressed product. -/
theorem leftHost_adj {n : ℕ} (J : Matrix (Fin n × Fin n) (Fin n) ℂ) :
    (J * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J)ᴴ)ᴴ =
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J) * classCopy (n := n) * Jᴴ := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- **The unit of the strand acts on the left as the read projection**, in host coordinates. -/
theorem leftUnit_host {n : ℕ} (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (hJ : Jᴴ * J = 1) :
    J * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J)ᴴ *
        (((1 : Matrix (Fin n) (Fin n) ℂ) * unitMatrix (n := n) * (1 : Matrix Unit Unit ℂ)) ⊗ₖ
          (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
      (ofEquiv (Equiv.uniqueProd (Fin n × Fin n) Unit) *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)))ᴴ =
    (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) * (J * Jᴴ) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (J * Jᴴ) *
        (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) := by
  have hk : ∀ {k : Type} (Y : Matrix (Unit × (Fin n × Fin n)) k ℂ),
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Jᴴ) *
          ((unitMatrix (n := n) ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) * Y) =
        (unitMatrix (n := n) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (((1 : Matrix Unit Unit ℂ) ⊗ₖ Jᴴ) * Y) := by
    intro k Y
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  have e : ((1 : Matrix Unit Unit ℂ) ⊗ₖ Jᴴ) * (ofEquiv (Equiv.uniqueProd (Fin n × Fin n) Unit))ᴴ =
      (ofEquiv (Equiv.uniqueProd (Fin n) Unit))ᴴ * Jᴴ := by
    have h := congrArg Matrix.conjTranspose
      (SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_uniqueProd_kronecker (α := Fin n) (α' := Fin n × Fin n) J)
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] at h
    exact h
  have hU : (classCopy (n := n))ᴴ * (unitMatrix (n := n) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) =
      ofEquiv (Equiv.uniqueProd (Fin n) Unit) :=
    copy_unit_left
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.one_kronecker_one]
  rw [conjTranspose_kronecker, conjTranspose_one]
  simp only [Matrix.mul_assoc]
  rw [hk, e, ← Matrix.mul_assoc (classCopy (n := n))ᴴ, hU, ← Matrix.mul_assoc (ofEquiv (Equiv.uniqueProd (Fin n) Unit)),
    mul_ofEquiv_adj, Matrix.one_mul, ← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]

/-- **Two left actions are the action of the product**, in host coordinates. -/
theorem leftTwice_host {n : ℕ} (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (hJ : Jᴴ * J = 1) :
    J * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J)ᴴ *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (J * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J)ᴴ)) =
      J * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J)ᴴ *
          (((1 : Matrix (Fin n) (Fin n) ℂ) * (classCopy (n := n))ᴴ *
              ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) ⊗ₖ
            (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
        (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)) *
          (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ
            (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)))ᴴ := by
  have h1 : ∀ {k : Type} (Z : Matrix (Fin n) k ℂ),
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Jᴴ) * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (J * Z)) =
        (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Z := by
    intro k Z
    rw [← mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc, hJ, Matrix.one_mul]
  have h2 : (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ((classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Jᴴ)) =
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (classCopy (n := n))ᴴ) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Jᴴ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have h3 : ∀ {k : Type} (Y : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) k ℂ),
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Jᴴ) *
          (((classCopy (n := n))ᴴ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) * Y) =
        ((classCopy (n := n))ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
          (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ Jᴴ) * Y) := by
    intro k Y
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  have hAs : ∀ {k : Type} (Y : Matrix ((Fin n × Fin n) × Fin n) k ℂ),
      (classCopy (n := n))ᴴ * (((classCopy (n := n))ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * Y) =
        (classCopy (n := n))ᴴ * (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (classCopy (n := n))ᴴ) *
          (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) * Y)) := by
    intro k Y
    have h := congrArg (· * Y) (classCopy_assoc (n := n))
    simp only [Matrix.mul_assoc] at h
    exact h
  have hA : ∀ {k : Type} (Y : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) k ℂ),
      ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) * (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ Jᴴ) * Y) =
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Jᴴ)) *
          (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)) * Y) := by
    intro k Y
    have h := SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_assoc_kronecker (1 : Matrix (Fin n) (Fin n) ℂ)
      (1 : Matrix (Fin n) (Fin n) ℂ) Jᴴ
    rw [Matrix.one_kronecker_one] at h
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.one_kronecker_one]
  rw [conjTranspose_kronecker, conjTranspose_one]
  simp only [Matrix.mul_assoc]
  rw [h1, h2, h3, hAs, hA, mul_ofEquiv_adj, Matrix.mul_one]

/-- **The adjoint left action is the left action after the cup of the strand**, in host coordinates. -/
theorem leftFrob_host {n : ℕ} (J : Matrix (Fin n × Fin n) (Fin n) ℂ) :
    (J * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J)ᴴ)ᴴ =
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (J * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J)ᴴ)) *
            (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)) *
              (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ
                (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ))) *
          ((((1 : Matrix (Fin n) (Fin n) ℂ) * (classCopy (n := n))ᴴ *
                ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)))ᴴ *
              ((1 : Matrix (Fin n) (Fin n) ℂ) * unitMatrix (n := n) * (1 : Matrix Unit Unit ℂ))) ⊗ₖ
            (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
        (ofEquiv (Equiv.uniqueProd (Fin n × Fin n) Unit) *
          ((1 : Matrix Unit Unit ℂ) ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)))ᴴ := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (J * ((classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Jᴴ))) =
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J) * (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (classCopy (n := n))ᴴ) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Jᴴ))) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  have hA : ∀ {k : Type} (Y : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) k ℂ),
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Jᴴ)) *
          (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)) * Y) =
        ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) *
          (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ Jᴴ) * Y) := by
    intro k Y
    have h := SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_assoc_kronecker (1 : Matrix (Fin n) (Fin n) ℂ)
      (1 : Matrix (Fin n) (Fin n) ℂ) Jᴴ
    rw [Matrix.one_kronecker_one] at h
    rw [← Matrix.mul_assoc, ← h, Matrix.mul_assoc]
  have hk : ∀ {k : Type} (Y : Matrix (Unit × (Fin n × Fin n)) k ℂ),
      ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ Jᴴ) *
          (((classCopy (n := n) * unitMatrix (n := n)) ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) * Y) =
        ((classCopy (n := n) * unitMatrix (n := n)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
          (((1 : Matrix Unit Unit ℂ) ⊗ₖ Jᴴ) * Y) := by
    intro k Y
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  have e : ((1 : Matrix Unit Unit ℂ) ⊗ₖ Jᴴ) * (ofEquiv (Equiv.uniqueProd (Fin n × Fin n) Unit))ᴴ =
      (ofEquiv (Equiv.uniqueProd (Fin n) Unit))ᴴ * Jᴴ := by
    have h := congrArg Matrix.conjTranspose
      (SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_uniqueProd_kronecker (α := Fin n) (α' := Fin n × Fin n) J)
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] at h
    exact h
  have hS : ∀ {k : Type} (Y : Matrix (Fin n) k ℂ),
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (classCopy (n := n))ᴴ) *
          (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) *
            (((classCopy (n := n) * unitMatrix (n := n)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
              ((ofEquiv (Equiv.uniqueProd (Fin n) Unit))ᴴ * Y))) = classCopy (n := n) * Y := by
    intro k Y
    have h := congrArg (· * Y) (classCopy_snakeL (n := n))
    simp only [Matrix.mul_assoc] at h
    exact h
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.one_kronecker_one, conjTranspose_conjTranspose]
  rw [leftHost_adj, conjTranspose_kronecker, conjTranspose_one]
  simp only [Matrix.mul_assoc]
  rw [h1]
  simp only [Matrix.mul_assoc]
  rw [hA, hk, e, hS]

/-- **The left action commutes with the right action through the split**, in host coordinates. -/
theorem leftSplit_host {n : ℕ} (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (hJ : Jᴴ * J = 1) :
    ((J ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * classCopy (n := n) * Jᴴ)ᴴ *
        ((J * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J)ᴴ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) =
      J * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J)ᴴ *
          ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ((J ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * classCopy (n := n) * Jᴴ)ᴴ) *
        (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)) *
          (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) ⊗ₖ
            (1 : Matrix (Fin n) (Fin n) ℂ))) := by
  have h1 : ∀ {k : Type} (Z : Matrix (Fin n) k ℂ),
      (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * ((J * Z) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) =
        Z ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := by
    intro k Z
    rw [← mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc, hJ, Matrix.one_mul]
  have h2 : ((classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Jᴴ)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) =
      ((classCopy (n := n))ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Jᴴ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have hAs : ∀ {k : Type} (Y : Matrix ((Fin n × Fin n) × Fin n) k ℂ),
      (classCopy (n := n))ᴴ * (((classCopy (n := n))ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * Y) =
        (classCopy (n := n))ᴴ * (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (classCopy (n := n))ᴴ) *
          (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) * Y)) := by
    intro k Y
    have h := congrArg (· * Y) (classCopy_assoc (n := n))
    simp only [Matrix.mul_assoc] at h
    exact h
  have hA : ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) *
      (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Jᴴ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) =
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) *
        ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)) :=
    SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_assoc_kronecker _ _ _
  have h3 : ∀ {k : Type} [Fintype k] {l : Type} (Z : Matrix (Fin n) k ℂ) (Y : Matrix (Fin n × k) l ℂ),
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Jᴴ) * (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (J * Z)) * Y) =
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Z) * Y := by
    intro k _ l Z Y
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc, hJ, Matrix.one_mul]
  have h4 : (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ((classCopy (n := n))ᴴ * (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) =
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (classCopy (n := n))ᴴ) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  simp only [Matrix.mul_one, Matrix.one_kronecker_one]
  rw [splitHost_adj, conjTranspose_kronecker, conjTranspose_one]
  simp only [Matrix.mul_assoc]
  rw [h1, h2, hAs, hA, h3, h4]
  simp only [Matrix.mul_assoc]

/-! ## The module laws of the left action -/

/-- **The unit of the strand acting on the left**, from the odd strand to itself. -/
def leftUnitDiag (o : Bool) :
    Diagram (statePalette P words).Gen (.letter (some (CompiledLetter.odd o)))
      (.letter (some (CompiledLetter.odd o))) :=
  .comp (.adjoint (.unitL _)) (.comp (.tensor (.gen (unitAGen P words)) (.id _)) (leftActDiag P words o))

/-- The left unit diagram has the same reading as the projection diagram of the odd strand. -/
theorem leftUnit_route (o : Bool) :
    (statePalette P words).read' (leftUnitDiag P words o) = (statePalette P words).read' (projDiagX P words o) := by
  apply stateExp_injective
  simp only [leftUnitDiag, projDiagX, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id,
    stateExp_read'_adjoint, stateExp_read'_unitL, stateExp_read'_gen, stateExp_leftActDiag, stateRange_tensor,
    stateRange_even, stateRange_odd, stateRange_empty, pairOpenG_val', pairCloseG_val', unitAGen_val]
  exact leftUnit_host (oddChartOf P o) (oddChartOf_iso P o)

/-- **Two left actions.** -/
def leftTwiceDiag (o : Bool) :
    Diagram (statePalette P words).Gen (.tensor αA (.tensor αA (.letter (some (CompiledLetter.odd o)))))
      (.letter (some (CompiledLetter.odd o))) :=
  .comp (.tensor (.id αA) (leftActDiag P words o)) (leftActDiag P words o)

/-- **The left action of the product of two states.** -/
def leftMulDiag (o : Bool) :
    Diagram (statePalette P words).Gen (.tensor αA (.tensor αA (.letter (some (CompiledLetter.odd o)))))
      (.letter (some (CompiledLetter.odd o))) :=
  .comp (.adjoint (.assoc αA αA _)) (.comp (.tensor (.gen (mulAGen P words)) (.id _)) (leftActDiag P words o))

/-- Acting twice on the left reads as acting with the product. -/
theorem leftTwice_route (o : Bool) :
    (statePalette P words).read' (leftTwiceDiag P words o) = (statePalette P words).read' (leftMulDiag P words o) := by
  apply stateExp_injective
  simp only [leftTwiceDiag, leftMulDiag, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id,
    stateExp_read'_adjoint, stateExp_read'_assoc, stateExp_read'_gen, stateExp_leftActDiag, stateRange_tensor,
    stateRange_even, stateRange_odd, mulAGen_val]
  exact leftTwice_host (oddChartOf P o) (oddChartOf_iso P o)

/-- **The adjoint left action is the left action after the cup of the strand.** -/
def leftFrobDiag (o : Bool) :
    Diagram (statePalette P words).Gen (.letter (some (CompiledLetter.odd o)))
      (.tensor αA (.letter (some (CompiledLetter.odd o)))) :=
  .comp (.adjoint (.unitL _))
    (.comp (.tensor (.comp (.gen (unitAGen P words)) (.adjoint (.gen (mulAGen P words)))) (.id _))
      (.comp (.assoc αA αA _) (.tensor (.id αA) (leftActDiag P words o))))

/-- The adjoint left action reads as the Frobenius form of the left action. -/
theorem leftFrob_route (o : Bool) :
    (statePalette P words).read' (.adjoint (leftActDiag P words o)) =
      (statePalette P words).read' (leftFrobDiag P words o) := by
  apply stateExp_injective
  simp only [leftFrobDiag, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_assoc, stateExp_read'_unitL, stateExp_read'_gen, stateExp_leftActDiag, stateRange_tensor,
    stateRange_even, stateRange_odd, stateRange_empty, mulAGen_val, unitAGen_val]
  exact leftFrob_host (oddChartOf P o)

/-- **The left action followed by the right action through the split.** -/
def leftSplitDiag (o : Bool) :
    Diagram (statePalette P words).Gen (.tensor (.tensor αA (.letter (some (CompiledLetter.odd o)))) αA)
      (.letter (some (CompiledLetter.odd o))) :=
  .comp (.tensor (leftActDiag P words o) (.id αA)) (.adjoint (splitDiagS P words o))

/-- **The right action through the split followed by the left action.** -/
def splitLeftDiag (o : Bool) :
    Diagram (statePalette P words).Gen (.tensor (.tensor αA (.letter (some (CompiledLetter.odd o)))) αA)
      (.letter (some (CompiledLetter.odd o))) :=
  .comp (.assoc αA _ αA) (.comp (.tensor (.id αA) (.adjoint (splitDiagS P words o))) (leftActDiag P words o))

/-- The left action and the split commute as diagrams. -/
theorem leftSplit_route (o : Bool) :
    (statePalette P words).read' (leftSplitDiag P words o) =
      (statePalette P words).read' (splitLeftDiag P words o) := by
  apply stateExp_injective
  simp only [leftSplitDiag, splitLeftDiag, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id,
    stateExp_read'_adjoint, stateExp_read'_assoc, stateExp_leftActDiag, stateExp_splitDiagS, stateRange_even,
    stateRange_odd]
  exact leftSplit_host (oddChartOf P o) (oddChartOf_iso P o)

/-! ## The left action at a reading -/

section Reading

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

/-- **The left action of the strand on an odd strand at a reading**, `A ⊗ X → X`. -/
def leftReadX (o : Bool) :
    R.w αA ⊗ R.w (.letter (some (CompiledLetter.odd o))) ⟶ R.w (.letter (some (CompiledLetter.odd o))) :=
  (R.e αA (.letter (some (CompiledLetter.odd o)))).inv ≫ R.diag (fun g => stateGenH P words g) (leftActDiag P words o)

/-- **The left action of a state of the strand on an odd strand.** -/
def leftActX (o : Bool) (x : 𝟙_ Q ⟶ R.w αA) :
    R.w (.letter (some (CompiledLetter.odd o))) ⟶ R.w (.letter (some (CompiledLetter.odd o))) :=
  (λ_ _).inv ≫ (x ▷ R.w (.letter (some (CompiledLetter.odd o)))) ≫
    (R.e αA (.letter (some (CompiledLetter.odd o)))).inv ≫ R.diag (fun g => stateGenH P words g) (leftActDiag P words o)

/-- The left action of a state `x` on an odd strand is `x` whiskered and followed by the left
    reader. -/
theorem leftActX_eq (o : Bool) (x : 𝟙_ Q ⟶ R.w αA) :
    leftActX P words R o x = (λ_ _).inv ≫ (x ▷ R.w (.letter (some (CompiledLetter.odd o)))) ≫ leftReadX P words R o :=
  rfl

/-- **The left action of the unit of the strand is the read projection of the odd strand.** -/
theorem leftActX_unit (o : Bool) :
    leftActX P words R o (unitReadA P words R) = pairOpenR P words R o ≫ pairCloseR P words R o := by
  have h := diag_eq_of_read' P words R (leftUnit_route P words o)
  simp only [leftUnitDiag, projDiagX, GeneratedReading.diag, d.adjoint_comp, R.e_unitary, d.adjoint_whiskerRight,
    R.e₀_unitary, d.adjoint_leftUnitor, Category.assoc, Iso.inv_hom_id_assoc, tensorHom_id] at h
  simp only [leftActX, unitReadA, pairOpenR, pairCloseR, Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]
  exact h

/-- **The left action is a left action**: twice is the action after the product. -/
theorem leftReadX_assoc (o : Bool) :
    (R.w αA ◁ leftReadX P words R o) ≫ leftReadX P words R o =
      (α_ _ _ _).inv ≫ (mulReadA P words R ▷ R.w (.letter (some (CompiledLetter.odd o)))) ≫ leftReadX P words R o := by
  have h := diag_eq_of_read' P words R (leftTwice_route P words o)
  simp only [leftTwiceDiag, leftMulDiag, GeneratedReading.diag, d.adjoint_comp, R.e_unitary,
    GeneratedReading.adjoint_e_inv, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    Category.assoc, Iso.inv_hom_id_assoc, tensorHom_id, id_tensorHom] at h
  have h' := (cancel_epi (R.e αA (.tensor αA (.letter (some (CompiledLetter.odd o))))).hom).1 h
  rw [leftReadX, mulReadA, stateMulA_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc, h',
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    comp_whiskerRight, Category.assoc]

/-- **The Frobenius law of the left action**: the adjoint left action is the left action after the cup. -/
theorem leftReadX_frob (o : Bool) :
    d.adjoint (leftReadX P words R o) =
      (λ_ _).inv ≫ ((unitReadA P words R ≫ d.adjoint (mulReadA P words R)) ▷
        R.w (.letter (some (CompiledLetter.odd o)))) ≫ (α_ _ _ _).hom ≫ (R.w αA ◁ leftReadX P words R o) := by
  have h := diag_eq_of_read' P words R (leftFrob_route P words o)
  simp only [leftFrobDiag, GeneratedReading.diag, d.adjoint_comp, R.e_unitary, d.adjoint_whiskerRight,
    R.e₀_unitary, d.adjoint_leftUnitor, Category.assoc, Iso.inv_hom_id_assoc, id_tensorHom, tensorHom_id] at h
  rw [leftReadX, d.adjoint_comp, GeneratedReading.adjoint_e_inv, h]
  simp only [unitReadA, mulReadA, stateUnitA_eq, stateMulA_eq, d.adjoint_comp, GeneratedReading.adjoint_e_inv,
    comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The left action commutes with the right action through the split**, at a reading. -/
theorem leftReadX_split (o : Bool) :
    (leftReadX P words R o ▷ R.w αA) ≫ d.adjoint (splitReadX P words R o) =
      (α_ _ _ _).hom ≫ (R.w αA ◁ d.adjoint (splitReadX P words R o)) ≫ leftReadX P words R o := by
  have h := diag_eq_of_read' P words R (leftSplit_route P words o)
  simp only [leftSplitDiag, splitLeftDiag, GeneratedReading.diag, Category.assoc, Iso.inv_hom_id_assoc,
    tensorHom_id, id_tensorHom] at h
  have h' := (cancel_epi (R.e (.tensor αA (.letter (some (CompiledLetter.odd o)))) αA).hom).1 h
  rw [leftReadX, splitReadX, d.adjoint_comp, R.e_unitary, comp_whiskerRight, Category.assoc, h',
    ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]

/-- **Left actions compose as the reversed product of the states.** -/
theorem leftActX_comp (o : Bool) (z z' : 𝟙_ Q ⟶ R.w αA) :
    leftActX P words R o z ≫ leftActX P words R o z' = leftActX P words R o (prodStates P words R z' z) := by
  rw [leftActX_eq, leftActX_eq, leftActX_eq]
  unfold prodStates
  simp only [Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftReadX_assoc, tensorHom_def']
  simp only [comp_whiskerRight, Category.assoc]
  monoidal

/-- **The adjoint of a left action is the left action of the involution of the state.** -/
theorem leftActX_adjoint (o : Bool) (z : 𝟙_ Q ⟶ R.w αA) :
    d.adjoint (leftActX P words R o z) = leftActX P words R o (starState P words R z) := by
  rw [leftActX_eq, leftActX_eq, d.adjoint_comp, d.adjoint_comp, leftReadX_frob, d.adjoint_whiskerRight,
    adjoint_leftUnitor_inv']
  unfold starState
  simp only [comp_whiskerRight, Category.assoc]
  rw [whisker_exchange_assoc, leftUnitor_naturality]
  monoidal

/-- **Left actions commute with right actions through the split.** -/
theorem leftActX_comm_splitActX (o : Bool) (z z' : 𝟙_ Q ⟶ R.w αA) :
    leftActX P words R o z ≫ splitActX P words R o z' = splitActX P words R o z' ≫ leftActX P words R o z := by
  rw [leftActX_eq, splitActX_eq]
  simp only [Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, leftReadX_split, leftUnitor_inv_naturality_assoc,
    whisker_exchange_assoc, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  monoidal

end Reading

end SymPlGH.Evaluation.Ordinary.Palette
