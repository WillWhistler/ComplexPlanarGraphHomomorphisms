module

public import SymPlGH.Evaluation.Ordinary.ClassEndRail
public import SymPlGH.Evaluation.Ordinary.ProbeTransport
public import SymPlGH.Evaluation.Ordinary.ProbeLaws

@[expose] public section

attribute [local simp] Function.swap

/-!
# The four-cycle reversed, and the colour wire against the commutant of the grades

Two statements of the section on a nonzero moment at an odd degree.

* `fourCycle_star_reverse`: reversing a wire conjugates the four-cycle: the complex conjugate of
  `R((a₃, a₄), (a₁, a₂))` is `R((a₃, a₁), (a₄, a₂))`. Only the formula of `R` is used.
* `colourWire_commutantWire_passages_inverse`: on an ordinary sheet with unit diagonal, scale one
  and finite type, a colour wire and the wire `vec(D')` of two colour wires pass each other by
  maps that are inverse to each other. Here `D'` is the commutant of the grades (the aggregate
  probe `probeComm`), `vec X` is the vector `(i, j) ↦ X i j` of two colour wires, `c` is the passage
  `pairCross` of two colour wires through one and `c'` the passage `strandCross` of one colour wire
  through two. Both `c c'` and `c' c` are the identity on the vectors `y ⊗ vec X`, respectively
  `vec X ⊗ y`, with `X` in `D'`. The first is `doublePass_cols` for one column; the second follows
  from the first, applied to `Xᵀ`, by the left-right mirror of the three wires, under which
  `c' c` is `c c'` (`strandCross_mul_pairCross_eq_mirror`, from `fourCycle_swap`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.OddMoment

open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Parity
open SymPlGH.Evaluation.Frames SymPlGH.Assembly SymPlGH.FiniteType Matrix
open scoped Matrix Kronecker

section FourCycle

variable {n : ℕ} (D : TriangleData n)

/-- **Reversing a wire conjugates the four-cycle**: the conjugate of the entry of `R` at the rows
`(a₃, a₄)` and the columns `(a₁, a₂)` is its entry at the rows `(a₃, a₁)` and the columns
`(a₄, a₂)`. -/
theorem fourCycle_star_reverse (a₁ a₂ a₃ a₄ : Fin n) :
    star (fourCycle D (a₃, a₄) (a₁, a₂)) = fourCycle D (a₃, a₁) (a₄, a₂) := by
  simp only [fourCycle, star_div₀, star_mul', star_star, star_natCast]
  ring

end FourCycle

section Mirror

variable {n : ℕ} (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)

/-- The mirror of a colour wire beside two: `((i, j), k) ↦ (k, (j, i))`. -/
def mirrorPS (n : ℕ) : (Fin n × Fin n) × Fin n ≃ Fin n × (Fin n × Fin n) where
  toFun p := (p.2, (p.1.2, p.1.1))
  invFun p := ((p.2.2, p.2.1), p.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The passage of one colour wire through two is the mirror of the passage of two through one. -/
theorem strandCross_eq_mirror :
    strandCross D PK = (pairCross D PK).submatrix (mirrorPS n) (mirrorPS n).symm := by
  ext ⟨⟨a₁, a₂⟩, e'⟩ ⟨e, b₁, b₂⟩
  rw [strandCross_apply, submatrix_apply]
  change _ = pairCross D PK (e', (a₂, a₁)) ((b₂, b₁), e)
  rw [pairCross_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [fourCycle_swap D e' a₂ b₂ y, fourCycle_swap D y a₁ b₁ e, mul_comm]

/-- The passage of two colour wires through one is the mirror of the passage of one through two. -/
theorem pairCross_eq_mirror :
    pairCross D PK = (strandCross D PK).submatrix (mirrorPS n).symm (mirrorPS n) := by
  rw [strandCross_eq_mirror, submatrix_submatrix]
  ext p q
  rfl

/-- **`c' c` is the mirror of `c c'`.** -/
theorem strandCross_mul_pairCross_eq_mirror :
    strandCross D PK * pairCross D PK =
      (pairCross D PK * strandCross D PK).submatrix (mirrorPS n) (mirrorPS n) := by
  conv_lhs => rw [strandCross_eq_mirror, pairCross_eq_mirror D PK]
  rw [submatrix_mul_equiv]
  rw [show ((strandCross D PK).submatrix (mirrorPS n).symm (mirrorPS n)) =
    pairCross D PK from (pairCross_eq_mirror D PK).symm]

end Mirror

section Commutant

/-- The vector `(i, j) ↦ X i j` of two colour wires of a matrix on one colour wire. -/
def vecOf {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : Fin n × Fin n → ℂ := fun p => X p.1 p.2

theorem one_kronecker_mulVec_col {n : ℕ} (B : Matrix (Fin n × Fin n) Unit ℂ) (y : Fin n → ℂ) :
    ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ B) *ᵥ (fun p : Fin n × Unit => y p.1) =
      tensorVec y (fun p => B p ()) := by
  funext ⟨k, p⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, tensorVec,
    Fintype.univ_unit, Finset.sum_singleton, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

theorem tensorVec_mirror {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℂ) :
    tensorVec (vecOf X) y = fun p => tensorVec y (vecOf Xᵀ) (mirrorPS n p) := by
  funext ⟨⟨i, j⟩, k⟩
  simp only [tensorVec, vecOf, transpose_apply, mirrorPS, Equiv.coe_fn_mk]
  ring

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **A colour wire passes round the commutant wire and back**: on an ordinary sheet with unit
diagonal, scale one and finite type, the passage `c'` of a colour wire through two colour wires
followed by the passage `c` of the two back through it is the identity on `y ⊗ vec X` for every
`X` commuting with the grades. -/
theorem doublePass_vecOf (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {X : Matrix (Fin L.order) (Fin L.order) ℂ}
    (hX : X ∈ probeComm (liftAtoms L frt)) (y : Fin L.order → ℂ) :
    (pairCross (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) *
        strandCross (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))) *ᵥ tensorVec y (vecOf X) =
      tensorVec y (vecOf X) := by
  set B : Matrix (Fin L.order × Fin L.order) Unit ℂ := fun p _ => X p.1 p.2 with hB
  have hcol : Matrix.of (fun x z => B (z, x) ()) = Xᵀ := by
    ext x z
    rfl
  have h := doublePass_cols (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (liftAtoms L frt)
    (endRailCoefficients_of_lift L hdiag scale frt (liftCodeModel L frt)) B
    (fun _ Q hQ => by
      rw [hcol]
      exact probeComm_comm (probeComm_transpose (liftAtoms_transpose L frt) hX) hQ)
  have e := one_kronecker_mulVec_col B y
  have e' : (fun p => B p ()) = vecOf X := rfl
  rw [e'] at e
  rw [← e, mulVec_mulVec, h]

/-- **The commutant wire passes round a colour wire and back**: on an ordinary sheet with unit
diagonal, scale one and finite type, the passage `c` of two colour wires through a colour wire
followed by the passage `c'` of the colour wire back through the two is the identity on
`vec X ⊗ y` for every `X` commuting with the grades. -/
theorem doublePass_vecOf' (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {X : Matrix (Fin L.order) (Fin L.order) ℂ}
    (hX : X ∈ probeComm (liftAtoms L frt)) (y : Fin L.order → ℂ) :
    (strandCross (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) *
        pairCross (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))) *ᵥ tensorVec (vecOf X) y =
      tensorVec (vecOf X) y := by
  have h := doublePass_vecOf L hdiag scale frt (probeComm_transpose (liftAtoms_transpose L frt) hX) y
  rw [strandCross_mul_pairCross_eq_mirror, tensorVec_mirror]
  funext p
  have := congrFun h (mirrorPS L.order p)
  rw [← this]
  simp only [mulVec, dotProduct, submatrix_apply]
  exact Fintype.sum_equiv (mirrorPS L.order) _ _ (fun _ => rfl)

/-- **A colour wire and the commutant wire pass each other by mutually inverse maps**: on an
ordinary sheet with unit diagonal, scale one and finite type, for every matrix `X` commuting with
the grades, the passage `c` of two colour wires through one undoes the passage `c'` of one colour
wire through two on `y ⊗ vec X`, and `c'` undoes `c` on `vec X ⊗ y`. -/
theorem colourWire_commutantWire_passages_inverse (hdiag : ∀ a, L.core a a = 1)
    (scale : L.scale = 1) (frt : OrdinaryFRT M) {X : Matrix (Fin L.order) (Fin L.order) ℂ}
    (hX : X ∈ probeComm (liftAtoms L frt)) (y : Fin L.order → ℂ) :
    pairCross (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) *ᵥ
        (strandCross (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) *ᵥ tensorVec y (vecOf X)) =
      tensorVec y (vecOf X) ∧
    strandCross (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) *ᵥ
        (pairCross (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) *ᵥ tensorVec (vecOf X) y) =
      tensorVec (vecOf X) y := by
  rw [mulVec_mulVec, mulVec_mulVec]
  exact ⟨doublePass_vecOf L hdiag scale frt hX y, doublePass_vecOf' L hdiag scale frt hX y⟩

end Commutant

end SymPlGH.Paper.OddMoment
