module

public import SymPlGH.Paper.Section14StepsSquareRangeFinite

/-!
# Lemma 14.15 (Step 2) at the datum, every clause

From finite type at two neutral terminals of either side:

* the chord test, in the quotient form of Lemma 14.15 (`chordQuotRows`, `chordQuotCols`): for two left
  colours `x, z` the quotient `C(z, y)/C(x, y)` is constant on every square class of the right side or sums to
  zero over every such class, and likewise for two columns and the square classes of the left side;
* every `ρ_{xz}` lies in `W` or is orthogonal to it, every `σ_{yŷ}` lies in `W_L` or is orthogonal to it;
* the passages `L^{(a)}`, `R^{(a)}` through `W`, realisable, the matched unit vectors
  `p_x = √t S^* e_x = n^{-1/2} ρ_{xx}` and `q_y = √t S^* S e_y = β_y e^{(-1)}_{ȷ(y)}`, their inner products,
  (14.calib) and, at finite type at the five wires, that `W` runs from `a` to `a - 2`;
* (14.pframe): the vectors `p_I = S^* e^{(1)}_I` are an orthonormal basis of `W` (`pI_expand`), with
  `p_x = conj(α_x) p_{ι(x)}` and `√(n/t) ⟨p_x, e^{(-1)}_J⟩ = α_x K(ι(x), J)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option quotPrecheck false

namespace SymPlGH.Paper.StepsSquareRange

open Matrix SymPlGH.CopyPartition SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsFiveWire SymPlGH.TwoSorted
  MarkedRectangularOperator SymPlGH.TwoSorted.FieldReaderCycle

section Generic

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Cl : Type} [Fintype Cl] [DecidableEq Cl] {C : Matrix ι ι ℂ}

/-- For a matrix of unit entries, `C(z, y) · conj C(x, y) = C(z, y) / C(x, y)`. -/
theorem mul_star_eq_div (hC : C.IsHadamard) (z x y y' : ι) : C z y * star (C x y') = C z y / C x y' := by
  rw [star_eq_inv_of_unit (habs hC x y'), div_eq_mul_inv]

/-- **The chord test on the rows, as quotients**: for two left colours `x, z` the quotient
`C(z, y)/C(x, y)`, as a function of `y`, is constant on every class of `cl`, or its sum over every class is
zero. -/
theorem chordQuotRows (hC : C.IsHadamard) {cl : ι → Cl} (chord : ChordRows C cl) (x z : ι) :
    (∀ y y', cl y = cl y' → C z y / C x y = C z y' / C x y') ∨
      (∀ J, ∑ y ∈ Finset.univ.filter (fun y => cl y = J), C z y / C x y = 0) := by
  simp only [← mul_star_eq_div hC]
  exact chord x z

/-- **The chord test on the columns, as quotients**: for two right colours `y, ŷ` the quotient
`C(x, ŷ)/C(x, y)`, as a function of `x`, is constant on every class of `cl`, or its sum over every class is
zero. -/
theorem chordQuotCols (hC : C.IsHadamard) {cl : ι → Cl} (chord : ChordCols C cl) (y yh : ι) :
    (∀ x x', cl x = cl x' → C x yh / C x y = C x' yh / C x' y) ∨
      (∀ I, ∑ x ∈ Finset.univ.filter (fun x => cl x = I), C x yh / C x y = 0) := by
  have h := chord yh y
  simp only [mul_star_eq_div hC] at h
  exact h

namespace SquareClasses

variable (Q : SquareClasses C Cl)

/-- `p_I = S^* e^{(1)}_I`: the vector `p_I`, written in the basis `e^{(-1)}_J` of `W`, is `S^* e^{(1)}_I`. -/
theorem eW_pI [Nonempty ι] (I : Cl) : Q.eW *ᵥ Q.pI I = Q.Sᴴ *ᵥ Q.eWL.col I := by
  unfold pI
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Q.proj_S_adj]

/-- **(14.pframe), the basis**: every vector of `W` (in the coordinates `e^{(-1)}_J`) is the sum of its
components along the orthonormal vectors `p_I`. -/
theorem pI_expand [Nonempty ι] (v : Cl → ℂ) : ∑ I, (star (Q.pI I) ⬝ᵥ v) • Q.pI I = v := by
  let M : Matrix Cl Cl ℂ := Matrix.of fun J I => Q.pI I J
  have h1 : Mᴴ * M = 1 := by
    ext I I'
    have := Q.pI_orth I I'
    simp only [dotProduct, Pi.star_apply] at this
    simp only [M, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, this]
  have h2 : M * Mᴴ = 1 := mul_eq_one_comm.mp h1
  funext J
  have e := congrFun (congrArg (· *ᵥ v) h2) J
  simp only [Matrix.one_mulVec] at e
  rw [← e]
  simp only [M, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Pi.star_apply, Matrix.mulVec,
    Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun I _ => ?_
  ring

end SquareClasses

end Generic

section Datum

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding
local notation "site[" s "]" => (fun _ : Fin 1 => s)

/-- **Lemma 14.15 at the datum, every clause.** At finite type at two neutral terminals of either side there
are square classes `Q` (with factors of order dividing `period / 2`) for which the chord test holds on the rows
(for the square classes of the right side) and on the columns (for those of the left side), in the quotient
form; and for every `a` with `a` and `a - 2` prime to the period: every `ρ_{xz}` lies in `W` or is orthogonal
to it and every `σ_{yŷ}` lies in `W_L` or is orthogonal to it; `L^{(a)}` and `R^{(a)}` are realisable passages
of the two colours through the range of the squares `W`, arrays of orthogonal projections with sum `1` in every
row and column; the unit vectors `p_x = √t S^* e_x = n^{-1/2} ρ_{xx}` and `q_y = √t S^* S e_y = β_y e^{(-1)}_{ȷ(y)}`
(defined without `a`) are matched at `x` and at `y`, with `⟨q_y, p_x⟩ = √(t/n) conj C(x, y)^2 ≠ 0`; (14.calib)
holds, and at finite type at the five wires `W` runs from `a` to `a - 2`. Moreover (14.pframe): the vectors
`p_I = S^* e^{(1)}_I` are an orthonormal basis of `W`, `p_x = conj(α_x) p_{ι(x)}` and
`√(n/t) ⟨p_x, e^{(-1)}_J⟩ = α_x K(ι(x), J)`. -/
theorem squareRange_wire_full (positive : 0 < q) {period phasePeriod : ℕ} (wide : 2 ≤ period)
    (even : Even period) (phasePositive : 0 < phasePeriod) (dvd : phasePeriod ∣ period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1) (had : (blockMatrix D).IsHadamard)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q) emb)
    (finite : ∀ side : Bool, (ResidueBoundaryGadget.rays D.residuePalette (fun _ : Fin 2 => side)).Finite) :
    ∃ m : ℕ, ∃ Q : SquareClasses (blockMatrix D) (Fin m), Q.HalfOrders (period / 2) ∧
      (∀ x z, (∀ y y', Q.clR y = Q.clR y' →
          blockMatrix D z y / blockMatrix D x y = blockMatrix D z y' / blockMatrix D x y') ∨
        (∀ J, ∑ y ∈ Finset.univ.filter (fun y => Q.clR y = J), blockMatrix D z y / blockMatrix D x y = 0)) ∧
      (∀ y yh, (∀ x x', Q.clL x = Q.clL x' →
          blockMatrix D x yh / blockMatrix D x y = blockMatrix D x' yh / blockMatrix D x' y) ∨
        (∀ I, ∑ x ∈ Finset.univ.filter (fun x => Q.clL x = I), blockMatrix D x yh / blockMatrix D x y = 0)) ∧
      (∀ I I', star (Q.pI I) ⬝ᵥ Q.pI I' = if I = I' then 1 else 0) ∧
      (∀ v : Fin m → ℂ, ∑ I, (star (Q.pI I) ⬝ᵥ v) • Q.pI I = v) ∧
      (∀ I, Q.eW *ᵥ Q.pI I = Q.Sᴴ *ᵥ Q.eWL.col I) ∧
      (∀ x, Q.pv x = star (Q.α x) • Q.pI (Q.clL x)) ∧
      (∀ x J, SquareClasses.sn (ι := Fin q) / Q.st * star (Q.pv x J) = Q.α x * Q.K (Q.clL x) J) ∧
      ∀ (periodPositive : 0 < period) (a : ℤ), a.natAbs.Coprime period → (a - 2).natAbs.Coprime period →
        (∀ x z, (Q.eW * Q.eWᴴ) *ᵥ rho (blockMatrix D) a (a - 2) x z = rho (blockMatrix D) a (a - 2) x z ∨
          Q.eWᴴ *ᵥ rho (blockMatrix D) a (a - 2) x z = 0) ∧
        (∀ y yh, (Q.eWL * Q.eWLᴴ) *ᵥ sigma (blockMatrix D) a (a - 2) y yh = sigma (blockMatrix D) a (a - 2) y yh ∨
          Q.eWLᴴ *ᵥ sigma (blockMatrix D) a (a - 2) y yh = 0) ∧
        RealisablePassageC (controlCWire D lc) (squareWire D positive lc Q) (passL D periodPositive Q a) ∧
        RealisablePassageC (controlCWire D rc) (squareWire D positive lc Q) (passR D periodPositive Q a) ∧
        (∀ z x, passageBlock (passL D periodPositive Q a) z x = Q.Lsq a z x) ∧
        (∀ yh y, passageBlock (passR D periodPositive Q a) yh y = Q.Rsq a yh y) ∧
        PassageArray (Q.Lsq a) ∧ PassageArray (Q.Rsq a) ∧
        (∀ x, Q.eW *ᵥ Q.pv x = Q.st • (Q.Sᴴ *ᵥ Pi.single x 1) ∧
          Q.eW *ᵥ Q.pv x = (SquareClasses.sn (ι := Fin q))⁻¹ • rho (blockMatrix D) a (a - 2) x x) ∧
        (∀ y, Q.eW *ᵥ Q.qv y = Q.st • ((Q.Sᴴ * Q.S) *ᵥ Pi.single y 1) ∧
          Q.eW *ᵥ Q.qv y = Q.β y • Q.eW.col (Q.clR y)) ∧
        (∀ x, star (Q.pv x) ⬝ᵥ Q.pv x = 1) ∧ (∀ y, star (Q.qv y) ⬝ᵥ Q.qv y = 1) ∧
        (∀ x, StepsFiveWire.Matched (Q.Lsq a) (Q.pv x) x) ∧ (∀ y, StepsFiveWire.Matched (Q.Rsq a) (Q.qv y) y) ∧
        (∀ x y, star (Q.qv y) ⬝ᵥ Q.pv x = Q.st * (SquareClasses.sn (ι := Fin q))⁻¹ * star (pw (blockMatrix D) 2 x y) ∧
          star (Q.qv y) ⬝ᵥ Q.pv x ≠ 0) ∧
        StepsFiveWire.Calibrated (blockMatrix D) a (a - 2) (Q.Lsq a) (Q.Rsq a) Q.pv Q.qv ∧
        (FiniteAt D (fiveRailWord site[true] site[false] (squareWire D positive lc Q).matrices.word) →
          RunsFrom (blockMatrix D) (Q.Lsq a) (Q.Rsq a) a (a - 2)) := by
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  obtain ⟨m, Q, half⟩ := exists_squareClasses D positive wide even leftDivides rightDivides torsion had finite
  have roots : ∀ x y, blockMatrix D x y ^ period = 1 := fun x y => by
    simp only [blockMatrix, Matrix.of_apply]; rw [← map_pow, torsion, map_one]
  have pp : 0 < period := by omega
  have chordR := chordRows_of_finite D Q had pp roots leftDivides rightDivides (finite false)
  have chordC := chordCols_of_finite D Q had pp roots leftDivides rightDivides (finite true)
  refine ⟨m, Q, half, chordQuotRows had chordR, chordQuotCols had chordC, Q.pI_orth, Q.pI_expand, Q.eW_pI,
    Q.pframe_eq, Q.pframe_coord had, fun periodPositive a cop cop' => ?_⟩
  obtain ⟨g1, g2, -, -, g5, g6, g7, g8, -, -, g11, -, -⟩ :=
    Q.squareRange had periodPositive roots chordR chordC a cop cop'
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11⟩ := squareRange_wire D positive periodPositive phasePositive
    dvd leftDivides rightDivides torsion phaseTorsion had lc rc Q chordR chordC a cop cop'
  exact ⟨g1, g2, w1, w2, w3, w4, w5, w6, g5, g6, g7, g8, w7, w8, g11, w10, w11⟩

end Datum

end SymPlGH.Paper.StepsSquareRange
