module

public import SymPlGH.Evaluation.Odd.Codes.CutWireChartRead
public import SymPlGH.Evaluation.Odd.Fine.CornerGram
public import SymPlGH.Evaluation.Odd.Fine.CutChart
public import SymPlGH.Evaluation.Odd.Record.GradeProjections
public import SymPlGH.Evaluation.Odd.Selection.MatchingCutTrace

/-!
# The matching cut at a point: the full matrix algebra graded by the host grades (Section 15)

Section 15 (the representation on the wire with standard traces), Section 15 (the position codes,
opened at the matching cut, grade `C`; the coisometry of the products).

At the point `t₀` the middle cut of the wire algebra `Wᵛ W` is `End(S) = Matrix Y Y`, `S = e W` with coordinates `Y`,
and its grades are the host grades read through the cut.

* `GradedProjections.gradeProj_eq`: the grade projection of the matching cut of graded projections is the given
  projection, both being the Hilbert–Schmidt orthogonal projection onto the grade; read flat it is `Γ_g`
  (`flatMat_gradeProj_eq`);
* `flatOp_mul_of_mat`, `flatOp_one_of_mat`: the graded products and the unit from their matrix forms;
* `GradeProjections.compress`: grades kept by an isometry `F`, read on its range as `Fᴴ Π_g F`;
* `isoRange_flat_mul`: grades of the range of an isometry carrying a product, multiplicative on the range, are
  multiplicative for the carried product;
* `fullCut`: the full matrix algebra with one grade; `midCutF`: the isometry of the middle cut at `t₀`
  (`midCutF_iso`, `midCutF_mul`, `midCutF_read_unit`);
* `WireHostGrades`: the passages of the points past the wire algebra with grades of the wire algebra kept by the
  middle cut, multiplicative and unital on it, the product on the cut coisometric; `WireHostGrades.cut` is the
  matching cut at `t₀` graded by these grades read through the cut (`flatMat_cut`), with the Gram identity from the
  coisometry (`cornerProjections`) and one common unit component (the grades span all matrices);
* `WireHostGrades.chart`: its chart (`CutHostChart.ofCutWire`) in the host `T × (Y × Y)` of the wire algebra, through
  the middle cut `I = F Fᴴ`: the chart is the cut wire (`chart_χ`), the host product and unit are those of the wire
  algebra on the cut, and the host grades are the grades on the cut (`chart_proj`);
* `WireHostGrades.rep`: the representation of the matching cut on the wire `S`, with standard traces of scale `1`
  (`CutRepresentation.ofOrthGrades`, the target grades being the grades themselves); `ofFlatTargetGrades`: a unital
  `*`-map multiplicative on the grades and carrying them into the grades of grade projections of the target is a cut
  representation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Frames
open scoped Kronecker ComplexOrder

section Flat

variable {Y : Type} [Fintype Y] [DecidableEq Y] {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The flat operator applied to a matrix unit reads a column of `M`. -/
theorem flatOp_single (M : Matrix (Y × Y) (Y × Y) ℂ) (i j k l : Y) :
    flatOp M (single i j 1) k l = M (k, l) (i, j) := by
  have e : cflat (single i j (1 : ℂ)) = Pi.single (i, j) 1 := by
    funext p
    obtain ⟨a, b⟩ := p
    simp only [cflat, single_apply, Pi.single_apply, Prod.mk.injEq]
    by_cases h1 : i = a <;> by_cases h2 : j = b <;> simp [h1, h2, eq_comm]
  change (M *ᵥ cflat (single i j (1 : ℂ))) (k, l) = _
  rw [e, Matrix.mulVec_single_one]
  rfl

/-- **Products of grades from the matrix form**: `Γ_(a+b) m (Γ_a ⊗ Γ_b) = m (Γ_a ⊗ Γ_b)` for the product `m` of
`Matrix Y Y` in coordinates. -/
theorem flatOp_mul_of_mat (Γ : G → Matrix (Y × Y) (Y × Y) ℂ)
    (h : ∀ a b, Γ (a + b) * matUnitMul Y * (Γ a ⊗ₖ Γ b) = matUnitMul Y * (Γ a ⊗ₖ Γ b)) (a b : G)
    (x y : Matrix Y Y ℂ) :
    flatOp (Γ (a + b)) (flatOp (Γ a) x * flatOp (Γ b) y) = flatOp (Γ a) x * flatOp (Γ b) y := by
  apply cflat_injective
  have e : kvec2 (flatOp (Γ a) x) (flatOp (Γ b) y) = (Γ a ⊗ₖ Γ b) *ᵥ kvec2 x y :=
    (kronecker_mulVec_kvec2 (Γ a) (Γ b) x y).symm
  rw [cflat_flatOp, ← matUnitMul_mulVec_kvec2, e, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h,
    ← Matrix.mulVec_mulVec]

/-- **The unit in grade `0` from the matrix form.** -/
theorem flatOp_one_of_mat (Γ : Matrix (Y × Y) (Y × Y) ℂ)
    (h : Γ * (oneColumn : Matrix (Y × Y) Unit ℂ) = (oneColumn : Matrix (Y × Y) Unit ℂ)) : flatOp Γ 1 = 1 := by
  have e : cflat (1 : Matrix Y Y ℂ) = fun q => (oneColumn : Matrix (Y × Y) Unit ℂ) q () := by
    funext q
    simp only [cflat, oneColumn, Matrix.of_apply, Matrix.one_apply]
  have key : ∀ p, (Γ *ᵥ fun q => (oneColumn : Matrix (Y × Y) Unit ℂ) q ()) p =
      (Γ * (oneColumn : Matrix (Y × Y) Unit ℂ)) p () := by
    intro p
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  apply cflat_injective
  rw [cflat_flatOp, e]
  funext p
  rw [key p, h]

/-- **The grade projection of the matching cut of graded projections is the given projection**: both are the
Hilbert–Schmidt orthogonal projection onto the grade. -/
theorem _root_.SymPlGH.Evaluation.Odd.Fine.GradedProjections.gradeProj_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : GradedProjections ι G) (g : G) (x : Matrix ι ι ℂ) : P.toMatchingCutAlgebra.gradeProj g x = P.Q g x := by
  let y : Matrix ι ι ℂ := P.toMatchingCutAlgebra.gradeProj g x
  have hy : y ∈ LinearMap.range (P.Q g) := P.toMatchingCutAlgebra.gradeProj_mem g x
  have hz : P.Q g x ∈ LinearMap.range (P.Q g) := LinearMap.mem_range_self _ x
  set d : Matrix ι ι ℂ := y - P.Q g x with hd
  have hdm : d ∈ LinearMap.range (P.Q g) := Submodule.sub_mem _ hy hz
  have hQd : P.Q g d = d := (P.toGradedLaws.mem_range_iff).mp hdm
  have hpd : P.toMatchingCutAlgebra.gradeProj g d = d := P.toMatchingCutAlgebra.gradeProj_of_mem hdm
  have t1 : (dᴴ * y).trace = (dᴴ * x).trace := by
    have h := P.toMatchingCutAlgebra.gradeProj_selfAdjoint g d x
    rw [hpd] at h
    exact h.symm
  have t2 : (dᴴ * P.Q g x).trace = (dᴴ * x).trace := by
    rw [← P.selfAdjoint, hQd]
  have t : (dᴴ * d).trace = 0 := by
    rw [hd, Matrix.mul_sub, Matrix.trace_sub, ← hd, t1, t2, sub_self]
  exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp t)

/-- **The grade projections of the matching cut of graded projections, read flat, are the `Γ_g`.** -/
theorem flatMat_gradeProj_eq (P : GradedProjections Y G) (Γ : G → Matrix (Y × Y) (Y × Y) ℂ)
    (hQ : ∀ g x, P.Q g x = flatOp (Γ g) x) (hfac : P.toMatchingCutAlgebra.Factor) (g : G) :
    flatMat (P.toMatchingCutAlgebra.trivialParity hfac) ((P.toMatchingCutAlgebra.trivialParity hfac).gradeProj g) =
      Γ g := by
  ext p q
  exact (congrArg (fun z : Matrix Y Y ℂ => z p.1 p.2) ((P.gradeProj_eq g (single q.1 q.2 1)).trans
    (hQ g _))).trans (flatOp_single _ _ _ _ _)

/-- The single grade of the coordinates. -/
def _root_.SymPlGH.Evaluation.Odd.Record.GradeProjections.single (X : Type) [Fintype X] [DecidableEq X] :
    GradeProjections X Unit where
  proj _ := 1
  herm _ := Matrix.isHermitian_one
  mul _ _ := by simp
  sum := by rw [Fintype.sum_unique]

/-- **Grades kept by an isometry, read on its range**: `Fᴴ Π_g F` for grade projections commuting with `F Fᴴ`. -/
def _root_.SymPlGH.Evaluation.Odd.Record.GradeProjections.compress {M N : Type} [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] (π : GradeProjections M G) (F : Matrix M N ℂ) (hF : Fᴴ * F = 1)
    (hc : ∀ g, π.proj g * (F * Fᴴ) = F * Fᴴ * π.proj g) : GradeProjections N G where
  proj g := Fᴴ * π.proj g * F
  herm g := by
    change (Fᴴ * π.proj g * F)ᴴ = Fᴴ * π.proj g * F
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      π.conjTranspose_proj, Matrix.mul_assoc]
  mul g h := by
    have e : Fᴴ * π.proj g * F * (Fᴴ * π.proj h * F) = Fᴴ * (π.proj g * π.proj h) * F := by
      calc Fᴴ * π.proj g * F * (Fᴴ * π.proj h * F) = Fᴴ * (π.proj g * (F * Fᴴ)) * π.proj h * F := by
            simp only [Matrix.mul_assoc]
        _ = Fᴴ * F * Fᴴ * (π.proj g * π.proj h) * F := by
            rw [hc]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hF, Matrix.one_mul]
    rw [e, π.mul]
    split_ifs
    · rfl
    · rw [Matrix.mul_zero, Matrix.zero_mul]
  sum := by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, π.sum, Matrix.mul_one, hF]

/-- The product of `Matrix Y Y` in coordinates is coisometric with Gram `|Y|`. -/
theorem matUnitMul_mul_adjoint : matUnitMul Y * (matUnitMul Y)ᴴ = (Fintype.card Y : ℂ) • 1 := by
  ext ⟨i, l⟩ ⟨i', l'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, matUnitMul, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases h1 : i = i' <;> by_cases h2 : l = l' <;>
    simp [h1, h2, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm]

/-- **The full matrix algebra on `Y` as a matching cut with one grade.** -/
def fullCut (Y : Type) [Fintype Y] [DecidableEq Y] : SuperCutAlgebra :=
  let P := cornerProjections (GradedLaws.ofFlat (fun _ : Unit => (1 : Matrix (Y × Y) (Y × Y) ℂ))
      (fun _ => Matrix.conjTranspose_one) (fun _ _ => by simp) (by rw [Fintype.sum_unique])
      (fun _ _ x y => by
        apply cflat_injective
        simp only [cflat_flatOp, Matrix.one_mulVec])
      (by apply cflat_injective; rw [cflat_flatOp, Matrix.one_mulVec]))
    (1 : Matrix (Y × Y) (Y × Y) ℂ) (matUnitMul Y) (fun _ => 1) (Fintype.card Y) (fun _ x => by
      change flatOp 1 x = flatOp ((1 : Matrix (Y × Y) (Y × Y) ℂ)ᴴ * 1 * 1) x
      rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_one])
    (by rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one])
    (by rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_kronecker_one, Matrix.mul_one])
    (fun _ _ => by rw [Matrix.one_kronecker_one, Matrix.mul_one, matUnitMul_mul_adjoint])
  P.toMatchingCutAlgebra.trivialParity (corner_factor P.toGradedLaws)

end Flat

section Range

variable {M N : Type} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]

/-- A map of the range of an isometry commutes with the range projection. -/
theorem isoRange_carry (F : Matrix M N ℂ) (hF : Fᴴ * F = 1) (X : Matrix N N ℂ) :
    F * X * Fᴴ * (F * Fᴴ) = F * Fᴴ * (F * X * Fᴴ) := by
  calc F * X * Fᴴ * (F * Fᴴ) = F * X * (Fᴴ * F) * Fᴴ := by simp only [Matrix.mul_assoc]
    _ = F * (Fᴴ * F) * X * Fᴴ := by rw [hF, Matrix.mul_one, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The range projection `F * Fᴴ` is self-adjoint. -/
theorem isoRange_herm (F : Matrix M N ℂ) : (F * Fᴴ)ᴴ = F * Fᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- The Kronecker square of a range projection is the range projection of the Kronecker square. -/
theorem isoRange_kron (F : Matrix M N ℂ) : (F * Fᴴ) ⊗ₖ (F * Fᴴ) = (F ⊗ₖ F) * (F ⊗ₖ F)ᴴ := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul]

/-- The Kronecker square of an isometry is an isometry. -/
theorem isoRange_kron_iso (F : Matrix M N ℂ) (hF : Fᴴ * F = 1) : (F ⊗ₖ F)ᴴ * (F ⊗ₖ F) = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, hF, one_kronecker_one]

/-- **The range of an isometry carrying a product is closed under it.** -/
theorem isoRange_mul (F : Matrix M N ℂ) (hF : Fᴴ * F = 1) (W : Matrix M (M × M) ℂ) (Mc : Matrix N (N × N) ℂ)
    (hW : W * (F ⊗ₖ F) = F * Mc) :
    W * ((F * Fᴴ) ⊗ₖ (F * Fᴴ)) = F * Fᴴ * (W * ((F * Fᴴ) ⊗ₖ (F * Fᴴ))) := by
  rw [isoRange_kron, ← Matrix.mul_assoc, hW, ← Matrix.mul_assoc (F * Fᴴ), ← Matrix.mul_assoc (F * Fᴴ),
    Matrix.mul_assoc F Fᴴ F, hF, Matrix.mul_one]

/-- For `X` commuting with the range of `F`, `F * (Fᴴ * X * F) = X * (F * Fᴴ) * F`. -/
theorem isoRange_comm_mul (F : Matrix M N ℂ) (X : Matrix M M ℂ) (hX : X * (F * Fᴴ) = F * Fᴴ * X) :
    F * (Fᴴ * X * F) = X * (F * Fᴴ) * F := by
  calc F * (Fᴴ * X * F) = F * Fᴴ * X * F := by simp only [Matrix.mul_assoc]
    _ = X * (F * Fᴴ) * F := by rw [← hX]

/-- **Grades of the range of an isometry, multiplicative for a product carried by it, read on the range**:
`Fᴴ Π_c F` maps the product of `Fᴴ Π_a F` and `Fᴴ Π_b F` to itself, for grades commuting with `F Fᴴ` with
`Π_c W (Π_a F Fᴴ ⊗ Π_b F Fᴴ) = W (Π_a F Fᴴ ⊗ Π_b F Fᴴ)`. -/
theorem isoRange_flat_mul (F : Matrix M N ℂ) (hF : Fᴴ * F = 1) (W : Matrix M (M × M) ℂ)
    (Mc : Matrix N (N × N) ℂ) (hWF : W * (F ⊗ₖ F) = F * Mc) (Pa Pb Pc : Matrix M M ℂ)
    (ha : Pa * (F * Fᴴ) = F * Fᴴ * Pa) (hb : Pb * (F * Fᴴ) = F * Fᴴ * Pb)
    (hW : Pc * W * ((Pa * (F * Fᴴ)) ⊗ₖ (Pb * (F * Fᴴ))) = W * ((Pa * (F * Fᴴ)) ⊗ₖ (Pb * (F * Fᴴ)))) :
    Fᴴ * Pc * F * Mc * ((Fᴴ * Pa * F) ⊗ₖ (Fᴴ * Pb * F)) = Mc * ((Fᴴ * Pa * F) ⊗ₖ (Fᴴ * Pb * F)) := by
  have ha1 : F * (Fᴴ * Pa * F) = Pa * (F * Fᴴ) * F := isoRange_comm_mul F Pa ha
  have hb1 : F * (Fᴴ * Pb * F) = Pb * (F * Fᴴ) * F := isoRange_comm_mul F Pb hb
  have hkr : (F ⊗ₖ F) * ((Fᴴ * Pa * F) ⊗ₖ (Fᴴ * Pb * F)) =
      ((Pa * (F * Fᴴ)) ⊗ₖ (Pb * (F * Fᴴ))) * (F ⊗ₖ F) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, ha1, hb1]
  have ha2 : F * Fᴴ * (Pa * (F * Fᴴ)) = Pa * (F * Fᴴ) := by
    rw [ha, ← Matrix.mul_assoc, GradeProjections.range_idem hF]
  have hb2 : F * Fᴴ * (Pb * (F * Fᴴ)) = Pb * (F * Fᴴ) := by
    rw [hb, ← Matrix.mul_assoc, GradeProjections.range_idem hF]
  have hXK : (F ⊗ₖ F) * (F ⊗ₖ F)ᴴ * ((Pa * (F * Fᴴ)) ⊗ₖ (Pb * (F * Fᴴ))) =
      (Pa * (F * Fᴴ)) ⊗ₖ (Pb * (F * Fᴴ)) := by
    rw [← isoRange_kron, ← mul_kronecker_mul, ha2, hb2]
  have hcm : Mc = Fᴴ * (W * (F ⊗ₖ F)) := by rw [hWF, ← Matrix.mul_assoc, hF, Matrix.one_mul]
  generalize hX : (Pa * (F * Fᴴ)) ⊗ₖ (Pb * (F * Fᴴ)) = X at hkr hXK hW
  generalize hAB : (Fᴴ * Pa * F) ⊗ₖ (Fᴴ * Pb * F) = AB at hkr ⊢
  have hWX : W * X = F * (Mc * ((F ⊗ₖ F)ᴴ * X)) := by
    calc W * X = W * (F ⊗ₖ F) * ((F ⊗ₖ F)ᴴ * X) := by
          conv_lhs => rw [← hXK]
          simp only [Matrix.mul_assoc]
      _ = F * (Mc * ((F ⊗ₖ F)ᴴ * X)) := by rw [hWF, Matrix.mul_assoc]
  have hFFW : F * Fᴴ * (W * X) = W * X := by
    rw [hWX, ← Matrix.mul_assoc (F * Fᴴ) F, Matrix.mul_assoc F Fᴴ F, hF, Matrix.mul_one]
  rw [hcm]
  calc Fᴴ * Pc * F * (Fᴴ * (W * (F ⊗ₖ F))) * AB = Fᴴ * (Pc * (F * Fᴴ * (W * X))) * (F ⊗ₖ F) := by
        simp only [Matrix.mul_assoc]
        rw [hkr]
    _ = Fᴴ * (Pc * W * X) * (F ⊗ₖ F) := by rw [hFFW]; simp only [Matrix.mul_assoc]
    _ = Fᴴ * (W * X) * (F ⊗ₖ F) := by rw [hW]
    _ = Fᴴ * (W * (F ⊗ₖ F)) * AB := by simp only [Matrix.mul_assoc]; rw [hkr]

end Range

section Wire

variable {T Y : Type} [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
  {P Q : Matrix (Y × T) (T × Y) ℂ} {R : Matrix ((Y × Y) × T) (T × (Y × Y)) ℂ}

/-- **The isometry of the middle cut of the wire algebra at the point `t₀`**, on the coordinates `Y × Y` of
`End(S)`, `S = e W`. -/
def midCutF (P : Matrix (Y × T) (T × Y) ℂ) (t₀ : T) : Matrix (T × (Y × Y)) (Y × Y) ℂ :=
  cutWireF (A := fullCut Y) P t₀ (Equiv.refl Y)

/-- The middle cut isometry at `t₀` is an isometry. -/
theorem midCutF_iso (hP : P * Pᴴ = 1) (t₀ : T) : (midCutF P t₀)ᴴ * midCutF P t₀ = 1 :=
  cutWireF_iso (A := fullCut Y) hP t₀ (Equiv.refl Y)

/-- The product of the wire algebra after the multiplication map of the points. -/
abbrev wireMul (R : Matrix ((Y × Y) × T) (T × (Y × Y)) ℂ) (hR : R * Rᴴ = 1) (hR' : Rᴴ * R = 1) :
    Matrix (T × (Y × Y)) ((T × (Y × Y)) × (T × (Y × Y))) ℂ :=
  ((1 : Matrix T T ℂ) ⊗ₖ wireMulCore Y) * jt (copyReg T) (unitaryPass R hR hR') (Y × Y)

/-- The unit of the wire algebra, the coordinate copairing beside the unit of the points. -/
abbrev wireUnit (T Y : Type) [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y] :
    Matrix (T × (Y × Y)) Unit ℂ :=
  ((1 : Matrix T T ℂ) ⊗ₖ NativeOwner.copairingColumn (1 : Matrix Y Y ℂ)) * BundleCodeReads.colA T

/-- The middle cut isometry carries the wire multiplication to the multiplication of the graded
    algebra. -/
theorem midCutF_mul (hP : P * Pᴴ = 1) (hm : CheckerboardBlockProjections P)
    (hmate : ∀ y a₁ a₀ y', P (y, a₁) (a₀, y') = Q (y', a₀) (a₁, y)) (hR : R * Rᴴ = 1) (hR' : Rᴴ * R = 1)
    (hcab : ∀ y w t a y₀ w₀, R ((y, w), t) (a, (y₀, w₀)) = ∑ b, P (y, b) (a, y₀) * Q (w, t) (b, w₀))
    (t₀ : T) : wireMul R hR hR' * (midCutF P t₀ ⊗ₖ midCutF P t₀) = midCutF P t₀ * matUnitMul Y :=
  cutWire_mul (A := fullCut Y) hP hm hmate hR hR' hcab t₀ (Equiv.refl Y)

/-- The middle cut isometry carries the wire unit to the unit column. -/
theorem midCutF_read_unit (hm : CheckerboardBlockProjections P) (t₀ : T) :
    (midCutF P t₀)ᴴ * wireUnit T Y = (oneColumn : Matrix (Y × Y) Unit ℂ) :=
  cutWire_read_unit (A := fullCut Y) hm t₀ (Equiv.refl Y)

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **The unit of `C` lies in grade `0` of the host grades on the cut**, when the unit of the wire algebra does. -/
theorem wireFlat_one (hP : P * Pᴴ = 1) (hm : CheckerboardBlockProjections P) (t₀ : T)
    (Z₀ : Matrix (T × (Y × Y)) (T × (Y × Y)) ℂ)
    (hc : Z₀ * (midCutF P t₀ * (midCutF P t₀)ᴴ) = midCutF P t₀ * (midCutF P t₀)ᴴ * Z₀)
    (hone : Z₀ * wireUnit T Y = wireUnit T Y) :
    (midCutF P t₀)ᴴ * Z₀ * midCutF P t₀ * (oneColumn : Matrix (Y × Y) Unit ℂ) =
      (oneColumn : Matrix (Y × Y) Unit ℂ) := by
  rw [← midCutF_read_unit hm t₀]
  set F := midCutF P t₀
  have hF : Fᴴ * F = 1 := midCutF_iso hP t₀
  calc Fᴴ * Z₀ * F * (Fᴴ * wireUnit T Y) = Fᴴ * (Z₀ * (F * Fᴴ)) * wireUnit T Y := by
        simp only [Matrix.mul_assoc]
    _ = Fᴴ * F * Fᴴ * (Z₀ * wireUnit T Y) := by rw [hc]; simp only [Matrix.mul_assoc]
    _ = Fᴴ * wireUnit T Y := by rw [hF, Matrix.one_mul, hone]

end Wire

section Chart

variable {T Y G : Type} [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y] [AddCommGroup G] [Fintype G]
  [DecidableEq G]

/-- **The wire algebra `Wᵛ W` at a point with host grades** (Section 15): the magic passage `P` of the
points past `Wᵛ`, its mate `Q` past `W` and their cable `R` past `Wᵛ W`; a point `t₀`; grades `Π_g` of the wire
algebra kept by the middle cut `E` at `t₀`, multiplicative for the product of the wire algebra on the cut, with the
unit in grade `0`; and the coisometry of the product on the cut, `m (Π_g E ⊗ Π_h E) mᴴ = c Π_(g+h) E` for the product
`m` of the wire algebra on the cut (Section 15). -/
structure WireHostGrades (T Y G : Type) [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y] [AddCommGroup G]
    [Fintype G] [DecidableEq G] where
  P : Matrix (Y × T) (T × Y) ℂ
  Q : Matrix (Y × T) (T × Y) ℂ
  R : Matrix ((Y × Y) × T) (T × (Y × Y)) ℂ
  hP : P * Pᴴ = 1
  hm : CheckerboardBlockProjections P
  hmate : ∀ y a₁ a₀ y', P (y, a₁) (a₀, y') = Q (y', a₀) (a₁, y)
  hR : R * Rᴴ = 1
  hR' : Rᴴ * R = 1
  hcab : ∀ y w t a y₀ w₀, R ((y, w), t) (a, (y₀, w₀)) = ∑ b, P (y, b) (a, y₀) * Q (w, t) (b, w₀)
  t₀ : T
  π : GradeProjections (T × (Y × Y)) G
  comm : ∀ g, π.proj g * (midCutF P t₀ * (midCutF P t₀)ᴴ) = midCutF P t₀ * (midCutF P t₀)ᴴ * π.proj g
  mul : ∀ a b, π.proj (a + b) * wireMul R hR hR' *
      ((π.proj a * (midCutF P t₀ * (midCutF P t₀)ᴴ)) ⊗ₖ (π.proj b * (midCutF P t₀ * (midCutF P t₀)ᴴ))) =
    wireMul R hR hR' *
      ((π.proj a * (midCutF P t₀ * (midCutF P t₀)ᴴ)) ⊗ₖ (π.proj b * (midCutF P t₀ * (midCutF P t₀)ᴴ)))
  one : π.proj 0 * wireUnit T Y = wireUnit T Y
  c : ℂ
  coiso : ∀ g h, wireMul R hR hR' * ((midCutF P t₀ * (midCutF P t₀)ᴴ) ⊗ₖ (midCutF P t₀ * (midCutF P t₀)ᴴ)) *
      ((π.proj g * (midCutF P t₀ * (midCutF P t₀)ᴴ)) ⊗ₖ (π.proj h * (midCutF P t₀ * (midCutF P t₀)ᴴ))) *
      (wireMul R hR hR' * ((midCutF P t₀ * (midCutF P t₀)ᴴ) ⊗ₖ (midCutF P t₀ * (midCutF P t₀)ᴴ)))ᴴ =
    c • (π.proj (g + h) * (midCutF P t₀ * (midCutF P t₀)ᴴ))

namespace WireHostGrades

variable (H : WireHostGrades T Y G)

/-- The cut wire on the coordinates `Y × Y`. -/
abbrev F₀ : Matrix (T × (Y × Y)) (Y × Y) ℂ := midCutF H.P H.t₀

/-- The product of the wire algebra on the middle cut, the product of the host. -/
abbrev hostMul : Matrix (T × (Y × Y)) ((T × (Y × Y)) × (T × (Y × Y))) ℂ :=
  wireMul H.R H.hR H.hR' * ((H.F₀ * H.F₀ᴴ) ⊗ₖ (H.F₀ * H.F₀ᴴ))

/-- The host grades on the middle cut. -/
abbrev hostProj (g : G) : Matrix (T × (Y × Y)) (T × (Y × Y)) ℂ := H.π.proj g * (H.F₀ * H.F₀ᴴ)

/-- The host grades read through the cut. -/
abbrev flatGrades : GradeProjections (Y × Y) G := H.π.compress H.F₀ (midCutF_iso H.hP H.t₀) H.comm

/-- **The graded laws of the host grades read through the cut** (Section 15). -/
def laws : GradedLaws Y G :=
  GradedLaws.ofFlat (fun g => H.flatGrades.proj g) (fun g => H.flatGrades.herm g) H.flatGrades.mul
    H.flatGrades.sum
    (flatOp_mul_of_mat _ fun a b => isoRange_flat_mul H.F₀ (midCutF_iso H.hP H.t₀) (wireMul H.R H.hR H.hR')
      (matUnitMul Y) (midCutF_mul H.hP H.hm H.hmate H.hR H.hR' H.hcab H.t₀) (H.π.proj a) (H.π.proj b)
      (H.π.proj (a + b)) (H.comm a) (H.comm b) (H.mul a b))
    (flatOp_one_of_mat _ (wireFlat_one H.hP H.hm H.t₀ (H.π.proj 0) (H.comm 0) H.one))

/-- The grade projections of the graded host are flat operators of the compressed host projections. -/
theorem laws_Q (g : G) (x : Matrix Y Y ℂ) : H.laws.Q g x = flatOp (H.F₀ᴴ * H.hostProj g * H.F₀) x := by
  have e : H.F₀ᴴ * H.hostProj g * H.F₀ = H.F₀ᴴ * H.π.proj g * H.F₀ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc H.F₀, midCutF_iso H.hP H.t₀, Matrix.mul_one,
      ← Matrix.mul_assoc]
  rw [e]
  rfl

/-- The compressed host multiplication is the matrix-unit multiplication. -/
theorem hostMul_read : H.F₀ᴴ * H.hostMul * (H.F₀ ⊗ₖ H.F₀) = matUnitMul Y := by
  have e : ((H.F₀ * H.F₀ᴴ) ⊗ₖ (H.F₀ * H.F₀ᴴ)) * (H.F₀ ⊗ₖ H.F₀) = H.F₀ ⊗ₖ H.F₀ := by
    rw [← mul_kronecker_mul, Matrix.mul_assoc, midCutF_iso H.hP H.t₀, Matrix.mul_one]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, e, midCutF_mul H.hP H.hm H.hmate H.hR H.hR' H.hcab H.t₀,
    ← Matrix.mul_assoc, midCutF_iso H.hP H.t₀, Matrix.one_mul]

/-- The compressed host multiplication absorbs the range of the chart on both factors. -/
theorem hostMul_compat : H.F₀ᴴ * H.hostMul = H.F₀ᴴ * H.hostMul * ((H.F₀ * H.F₀ᴴ) ⊗ₖ (H.F₀ * H.F₀ᴴ)) := by
  rw [Matrix.mul_assoc _ H.hostMul, Matrix.mul_assoc (wireMul H.R H.hR H.hR'), ← mul_kronecker_mul,
    GradeProjections.range_idem (midCutF_iso H.hP H.t₀)]

/-- **The graded projections of the matching cut at `t₀`**, with the Gram identity from the coisometry of the
product of the host (`cornerProjections`). -/
def projs : GradedProjections Y G :=
  cornerProjections H.laws H.F₀ H.hostMul H.hostProj H.c H.laws_Q H.hostMul_read H.hostMul_compat H.coiso

/-- **The matching cut at `t₀`**: `End(S) = Matrix Y Y` graded by the host grades read through the cut, with one
common unit component (the grades span all matrices) and the trivial parity. -/
def cut : SuperCutAlgebra := H.projs.toMatchingCutAlgebra.trivialParity (corner_factor H.laws)

/-- The cut wire at `t₀`, on the coordinates of the matching cut. -/
abbrev wire : Matrix (T × (Y × Y)) (H.cut.ι × H.cut.ι) ℂ := cutWireF (A := H.cut) H.P H.t₀ (Equiv.refl Y)

/-- The wire chart is an isometry. -/
theorem wire_iso : H.wireᴴ * H.wire = 1 := cutWireF_iso (A := H.cut) H.hP H.t₀ (Equiv.refl Y)

/-- The grade projections commute with the range of the wire chart. -/
theorem wire_comm (g : G) : H.π.proj g * (H.wire * H.wireᴴ) = H.wire * H.wireᴴ * H.π.proj g := H.comm g

/-- The wire multiplication through the wire chart is the chart of the coordinate multiplication. -/
theorem wire_mul : wireMul H.R H.hR H.hR' * (H.wire ⊗ₖ H.wire) = H.wire * mulC H.cut :=
  cutWire_mul (A := H.cut) H.hP H.hm H.hmate H.hR H.hR' H.hcab H.t₀ (Equiv.refl Y)

/-- **The grades of the matching cut read flat are the host grades read through the cut.** -/
theorem flatMat_cut (g : G) : flatMat H.cut (H.cut.gradeProj g) = H.wireᴴ * H.π.proj g * H.wire :=
  flatMat_gradeProj_eq H.projs (fun g => H.F₀ᴴ * H.π.proj g * H.F₀) (fun _ _ => rfl) _ g

/-- **The chart of the matching cut at `t₀` in the wire algebra** (Section 15): the
host `T × (Y × Y)` of the wire algebra, the chart `I = F Fᴴ` the middle cut, the product and the unit of the wire
algebra on the cut, the grades and the super flip of `C` carried by the cut wire `F`. -/
def chart : CutHostChart H.cut (T × (Y × Y)) :=
  CutHostChart.ofCutWire (A := H.cut) (wireMul H.R H.hR H.hR' * ((H.wire * H.wireᴴ) ⊗ₖ (H.wire * H.wireᴴ)))
    (H.wire * H.wireᴴ * wireUnit T Y) (cutGradeProj H.wire) (cutFlip H.wire) (H.wire * H.wireᴴ) H.hP H.hm
    H.hmate H.hR H.hR' H.hcab H.t₀ (Equiv.refl Y)
    (by rw [isoRange_herm, GradeProjections.range_idem H.wire_iso])
    (isoRange_mul _ H.wire_iso _ _ H.wire_mul)
    (by rw [← Matrix.mul_assoc, GradeProjections.range_idem H.wire_iso])
    (fun g => isoRange_carry _ H.wire_iso _)
    (by
      unfold cutFlip
      rw [isoRange_kron]
      exact isoRange_carry _ (isoRange_kron_iso _ H.wire_iso) _)

/-- **The grades of the host of the chart are the host grades on the cut.** -/
theorem chart_proj (g : G) : H.chart.proj g = H.π.proj g * (H.wire * H.wireᴴ) := by
  change H.wire * flatMat H.cut (H.cut.gradeProj g) * H.wireᴴ = _
  rw [H.flatMat_cut]
  calc H.wire * (H.wireᴴ * H.π.proj g * H.wire) * H.wireᴴ = H.wire * H.wireᴴ * H.π.proj g * (H.wire * H.wireᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = H.π.proj g * (H.wire * H.wireᴴ) * (H.wire * H.wireᴴ) := by rw [H.wire_comm]
    _ = _ := by rw [Matrix.mul_assoc, GradeProjections.range_idem H.wire_iso]

/-- **The representation of the matching cut on the wire `S` at `t₀`** (Section 15): the identity, with the target
grades the grades themselves (`CutRepresentation.ofOrthGrades`), of trace scale `1`. -/
def rep [Nonempty Y] : CutRepresentation H.cut.toMatchingCutAlgebra H.cut.ι :=
  haveI : Nonempty H.cut.ι := ‹Nonempty Y›
  CutRepresentation.ofOrthGrades LinearMap.id rfl (fun _ _ => rfl) (fun _ => rfl) H.cut.factor H.cut.part
    (fun hx => hx) (fun hgh ha hb => H.cut.orthogonal hgh ha hb)

end WireHostGrades

end Chart

end SymPlGH.Evaluation.Odd.Codes
