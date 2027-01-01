module

public import SymPlGH.Paper.Section15StepsLiftsPassing
public import SymPlGH.Paper.Section15StepsLiftsBalance
public import SymPlGH.Paper.Section15StepsLiftsUnique
public import SymPlGH.Evaluation.Frames.RegularCentral

/-!
# Section 15.11, Lemma 15.60: the projection onto the numberings acts alike from both sides

Let `R` be a slot resolution of the frame on `sort`: the numberings are the regular range, with orthonormal
coordinates `ι`. The projection onto the numberings is `P = ι ιᴴ`, and as an element of the list algebra it is
`p = P 1` (`numUnit`). Lemma 15.60, the restriction:

* `listLeft_numUnit`, `listRight_numUnit`: on the list algebra `p` acts by `P` from the left and from the right;
* `adjLeft_numUnit`, `adjRight_numUnit`: on every wire with lists adjoined, `𝒩 ⊗ Z`, it acts by `P ⊗ 1` from the
  left and from the right (every string, and every carrier passing the lists);
* `bimod_numUnit_alike`, `bimod_numUnit_idem`, `bimod_numUnit_herm`: on every bimodule carried isometrically (up to
  a positive factor) into a wire with lists adjoined by a map that intertwines the two actions, `p` acts alike from
  the left and from the right, by an orthogonal projection; `lift_numUnit_alike`: in particular on every lift with a
  realisation (Lemma 15.46);
* `bimodHom_numUnit`, `actsCommute_numUnit`: every map of bimodules, and every map between strings commuting with the
  two actions, commutes with these projections;
* `balanceWith_numUnit`: on a product over `𝒩` keeping the projection on one factor is keeping it on both;
* `liftPassage_numUnit`: the passage of a lift through a string commutes with the projection (15.relrule at `P ⊗ 1`),
  and `R_{X,T} (1 ⊗ P_T) = R_{X,T} (P_X ⊗ 1)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Algebra

variable {F : CodeFamily Bool} {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ} (R : F.SlotResolution sort k)

/-- **The projection onto the numberings**, `P = ι ιᴴ`, on the list algebra. -/
abbrev numProj : Matrix (F.Tup sort) (F.Tup sort) ℂ := R.ι * R.ιᴴ

/-- **The numberings as an element of the list algebra**, `p = P 1`. -/
def numUnit : F.Tup sort → ℂ := numProj R *ᵥ F.frameUnit sort

theorem numProj_idem : numProj R * numProj R = numProj R := by
  simp only [numProj]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc R.ιᴴ, R.iso, Matrix.one_mul]

theorem numProj_herm : (numProj R)ᴴ = numProj R := by
  simp only [numProj, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem numProj_mul_ι : numProj R * R.ι = R.ι := by
  rw [numProj, Matrix.mul_assoc, R.iso, Matrix.mul_one]

/-- `L_{P η} = P L_η`: the left multiplication by a vector of the regular range. -/
theorem listLeft_numProj_mulVec (η : F.Tup sort → ℂ) :
    listLeft F sort (numProj R *ᵥ η) = numProj R * listLeft F sort η := by
  have h := R.frameMul_regular_left
  ext a b
  have e : ∀ c, ∑ x, F.frameMul sort a (x, b) * (R.ι * R.ιᴴ) x c =
      ∑ j, (R.ι * R.ιᴴ) a j * F.frameMul sort j (c, b) := by
    intro c
    have := congrFun (congrFun h a) (c, b)
    simpa only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero] using this
  simp only [listLeft, leftMulM, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, numProj]
  simp only [Matrix.mul_apply] at e
  calc ∑ x, F.frameMul sort a (x, b) * ∑ c, (∑ t, R.ι x t * R.ιᴴ t c) * η c
      = ∑ c, (∑ x, F.frameMul sort a (x, b) * ∑ t, R.ι x t * R.ιᴴ t c) * η c := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ => ?_
        ring
    _ = ∑ c, (∑ j, (∑ t, R.ι a t * R.ιᴴ t j) * F.frameMul sort j (c, b)) * η c := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [e c]
    _ = ∑ j, (∑ t, R.ι a t * R.ιᴴ t j) * ∑ c, F.frameMul sort j (c, b) * η c := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => ?_
        ring

/-- `R_{P η} = P R_η`: the right multiplication by a vector of the regular range. -/
theorem listRight_numProj_mulVec (η : F.Tup sort → ℂ) :
    listRight F sort (numProj R *ᵥ η) = numProj R * listRight F sort η := by
  have h := R.frameMul_regular_right
  ext a b
  have e : ∀ c, ∑ x, F.frameMul sort a (b, x) * (R.ι * R.ιᴴ) x c =
      ∑ j, (R.ι * R.ιᴴ) a j * F.frameMul sort j (b, c) := by
    intro c
    have := congrFun (congrFun h a) (b, c)
    simpa only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero] using this
  simp only [listRight, rightMulM, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, numProj]
  simp only [Matrix.mul_apply] at e
  calc ∑ x, F.frameMul sort a (b, x) * ∑ c, (∑ t, R.ι x t * R.ιᴴ t c) * η c
      = ∑ c, (∑ x, F.frameMul sort a (b, x) * ∑ t, R.ι x t * R.ιᴴ t c) * η c := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ => ?_
        ring
    _ = ∑ c, (∑ j, (∑ t, R.ι a t * R.ιᴴ t j) * F.frameMul sort j (b, c)) * η c := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [e c]
    _ = ∑ j, (∑ t, R.ι a t * R.ιᴴ t j) * ∑ c, F.frameMul sort j (b, c) * η c := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => ?_
        ring

/-- **Lemma 15.60: the numberings act by `P` from the left on the list algebra.** -/
theorem listLeft_numUnit : listLeft F sort (numUnit R) = numProj R := by
  rw [numUnit, listLeft_numProj_mulVec, listLeft_unit, Matrix.mul_one]

/-- **Lemma 15.60: the numberings act by `P` from the right on the list algebra.** -/
theorem listRight_numUnit : listRight F sort (numUnit R) = numProj R := by
  rw [numUnit, listRight_numProj_mulVec, listRight_unit, Matrix.mul_one]

/-- The numberings are a central element: their left and right multiplications agree. -/
theorem listLeft_numUnit_eq_listRight : listLeft F sort (numUnit R) = listRight F sort (numUnit R) := by
  rw [listLeft_numUnit, listRight_numUnit]

/-- `P` commutes with every left multiplication. -/
theorem numProj_listLeft_comm (η : F.Tup sort → ℂ) :
    numProj R * listLeft F sort η = listLeft F sort η * numProj R := by
  rw [← listRight_numUnit R]
  exact (listLeft_listRight_comm F sort η (numUnit R)).symm

/-- `P` commutes with every right multiplication. -/
theorem numProj_listRight_comm (η : F.Tup sort → ℂ) :
    numProj R * listRight F sort η = listRight F sort η * numProj R := by
  rw [← listLeft_numUnit R]
  exact listLeft_listRight_comm F sort (numUnit R) η

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **Lemma 15.60: on a wire with lists adjoined the numberings act by `P ⊗ 1` from the left.** -/
theorem adjLeft_numUnit : adjLeft (Y := Y) F sort (numUnit R) = numProj R ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [adjLeft, listLeft_numUnit]

/-- **Lemma 15.60: on every wire with lists adjoined the numberings act by `P ⊗ 1` from the right**, whatever the
passage of the lists through the wire. -/
theorem adjRight_numUnit (P : F.Carrier Y) : adjRight F sort P (numUnit R) = numProj R ⊗ₖ (1 : Matrix Y Y ℂ) := by
  have hu := CodeFamily.cablePass_unitary (fun i => P.pass (sort i)) (fun i => P.magic (sort i))
  have hc := R.comm P
  rw [adjRight_eq_conj, listRight_numUnit, Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc]
  change (F.framePassage P sort)ᴴ * F.framePassage P sort * (numProj R ⊗ₖ (1 : Matrix Y Y ℂ)) = _
  rw [hu.2, Matrix.one_mul]

/-- The two actions of the numberings on a wire with lists adjoined agree. -/
theorem adjLeft_numUnit_eq_adjRight (P : F.Carrier Y) :
    adjLeft (Y := Y) F sort (numUnit R) = adjRight F sort P (numUnit R) := by
  rw [adjLeft_numUnit, adjRight_numUnit]

theorem numProj_kron_idem :
    (numProj R ⊗ₖ (1 : Matrix Y Y ℂ)) * (numProj R ⊗ₖ (1 : Matrix Y Y ℂ)) = numProj R ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [← Matrix.mul_kronecker_mul, numProj_idem, Matrix.one_mul]

theorem numProj_kron_herm : (numProj R ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ = numProj R ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [Matrix.conjTranspose_kronecker, numProj_herm, Matrix.conjTranspose_one]

/-- **Every map between wires with lists adjoined that commutes with the left actions commutes with the
projection onto the numberings.** -/
theorem numProj_kron_comm {Y' : Type} [Fintype Y'] [DecidableEq Y'] (f : Matrix (F.Tup sort × Y') (F.Tup sort × Y) ℂ)
    (hf : ∀ η, f * adjLeft F sort η = adjLeft F sort η * f) :
    f * (numProj R ⊗ₖ (1 : Matrix Y Y ℂ)) = (numProj R ⊗ₖ (1 : Matrix Y' Y' ℂ)) * f := by
  rw [← adjLeft_numUnit, ← adjLeft_numUnit, hf]

/-- **Every bimodule carried into a wire with lists adjoined by a map intertwining both actions, isometric up to a
nonzero factor, is acted on alike by the numberings from the left and from the right.** -/
theorem bimod_numUnit_alike {L : Type} [Fintype L] [DecidableEq L]
    (B : BimoduleWire (F.frameMul sort) (F.frameUnit sort) L) (P : F.Carrier Y)
    (ρ : Matrix (F.Tup sort × Y) L ℂ) (ν : ℂ) (hν : ν ≠ 0) (hρ : ρᴴ * ρ = ν • 1)
    (hl : ∀ η, ρ * B.l η = adjLeft F sort η * ρ) (hr : ∀ η, ρ * B.r η = adjRight F sort P η * ρ) :
    B.l (numUnit R) = B.r (numUnit R) := by
  have e : ρ * B.l (numUnit R) = ρ * B.r (numUnit R) := by
    rw [hl, hr, adjLeft_numUnit_eq_adjRight R P]
  have e2 := congrArg (fun A => ρᴴ * A) e
  simp only [← Matrix.mul_assoc, hρ, Matrix.smul_mul, Matrix.one_mul] at e2
  have := congrArg (fun A => ν⁻¹ • A) e2
  simpa only [smul_smul, inv_mul_cancel₀ hν, one_smul] using this

/-- On such a bimodule the action of the numberings is idempotent. -/
theorem bimod_numUnit_idem {L : Type} [Fintype L] [DecidableEq L]
    (B : BimoduleWire (F.frameMul sort) (F.frameUnit sort) L)
    (ρ : Matrix (F.Tup sort × Y) L ℂ) (ν : ℂ) (hν : ν ≠ 0) (hρ : ρᴴ * ρ = ν • 1)
    (hl : ∀ η, ρ * B.l η = adjLeft F sort η * ρ) :
    B.l (numUnit R) * B.l (numUnit R) = B.l (numUnit R) := by
  have e : ρ * (B.l (numUnit R) * B.l (numUnit R)) = ρ * B.l (numUnit R) := by
    rw [← Matrix.mul_assoc, hl, Matrix.mul_assoc, hl, ← Matrix.mul_assoc, adjLeft_numUnit, numProj_kron_idem]
  have e2 := congrArg (fun A => ρᴴ * A) e
  simp only [← Matrix.mul_assoc, hρ, Matrix.smul_mul, Matrix.one_mul] at e2
  have := congrArg (fun A => ν⁻¹ • A) e2
  simpa only [smul_smul, inv_mul_cancel₀ hν, one_smul, Matrix.mul_assoc] using this

/-- On such a bimodule the action of the numberings is self-adjoint. -/
theorem bimod_numUnit_herm {L : Type} [Fintype L] [DecidableEq L]
    (B : BimoduleWire (F.frameMul sort) (F.frameUnit sort) L)
    (ρ : Matrix (F.Tup sort × Y) L ℂ) (ν : ℝ) (hν : ν ≠ 0) (hρ : ρᴴ * ρ = (ν : ℂ) • 1)
    (hl : ∀ η, ρ * B.l η = adjLeft F sort η * ρ) :
    (B.l (numUnit R))ᴴ = B.l (numUnit R) := by
  have hν' : (ν : ℂ) ≠ 0 := by exact_mod_cast hν
  have e : B.l (numUnit R) = ((ν : ℂ)⁻¹) • (ρᴴ * (numProj R ⊗ₖ (1 : Matrix Y Y ℂ)) * ρ) := by
    rw [Matrix.mul_assoc, ← adjLeft_numUnit, ← hl, ← Matrix.mul_assoc, hρ, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, inv_mul_cancel₀ hν', one_smul]
  rw [e, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, numProj_kron_herm,
    Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc]
  congr 1
  simp [Complex.conj_ofReal]

/-- **Every map of bimodules commutes with the actions of the numberings.** -/
theorem bimodHom_numUnit {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    {B : BimoduleWire (F.frameMul sort) (F.frameUnit sort) X} {B' : BimoduleWire (F.frameMul sort) (F.frameUnit sort) X'}
    {f : Matrix X' X ℂ} (hf : BimodHom sort B B' f) :
    f * B.l (numUnit R) = B'.l (numUnit R) * f ∧ f * B.r (numUnit R) = B'.r (numUnit R) * f :=
  hf (numUnit R)

/-- **On a product over `𝒩` keeping the numberings on one factor is keeping them on the other**, and both commute
with the product when the numberings act alike on the first factor. -/
theorem balanceWith_numUnit {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    (B : BimoduleWire (F.frameMul sort) (F.frameUnit sort) X) {lX' : (F.Tup sort → ℂ) → Matrix X' X' ℂ}
    (hl : IsLeftActionOf sort lX') (halike : B.l (numUnit R) = B.r (numUnit R)) :
    balanceWith sort B.r lX' * (B.r (numUnit R) ⊗ₖ (1 : Matrix X' X' ℂ)) =
      balanceWith sort B.r lX' * ((1 : Matrix X X ℂ) ⊗ₖ lX' (numUnit R)) ∧
    (B.r (numUnit R) ⊗ₖ (1 : Matrix X' X' ℂ)) * balanceWith sort B.r lX' =
      balanceWith sort B.r lX' * (B.r (numUnit R) ⊗ₖ (1 : Matrix X' X' ℂ)) := by
  refine ⟨balanceWith_balance B.isRightActionOf hl (numUnit R), ?_⟩
  rw [← halike]
  exact balanceWith_commute_left fun η => B.comm (numUnit R) η

end Algebra

section Lifts

variable {l r : ℕ} {Pr : Presentation l r} {R₀ : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  {K : KindCharts R₀ F q} {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ} (R : F.SlotResolution sort k)
  {pc : F.Tup sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((F.Tup sort × strType q (padded T)) × Xo) (Xo × (F.Tup sort × strType q (padded T))) ℂ}

/-- **The passage of a lift through a string commutes with the projection onto the numberings**, when the
numberings act alike on the lift: `R_{X,T} (1 ⊗ P_T) = R_{X,T} (P_X ⊗ 1) = (P_T ⊗ 1) R_{X,T}`, with
`P_T = P ⊗ 1` on `𝒩 ⊗ T`. -/
theorem liftPassage_numUnit (Λ : LiftAt K sort pc Xo cX) (T : List Bool)
    {Rm : Matrix ((F.Tup sort × strType q T) × Λ.L) (Λ.L × (F.Tup sort × strType q T)) ℂ}
    (hR : IsLiftPassage Λ T Rm) (halike : Λ.bim.l (numUnit R) = Λ.bim.r (numUnit R)) :
    Rm * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ (numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))) =
      Rm * (Λ.bim.l (numUnit R) ⊗ₖ (1 : Matrix (F.Tup sort × strType q T) (F.Tup sort × strType q T) ℂ)) ∧
    Rm * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ (numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))) =
      ((numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Rm := by
  have hsrc : Rm * balanceWith sort Λ.bim.r (adjLeft (Y := strType q T) F sort) = Rm := by
    rw [← hR.1, ← Matrix.mul_assoc]
    exact fixed_of_partialIsometry Rm (by rw [hR.1]; exact balanceWith_idem Λ.bim.isRightActionOf isLeftActionOf_adjLeft)
  obtain ⟨hb, -⟩ := balanceWith_numUnit R Λ.bim (isLeftActionOf_adjLeft (Y := strType q T) (sort := sort)) halike
  rw [adjLeft_numUnit] at hb
  have e1 : Rm * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ (numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))) =
      Rm * (Λ.bim.l (numUnit R) ⊗ₖ (1 : Matrix (F.Tup sort × strType q T) (F.Tup sort × strType q T) ℂ)) := by
    conv_lhs => rw [← hsrc]
    rw [Matrix.mul_assoc, ← hb, ← Matrix.mul_assoc, hsrc, ← halike]
  refine ⟨e1, ?_⟩
  rw [e1, hR.2.2.1, adjLeft_numUnit]
  rfl

/-- **(15.relrule) at the projection onto the numberings.** -/
theorem relRule_numUnit (Λ : LiftAt K sort pc Xo cX) (T : List Bool)
    {Rm : Matrix ((F.Tup sort × strType q T) × Λ.L) (Λ.L × (F.Tup sort × strType q T)) ℂ}
    (hR : IsLiftPassage Λ T Rm) (halike : Λ.bim.l (numUnit R) = Λ.bim.r (numUnit R)) :
    Rm * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ adjLeft (Y := strType q T) F sort (numUnit R)) =
      (adjLeft (Y := strType q T) F sort (numUnit R) ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Rm := by
  rw [adjLeft_numUnit]
  exact (liftPassage_numUnit R Λ T hR halike).2

end Lifts

end SymPlGH.Paper.Section15Steps
