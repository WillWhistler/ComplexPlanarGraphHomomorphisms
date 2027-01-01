module

public import SymPlGH.Paper.Section15ConjGradeZero
public import SymPlGH.Paper.Section15StepsSymmetryWays
public import SymPlGH.Paper.Section15StepsSymmetryStrings
public import SymPlGH.Paper.Section15GradeZeroKeeps
public import SymPlGH.Paper.Section15StepsSymmetryCPassagesFamily
public import SymPlGH.Paper.Section15LoopsEntryConj
public import SymPlGH.Problem.CurrentFiveRailReturn

/-!
# The conjugate way of passing a string, and conjugation of the passages of grade zero

A string `𝒳` of fine classes is passed by the fine classes in a second way, the **conjugate way**: by the
entrywise conjugates of the passages of Step 1 through its letters. The conjugate way is realisable (its
charts are real and realisable maps are closed under conjugation), its passages have magic arrays of
entries, the vector `𝟙` is transparent for it, and its passages of the two sides satisfy the Yang–Baxter
relation with the passage of Step 1 by Lemma 13.9 (five wires, `probeHalfBraid_of_currentHost`). By
Lemma 15.44(i) (`passage_twoWays`) the passages of the part of grade zero of every string through `𝒳` in
the two ways agree: **(15.conjpass)**, `conj(c_{X,𝒳}) (P_X ⊗ 1) = c_{X,𝒳} (P_X ⊗ 1)` with `P_X` real
(`gradeZeroProj_map_conj`).

* `conjWay`, `conjWay_bothSides`: the conjugate way, a wire that the fine classes pass in the sense of (7h);
* `stringPass_conjWay_gradeZero`, `stringCrossOf_conj_gradeZero`: **(15.conjpass)** for strings;
* `finePass_conj_zero_left`, `finePass_conj_zero_right`: the passage `u` of Step 1 with `P₀` on the passing,
  and (for two different sides) on the passed letter is fixed by conjugation: `ū (P₀ ⊗ 1) = u (P₀ ⊗ 1)`,
  `ū (1 ⊗ P₀) = u (1 ⊗ P₀)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

local notation "χ" => starRingEnd ℂ

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL)

theorem emptyPacketChart_map_conj {l r : ℕ} :
    (emptyPacketChart : Matrix (Fin 0 → Fin l ⊕ Fin r) Unit ℂ).map χ = emptyPacketChart := by
  ext a u
  simp [emptyPacketChart]

/-- **The chart of a string is real.** -/
theorem stringChart_map_conj : ∀ L : List FineLetter, (stringChart d L).map χ = stringChart d L
  | [] => emptyPacketChart_map_conj
  | l :: L => by
      show (orderedProductChart (d.F.chart l.1) (stringChart d L)).map χ = _
      rw [FineCodeData.map_conj_orderedProductChart, FineCodeData.chart_map_conj, stringChart_map_conj L]
      rfl

/-- The conjugate of a matrix with block projections has block projections. -/
theorem blocks_map_conj {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {P : Matrix (B × A) (A × B) ℂ} (hP : CheckerboardBlockProjections P) :
    CheckerboardBlockProjections (P.map χ) := by
  have h := FineCodeData.blocks_conj_relabel hP (Equiv.refl A)
  rwa [Equiv.prodCongr_refl_refl, Equiv.prodCongr_refl_refl, Equiv.coe_refl, Equiv.coe_refl,
    Matrix.submatrix_id_id] at h

/-- **The conjugate way**: a string of fine classes passed by the fine classes by the conjugates of the passages
of Step 1 through its letters. -/
abbrev conjWay (L' : List FineLetter) : FinePassedWire d :=
  FinePassedWire.ofBlocks d (stringLen L') (stringWord d L') (stringWire d L') (stringChart d L')
    (stringChart_isometry d L') (stringWire_one_mem d L') (fun b => ((stringWireA d L').pass b).map χ)
    (fun b => by
      have h := X.palette.currentCodeMapBank_conjugate X.mirror X.conj X.keep X.edge X.left X.right
        ((stringWireA d L').pass_actual b)
      simp only [neg_zero] at h
      rwa [FineCodeData.map_conj_orderedProductChart, FineCodeData.map_conj_orderedProductChart,
        stringChart_map_conj, FineCodeData.chart_map_conj] at h)
    (fun b => blocks_map_conj (carrierString_blocks (fun j => finePass_checkerboard d b j) L'))

theorem conjWay_pass (L' : List FineLetter) (b : Bool) :
    (conjWay d L').pass b = ((stringWireA d L').pass b).map χ := rfl

theorem mulVec_ones_map_conj {m n : Type} [Fintype n] (M : Matrix m n ℂ) :
    M.map χ *ᵥ (fun _ => (1 : ℂ)) = fun y => star ((M *ᵥ fun _ => (1 : ℂ)) y) := by
  funext y
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, mul_one, star_sum, starRingEnd_apply]

/-- The vector `𝟙` is transparent for the conjugate way. -/
theorem conjWay_ones (L' : List FineLetter) (b : Bool) :
    Transparent ((conjWay d L').pass b) (fun _ => 1) := by
  intro a a'
  have h := stringWireA_ones d L' b a a'
  change (passageBlock ((stringWireA d L').pass b) a a').map χ *ᵥ (fun _ => (1 : ℂ)) = _
  rw [mulVec_ones_map_conj, h]
  funext y
  split_ifs <;> simp

/-- **Lemma 13.9 for the conjugate way**: its passages of two sides satisfy the Yang–Baxter relation with the
passage of Step 1. -/
theorem conjWay_braid (L' : List FineLetter) (i j : Bool) :
    ProbeHalfBraid (finePass d i j) ((conjWay d L').pass i) ((conjWay d L').pass j) := by
  have := d.nonempty i
  have := d.nonempty j
  obtain ⟨cMem, ci, cc, copyCA, copyCB, units⟩ := (fine_passages d).1 i j
  have z11 := LabelWireRigidity.zeroAppend (R := X.palette) (a := 1) (b := 1)
  have z1n := LabelWireRigidity.zeroAppend (R := X.palette) (a := 1) (b := stringLen L')
  have zn1 := LabelWireRigidity.zeroAppend (R := X.palette) (a := stringLen L') (b := 1)
  have point : ∀ c (a : fineWire d c), passageBlock ((conjWay d L').pass c) a a *ᵥ (fun _ => (1 : ℂ)) =
      fun _ => 1 := fun c a => by
    have h := conjWay_ones d L' c a a
    rwa [ite_eq_left rfl] at h
  have nU := ((conjWay d L').pass_actual i)
  have nV := ((conjWay d L').pass_actual j)
  rw [← z1n, ← zn1] at nU nV
  rw [← z11] at cMem
  exact X.palette.probeHalfBraid_of_currentHost (pCur := 0) (qCur := 0) (xCur := 0)
    (d.F.isometry i) (d.F.isometry j) (stringChart_isometry d L') (finePass d i j) _ _ ci cc
    ((conjWay d L').pass_unitary i).2 ((conjWay d L').pass_unitary j).2 copyCA copyCB
    ((conjWay d L').pass_mul i) ((conjWay d L').pass_mul j) units (fun _ => 1) (stringOnes_ne d L')
    (point i) (point j) cMem nU nV (d.F.copy i) (d.F.copy j) (d.F.wire i) (d.F.wire j)
    (stringWire_one_mem d L') X.mirror X.edge X.left X.right X.conj X.keep (X.finite _)

/-- **The conjugate way is a wire that the fine classes pass in the sense of (7h).** -/
theorem conjWay_bothSides (L' : List FineLetter) : (conjWay d L').BothSides d :=
  ⟨fun i j _ => conjWay_braid d L' i j, fun _ => 1, stringOnes_ne d L', conjWay_ones d L' false,
    conjWay_ones d L' true⟩

/-- **(15.conjpass) for strings**: the passages of the part of grade zero of a string `L` through a string `L'` in the
conjugate way and in the way of Step 1 agree (Lemma 15.44(i)). -/
theorem stringPass_conjWay_gradeZero (L L' : List FineLetter) :
    stringPass d (conjWay d L').pass L * (gradeZeroProj d L ⊗ₖ (1 : Matrix (stringWire d L') (stringWire d L') ℂ)) =
      stringPass d (stringWireA d L').pass L *
        (gradeZeroProj d L ⊗ₖ (1 : Matrix (stringWire d L') (stringWire d L') ℂ)) := by
  have h := passage_twoWays (stringWireA d L') (conjWay d L') 1 (stringWire_one_mem d L')
    (stringWireA_bothSides d L') (conjWay_bothSides d L') (fun _ => 1) (stringWireA_ones d L')
    (by rw [Matrix.one_mulVec]; exact conjWay_ones d L') (by rw [Matrix.one_mulVec]; exact stringOnes_ne d L')
    L (gzString d L)
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul] at h
  exact h

/-- **(15.conjpass)**, in the notation of the passage of a string through a string built from the passages of
Step 1 (`stringCrossOf`): `conj(c) (P_X ⊗ 1) = c (P_X ⊗ 1)`. -/
theorem stringCrossOf_conj_gradeZero (L L' : List FineLetter) :
    stringCrossOf d (PassFamily.conj d fun i j => finePass d i j) L L' *
        (gradeZeroProj d L ⊗ₖ (1 : Matrix (stringWire d L') (stringWire d L') ℂ)) =
      stringCrossOf d (fun i j => finePass d i j) L L' *
        (gradeZeroProj d L ⊗ₖ (1 : Matrix (stringWire d L') (stringWire d L') ℂ)) := by
  have e : stringCrossOf d (PassFamily.conj d fun i j => finePass d i j) L L' =
      stringPass d (conjWay d L').pass L := by
    rw [← entryConj_stringCrossOf]
    unfold stringCrossOf
    rw [entryConj_stringPass]
    rfl
  rw [e]
  exact stringPass_conjWay_gradeZero d L L'

end SymPlGH.Paper.Section15Steps
