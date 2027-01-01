module

public import SymPlGH.Paper.Section15StepsLiftsLetterHom

/-!
# Section 15.11, group D8: the uncut readout of a letter and the twisted action (Lemma 15.46)

The uncut readout `B₀ = ε_{V Vᵛ, V} (j₀ ⊗ 1_M)` of a fine letter, `j₀ = 𝟙 ⊗ ȷ`, carries the left action of `𝒩`
to the left action twisted by the passage `P` of the lists through the fine
wire: `ℓ(e_i) B₀ = B₀ C_i`, `C_i = ∑_j c_{ij} ⊗ ℓ_M(e_j)`, `c_{ij}(d', d) = P((d', j), (i, d))`
(`letterB0_twist`). Its Gram is `k`, the common size of the fine classes (`letterB0_gram`).

* `unitCol`: `d ↦ 𝟙 ⊗ e_d`; `letterJ0_eq`: `j₀ = (1 ⊗ ȷ) (𝟙 ⊗ ·)`.
* `adjRight_unitCol_apply`: `r_D(e_j)(𝟙 ⊗ e_d) = ∑ P((d, j), ·)^*`.
* `adjLeft_unitCol`: `ℓ_D(e_i)(𝟙 ⊗ ·) = ∑_j r_D(e_j)(𝟙 ⊗ ·) c_{ij}`.
* `twistLeft`, `twistLeft_eq`: the twisted left action `C_i` on `D ⊗ M`.
* `letterB0_twist`, `letterB0_gram`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} (sort : Fin N → Bool)

/-- The concatenation onto a string `U = S S'` balances the two actions. -/
theorem strConcatTo_balance (S S' U : List Bool) (h : S ++ S' = U) (η : F.Tup sort → ℂ) :
    strConcatTo K sort S S' U h * ((1 : Matrix (F.Tup sort × strType q S) (F.Tup sort × strType q S) ℂ) ⊗ₖ
      adjLeft (Y := strType q S') F sort η) =
    strConcatTo K sort S S' U h * (adjRight F sort (K.strCarrier S) η ⊗ₖ
      (1 : Matrix (F.Tup sort × strType q S') (F.Tup sort × strType q S') ℂ)) := by
  subst h
  exact strConcat_balance S S' η

/-- **The concatenation after a map beside the identity, in entries**. -/
theorem strConcat_kron_one_apply (S S' : List Bool) {X : Type} [Fintype X] (A : Matrix (F.Tup sort × strType q S) X ℂ)
    (g : F.Tup sort) (y : strType q (S ++ S')) (x : X) (n : F.Tup sort) (t : strType q S') :
    (strConcat K sort S S' * (A ⊗ₖ (1 : Matrix (F.Tup sort × strType q S') (F.Tup sort × strType q S') ℂ)))
        (g, y) (x, (n, t)) =
      (adjRight F sort (K.strCarrier S) (Pi.single n 1) * A) (g, (strAppendEquiv S S' y).1) x *
        (if (strAppendEquiv S S' y).2 = t then 1 else 0) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun p₁ _ => Finset.sum_eq_single (n, t) (fun p₂ _ hp => by
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hp]) (by simp)).trans ?_
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  obtain ⟨n₁, s₁⟩ := p₁
  rw [strConcat_apply']
  ring

end Generic

section Wire

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) {Dw : Type} [Fintype Dw] [DecidableEq Dw]
  (Pc : F.Carrier Dw)

local notation "G" => F.Tup sort

/-- **The unit of the list algebra beside a vector of the wire**: `d ↦ 𝟙 ⊗ e_d`. -/
def unitCol : Matrix (G × Dw) Dw ℂ := Matrix.of fun p d => if p.2 = d then 1 else 0

/-- The blocks `c_{ij}(d', d) = P((d', j), (i, d))` of the passage of the lists through the wire. -/
def passBlock (i j : G) : Matrix Dw Dw ℂ := Matrix.of fun d' d => F.framePassage Pc sort (d', j) (i, d)

/-- **The right action on the unit beside a vector**: `r(e_j)(𝟙 ⊗ e_d) = ∑ \overline{P((d, j), ·)}`. -/
theorem adjRight_unitCol_apply (j : G) (g : G) (y d : Dw) :
    (adjRight F sort Pc (Pi.single j 1) * unitCol (F := F) (Dw := Dw) sort) (g, y) d = star (F.framePassage Pc sort (d, j) (g, y)) := by
  simp only [adjRight, rightActM, unitCol, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, F.frame_unit_mul sort, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-- **The left action on the unit is the right action twisted by the passage**:
`ℓ(e_i)(𝟙 ⊗ ·) = ∑_j r(e_j)(𝟙 ⊗ ·) c_{ij}`. -/
theorem adjLeft_unitCol (i : G) :
    adjLeft (Y := Dw) F sort (Pi.single i 1) * unitCol (F := F) (Dw := Dw) sort =
      ∑ j : G, adjRight F sort Pc (Pi.single j 1) * unitCol (F := F) (Dw := Dw) sort * passBlock (F := F) sort Pc i j := by
  have hu := (CodeFamily.cablePass_unitary (fun k => Pc.pass (sort k)) fun k => Pc.magic _).2
  ext ⟨g, y⟩ d
  have hl : (adjLeft (Y := Dw) F sort (Pi.single i 1) * unitCol (F := F) (Dw := Dw) sort) (g, y) d =
      if g = i ∧ y = d then 1 else 0 := by
    simp only [adjLeft, unitCol, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have := listLeft_rowSum sort (Pi.single i (1 : ℂ)) g
    by_cases h : y = d
    · simp only [h, if_true, this, Pi.single_apply, and_true]
    · simp [h]
  rw [hl, Matrix.sum_apply]
  have e := congrFun (congrFun hu (g, y)) (i, d)
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
  simp only [Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] at e
  rw [← e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun d' _ => ?_
  rw [adjRight_unitCol_apply, passBlock, Matrix.of_apply]

end Wire

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) (d : FineCodeData M.X charts.right charts.left)
  {N : ℕ} (sort : Fin N → Bool)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Fs" => shoreFamily M
local notation "Ks" => shoreKindCharts M

/-- `j₀ = (1 ⊗ ȷ)(𝟙 ⊗ ·)`. -/
theorem letterJ0_eq (l : FineLetter) :
    letterJ0 M d sort l = ((1 : Matrix G G ℂ) ⊗ₖ classLeg M d l.1) * unitCol (F := Fs) sort := by
  ext ⟨g, w⟩ φ
  simp only [letterJ0, classLeg, jmathVec, unitCol, CodeFamily.frameUnit, Matrix.mul_apply, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, one_mul, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **The twisted left action** `C_i = (1_D ⊗ ℓ_M)(R^† ⊗ 1_M)` at the list point `e_i`, for a passage
`R : D ⊗ 𝒩 → 𝒩 ⊗ D` of the letter through the lists. -/
def twistLeft {Xo : Type} [Fintype Xo] [DecidableEq Xo] (R : Matrix (G × Xo) (Xo × G) ℂ) (i : G) :
    Matrix (Xo × (G × strType q [true])) (Xo × (G × strType q [true])) ℂ :=
  Matrix.of fun p p' => ∑ j : G, star (R (i, p'.1) (p.1, j)) *
    adjLeft (Y := strType q [true]) (shoreFamily M) sort (Pi.single j 1) p.2 p'.2

/-- For `R = P^†`, the twisted action is `∑_j c_{ij} ⊗ ℓ_M(e_j)`. -/
theorem twistLeft_eq {Xo : Type} [Fintype Xo] [DecidableEq Xo] (Pc : (shoreFamily M).Carrier Xo) (i : G) :
    twistLeft M sort ((shoreFamily M).framePassage Pc sort)ᴴ i =
      ∑ j : G, passBlock sort Pc i j ⊗ₖ adjLeft (Y := strType q [true]) (shoreFamily M) sort (Pi.single j 1) := by
  ext p p'
  simp [twistLeft, passBlock, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]

/-- **The uncut readout carries the left action to the twisted action**:
`ℓ(e_i) B₀ = B₀ C_i`, the lists passing the letter by the passage `P` of the carrier of the fine wire. -/
theorem letterB0_twist (l : FineLetter) (i : G) :
    adjLeft (Y := strType q [true, false, true]) Fs sort (Pi.single i 1) * letterB0 M d sort l =
      letterB0 M d sort l *
        twistLeft M sort ((shoreFamily M).framePassage (fineCarrier M d l.1) sort)ᴴ i := by
  set f := classLeg M d l.1 with hf
  set U := unitCol (F := Fs) (Dw := fineWire d l.1) sort with hU
  set ε := strConcatTo Ks sort [true, false] [true] [true, false, true] rfl with hε
  have hom := jmathLeg_hom M d l.1
  have hj : ∀ j : G, ((1 : Matrix G G ℂ) ⊗ₖ f) * adjRight Fs sort (fineCarrier M d l.1) (Pi.single j 1) =
      adjRight Fs sort ((Ks).strCarrier [true, false]) (Pi.single j 1) * ((1 : Matrix G G ℂ) ⊗ₖ f) :=
    fun j => adjRight_carrierHom sort _ _ f hom _
  have hlf : adjLeft (Y := strType q [true, false]) Fs sort (Pi.single i 1) * ((1 : Matrix G G ℂ) ⊗ₖ f) =
      ((1 : Matrix G G ℂ) ⊗ₖ f) * adjLeft (Y := fineWire d l.1) Fs sort (Pi.single i 1) := by
    rw [adjLeft, adjLeft, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one]
  -- `ℓ(e_i) j₀ = ∑_j r(e_j) j₀ c_{ij}`
  have hj0 : adjLeft (Y := strType q [true, false]) Fs sort (Pi.single i 1) * letterJ0 M d sort l =
      ∑ j : G, adjRight Fs sort ((Ks).strCarrier [true, false]) (Pi.single j 1) * letterJ0 M d sort l *
        passBlock sort (fineCarrier M d l.1) i j := by
    rw [letterJ0_eq, ← Matrix.mul_assoc, hlf, Matrix.mul_assoc, adjLeft_unitCol sort (fineCarrier M d l.1) i,
      Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hj, Matrix.mul_assoc _ ((1 : Matrix G G ℂ) ⊗ₖ f)]
  rw [twistLeft_eq, letterB0, ← hε, ← Matrix.mul_assoc, ← strConcatTo_adjLeft, Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, hj0, sum_kronecker_right, Matrix.mul_sum, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (adjRight Fs sort ((Ks).strCarrier [true, false]) (Pi.single j 1) * letterJ0 M d sort l *
        passBlock sort (fineCarrier M d l.1) i j) ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) =
      (adjRight Fs sort ((Ks).strCarrier [true, false]) (Pi.single j 1) ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
      ((letterJ0 M d sort l * passBlock sort (fineCarrier M d l.1) i j) ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc],
    ← Matrix.mul_assoc, ← strConcatTo_balance, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- **`ȷ` on the leg in terms of the passage**: `B₀ = (X ⊗ 1)` read through the coordinates, with
`X = (1 ⊗ ȷ) P^†`. -/
theorem letterB0_apply (l : FineLetter) (g : G) (a b c : Fin q) (φ : fineWire d l.1) (n : G) (c' : Fin q) :
    letterB0 M d sort l (g, (a, (b, (c, ())))) (φ, (n, (c', ()))) =
      (if c = c' then 1 else 0) * (((1 : Matrix G G ℂ) ⊗ₖ classLeg M d l.1) *
        ((shoreFamily M).framePassage (fineCarrier M d l.1) sort)ᴴ) (g, (a, (b, ()))) (φ, n) := by
  have hom := jmathLeg_hom M d l.1
  have hj := adjRight_carrierHom sort _ _ (classLeg M d l.1) hom (Pi.single n (1 : ℂ))
  have e1 : letterB0 M d sort l (g, (a, (b, (c, ())))) (φ, (n, (c', ()))) =
      (if c = c' then 1 else 0) *
        (adjRight Fs sort ((Ks).strCarrier [true, false]) (Pi.single n 1) * letterJ0 M d sort l) (g, (a, (b, ()))) φ := by
    have := strConcat_kron_one_apply Ks sort [true, false] [true] (letterJ0 M d sort l) g (a, (b, (c, ()))) φ n
      (c', ())
    refine this.trans ?_
    rw [mul_comm]
    congr 1
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (congrArg Prod.fst h1) h2
    · exact absurd (by subst h2; rfl) h1
    · rfl
  rw [e1, letterJ0_eq, ← Matrix.mul_assoc, ← hj, Matrix.mul_assoc]
  congr 1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨g', y'⟩ := p
  rw [adjRight_unitCol_apply, Matrix.conjTranspose_apply]

variable (pair) in
/-- **The common size of the fine classes of a side**: `|V| / |S|` rows in each fine class of rows, `|V| / |T|`
columns in each fine class of columns. -/
def fineSize : Bool → ℕ
  | false => Fintype.card (Fin q) / pair.rightSupport.card
  | true => Fintype.card (Fin q) / pair.leftSupport.card

/-- The diagonal projection of a fine class has the trace `fineSize`. -/
theorem trace_classInd_right (φ : pair.rightSupport) :
    (Matrix.diagonal fun x : Fin q => if (charts.right.row x).2 = φ then (1 : ℂ) else 0).trace = fineSize pair false := by
  rw [Matrix.trace_diagonal]
  rw [← Equiv.sum_comp charts.right.row.symm, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, fineSize]

theorem trace_classInd_left (ψ : pair.leftSupport) :
    (Matrix.diagonal fun x : Fin q => if (charts.left.row x).2 = ψ then (1 : ℂ) else 0).trace = fineSize pair true := by
  rw [Matrix.trace_diagonal]
  rw [← Equiv.sum_comp charts.left.row.symm, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, fineSize]

/-- The Gram of the vectors of `V Vᵛ` is the trace pairing of matrices. -/
theorem sum_strTwo_star_mul (A B : Matrix (Fin q) (Fin q) ℂ) :
    ∑ w : strType q [true, false], star (A w.1 w.2.1) * B w.1 w.2.1 = (Aᴴ * B).trace := by
  rw [sum_strTwo, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

theorem diagInd_mul {X : Type} [DecidableEq X] (rw : Fin q → X) (φ ψ : X) :
    (Matrix.diagonal fun x => if rw x = φ then (1 : ℂ) else 0)ᴴ * Matrix.diagonal (fun x => if rw x = ψ then (1 : ℂ) else 0) =
      if φ = ψ then Matrix.diagonal (fun x => if rw x = φ then (1 : ℂ) else 0) else 0 := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  split_ifs with e
  · subst e; congr 1; funext x; by_cases a : rw x = φ <;> simp [a]
  · rw [← Matrix.diagonal_zero]; congr 1; funext x
    by_cases a : rw x = φ <;> by_cases b : rw x = ψ <;> simp_all

theorem classDiag_herm_mul (had : (core D.presentation).IsHadamard) (positive : 0 < q) (b : Bool)
    (φ ψ : fineWire d b) :
    (classDiag M d b φ)ᴴ * classDiag M d b ψ = if φ = ψ then classDiag M d b φ else 0 := by
  cases b with
  | false => exact diagInd_mul (fun x => (charts.right.row x).2) φ ψ
  | true =>
    have hu := normEdge_mul_conjTranspose (D := D) had positive
    have hu' : (normEdge (D := D))ᴴ * normEdge (D := D) = 1 := mul_eq_one_comm.mp hu
    have h := diagInd_mul (fun x => (charts.left.row x).2) φ ψ
    simp only [classDiag]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (normEdge (D := D)) * ((Matrix.diagonal fun x => if (charts.left.row x).2 = φ then (1 : ℂ) else 0)ᴴ *
          (normEdge (D := D))ᴴ) * (normEdge (D := D) *
          Matrix.diagonal (fun x => if (charts.left.row x).2 = ψ then (1 : ℂ) else 0) * (normEdge (D := D))ᴴ)
        = normEdge (D := D) * ((Matrix.diagonal fun x => if (charts.left.row x).2 = φ then (1 : ℂ) else 0)ᴴ *
          Matrix.diagonal (fun x => if (charts.left.row x).2 = ψ then (1 : ℂ) else 0)) * (normEdge (D := D))ᴴ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (normEdge (D := D))ᴴ (normEdge (D := D)), hu', Matrix.one_mul]
      _ = _ := by
          rw [h]
          split_ifs <;> simp

/-- **`ȷ` on the leg has orthogonal columns of the common squared norm `fineSize`**. -/
theorem classLeg_gram (had : (core D.presentation).IsHadamard) (positive : 0 < q) (b : Bool) :
    (classLeg M d b)ᴴ * classLeg M d b = ((fineSize pair b : ℕ) : ℂ) • 1 := by
  have hu := normEdge_mul_conjTranspose (D := D) had positive
  have hu' : (normEdge (D := D))ᴴ * normEdge (D := D) = 1 := mul_eq_one_comm.mp hu
  ext φ ψ
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, classLeg, Matrix.of_apply]
  rw [sum_strTwo_star_mul, classDiag_herm_mul M d had positive b φ ψ]
  split_ifs with e
  · subst e
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    cases b with
    | false => exact trace_classInd_right (charts := charts) φ
    | true =>
      simp only [classDiag]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hu', Matrix.one_mul]
      exact trace_classInd_left (charts := charts) φ
  · rw [Matrix.trace_zero, Matrix.smul_apply, Matrix.one_apply_ne e, smul_zero]

/-- **The Gram of the uncut readout of a letter**: `B₀^† B₀ = k`, `k` the common size of the fine classes. -/
theorem letterB0_gram (had : (core D.presentation).IsHadamard) (positive : 0 < q) (l : FineLetter) :
    (letterB0 M d sort l)ᴴ * letterB0 M d sort l = ((fineSize pair l.1 : ℕ) : ℂ) • 1 := by
  set Pp := (shoreFamily M).framePassage (fineCarrier M d l.1) sort with hPp
  set X := ((1 : Matrix G G ℂ) ⊗ₖ classLeg M d l.1) * Ppᴴ with hX
  have hPu : Pp * Ppᴴ = 1 :=
    (CodeFamily.cablePass_unitary (fun k => (fineCarrier M d l.1).pass (sort k))
      fun k => (fineCarrier M d l.1).magic _).1
  have hXX : Xᴴ * X = ((fineSize pair l.1 : ℕ) : ℂ) • 1 := by
    rw [hX, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix G G ℂ) ⊗ₖ (classLeg M d l.1)ᴴ),
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, classLeg_gram M d had positive, Matrix.kronecker_smul,
      Matrix.one_kronecker_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hPu]
  ext ⟨φ, n, c, u⟩ ⟨φ', n', c', u'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hsum : ∀ g : G, ∑ y : strType q [true, false, true],
      star (letterB0 M d sort l (g, y) (φ, (n, (c, u)))) * letterB0 M d sort l (g, y) (φ', (n', (c', u'))) =
      (if c = c' then 1 else 0) * ∑ w : strType q [true, false], star (X (g, w) (φ, n)) * X (g, w) (φ', n') := by
    intro g
    obtain ⟨⟩ := u
    obtain ⟨⟩ := u'
    have e1 : ∀ a b e : Fin q, star (letterB0 M d sort l (g, (a, (b, (e, ())))) (φ, (n, (c, ())))) *
        letterB0 M d sort l (g, (a, (b, (e, ())))) (φ', (n', (c', ()))) =
        ((if e = c then 1 else 0) * (if e = c' then 1 else 0)) *
          (star (X (g, (a, (b, ()))) (φ, n)) * X (g, (a, (b, ()))) (φ', n')) := by
      intro a b e
      rw [letterB0_apply, letterB0_apply, hX, hPp]
      split_ifs <;> simp
    rw [sum_strCons]
    simp only [sum_strTwo, e1]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Matrix.conjTranspose_apply, hsum]
  rw [← Finset.mul_sum]
  have k := congrFun (congrFun hXX (φ, n)) (φ', n')
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at k
  simp only [Matrix.conjTranspose_apply] at k
  rw [k]
  obtain ⟨⟩ := u
  obtain ⟨⟩ := u'
  have key : ∀ (m m' : G) (e e' : Fin q),
      ((m, (e, ())) : G × strType q [true]) = (m', (e', ())) ↔ m = m' ∧ e = e' := by
    intro m m' e e'
    constructor
    · intro h
      exact ⟨congrArg Prod.fst h, congrArg (fun p : G × strType q [true] => p.2.1) h⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  by_cases h3 : c = c'
  · subst h3
    by_cases h1 : φ = φ' <;> by_cases h2 : n = n' <;> simp [Matrix.one_apply, key, h1, h2]
    all_goals (intro h; exact absurd (congrArg Prod.fst h) h2)
  · have hne : ¬ (((φ, (n, (c, ()))) : fineWire d l.1 × (G × strType q [true])) = (φ', (n', (c', ())))) :=
      fun h' => h3 (congrArg (fun p : fineWire d l.1 × (G × strType q [true]) => p.2.2.1) h')
    simp [h3, hne, Matrix.one_apply]
    intro _ h
    exact absurd (congrArg (fun p => p.2.1) h) h3

end Shores

end SymPlGH.Paper.Section15Steps
