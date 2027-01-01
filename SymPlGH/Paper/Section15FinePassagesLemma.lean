module

public import SymPlGH.Paper.Section15FinePassagesBases
public import SymPlGH.Paper.Section15FinePassagesBarredWire
public import SymPlGH.Algebra.Super.Frames

@[expose] public section
/-!
# Lemma 15.26: the passages of the fine classes, as printed

At a support pair with its two charts (the class numbering `C` of the rows on `S`, with the fine classes `φ ∈ S`
of rows, and `D` of the columns on `T`, with the fine classes `ψ ∈ T` of columns) and a fine palette of the pair:

* `lemma_15_26_i`: **Lemma 15.26 (i)**: the label wires `F_L`, `F_R` of the fine classes have realisable unitary
  passages through themselves and through each other, which are passages (natural for the product of each of
  the two wires, with the unit laws) and satisfy the Yang–Baxter relation (13.yb) for every triple; the passage
  of `F_R` through `F_L` is the inverse of that of `F_L` through `F_R`.
* `lemma_15_26_ii_printed`: **Lemma 15.26 (ii)**: the maps `e_ψ ⊗ e_φ ↦ √f Q_ψ P_φ` and
  `e_φ ⊗ e_ψ ↦ √f P_φ Q_ψ` are unitaries from `F_R ⊗ F_L` and from `F_L ⊗ F_R` onto the algebra
  `𝖢 = ⊕_{ℐ,𝒥} P_ℐ Q_𝒥 End(V) P_ℐ Q_𝒥`; `𝖢` is a sum of `n_L n_R` matrix algebras of order `f`
  (`n = n_L f n_R`, each corner `P_ℐ Q_𝒥 End(V) P_ℐ Q_𝒥` is carried onto the matrices of order `f` by an
  isometry `U` with `U U^* = P_ℐ Q_𝒥`); and the passage of `F_L` through `F_R` is the compression by
  `J_L` and `J_R` of the four-cycle (13.fourcycle) of `H`, the matrix with the entries
  `(1/n) H(x,y) conj H(x,y') conj H(x',y) H(x',y')` (`fourCycle`).
* `lemma_15_26`: **Lemma 15.26**, (i), (ii) and (iii) for one fine code datum.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  MarkedRectangularOperator
open FieldReaderCycle (leftColourEmbedding controlEmbedding)
open scoped Classical Matrix Kronecker

/-! ### The four-cycle and the charts of the fine classes -/

section FourCycle

variable {q : ℕ}

/-- **The four-cycle of `H`, divided by `n`** (13.fourcycle, the exponent `1`): the passage of the colour wire
of each side through that of the other, `P((y', x'), (x, y)) = (1/n) H(x,y) conj H(x,y') conj H(x',y) H(x',y')`. -/
def fourCycle (H : Matrix (Fin q) (Fin q) ℂ) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  Matrix.of fun o i => (q : ℂ)⁻¹ * (H i.1 i.2 * star (H i.1 o.1) * star (H o.2 i.2) * H o.2 o.1)

/-- **The isometry `J : e_φ ↦ (n / |U|)^{-1/2} 𝟙_φ`** from the label wire of the fine classes of a class
numbering into the leg: the normalised indicator vectors of the fine classes. -/
def fineClassChart {K : Matrix (Fin q) (Fin q) ℂ} {U : Finset (Fin q)} (A : MaskedHadamardClassNumbering K U) :
    Matrix (Fin q) U ℂ :=
  (hadamardClassIncidence : Matrix (Fin (Fintype.card (Fin q) / U.card) × U) U ℂ).submatrix A.row id

theorem fineClassChart_apply {K : Matrix (Fin q) (Fin q) ℂ} {U : Finset (Fin q)}
    (A : MaskedHadamardClassNumbering K U) (x : Fin q) (φ : U) :
    fineClassChart A x φ =
      if (A.row x).2 = φ then (((Real.sqrt ((q / U.card : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by
  simp only [fineClassChart, Matrix.submatrix_apply, id, hadamardClassIncidence, Matrix.of_apply,
    hadamardClassScale, Fintype.card_fin]

theorem fineClassChart_isometry {K : Matrix (Fin q) (Fin q) ℂ} {U : Finset (Fin q)}
    (A : MaskedHadamardClassNumbering K U) : (fineClassChart A)ᴴ * fineClassChart A = 1 := by
  have : Nonempty (Fin (Fintype.card (Fin q) / U.card)) := ⟨A.referenceClass⟩
  change ((hadamardClassIncidence : Matrix (Fin (Fintype.card (Fin q) / U.card) × U) U ℂ).submatrix
    A.row (Equiv.refl _))ᴴ * (hadamardClassIncidence.submatrix A.row (Equiv.refl _)) = 1
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    hadamardClassIncidence_isometry, Matrix.submatrix_one_equiv]

theorem fineClassChart_star {K : Matrix (Fin q) (Fin q) ℂ} {U : Finset (Fin q)}
    (A : MaskedHadamardClassNumbering K U) (x : Fin q) (φ : U) :
    star (fineClassChart A x φ) = fineClassChart A x φ := by
  simp only [fineClassChart, Matrix.submatrix_apply, id, hadamardClassIncidence, Matrix.of_apply]
  split_ifs
  · exact hadamardClassScale_adjoint
  · exact star_zero _

variable {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}

/-- **The passage `τ` is the compression of the four-cycle by the charts of the fine classes**:
`τ = (J_R ⊗ J_L)^* P (J_L ⊗ J_R)`. -/
theorem fineTwist_eq_compression (C : MaskedHadamardClassNumbering H S) (D : MaskedHadamardClassNumbering Hᵀ T) :
    fineTwist C D = (fineClassChart D ⊗ₖ fineClassChart C)ᴴ * fourCycle H * (fineClassChart C ⊗ₖ fineClassChart D) := by
  have hJ : ∀ {K : Matrix (Fin q) (Fin q) ℂ} {U : Finset (Fin q)} (A : MaskedHadamardClassNumbering K U),
      (fineClassChart A).map (starRingEnd ℂ) = fineClassChart A := fun A => by
    ext x φ; exact fineClassChart_star A x φ
  have hK : ∀ {a b c d : Type} (A : Matrix a b ℂ) (B : Matrix c d ℂ),
      (A ⊗ₖ B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) ⊗ₖ B.map (starRingEnd ℂ) := fun A B => by
    ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.kroneckerMap_apply]
  have hH : ∀ {a b : Type} (A : Matrix a b ℂ), (Aᴴ).map (starRingEnd ℂ) = (A.map (starRingEnd ℂ))ᴴ :=
    fun A => by ext; simp
  have hE : ((checkerboardSourceCrossing H)ᵀ).map (starRingEnd ℂ) = fourCycle H := by
    ext o i
    simp only [Matrix.map_apply, Matrix.transpose_apply, checkerboardSourceCrossing, Matrix.of_apply,
      checkerboardEncoderPhase_apply, fourCycle, Fintype.card_fin, starRingEnd_apply, star_mul', star_star,
      star_inv₀, star_natCast]
    ring
  show ((fineClassChart D ⊗ₖ fineClassChart C)ᴴ *
    ((checkerboardSourceCrossing H)ᵀ * (fineClassChart C ⊗ₖ fineClassChart D))).map (starRingEnd ℂ) = _
  rw [Matrix.map_mul, Matrix.map_mul, hH, hK, hK, hJ, hJ, hE, Matrix.mul_assoc]

end FourCycle

/-! ### The corners of `𝖢` are matrix algebras of order `f` -/

section Corners

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **A corner of a projection of trace `f` is a matrix algebra of order `f`**: an isometry `U` from `ℂ^f` with
`U U^* = P` carries the matrices of order `f` onto `P End P` as a `*`-algebra map, injectively. -/
theorem corner_matrixAlgebra (P : Matrix n n ℂ) (hPP : P * P = P) (hPh : Pᴴ = P) (f : ℕ)
    (htr : P.trace = f) :
    ∃ U : Matrix n (Fin f) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = P ∧
      (∀ Y, P * Y * P = Y ↔ ∃ M : Matrix (Fin f) (Fin f) ℂ, U * M * Uᴴ = Y) ∧
      (∀ M N : Matrix (Fin f) (Fin f) ℂ, U * (M * N) * Uᴴ = (U * M * Uᴴ) * (U * N * Uᴴ)) ∧
      (∀ M : Matrix (Fin f) (Fin f) ℂ, (U * M * Uᴴ)ᴴ = U * Mᴴ * Uᴴ) ∧
      U * (1 : Matrix (Fin f) (Fin f) ℂ) * Uᴴ = P ∧
      Function.Injective fun M : Matrix (Fin f) (Fin f) ℂ => U * M * Uᴴ := by
  obtain ⟨m, V, iso, range, -⟩ := Algebra.Super.exists_isometryK Algebra.Super.GoodField.top hPP hPh
    (fun _ _ => Subfield.mem_top _)
  have hm : m = f := by
    have h1 : P.trace = m := by
      rw [← range, Matrix.trace_mul_comm, iso, Matrix.trace_one, Fintype.card_fin]
    exact_mod_cast h1.symm.trans htr
  subst hm
  refine ⟨V, iso, range, fun Y => ⟨fun hY => ⟨Vᴴ * Y * V, ?_⟩, ?_⟩, fun M N => ?_, fun M => ?_, ?_, ?_⟩
  · calc V * (Vᴴ * Y * V) * Vᴴ = (V * Vᴴ) * Y * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = Y := by rw [range, hY]
  · rintro ⟨M, rfl⟩
    rw [← range]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, iso, Matrix.one_mul, ← Matrix.mul_assoc Vᴴ V, iso, Matrix.one_mul]
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, iso, Matrix.one_mul]
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  · rw [Matrix.mul_one, range]
  · have back : ∀ M : Matrix (Fin m) (Fin m) ℂ, Vᴴ * (V * M * Vᴴ) * V = M := fun M => by
      rw [show Vᴴ * (V * M * Vᴴ) * V = (Vᴴ * V) * M * (Vᴴ * V) by simp only [Matrix.mul_assoc], iso,
        Matrix.one_mul, Matrix.mul_one]
    intro M N h
    rw [← back M, ← back N]
    exact congrArg (fun Y => Vᴴ * Y * V) h

end Corners

/-! ### Lemma 15.26 -/

section Pair

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (pair : OddSupportPair R)
  (X : DoubleHadamardCharts P pair.rightSupport pair.leftSupport)

/-- `χ_L(e_φ ⊗ e_ψ) = √f P_φ Q_ψ`. -/
theorem doubledChartL_single {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
    (C : MaskedHadamardClassNumbering H S) (D : MaskedHadamardClassNumbering Hᵀ T) (φ : S) (ψ : T) :
    doubledChartL C D (Matrix.of fun u (_ : Unit) => if u = (φ, ψ) then 1 else 0) =
      ((Real.sqrt (fnum S T) : ℝ) : ℂ) • (fineRowCorner C φ * fineColumnCorner D ψ) := by
  rw [doubledChartL]
  congr 1
  rw [Finset.sum_eq_single (φ, ψ)]
  · simp
  · intro u _ hu
    simp [hu]
  · simp

include X in
/-- The number `f` is a natural number: with the coarse classes, `n = n_L f n_R`. -/
theorem exists_fnum_nat (had : (core P).IsHadamard) :
    ∃ f : ℕ, (f : ℝ) = fnum pair.rightSupport pair.leftSupport ∧
      ((q / pair.leftSupport.card : ℕ) : ℝ) * f * ((q / pair.rightSupport.card : ℕ) : ℝ) = q := by
  obtain ⟨-, -, -, -, -, h6⟩ := pair.classRefinement had X
  set f := Fintype.card {l : pair.rightSupport // X.right.outerOfFine X.left l = X.left.referenceClass}
  have hT := h6 X.left.referenceClass
  simp only [Fintype.card_fin] at hT
  have hS := card_eq_width_mul X.right
  have hT' := card_eq_width_mul X.left
  have hq : (0 : ℝ) < q := by exact_mod_cast X.right.anchor.val.pos
  have hTr : ((q / pair.rightSupport.card : ℕ) : ℝ) * f = pair.leftSupport.card := by exact_mod_cast hT
  refine ⟨f, ?_, ?_⟩
  · rw [fnum, eq_div_iff hq.ne']
    calc (f : ℝ) * q = f * (((q / pair.rightSupport.card : ℕ) : ℝ) * pair.rightSupport.card) := by rw [← hS]
      _ = pair.rightSupport.card * (((q / pair.rightSupport.card : ℕ) : ℝ) * f) := by ring
      _ = _ := by rw [hTr]
  · calc ((q / pair.leftSupport.card : ℕ) : ℝ) * f * ((q / pair.rightSupport.card : ℕ) : ℝ)
        = ((q / pair.leftSupport.card : ℕ) : ℝ) * (((q / pair.rightSupport.card : ℕ) : ℝ) * f) := by ring
      _ = q := by rw [hTr, ← hT']

/-- **Lemma 15.26 (i)** (Step 1: the passages of the fine classes): for every fine code datum, the label wires
`F_L` (`false`) and `F_R` (`true`) of the fine classes have realisable unitary passages through themselves and
through each other, which are passages (natural for the product of each of the two wires, with the unit laws)
and satisfy the Yang–Baxter relation (13.yb) for every triple; and the passage of `F_R` through `F_L` is the
inverse of that of `F_L` through `F_R`. Fine code data exist at every fine palette
(`SupportFinePalette.nonempty_fineCodeData`). -/
theorem lemma_15_26_i {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {Xf : SupportFinePalette H S T}
    {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
    (d : Fine.FineCodeData Xf CR CL) :
    (∀ i j, (finePass d) i j ∈ Xf.palette.currentCodeMapBank
        (Fin.append (fun _ : Fin 1 => d.F.shore i) (fun _ : Fin 1 => d.F.shore j))
        (Fin.append (fun _ : Fin 1 => d.F.shore j) (fun _ : Fin 1 => d.F.shore i)) 0 0
        (orderedProductChart (d.F.chart i) (d.F.chart j))
        (orderedProductChart (d.F.chart j) (d.F.chart i)) ∧
      ((finePass d) i j)ᴴ * (finePass d) i j = 1 ∧ (finePass d) i j * ((finePass d) i j)ᴴ = 1 ∧
      MatrixPassNatural (successiveCablePassage ((finePass d) i j) ((finePass d) i j)) ((finePass d) i j)
        (coordinateCopy (C := (fineWire d) i))ᴴ ∧
      MatrixPassNatural (successiveCablePassage (secondProbeExchange ((finePass d) i j))
        (secondProbeExchange ((finePass d) i j))) (secondProbeExchange ((finePass d) i j))
        (coordinateCopy (C := (fineWire d) j))ᴴ ∧
      ProbeExchangeUnits ((finePass d) i j)) ∧
    (∀ i j k, ProbeHalfBraid ((finePass d) i j) ((finePass d) i k) ((finePass d) j k)) ∧
    (finePass d) true false * (finePass d) false true = 1 ∧
    (finePass d) false true * (finePass d) true false = 1 :=
  fine_passages d

/-- **Lemma 15.26 (ii)** (Step 1), as printed. At a support pair with its two charts:

* the maps `χ : e_ψ ⊗ e_φ ↦ √f Q_ψ P_φ` and `χ_L : e_φ ⊗ e_ψ ↦ √f P_φ Q_ψ` are unitaries from `F_R ⊗ F_L` and
  from `F_L ⊗ F_R` onto the algebra `𝖢 = ⊕_{ℐ,𝒥} P_ℐ Q_𝒥 End(V) P_ℐ Q_𝒥` (they keep the inner products and their
  range is `𝖢`);
* `𝖢` is a sum of `n_L n_R` matrix algebras of order `f`: the `n_L n_R` projections `P_ℐ Q_𝒥` are orthogonal
  with the sum `1`, `𝖢` is the set of matrices fixed by `Y ↦ Σ P_ℐ Q_𝒥 Y P_ℐ Q_𝒥`, `f` is a natural number with
  `n = n_L f n_R`, and every corner `P_ℐ Q_𝒥 End(V) P_ℐ Q_𝒥` is the image of the matrices of order `f` under an
  injective unital `*`-algebra map `M ↦ U M U^*`, `U` an isometry with `U U^* = P_ℐ Q_𝒥`;
* for every fine palette of the pair and every fine code datum, the passage of `F_L` through `F_R` is the
  compression `(J_R ⊗ J_L)^* P (J_L ⊗ J_R)` of the four-cycle `P` of `H` (13.fourcycle) by the isometries
  `J_L`, `J_R` of the fine classes. -/
theorem lemma_15_26_ii_printed (had : (core P).IsHadamard) :
    -- the two unitaries onto `𝖢`
    (∀ ψ φ, doubledChart X.right X.left (Matrix.of fun u (_ : Unit) => if u = (ψ, φ) then 1 else 0) =
      ((Real.sqrt (fnum pair.rightSupport pair.leftSupport) : ℝ) : ℂ) •
        (fineColumnCorner X.left ψ * fineRowCorner X.right φ)) ∧
    (∀ w v, ((doubledChart X.right X.left w)ᴴ * doubledChart X.right X.left v).trace = (wᴴ * v) () ()) ∧
    (∀ Y, Y ∈ doubledAlgebra X.right X.left ↔ ∃ w, doubledChart X.right X.left w = Y) ∧
    (∀ φ ψ, doubledChartL X.right X.left (Matrix.of fun u (_ : Unit) => if u = (φ, ψ) then 1 else 0) =
      ((Real.sqrt (fnum pair.rightSupport pair.leftSupport) : ℝ) : ℂ) •
        (fineRowCorner X.right φ * fineColumnCorner X.left ψ)) ∧
    (∀ w v, ((doubledChartL X.right X.left w)ᴴ * doubledChartL X.right X.left v).trace = (wᴴ * v) () ()) ∧
    (∀ Y, Y ∈ doubledAlgebra X.right X.left ↔ ∃ w, doubledChartL X.right X.left w = Y) ∧
    -- `𝖢` is a sum of `n_L n_R` matrix algebras of order `f`
    (∀ c, fineClassPair X.right X.left c = fineLeftOuter X.right X.left c.1 * fineRightOuter X.right X.left c.2) ∧
    (∀ c, (fineClassPair X.right X.left c)ᴴ = fineClassPair X.right X.left c) ∧
    (∀ c c', fineClassPair X.right X.left c * fineClassPair X.right X.left c' =
      if c = c' then fineClassPair X.right X.left c else 0) ∧
    ∑ c, fineClassPair X.right X.left c = 1 ∧
    (∀ Y, Y ∈ doubledAlgebra X.right X.left ↔
      ∑ c, fineClassPair X.right X.left c * Y * fineClassPair X.right X.left c = Y) ∧
    (∃ f : ℕ, (f : ℝ) = fnum pair.rightSupport pair.leftSupport ∧
      ((q / pair.leftSupport.card : ℕ) : ℝ) * f * ((q / pair.rightSupport.card : ℕ) : ℝ) = q ∧
      ∀ c, ∃ U : Matrix (Fin q) (Fin f) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = fineClassPair X.right X.left c ∧
        (∀ Y, fineClassPair X.right X.left c * Y * fineClassPair X.right X.left c = Y ↔
          ∃ M : Matrix (Fin f) (Fin f) ℂ, U * M * Uᴴ = Y) ∧
        (∀ M N : Matrix (Fin f) (Fin f) ℂ, U * (M * N) * Uᴴ = (U * M * Uᴴ) * (U * N * Uᴴ)) ∧
        (∀ M : Matrix (Fin f) (Fin f) ℂ, (U * M * Uᴴ)ᴴ = U * Mᴴ * Uᴴ) ∧
        U * (1 : Matrix (Fin f) (Fin f) ℂ) * Uᴴ = fineClassPair X.right X.left c ∧
        Function.Injective fun M : Matrix (Fin f) (Fin f) ℂ => U * M * Uᴴ) ∧
    -- the passage of `F_L` through `F_R` is the compression of the four-cycle
    (∀ (Xf : SupportFinePalette (core P) pair.rightSupport pair.leftSupport)
      (d : Fine.FineCodeData Xf X.right X.left),
      finePass d false true = (fineClassChart X.left ⊗ₖ fineClassChart X.right)ᴴ * fourCycle (core P) *
        (fineClassChart X.right ⊗ₖ fineClassChart X.left)) := by
  obtain ⟨-, -, hC, hD, -, -⟩ := pair.classRefinement had X
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := lemma_15_26_ii pair X had
  obtain ⟨-, -, c3, c4, c5, c6, c7, -⟩ := doubledWire_chart pair X had
  obtain ⟨f, hf, hn⟩ := exists_fnum_nat pair X had
  refine ⟨h3, h1, h2, doubledChartL_single X.right X.left, h4, h5, c3, c4, c5, c6, c7, ⟨f, hf, hn, fun c => ?_⟩,
    fun Xf d => (h6 Xf d).trans (fineTwist_eq_compression X.right X.left)⟩
  refine corner_matrixAlgebra _ (fineClassPair_idem X.right X.left hC hD X.rightForm had c)
    (fineClassPair_conjTranspose X.right X.left hC hD X.rightForm c) f ?_
  have htr := trace_fineClassPair X.right X.left hC hD had c
  have hq : (Fintype.card (Fin q) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨X.right.anchor.val⟩).ne'
  have hfC : (f : ℂ) = ((pair.rightSupport.card : ℂ) * pair.leftSupport.card) / (q : ℂ) := by
    have : ((f : ℝ) : ℂ) = ((fnum pair.rightSupport pair.leftSupport : ℝ) : ℂ) := by rw [hf]
    rw [Complex.ofReal_natCast] at this
    rw [this, fnum]
    push_cast
    ring
  simp only [Fintype.card_fin] at htr
  rw [hfC, eq_div_iff (by simpa [Fintype.card_fin] using hq), htr]
  ring

/-- **Lemma 15.26** (Step 1: the passages of the fine classes). At a support pair with its two charts and a fine
palette of the pair there is a fine code datum, fixing the passages of the label wires `F_L`, `F_R` of the fine
classes, for which (i), (ii) and (iii) hold together:

* (i) the passages are realisable and unitary, they are passages, they satisfy the Yang–Baxter relation for
  every triple, and the passage of `F_R` through `F_L` is the inverse of that of `F_L` through `F_R`;
* (ii) the two maps `e_ψ ⊗ e_φ ↦ √f Q_ψ P_φ`, `e_φ ⊗ e_ψ ↦ √f P_φ Q_ψ` are unitaries onto
  `𝖢 = ⊕ P_ℐ Q_𝒥 End(V) P_ℐ Q_𝒥`, a sum of `n_L n_R` matrix algebras of order `f`, and the passage of `F_L`
  through `F_R` is the compression by `J_L` and `J_R` of the four-cycle of `H`;
* (iii) with the part `Y` of the leg on `S`, the realisable passage `c` of `F_L` through `Y` for which the
  weight is transparent, the realisable isometric homomorphism `ȷ`, `ȷ(e_φ)` the projection onto
  `s ↦ |S|^{-1/2} conj Ψ(φ, s)`, and the passage `ĉ` through `End(Y)` that `c` and its mate induce, the passage
  of `F_L` through itself is `(ȷ^* ⊗ 1) ĉ (1 ⊗ ȷ)`; and the same for `F_R`, on the leg `l(L, 1)` with the
  positive current (`FineSupportWire` at the transposed palette, `ȷ(e_ψ)` the projection onto
  `t ↦ |T|^{-1/2} Ψ(ψ, t)`), and also in the dual (barred) form. -/
theorem lemma_15_26 (had : (core P).IsHadamard)
    (Xf : SupportFinePalette (core P) pair.rightSupport pair.leftSupport) :
    ∃ d : Fine.FineCodeData Xf X.right X.left,
      -- (i)
      ((∀ i j, (finePass d) i j ∈ Xf.palette.currentCodeMapBank
          (Fin.append (fun _ : Fin 1 => d.F.shore i) (fun _ : Fin 1 => d.F.shore j))
          (Fin.append (fun _ : Fin 1 => d.F.shore j) (fun _ : Fin 1 => d.F.shore i)) 0 0
          (orderedProductChart (d.F.chart i) (d.F.chart j))
          (orderedProductChart (d.F.chart j) (d.F.chart i)) ∧
        ((finePass d) i j)ᴴ * (finePass d) i j = 1 ∧ (finePass d) i j * ((finePass d) i j)ᴴ = 1 ∧
        MatrixPassNatural (successiveCablePassage ((finePass d) i j) ((finePass d) i j)) ((finePass d) i j)
          (coordinateCopy (C := (fineWire d) i))ᴴ ∧
        MatrixPassNatural (successiveCablePassage (secondProbeExchange ((finePass d) i j))
          (secondProbeExchange ((finePass d) i j))) (secondProbeExchange ((finePass d) i j))
          (coordinateCopy (C := (fineWire d) j))ᴴ ∧
        ProbeExchangeUnits ((finePass d) i j)) ∧
      (∀ i j k, ProbeHalfBraid ((finePass d) i j) ((finePass d) i k) ((finePass d) j k)) ∧
      (finePass d) true false * (finePass d) false true = 1 ∧
      (finePass d) false true * (finePass d) true false = 1) ∧
      -- (ii)
      ((∀ ψ φ, doubledChart X.right X.left (Matrix.of fun u (_ : Unit) => if u = (ψ, φ) then 1 else 0) =
        ((Real.sqrt (fnum pair.rightSupport pair.leftSupport) : ℝ) : ℂ) •
          (fineColumnCorner X.left ψ * fineRowCorner X.right φ)) ∧
      (∀ w v, ((doubledChart X.right X.left w)ᴴ * doubledChart X.right X.left v).trace = (wᴴ * v) () ()) ∧
      (∀ Y, Y ∈ doubledAlgebra X.right X.left ↔ ∃ w, doubledChart X.right X.left w = Y) ∧
      (∀ φ ψ, doubledChartL X.right X.left (Matrix.of fun u (_ : Unit) => if u = (φ, ψ) then 1 else 0) =
        ((Real.sqrt (fnum pair.rightSupport pair.leftSupport) : ℝ) : ℂ) •
          (fineRowCorner X.right φ * fineColumnCorner X.left ψ)) ∧
      (∀ w v, ((doubledChartL X.right X.left w)ᴴ * doubledChartL X.right X.left v).trace = (wᴴ * v) () ()) ∧
      (∀ Y, Y ∈ doubledAlgebra X.right X.left ↔ ∃ w, doubledChartL X.right X.left w = Y) ∧
      (∀ c, fineClassPair X.right X.left c = fineLeftOuter X.right X.left c.1 * fineRightOuter X.right X.left c.2) ∧
      (∀ c, (fineClassPair X.right X.left c)ᴴ = fineClassPair X.right X.left c) ∧
      (∀ c c', fineClassPair X.right X.left c * fineClassPair X.right X.left c' =
        if c = c' then fineClassPair X.right X.left c else 0) ∧
      ∑ c, fineClassPair X.right X.left c = 1 ∧
      (∀ Y, Y ∈ doubledAlgebra X.right X.left ↔
        ∑ c, fineClassPair X.right X.left c * Y * fineClassPair X.right X.left c = Y) ∧
      (∃ f : ℕ, (f : ℝ) = fnum pair.rightSupport pair.leftSupport ∧
        ((q / pair.leftSupport.card : ℕ) : ℝ) * f * ((q / pair.rightSupport.card : ℕ) : ℝ) = q ∧
        ∀ c, ∃ U : Matrix (Fin q) (Fin f) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = fineClassPair X.right X.left c ∧
          (∀ Y, fineClassPair X.right X.left c * Y * fineClassPair X.right X.left c = Y ↔
            ∃ M : Matrix (Fin f) (Fin f) ℂ, U * M * Uᴴ = Y) ∧
          (∀ M N : Matrix (Fin f) (Fin f) ℂ, U * (M * N) * Uᴴ = (U * M * Uᴴ) * (U * N * Uᴴ)) ∧
          (∀ M : Matrix (Fin f) (Fin f) ℂ, (U * M * Uᴴ)ᴴ = U * Mᴴ * Uᴴ) ∧
          U * (1 : Matrix (Fin f) (Fin f) ℂ) * Uᴴ = fineClassPair X.right X.left c ∧
          Function.Injective fun M : Matrix (Fin f) (Fin f) ℂ => U * M * Uᴴ) ∧
      finePass d false true = (fineClassChart X.left ⊗ₖ fineClassChart X.right)ᴴ * fourCycle (core P) *
        (fineClassChart X.right ⊗ₖ fineClassChart X.left)) ∧
      -- (iii)
      Xf.FineSupportWireBarred X.right X.rightForm ∧
      finePass d false false = (familyTranspose X.rightForm.referenceSourceEndInclusion ⊗ₖ
          (1 : Matrix pair.rightSupport pair.rightSupport ℂ))ᴴ *
        fineEndPass (X.rightForm.chargedFineCrossing (star fun s : pair.rightSupport =>
          Xf.presentation.field.complexEmbedding (Xf.fieldR (X.right.column.symm (X.right.referenceClass, s))))) *
        ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ
          familyTranspose X.rightForm.referenceSourceEndInclusion) ∧
      Xf.transpose.FineSupportWireBarred X.left X.leftForm ∧
      finePass d true true = (familyTranspose X.leftForm.referenceSourceEndInclusion ⊗ₖ
          (1 : Matrix pair.leftSupport pair.leftSupport ℂ))ᴴ *
        fineEndPass (X.leftForm.chargedFineCrossing (star fun t : pair.leftSupport =>
          Xf.presentation.field.complexEmbedding (Xf.fieldL (X.left.column.symm (X.left.referenceClass, t))))) *
        ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ
          familyTranspose X.leftForm.referenceSourceEndInclusion) ∧
      Xf.transpose.FineSupportWire X.left X.leftForm ∧
      finePass d true true = (X.leftForm.referenceSourceEndInclusion ⊗ₖ
          (1 : Matrix pair.leftSupport pair.leftSupport ℂ))ᴴ *
        fineEndPass (X.leftForm.chargedFineCrossing fun t : pair.leftSupport =>
          Xf.presentation.field.complexEmbedding (Xf.fieldL (X.left.column.symm (X.left.referenceClass, t)))) *
        ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ X.leftForm.referenceSourceEndInclusion) := by
  obtain ⟨d, selfL, selfR⟩ := Xf.exists_fineCodeData_selfPassages X.right X.rightForm X.left X.leftForm
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := lemma_15_26_ii_printed pair X had
  refine ⟨d, lemma_15_26_i d, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13 Xf d⟩,
    Xf.fineSupportWireBarred X.right X.rightForm, ?_, Xf.transpose.fineSupportWireBarred X.left X.leftForm, ?_,
    Xf.transpose.fineSupportWire X.left X.leftForm, ?_⟩
  · rw [selfL]
    exact (Xf.barredCable X.right X.rightForm).2.1
  · rw [selfR]
    exact (Xf.transpose.barredCable X.left X.leftForm).2.1
  · rw [selfR, fineEndPass_eq_reverseEnd, restrictProbePassage_eq_compression]

/-- A vector is fixed or killed by the blocks of a passage when a nonzero multiple of it is. -/
theorem mulVec_eq_ite_of_smul {ι n : Type} [Fintype n] [DecidableEq ι] (B : ι → ι → Matrix n n ℂ) (v : n → ℂ)
    {k : ℂ} (hk : k ≠ 0) (h : ∀ φ φ', B φ' φ *ᵥ (k • v) = if φ' = φ then k • v else 0) (φ φ' : ι) :
    B φ' φ *ᵥ v = if φ' = φ then v else 0 := by
  have h1 := h φ φ'
  rw [Matrix.mulVec_smul] at h1
  apply smul_right_injective _ hk
  simp only
  rw [h1]
  split_ifs <;> simp

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.26 at the fine palette of the source vector of the pair**: when the field has a conjugation and the
square roots of `0, …, q`, both moduli divide a period `N` of the interaction, the core is Hadamard and the palette
has finite raw type, the support pair has a fine palette `Xf` and a source vector `w` (with `supp w = S` and
`supp Hw = T`) at which Lemma 15.26 holds, with the weights of (iii) the vector `w` of the pair itself on the side of
the rows and the vector `C̃ w`, proportional to `H w`, on the side of the columns: `w` is transparent for the passage
of `F_L` through `Y` and `H w` for the passage of `F_R` through the support wire of the leg `l(L, 1)`. -/
theorem lemma_15_26_seed (N : ℕ) (positive : 0 < N) (leftDivides : R.leftOrder ∣ N)
    (rightDivides : R.rightOrder ∣ N) (torsion : ∀ x y, P.block x y ^ N = 1) (had : (core P).IsHadamard)
    (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays R word).Finite)
    (conj : P.field.K →+* P.field.K)
    (keep : ∀ a, P.field.complexEmbedding (conj a) = star (P.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : P.field.K, P.field.complexEmbedding root = balancedCopyScale n) :
    ∃ (Xf : SupportFinePalette (core P) pair.rightSupport pair.leftSupport) (w : Fin q → ℂ),
      w ≠ 0 ∧ (∀ a, w a ≠ 0 ↔ a ∈ pair.rightSupport) ∧ (∀ b, (core P *ᵥ w) b ≠ 0 ↔ b ∈ pair.leftSupport) ∧
      (∀ φ φ', passageBlock (X.rightForm.chargedFineCrossing (star fun s : pair.rightSupport =>
          Xf.presentation.field.complexEmbedding (Xf.fieldR (X.right.column.symm (X.right.referenceClass, s)))))
            φ' φ *ᵥ (fun s : pair.rightSupport => w (X.right.column.symm (X.right.referenceClass, s))) =
        if φ' = φ then (fun s : pair.rightSupport => w (X.right.column.symm (X.right.referenceClass, s))) else 0) ∧
      (∀ ψ ψ', passageBlock (X.leftForm.chargedFineCrossing fun t : pair.leftSupport =>
          Xf.presentation.field.complexEmbedding (Xf.fieldL (X.left.column.symm (X.left.referenceClass, t))))
            ψ' ψ *ᵥ (fun t : pair.leftSupport => (core P *ᵥ w) (X.left.column.symm (X.left.referenceClass, t))) =
        if ψ' = ψ then (fun t : pair.leftSupport => (core P *ᵥ w) (X.left.column.symm (X.left.referenceClass, t)))
          else 0) ∧
      type_of% (lemma_15_26 pair X had Xf) := by
  obtain ⟨Xf, ⟨w, hw0, hS, hT, ⟨κ, hκ, hR⟩, ⟨κL, hκL, hL⟩⟩, -⟩ :=
    pair.exists_supportFinePalette_seed N positive leftDivides rightDivides torsion had finite conj keep roots
  refine ⟨Xf, w, hw0, hS, hT, fun φ φ' => ?_, fun ψ ψ' => ?_, lemma_15_26 pair X had Xf⟩
  · have e : (star fun s : pair.rightSupport =>
        Xf.presentation.field.complexEmbedding (Xf.fieldR (X.right.column.symm (X.right.referenceClass, s)))) =
        star κ • fun s : pair.rightSupport => w (X.right.column.symm (X.right.referenceClass, s)) := by
      funext s
      simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, hR, star_mul', star_star]
    have ht := (Xf.fineSupportWireBarred X.right X.rightForm).2.2.2.2.2.2.2.1
    refine mulVec_eq_ite_of_smul _ _ (star_ne_zero.mpr hκ) (fun φ φ' => ?_) φ φ'
    rw [← e]
    exact ht φ φ'
  · have e : (fun t : pair.leftSupport =>
        Xf.presentation.field.complexEmbedding (Xf.fieldL (X.left.column.symm (X.left.referenceClass, t)))) =
        κL • fun t : pair.leftSupport => (core P *ᵥ w) (X.left.column.symm (X.left.referenceClass, t)) := by
      funext t
      simp only [Pi.smul_apply, smul_eq_mul, hL]
    have ht := (Xf.transpose.fineSupportWire X.left X.leftForm).2.2.2.2.2.2.2.1
    refine mulVec_eq_ite_of_smul _ _ hκL (fun ψ ψ' => ?_) ψ ψ'
    rw [← e]
    exact ht ψ ψ'

end Pair

end SymPlGH.Paper.Section15Steps
