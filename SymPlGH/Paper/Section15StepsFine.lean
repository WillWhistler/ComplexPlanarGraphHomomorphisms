module

public import SymPlGH.Evaluation.Odd.Fine.Atoms
public import SymPlGH.Evaluation.Odd.Fine.LiftProjections
public import SymPlGH.Evaluation.Odd.Structure.ShoreVacuumProducers

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemmas 15.26 and 15.26: the passages of the fine classes, and the projection `P₀`

The fine classes of the two sides are fixed by a fine code datum `d` (`FineCodeData`): its fine
family `d.F` has the two strands `false` (the label wire `F_L` of the fine classes of rows, on `S`)
and `true` (the label wire `F_R`, on `T`), with their charts on the legs, and on each strand the
least realisable expectation with its split model.

* `fineWire`, `finePass`: the label wire of the fine classes of a side and the passage of one
  through another.
* `fineAlgebra`: the algebra `𝒜` that Theorem 13.6 gives the label wire of the fine classes of a
  side, the commutant of the range of its least realisable expectation, as the set of fixed
  matrices of the projection onto it; `fineLabel γ = P_γ` its minimal projections, `fineCount = s`
  their number, `fineRank = r_𝒜` their rank, `fineZero` the label whose projection fixes `𝟙`.
* `fine_passages`: **Lemma 15.26** (Step 1).
* `fine_projection`: **Lemma 15.26** (Step 2), with the identities (15.unopened).
* `fine_projection_vacuum`: the projection `P₀` of Lemma 15.26 is the projection of the vacuum of
  the fine classes of each side (`ShoreSide.Vacuum`) of Lemma 15.16(b) (`ShoreMatrices.leftVacuum`, `rightVacuum`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator SymPlGH.Core
open SymPlGH.ChannelProjection (entries)
open scoped Classical Matrix Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

/-! ### The product of a label wire is the entrywise product -/

section Copy

variable {I : Type} [Fintype I] [DecidableEq I]

theorem copy_sandwich_apply (A B : Matrix I I ℂ) (x y : I) :
    ((coordinateCopy (C := I))ᴴ * (A ⊗ₖ B) * coordinateCopy (C := I)) x y = A x y * B x y := by
  simp [Matrix.mul_apply, coordinateCopy, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Prod.ext_iff, ite_and, Finset.sum_ite_eq']

/-- `μ (A ⊗ B) μ^* = μ (B ⊗ A) μ^*`: in the given basis it is the entrywise product. -/
theorem copy_sandwich_comm (A B : Matrix I I ℂ) :
    (coordinateCopy (C := I))ᴴ * (A ⊗ₖ B) * coordinateCopy (C := I) =
      (coordinateCopy (C := I))ᴴ * (B ⊗ₖ A) * coordinateCopy (C := I) := by
  ext x y
  rw [copy_sandwich_apply, copy_sandwich_apply, mul_comm]

end Copy

section Fine

variable (d : FineCodeData X CR CL)

/-- **The label wire of the fine classes of a side**: `false` the rows (`F_L`), `true` the columns
(`F_R`). -/
abbrev fineWire (_d : FineCodeData X CR CL) (i : Bool) : Type := FineProbeLabel S T i

/-- **The passage of the fine classes of the side `i` through those of the side `j`**,
`F_i ⊗ F_j → F_j ⊗ F_i`. -/
def finePass (i j : Bool) : Matrix ((fineWire d) j × (fineWire d) i) ((fineWire d) i × (fineWire d) j) ℂ :=
  (d.F.exchange i j).exchange

/-- **The algebra `𝒜` of Theorem 13.6** on the label wire of the fine classes of a side: the
commutant of the range of the least realisable expectation, the matrices fixed by the realisable
projection onto it. -/
def fineAlgebra (i : Bool) : Set (Matrix ((fineWire d) i) ((fineWire d) i) ℂ) :=
  {A | (d.D i).commutantChannel *ᵥ entries A = entries A}

/-- The number `s` of minimal projections of `𝒜`. -/
abbrev fineCount (i : Bool) : ℕ := (d.D i).blockCount

/-- **The minimal projection `P_γ` of `𝒜`.** -/
def fineLabel (i : Bool) (γ : Fin ((fineCount d) i)) : Matrix ((fineWire d) i) ((fineWire d) i) ℂ :=
  (d.D i).codeAtom γ

/-- The label `0`, whose projection `P₀` fixes `𝟙`. -/
abbrev fineZero (i : Bool) : Fin ((fineCount d) i) := d.root i

/-- The rank `r_𝒜` of the minimal projections of `𝒜`. -/
abbrev fineRank (i : Bool) : ℕ := (d.D i).size (d.root i)

/-- The product `μ` of the label wire, `e_x ⊗ e_y ↦ [x = y] e_x`. -/
abbrev fineMul (i : Bool) : Matrix ((fineWire d) i) ((fineWire d) i × (fineWire d) i) ℂ :=
  (coordinateCopy (C := (fineWire d) i))ᴴ

/-! ### Lemma 15.26 -/

/-- **Lemma 15.26** (Step 1: the passages of the fine classes): the label wires `F_L`, `F_R` of the
fine classes have realisable unitary passages through themselves and through each other, which are
passages (natural for the product of each of the two wires, carrying `𝟙` across) and satisfy the
Yang–Baxter relation (13.yb) for every triple; the passage of `F_R` through `F_L` is the inverse of
that of `F_L` through `F_R`. -/
theorem fine_passages :
    (∀ i j, (finePass d) i j ∈ X.palette.currentCodeMapBank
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
    (finePass d) false true * (finePass d) true false = 1 := by
  refine ⟨fun i j => ⟨d.exch_actual i j, (d.F.exchange i j).iso, (d.F.exchange i j).coiso,
    (d.F.exchange i j).copyLeft, (d.F.exchange i j).copyRight, (d.F.exchange i j).units⟩,
    fun i j k => d.braid i j k, ?_, ?_⟩
  · change (d.F.exchange true false).exchange * (d.F.exchange false true).exchange = 1
    rw [d.back]
    exact (d.F.exchange false true).iso
  · change (d.F.exchange false true).exchange * (d.F.exchange true false).exchange = 1
    rw [d.back]
    exact (d.F.exchange false true).coiso

/-! ### Lemma 15.26 -/

theorem fineAlgebra_eq_span (i : Bool) (A : Matrix ((fineWire d) i) ((fineWire d) i) ℂ) :
    A ∈ (fineAlgebra d) i ↔ ∃ c : Fin ((fineCount d) i) → ℂ, A = ∑ γ, c γ • (fineLabel d) i γ := by
  constructor
  · intro h
    exact (d.D i).coefficients_of_code_fixed (d.one i) A (by rw [fineAlgebra, Set.mem_ofPred_eq] at h; exact h)
  · rintro ⟨c, rfl⟩
    change (d.D i).commutantChannel *ᵥ entries (∑ γ, c γ • (d.D i).codeAtom γ) =
      entries (∑ γ, c γ • (d.D i).codeAtom γ)
    have e : entries (∑ γ, c γ • (d.D i).codeAtom γ) = ∑ γ, c γ • entries ((d.D i).codeAtom γ) := by
      funext p
      simp [entries, Matrix.sum_apply, Finset.sum_apply]
    rw [e, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun γ _ => by rw [Matrix.mulVec_smul, (d.D i).commutantChannel_fixes_atom γ]

theorem fineLabel_trace (i : Bool) (γ : Fin ((fineCount d) i)) :
    ((fineLabel d) i γ).trace = ((fineRank d) i : ℂ) := by
  change ((d.D i).codeAtom γ).trace = _
  rw [(d.D i).codeAtom_trace, d.one, mul_one, d.sizes i γ (d.root i)]

theorem fineRank_mul_count (i : Bool) :
    ((fineRank d) i : ℂ) * ((fineCount d) i : ℂ) = (Fintype.card ((fineWire d) i) : ℂ) := by
  have h := congrArg Matrix.trace (d.D i).codeAtom_sum
  rw [Matrix.trace_sum, Matrix.trace_one] at h
  have e : ∀ γ, ((d.D i).codeAtom γ).trace = ((fineRank d) i : ℂ) := (fineLabel_trace d) i
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [mul_comm]
  exact h

/-- **Lemma 15.26** (Step 2: the projection `P₀`). Let `𝒜` be the algebra that Theorem 13.6 gives
the label wire of the fine classes of a side: the commutant of the range of the least realisable
expectation `E`, spanned by its `s` minimal projections `P_γ` (hermitian, pairwise orthogonal, with
the sum `1`, realisable, of one rank `r_𝒜` with `r_𝒜 s = |F|`), of which `P₀` fixes `𝟙` and the
others kill it. Then

  `μ (P₀ ⊗ 1) μ^* = 1/s`,  `μ (P₀ ⊗ P₀) μ^* = P₀/s`,

and (15.unopened) holds for every `P_γ`: `μ (P_γ ⊗ 1) μ^* = 1/s`, `μ (P_γ ⊗ P₀) μ^* = P_γ/s`,
`tr μ (P_γ ⊗ P_γ') μ^* = r_𝒜/s`. Moreover `P₀` is the averaging over the classes of a partition of
the fine classes into sets of `s` elements, and every `P_γ` is supported on these classes. -/
theorem fine_projection (i : Bool) :
    -- the least realisable expectation
    SupportedAnchoredExpectation (I := (fineWire d) i) X.palette (neutralChannelWord (d.F.shore i)) 0
        (orderedProductChart (d.F.chart i) (d.F.chart i)) (d.E i) ∧
    (∀ A, SupportedAnchoredExpectation (I := (fineWire d) i) X.palette (neutralChannelWord (d.F.shore i)) 0
        (orderedProductChart (d.F.chart i) (d.F.chart i)) A → d.E i * A = d.E i ∧ A * d.E i = d.E i) ∧
    -- the algebra `𝒜` and its minimal projections
    (∀ A, A ∈ (fineAlgebra d) i ↔ ∃ c : Fin ((fineCount d) i) → ℂ, A = ∑ γ, c γ • (fineLabel d) i γ) ∧
    (∀ γ, (fineLabel d) i γ ∈ (fineAlgebra d) i) ∧
    (∀ γ, ((fineLabel d) i γ).IsHermitian) ∧
    (∀ γ γ', (fineLabel d) i γ * (fineLabel d) i γ' = if γ = γ' then (fineLabel d) i γ else 0) ∧
    ∑ γ, (fineLabel d) i γ = 1 ∧
    (∀ γ, ((fineLabel d) i γ).trace = ((fineRank d) i : ℂ)) ∧
    ((fineRank d) i : ℂ) * ((fineCount d) i : ℂ) = (Fintype.card ((fineWire d) i) : ℂ) ∧
    0 < (fineCount d) i ∧
    (fineLabel d) i ((fineZero d) i) ∈ X.palette.currentCodeMapBank (fun _ : Fin 1 => d.F.shore i)
      (fun _ : Fin 1 => d.F.shore i) 0 0 (d.F.chart i) (d.F.chart i) ∧
    (∀ γ, (fineLabel d) i γ *ᵥ (1 : (fineWire d) i → ℂ) = if γ = (fineZero d) i then 1 else 0) ∧
    -- the two displayed equations
    (fineMul d) i * ((fineLabel d) i ((fineZero d) i) ⊗ₖ (1 : Matrix ((fineWire d) i) ((fineWire d) i) ℂ)) *
        ((fineMul d) i)ᴴ = (((fineCount d) i : ℂ))⁻¹ • (1 : Matrix ((fineWire d) i) ((fineWire d) i) ℂ) ∧
    (fineMul d) i * ((fineLabel d) i ((fineZero d) i) ⊗ₖ (fineLabel d) i ((fineZero d) i)) * ((fineMul d) i)ᴴ =
      (((fineCount d) i : ℂ))⁻¹ • (fineLabel d) i ((fineZero d) i) ∧
    -- (15.unopened)
    (∀ γ, (fineMul d) i * ((fineLabel d) i γ ⊗ₖ (1 : Matrix ((fineWire d) i) ((fineWire d) i) ℂ)) *
        ((fineMul d) i)ᴴ = (((fineCount d) i : ℂ))⁻¹ • (1 : Matrix ((fineWire d) i) ((fineWire d) i) ℂ)) ∧
    (∀ γ, (fineMul d) i * ((fineLabel d) i γ ⊗ₖ (fineLabel d) i ((fineZero d) i)) * ((fineMul d) i)ᴴ =
      (((fineCount d) i : ℂ))⁻¹ • (fineLabel d) i γ) ∧
    (∀ γ γ', ((fineMul d) i * ((fineLabel d) i γ ⊗ₖ (fineLabel d) i γ') * ((fineMul d) i)ᴴ).trace =
      ((fineRank d) i : ℂ) / ((fineCount d) i : ℂ)) ∧
    -- the averaging over a partition
    ∃ classes : Setoid ((fineWire d) i),
      (∀ x, (matrixAverageClass classes x).card = (fineCount d) i) ∧
      (fineLabel d) i ((fineZero d) i) = (matrixClassAverage classes).map Complex.ofReal ∧
      ∀ γ x y, ¬ classes.r x y → (fineLabel d) i γ x y = 0 := by
  obtain ⟨classes, pos, size, average, -, off, -, exposed, row, trace⟩ := d.flatAtoms i
  have hμ : ((coordinateCopy (C := (fineWire d) i))ᴴ)ᴴ = coordinateCopy (C := (fineWire d) i) :=
    Matrix.conjTranspose_conjTranspose _
  refine ⟨d.native i, d.common i, (fineAlgebra_eq_span d) i, fun γ => show (d.D i).commutantChannel *ᵥ entries ((d.D i).codeAtom γ) = _ from
      (d.D i).commutantChannel_fixes_atom γ,
    fun γ => (d.D i).codeAtom_hermitian γ, fun γ γ' => (d.D i).codeAtom_mul γ γ', (d.D i).codeAtom_sum,
    (fineLabel_trace d) i, (fineRank_mul_count d) i, pos, d.vacuum i, d.line i, exposed (d.root i),
    row (d.root i), exposed, fun γ => ?_, fun γ γ' => ?_, classes, size, average, off⟩
  · have h := row γ
    simp only [fineMul, hμ] at h ⊢
    rw [copy_sandwich_comm]
    exact h
  · exact (trace γ γ').trans (by rw [div_eq_inv_mul])

/-- **The projection `P₀` of Lemma 15.26 is the vacuum of Lemma 15.16(b)**: at the matrices of the
shores of a support pair with fine code data `d`, the vacuum of the fine classes of each side
(`ShoreSide.Vacuum`) has the projection `P₀ = fineLabel 0` and the number `s = fineCount`. -/
theorem fine_projection_vacuum {q' : ℕ} {P : Presentation q' q'} {R₀ : ResiduePalette P}
    {D : FramedProductData P R₀} {period : ℕ} {C : FramedCyclicPresentation D period}
    {finite : C.HasFiniteRawType}
    {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
    {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
    [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
    (M : pair.ShoreMatrices C finite charts) (e : FineCodeData M.X charts.right charts.left) :
    (∃ ν : M.leftSide.Vacuum, ν.P₀ = (fineLabel e) false ((fineZero e) false) ∧ ν.s = (fineCount e) false) ∧
    (∃ ν : M.rightSide.Vacuum, ν.P₀ = (fineLabel e) true ((fineZero e) true) ∧ ν.s = (fineCount e) true) := by
  exact ⟨⟨M.leftVacuum e, rfl, rfl⟩, ⟨M.rightVacuum e, rfl, rfl⟩⟩

end Fine

end SymPlGH.Paper.Section15Steps
