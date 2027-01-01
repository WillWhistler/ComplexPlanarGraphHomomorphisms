module

public import SymPlGH.Paper.Section13LabelWireConjugationPasses
public import SymPlGH.Problem.Native.NativeNeutralProbeCode
public import SymPlGH.Paper.WireLabelsAbsoluteValues
public import SymPlGH.Problem.Binary.BinaryFiniteType

@[expose] public section

attribute [local simp] Function.swap

/-!
# Theorem 13.6 and Corollary 13.8 for a label wire closed under conjugation

The label wire `V` is the range of a realisable projection on one leg of the degree class `0`, with
an isometric chart `J` given by its basis, and with its equality structure: the copying tensor
`e_a ↦ e_a ⊗ e_a`, its adjoint and the vector `1` are realisable. It is closed under conjugation, and
the adjoint of its cup is realisable.

* `labelWire_labels` (Theorem 13.6): the least realisable expectation `E` exists (the identity is a
  realisable expectation), it equals its transpose, its split model has multiplicity one and one
  block size, the projection onto the commutant is realisable, and exactly one minimal projection
  of the commutant fixes `1`. If moreover every realisable map of `V` to itself is torsion, then
  every nonzero entry of every minimal projection has absolute value `1 / d`, `d` the number of
  minimal projections, and every minimal projection has the support of the one fixing `1`.
* `labelWire_labelsPass` (Corollary 13.8), in the setting of framed product tables.

For the last clause: the two readings `Bm(x, y) = E_𝒜((x, x), (y, y))` and
`F(x, y) = E_𝒜((x, y), (x, y))` of the projection `E_𝒜` onto the commutant are maps of `V` to itself,
`Bm = c^* E_𝒜 c` and `Fᵀ = c^* Ch(E_𝒜) c` with the copying tensor `c` and the Choi operator `Ch`; both are
realisable, hence torsion, and a torsion function has finitely many rays of pointwise powers.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.LabelWireLabels

open SymPlGH SymPlGH.Evaluation.Structural Matrix

/-- A function whose nonzero values differ by roots of unity has finitely many rays of pointwise
powers. -/
theorem finitePointwiseRays_of_hasTorsionRatios {α : Type} [Fintype α] {g : α → ℂ}
    (h : SymPlGH.HasTorsionRatios g) : FinitePointwiseRays g := by
  classical
  by_cases zero : ∀ i, g i = 0
  · have : ∀ k : ℕ, g ^ (k + 1) = 0 := fun k => by
      funext i; simp [zero i]
    refine (Set.finite_singleton (projectiveRay ℂ (0 : α → ℂ))).subset ?_
    rintro _ ⟨k, rfl⟩
    simp only [this, Set.mem_singleton_iff]
  push Not at zero
  obtain ⟨i₀, hi₀⟩ := zero
  have order : ∀ j, ∃ n : ℕ, 0 < n ∧ (g j ≠ 0 → (g j / g i₀) ^ n = 1) := by
    intro j
    by_cases hj : g j = 0
    · exact ⟨1, one_pos, fun h' => absurd hj h'⟩
    · obtain ⟨n, hn, e⟩ := (h j i₀ hj hi₀).exists_pow_eq_one
      exact ⟨n, hn, fun _ => e⟩
  choose n npos ne using order
  set N := ∏ j, n j with hN
  have Npos : 0 < N := Finset.prod_pos fun j _ => npos j
  have period : ∀ j, g j ^ N = g i₀ ^ N ∨ g j = 0 := by
    intro j
    by_cases hj : g j = 0
    · exact Or.inr hj
    · left
      obtain ⟨c, hc⟩ : n j ∣ N := Finset.dvd_prod_of_mem n (Finset.mem_univ j)
      have e : (g j / g i₀) ^ N = 1 := by rw [hc, pow_mul, ne j hj, one_pow]
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hi₀)] at e
      exact e
  have shift : ∀ k : ℕ, g ^ (k + 1 + N) = g i₀ ^ N • g ^ (k + 1) := by
    intro k
    funext j
    simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul]
    rcases period j with e | e
    · rw [pow_add, e, mul_comm]
    · simp [e]
  have rayShift : ∀ k q : ℕ, projectiveRay ℂ (g ^ (k + 1 + N * q)) = projectiveRay ℂ (g ^ (k + 1)) := by
    intro k q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show k + 1 + N * (q + 1) = (k + N * q) + 1 + N by ring, shift,
        projectiveRay_smul_nonzero ℂ _ (pow_ne_zero _ hi₀), show k + N * q + 1 = k + 1 + N * q by ring,
        ih]
  refine ((Set.finite_Iio N).image fun k : ℕ => projectiveRay ℂ (g ^ (k + 1))).subset ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨k % N, Nat.mod_lt _ Npos, ?_⟩
  have := rayShift (k % N) (k / N)
  rw [show k % N + 1 + N * (k / N) = k + 1 by have := Nat.mod_add_div k N; omega] at this
  exact this.symm

/-- Torsion is kept by precomposition. -/
theorem hasTorsionRatios_comp {α β : Type} {g : α → ℂ} (h : SymPlGH.HasTorsionRatios g)
    (f : β → α) : SymPlGH.HasTorsionRatios (g ∘ f) :=
  fun i j hi hj => h (f i) (f j) hi hj

/-- `c^* M c` for the copying tensor `c` reads `M` at `((x, x), (y, y))`. -/
theorem copyingTensor_sandwich_apply {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix (I × I) (I × I) ℂ) (x y : I) :
    ((SymPlGH.TwoSorted.copyingTensor I)ᴴ * M * SymPlGH.TwoSorted.copyingTensor I) x y =
      M (x, x) (y, y) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, SymPlGH.TwoSorted.copyingTensor,
    Matrix.of_apply, Fintype.sum_prod_type]
  simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The atoms of the commutant of a multiplicity-one split expectation with one block size, the
atom `a₀` fixing `1` as vacuum. -/
def splitCodeAtoms {I : Type} [Fintype I] [DecidableEq I] {E : Matrix (I × I) (I × I) ℂ}
    (D : SplitExpectationModel I E) (one : ∀ a, D.multiplicity a = 1)
    (size : ∀ a b, D.size a = D.size b) (a₀ : Fin D.blockCount)
    (line : ∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = a₀ then 1 else 0) : CodeAtoms I where
  A := Fin D.blockCount
  vac := a₀
  P := D.codeAtom
  idem a := by rw [D.codeAtom_mul, ite_eq_left rfl]
  herm a := (D.codeAtom_hermitian a).eq
  orth h := by rw [D.codeAtom_mul, ite_eq_right h]
  total := D.codeAtom_sum
  d := D.size a₀
  d_pos := D.size_pos _
  rank a := by rw [D.codeAtom_trace, one, mul_one, size a a₀]
  dim := by
    have t := congrArg Matrix.trace D.codeAtom_sum
    rw [Matrix.trace_sum, Matrix.trace_one] at t
    simp only [D.codeAtom_trace, one, mul_one, fun a => size a a₀, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at t
    exact_mod_cast t
  unit := by
    have := line a₀
    rw [ite_eq_left rfl] at this
    exact this

/-- The projection onto the commutant in the atoms:
`E_𝒜((x, x'), (y, y')) = ∑_a P_a(x, x') P̄_a(y, y') / d`. -/
theorem commutantChannel_apply_atoms {I : Type} [Fintype I] [DecidableEq I]
    {E : Matrix (I × I) (I × I) ℂ} (D : SplitExpectationModel I E) (one : ∀ a, D.multiplicity a = 1)
    (a₀ : Fin D.blockCount) (size : ∀ a, D.size a = D.size a₀) (p q : I × I) :
    D.commutantChannel p q =
      ∑ a, D.codeAtom a p.1 p.2 * star (D.codeAtom a q.1 q.2) / (D.size a₀ : ℂ) := by
  rw [← D.uniformAtomChart_projection a₀ one size]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, SplitExpectationModel.uniformAtomChart,
    Matrix.smul_apply, SplitExpectationModel.atomColumnMatrix, Matrix.of_apply, smul_eq_mul,
    star_mul', star_inv₀, SplitExpectationModel.atomColumnLength, Complex.star_def,
    Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hpos : (0 : ℝ) ≤ (D.size a₀ : ℝ) := Nat.cast_nonneg _
  have sq : ((Real.sqrt (D.size a₀) : ℂ)) * (Real.sqrt (D.size a₀)) = (D.size a₀ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos, Complex.ofReal_natCast]
  have ne : (Real.sqrt (D.size a₀) : ℂ) ≠ 0 := D.atomColumnLength_ne_zero a₀
  rw [← sq]
  field_simp

end SymPlGH.Paper.LabelWireLabels

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Structural
  SymPlGH.Paper.LabelWireLabels
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  (J : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ)

local notation "pair" => orderedProductChart J J
local notation "word" => neutralChannelWord side
local notation "site" => (fun _ : Fin 1 => side)
local notation "bank" => R.currentCodeMapBank word word 0 0 pair pair
local notation "cupI" => (coordinateCupColumn : Matrix (I × I) Unit ℂ)

/-- **Theorem 13.6, for a label wire closed under conjugation.** Let the label wire `V` be the
range of a realisable projection on one leg of the degree class `0`, with the isometric chart `J`
of its basis and its equality structure (the copying tensor, its adjoint and the vector `1` are
realisable), with a realisable adjoint of its cup, closed under conjugation (the entrywise
conjugate of the matrix of every realisable map of `V ⊗ V` to itself is realisable), and with
finitely many lines at four legs. Then among the realisable expectations there is a least one `E`;
it equals its transpose; its split model has multiplicity one and one block size, so that the
commutant of its range is commutative with minimal projections `P_a` of one rank, and its range is
the algebra of the matrices commuting with them; the projection onto the commutant is realisable;
and exactly one minimal projection fixes `1`. If moreover every realisable map of `V` to itself is
torsion, then every nonzero entry of every `P_a` has absolute value `1 / d`, `d` the number of the
minimal projections, and every `P_a` has the support of the one fixing `1`. -/
theorem labelWire_labels (iso : Jᴴ * J = 1) (inhabited : Nonempty I)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank site site 0 0 J J)
    (copy : copyingTensor I ∈ R.currentCodeMapBank site word 0 0 J pair)
    (copyAdj : (copyingTensor I)ᴴ ∈ R.currentCodeMapBank word site 0 0 pair J)
    (ones : (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) ∈
      R.currentCodeMapBank Fin.elim0 site 0 0 emptyPacketChart J)
    (cap : cupIᴴ ∈ R.currentCodeMapBank word Fin.elim0 0 0 pair emptyPacketChart)
    (conjugate : ∀ X, X ∈ bank → X.map (starRingEnd ℂ) ∈ bank)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite) :
    ∃ E, SupportedAnchoredExpectation (I := I) R word 0 pair E ∧
      (∀ A, SupportedAnchoredExpectation (I := I) R word 0 pair A → E * A = E ∧ A * E = E) ∧
      Eᵀ = E ∧
      ∃ D : SplitExpectationModel I E,
        (∀ a, D.multiplicity a = 1) ∧ (∀ a b, D.size a = D.size b) ∧ D.commutantChannel ∈ bank ∧
        ∃ a₀ : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = a₀ then 1 else 0) ∧
          (∀ b : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = b then 1 else 0) →
            b = a₀) ∧
          ((∀ M : Matrix I I ℂ, M ∈ R.currentCodeMapBank site site 0 0 J J →
              SymPlGH.HasTorsionRatios (fun p : I × I => M p.1 p.2)) →
            (∀ a x y, D.codeAtom a x y ≠ 0 → ‖D.codeAtom a x y‖ = 1 / D.blockCount) ∧
            (∀ a x y, D.codeAtom a x y ≠ 0 ↔ D.codeAtom a₀ x y ≠ 0)) := by
  have cup := wireCup_mem_bank_of_copy iso copy ones
  obtain ⟨E, actual, common, transpose, D, one, size, placed, a₀, line, only⟩ :=
    exists_supportedFineUniformCode_labels_of_conjugate J iso inhabited wire cup cap conjugate
      finite ⟨1, SupportedAnchoredExpectation.ofWire J wire⟩
  refine ⟨E, actual, common, transpose, D, one, size, placed, a₀, line, fun b hb => only b hb,
    fun torsion => ?_⟩
  have := inhabited
  have pairIso := orderedProductChart_isometry J J iso iso
  let C := splitCodeAtoms D one size a₀ line
  have hQ := commutantChannel_apply_atoms D one a₀ (fun a => size a a₀)
  have sandwich : ∀ {X : Matrix (I × I) (I × I) ℂ}, X ∈ bank →
      (copyingTensor I)ᴴ * X * copyingTensor I ∈ R.currentCodeMapBank site site 0 0 J J := by
    intro X hX
    have h1 := R.currentCodeMapBank_series (B := pair) (by convert pairIso) copy hX
    have h2 := R.currentCodeMapBank_series (B := pair) (by convert pairIso) h1 copyAdj
    simpa only [Matrix.mul_assoc] using h2
  have diag : ∀ a (y : I), star (D.codeAtom a y y) = D.codeAtom a y y := by
    intro a y
    have := congrFun (congrFun (D.codeAtom_hermitian a).eq y) y
    simpa [Matrix.conjTranspose_apply] using this
  have bmEq : (fun p : I × I => ((copyingTensor I)ᴴ * D.commutantChannel * copyingTensor I) p.1 p.2) =
      C.bm := by
    funext p
    rw [copyingTensor_sandwich_apply, hQ]
    simp only [CodeAtoms.bm, C, splitCodeAtoms, diag]
    rfl
  have fmEq : (fun p : I × I =>
      ((copyingTensor I)ᴴ * adjacentChoiOperator D.commutantChannel * copyingTensor I) p.2 p.1) =
      C.fm := by
    funext p
    rw [copyingTensor_sandwich_apply]
    simp only [adjacentChoiOperator, Matrix.of_apply]
    rw [hQ]
    simp only [CodeAtoms.fm, C, splitCodeAtoms]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.star_def, Complex.mul_conj]
  have flat : C.FlatInput := by
    constructor
    · rw [← bmEq]
      exact finitePointwiseRays_of_hasTorsionRatios (torsion _ (sandwich placed))
    · rw [← fmEq]
      exact finitePointwiseRays_of_hasTorsionRatios (hasTorsionRatios_comp (torsion _
        (sandwich (adjacentChoi_mem_bank_of_wireCup J iso wire cup cap placed))) Prod.swap)
  refine ⟨fun a x y hne => ?_, fun a x y => C.ne_zero_iff_vac_ne_zero flat a x y⟩
  have := C.norm_eq_of_ne_zero flat a hne
  simpa [C, splitCodeAtoms, CodeAtoms.s] using this

section Framed

variable {X : Type} [Fintype X] [DecidableEq X] {b' : ℕ} {u' : Fin b' → Bool}
variable {P₀ : Presentation l r} {R₀ : ResiduePalette P₀} (D₀ : FramedProductData P₀ R₀)
  {p' : Fin b' → D₀.residuePalette.PortCurrent}
  {A₀ : NativePacketCut D₀.residuePalette P₀.field.complexEmbedding u' p' X}

/-- **Corollary 13.8, for a label wire closed under conjugation**, in the setting of framed product
tables whose entries have a common period, with a coefficient field closed under complex
conjugation. Let the label wire `V` (on one leg, chart `J`, with its equality structure) be closed
under conjugation, with finitely many lines at four legs, and let it pass a packet `A₀` by a
realisable passage `W.operator`. Then for the least realisable expectation `E` of Theorem 13.6, with
its split model `D` and the atom `root` whose projection fixes `1`, the passage applied to both
factors of `V ⊗ V` restricts, through the atom chart, to a realisable passage `f` of the label wire
of `V` through the packet, and the basis vector of the label `root` passes unchanged. -/
theorem FramedProductData.labelWire_labelsPass [Nonempty X] (entryPeriod : ℕ)
    (positive : 0 < entryPeriod) (periodic : ∀ x y, D₀.presentation.block x y ^ entryPeriod = 1)
    (conjugation : ∃ conj : P₀.field.K →+* P₀.field.K,
      ∀ z, P₀.field.complexEmbedding (conj z) = star (P₀.field.complexEmbedding z))
    (iso : Jᴴ * J = 1) (inhabited : Nonempty I)
    (wire : (1 : Matrix I I ℂ) ∈ D₀.residuePalette.currentCodeMapBank site site 0 0 J J)
    (copy : copyingTensor I ∈ D₀.residuePalette.currentCodeMapBank site word 0 0 J pair)
    (ones : (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) ∈
      D₀.residuePalette.currentCodeMapBank Fin.elim0 site 0 0 emptyPacketChart J)
    (conjugate : ∀ Y, Y ∈ D₀.residuePalette.currentCodeMapBank word word 0 0 pair pair →
      Y.map (starRingEnd ℂ) ∈ D₀.residuePalette.currentCodeMapBank word word 0 0 pair pair)
    (finite : (ResidueBoundaryGadget.rays D₀.residuePalette (operatorContour word word)).Finite)
    (W : LabelPacketPassage A₀ side J) :
    ∃ E, SupportedAnchoredExpectation (I := I) D₀.residuePalette word 0 pair E ∧
      (∀ A', SupportedAnchoredExpectation (I := I) D₀.residuePalette word 0 pair A' →
        E * A' = E ∧ A' * E = E) ∧
      ∃ D : SplitExpectationModel I E, (∀ a, D.multiplicity a = 1) ∧
        (∀ a b, D.size a = D.size b) ∧
        D.commutantChannel ∈ D₀.residuePalette.currentCodeMapBank word word 0 0 pair pair ∧
        ∃ root : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0) ∧
          let T := successiveCablePassage W.operator W.operator
          let f := SymPlGH.Paper.LabelWirePasses.restrictToAtoms D root T
          T * (D.uniformAtomChart root ⊗ₖ (1 : Matrix X X ℂ)) =
              ((1 : Matrix X X ℂ) ⊗ₖ D.uniformAtomChart root) * f ∧
            CheckerboardBlockProjections f ∧
            (∀ k, passageBlock f k root = if k = root then 1 else 0) ∧
            f ∈ D₀.residuePalette.currentCodeMapBank (Fin.append word u') (Fin.append u' word)
              (Fin.append 0 p') (Fin.append p' 0)
              (orderedProductChart (pair * D.uniformAtomChart root) A₀.chart)
              (orderedProductChart A₀.chart (pair * D.uniformAtomChart root)) :=
  D₀.exists_labelCodePassage_of_conjugate entryPeriod positive periodic conjugation iso inhabited wire
    (wireCup_mem_bank_of_copy iso copy ones) conjugate finite
    ⟨1, SupportedAnchoredExpectation.ofWire J wire⟩ W

end Framed

end SymPlGH.TwoSorted
