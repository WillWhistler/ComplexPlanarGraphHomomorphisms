module

public import SymPlGH.Paper.Section13WireLabelsPrintedFull
public import SymPlGH.Paper.Section13LabelsPassAt
public import SymPlGH.Paper.Section13PassageInverse

/-!
# Corollary 13.8 for a label wire on any string

The label wire `V` is the range of a realisable projection on the string `u`, whose legs have the
degree classes `κ`, given by the isometric chart `J` of its basis (Section 13.2 of the paper). A
passage of `V` through a wire `X` (on the word `w` at the currents `p`) is placed from `V ⊗ X` to
`X ⊗ V` at the currents `(κ, p)` in and `(p, κ)` out (`LabelWordPassage`). The passage applied to
both factors of `V ⊗ V`, the transported projections and the restriction to the atoms are realisable
(`LabelWordPassage.cable_mem_bank_of_wire`, `transportedProjection_mem_bank`,
`restrictToAtoms_mem_bank`), and the label wire of `V` is a label wire (`labelWireOfWire_structure_word`,
the paragraph after Theorem 13.6). The least realisable expectation is that of Theorem 13.6 for
`V` (`exists_supportedFineUniformCode_labels_of_conjugate_word`), and its passage is
`exists_labelCodePassage_word`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.Paper.LabelWirePasses SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.Paper.CableOfPassage SymPlGH.Evaluation.Frames SymPlGH.TwoSorted.LabelWireWord
open SymPlGH.ChannelProjection (entries)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Kronecker

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {w : Fin b → Bool} {p : Fin b → R.PortCurrent}
  {u : Fin a → Bool} {κ : Fin a → R.PortCurrent}

local notation "word" => Fin.append u u
local notation "charge" => Fin.append κ κ
local notation "cupI" => (coordinateCupColumn : Matrix (I × I) Unit ℂ)

/-- **A passage of a label wire on a string through a wire.** The label wire `V` is read in the
isometric chart `J` on the string `u` with the degree classes `κ`; the passage is an operator
`X ⊗ V ← V ⊗ X` whose entries are projections with the row and column sums `1`, placed from the
string and the wire to the wire and the string, at the currents `(κ, p)` in and `(p, κ)` out, with a
nonzero scalar of the coefficient field. -/
structure LabelWordPassage (A : NativePacketCut R P.field.complexEmbedding w p X) (u : Fin a → Bool)
    (κ : Fin a → R.PortCurrent) (J : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ) where
  operator : Matrix (X × I) (I × X) ℂ
  blocks : CheckerboardBlockProjections operator
  placed : MarkedRectangularOperator R (Fin.append u w) (Fin.append w u) (Fin.append κ p)
    (Fin.append p κ)
  scale : P.field.Kˣ
  read : placed.table.map P.field.complexEmbedding = P.field.complexEmbedding (scale : P.field.K) •
    (orderedProductChart A.chart J * operator * (orderedProductChart J A.chart)ᴴ)

namespace LabelWordPassage

variable {A : NativePacketCut R P.field.complexEmbedding w p X} {J : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ}
  (W : LabelWordPassage A u κ J)

local notation "pair" => orderedProductChart J J

/-- The passage is realisable. -/
theorem mem_bank : W.operator ∈ R.currentCodeMapBank (Fin.append u w) (Fin.append w u)
    (Fin.append κ p) (Fin.append p κ) (orderedProductChart J A.chart) (orderedProductChart A.chart J) :=
  ⟨W.placed, W.scale, W.scale.ne_zero, W.read⟩

/-- **The passage applied to both factors is realisable**: from the two copies of the string and the
wire to the wire and the two copies of the string. -/
theorem cable_mem_bank_of_wire (iso : Jᴴ * J = 1)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank u u κ κ J J) :
    successiveCablePassage W.operator W.operator ∈ R.currentCodeMapBank (Fin.append word w)
      (Fin.append w word) (Fin.append charge p) (Fin.append p charge)
      (orderedProductChart pair A.chart) (orderedProductChart A.chart pair) :=
  R.currentCodeMapBank_orderedCable iso iso A.isometry W.operator W.operator wire wire
    W.mem_bank W.mem_bank

/-- **The transported projection of a realisable map is realisable** at four legs of the label
wire. -/
theorem transportedProjection_mem_bank [Nonempty X] (Mi : BankAdjointData R) (iso : Jᴴ * J = 1)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank u u κ κ J J)
    {Q : Matrix (I × I) (I × I) ℂ} (placed : Q ∈ R.currentCodeMapBank word word charge charge pair pair) :
    transportedProjection ((successiveCablePassage W.operator W.operator).submatrix Prod.swap Prod.swap) Q ∈
      R.currentCodeMapBank word word charge charge pair pair := by
  set T := successiveCablePassage W.operator W.operator
  have cable : T ∈ _ := W.cable_mem_bank_of_wire iso wire
  have pairIso := orderedProductChart_isometry J J iso iso
  have cutIso := orderedProductChart_isometry (orderedProductChart J J) A.chart pairIso A.isometry
  have tensor := R.currentCodeMapBank_parallel placed A.one_mem_bank
  have first := R.currentCodeMapBank_series (B := orderedProductChart pair A.chart)
    (by convert cutIso) tensor cable
  have second := R.currentCodeMapBank_series (B := orderedProductChart pair A.chart)
    (by convert cutIso) (Mi.adjoint_mem cable) first
  have closed := R.currentCodeMapBank_traceFirstCharged A.isometry second
  have scaled := R.currentCodeMapBank_invNatSmul closed (Fintype.card_ne_zero (α := X))
  rw [LabelPacketPassage.transportedProjection_eq]
  exact scaled

/-- The transported projection of a realisable map has its powers on finitely many lines. -/
theorem finitePowerRays_transportedProjection [Nonempty X] (Mi : BankAdjointData R) (iso : Jᴴ * J = 1)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank u u κ κ J J)
    (finite : FiniteLinesAt R word word charge charge)
    {Q : Matrix (I × I) (I × I) ℂ} (placed : Q ∈ R.currentCodeMapBank word word charge charge pair pair) :
    FinitePowerRays
      (transportedProjection ((successiveCablePassage W.operator W.operator).submatrix Prod.swap Prod.swap) Q) :=
  finitePowerRays_of_mem_currentCodeMapBank_at pair
    (by convert orderedProductChart_isometry J J iso iso) finite (W.transportedProjection_mem_bank Mi iso wire placed)

/-- **The restricted passage is realisable**, from the label wire of `V` (the matrices of `V` read
through the atom chart) and the wire to the wire and the label wire. -/
theorem restrictToAtoms_mem_bank [Nonempty X] (Mi : BankAdjointData R) (iso : Jᴴ * J = 1)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank u u κ κ J J) {E : Matrix (I × I) (I × I) ℂ}
    (D : SplitExpectationModel I E) (root : Fin D.blockCount)
    (one : ∀ a, D.multiplicity a = 1) (uniform : ∀ a, D.size a = D.size root)
    (code : D.commutantChannel ∈ R.currentCodeMapBank word word charge charge pair pair) :
    restrictToAtoms D root (successiveCablePassage W.operator W.operator) ∈
      R.currentCodeMapBank (Fin.append word w) (Fin.append w word) (Fin.append charge p)
        (Fin.append p charge) (orderedProductChart (pair * D.uniformAtomChart root) A.chart)
        (orderedProductChart A.chart (pair * D.uniformAtomChart root)) := by
  set T := successiveCablePassage W.operator W.operator
  set B := D.uniformAtomChart root
  have pairIso := orderedProductChart_isometry J J iso iso
  have projection : B * Bᴴ ∈ R.currentCodeMapBank word word charge charge pair pair := by
    rw [D.uniformAtomChart_projection root one uniform]; exact code
  have back := Mi.adjoint_mem (W.cable_mem_bank_of_wire iso wire)
  have restricted := R.currentCodeMapBank_restrictCarrier A.isometry (by convert pairIso) B Tᴴ
    A.one_mem_bank projection back
  have adjoint : restrictBetweenCurrentCharts B B Tᴴ = (restrictToAtoms D root T)ᴴ := by
    rw [restrictBetweenCurrentCharts, restrictToAtoms, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]
  rw [adjoint] at restricted
  simpa only [Matrix.conjTranspose_conjTranspose] using Mi.adjoint_mem restricted

variable {F : ExactFieldPresentation} (lift : P.field.K →+* F.K)
  (keep : ∀ z, F.complexEmbedding (lift z) = P.field.complexEmbedding z)

/-- **The same passage over the larger field**: the same matrix, with the extension of its placed
operator and of its scalar. -/
def coefficientExtend : LabelWordPassage (A.coefficientExtend lift keep) u κ J where
  operator := W.operator
  blocks := W.blocks
  placed := W.placed.coefficientExtend lift
  scale := Units.map lift.toMonoidHom W.scale
  read := by
    change (W.placed.coefficientExtend lift).table.map F.complexEmbedding =
      F.complexEmbedding (lift (W.scale : P.field.K)) •
        (orderedProductChart A.chart J * W.operator * (orderedProductChart J A.chart)ᴴ)
    rw [MarkedRectangularOperator.table_coefficientExtend, map_embeddedTable lift keep, keep]
    exact W.read

@[simp] theorem coefficientExtend_operator : (W.coefficientExtend lift keep).operator = W.operator := rfl

end LabelWordPassage

section Word

variable (J : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ)

local notation "pair" => orderedProductChart J J
local notation "bank" => R.currentCodeMapBank word word charge charge pair pair

/-- **The product of matrices of a label wire is realisable from its cup**: the wire passed twice
through and once closed by the adjoint of the cup. -/
theorem matrixHostProduct_mem_bank_word
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank u u κ κ J J)
    (cap : cupIᴴ ∈ R.currentCodeMapBank word Fin.elim0 charge 0 pair emptyPacketChart) :
    matrixHostProductMatrix ∈ R.currentCodeMapBank (Fin.append word word) word
      (Fin.append charge charge) charge (orderedProductChart pair pair) pair := by
  have inner := R.currentCodeMapBank_recastCuts (u' := Fin.append word u) (v' := u)
    (p' := Fin.append charge κ) (q' := κ) (A' := orderedProductChart pair J) (B' := J)
    (R.currentCodeMapBank_parallel cap wire) rfl (Nat.zero_add a).symm rfl
    (nil_append_word Fin.elim0 u) rfl (nil_append_word 0 κ) (Equiv.refl _)
    (Equiv.punitProd I).symm (by ext x i; rfl) (nil_chart_word J)
  have placed := R.currentCodeMapBank_parallel wire inner
  have result := R.currentCodeMapBank_recastCuts (u' := Fin.append word word) (v' := word)
    (p' := Fin.append charge charge) (q' := charge) (A' := orderedProductChart pair pair) (B' := pair)
    placed regroupWord_length rfl (regroupWord_string u) rfl (regroupWord_string κ) rfl
    (regroupWord I) (Equiv.refl _) (regroupWord_chart J) (by ext x i; rfl)
  convert result using 1
  ext ⟨x, y⟩ ⟨⟨i, j⟩, ⟨k, t⟩⟩
  simp only [matrixHostProductMatrix, Matrix.of_apply, Matrix.submatrix_apply, regroupWord,
    Equiv.coe_fn_mk, Equiv.refl_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Equiv.punitProd_symm_apply, Matrix.conjTranspose_apply, coordinateCupColumn, Prod.mk.injEq]
  by_cases first : x = i <;> by_cases middle : j = k <;> by_cases last : y = t <;>
    simp [first, middle, last]

variable {E : Matrix (I × I) (I × I) ℂ}

/-- **The label wire of `V` is a label wire** (the paragraph after Theorem 13.6): in the chart
`H = pair * B` of the label wire, with `B` the normalized minimal projections of `𝒜`, the identity,
the cup `∑_a e_a ⊗ e_a` and the projection `cp cp^*` onto the span of the `e_a ⊗ e_a` are
realisable. -/
theorem labelWireOfWire_structure_word (iso : Jᴴ * J = 1)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank u u κ κ J J)
    (copy : copyingTensor I ∈ R.currentCodeMapBank u word κ charge J pair)
    (ones : (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) ∈
      R.currentCodeMapBank Fin.elim0 u 0 κ emptyPacketChart J)
    (Mi : BankAdjointData R)
    (D : SplitExpectationModel I E) (root : Fin D.blockCount)
    (rankOne : ∀ a, D.multiplicity a = 1) (uniform : ∀ a, D.size a = D.size root)
    (projection : D.commutantChannel ∈ bank) :
    let H := pair * D.uniformAtomChart root
    (1 : Matrix (Fin D.blockCount) (Fin D.blockCount) ℂ) ∈ R.currentCodeMapBank word word charge charge H H ∧
      (coordinateCupColumn : Matrix (Fin D.blockCount × Fin D.blockCount) Unit ℂ) ∈
        R.currentCodeMapBank Fin.elim0 (Fin.append word word) 0 (Fin.append charge charge) emptyPacketChart
          (orderedProductChart H H) ∧
      coordinateCopy (C := Fin D.blockCount) * (coordinateCopy (C := Fin D.blockCount))ᴴ ∈
        R.currentCodeMapBank (Fin.append word word) (Fin.append word word) (Fin.append charge charge)
          (Fin.append charge charge) (orderedProductChart H H) (orderedProductChart H H) := by
  intro H
  let K := orderedProductChart J J
  let B := D.uniformAtomChart root
  let Δ := coordinateCopy (C := Fin D.blockCount)
  let M : Matrix (I × I) ((I × I) × (I × I)) ℂ := matrixHostProductMatrix
  let α := D.atomColumnLength root
  have αLive : α ≠ 0 := D.atomColumnLength_ne_zero root
  have αReal : star α = α := Complex.conj_ofReal _
  have αSq : α * α = (D.size root : ℂ) := SymPlGH.Paper.LabelWirePasses.atomLength_sq D root
  have cupV := wireCup_mem_bank_word J iso copy ones
  have host := matrixHostProduct_mem_bank_word J wire (Mi.adjoint_mem cupV)
  obtain ⟨Q, s, sLive, qRead⟩ := projection
  have included : Q.table.map P.field.complexEmbedding =
      P.field.complexEmbedding s • (K * (B * Bᴴ) * Kᴴ) := by
    rw [D.uniformAtomChart_projection root rankOne uniform]
    exact qRead
  have enter : B ∈ R.currentCodeMapBank word word charge charge H K := by
    refine ⟨Q, s, sLive, ?_⟩
    change _ = _ • (K * B * (K * B)ᴴ)
    rw [included, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have exit : Bᴴ ∈ R.currentCodeMapBank word word charge charge K H := by
    refine ⟨Q, s, sLive, ?_⟩
    change _ = _ • ((K * B) * Bᴴ * Kᴴ)
    rw [included]
    simp only [Matrix.mul_assoc]
  have kIso : Kᴴ * K = 1 := orderedProductChart_isometry J J iso iso
  have inIso := orderedProductChart_isometry K K kIso kIso
  have bIso : Bᴴ * B = 1 := D.uniformAtomChart_isometry root rankOne uniform
  have hIso : Hᴴ * H = 1 := by
    change (K * B)ᴴ * (K * B) = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Kᴴ, kIso, Matrix.one_mul, bIso]
  have first : B ⊗ₖ B ∈ R.currentCodeMapBank (Fin.append word word) (Fin.append word word)
      (Fin.append charge charge) (Fin.append charge charge) (orderedProductChart H H)
      (orderedProductChart K K) := R.currentCodeMapBank_parallel enter enter
  have paid := R.currentCodeMapBank_series (B := K) (by convert kIso)
    (R.currentCodeMapBank_series (B := orderedProductChart K K) (by convert inIso) first host) exit
  have hostRead : M * (B ⊗ₖ B) = α⁻¹ • (B * Δᴴ) := normalizedFineCodeMultiplication_read D root
  have productRead : Bᴴ * (M * (B ⊗ₖ B)) = α⁻¹ • Δᴴ := by
    rw [hostRead, Matrix.mul_smul, ← Matrix.mul_assoc, bIso, Matrix.one_mul]
  change Bᴴ * (M * (B ⊗ₖ B)) ∈ _ at paid
  rw [productRead] at paid
  have paidAdj := Mi.adjoint_mem paid
  refine ⟨?_, ?_, ?_⟩
  · have h := R.currentCodeMapBank_series (B := K) (by convert kIso) enter exit
    rwa [bIso] at h
  · have toAtoms := R.currentCodeMapBank_series (B := K) (by convert kIso) cupV exit
    have h := R.currentCodeMapBank_series (B := H) (by convert hIso) toAtoms paidAdj
    have cupCol : (coordinateCupColumn : Matrix (I × I) Unit ℂ) =
        SymPlGH.Paper.CableOfPassage.identityColumn I := by
      ext ⟨x, y⟩ w
      rfl
    have read : (α⁻¹ • Δᴴ)ᴴ * (Bᴴ * (coordinateCupColumn : Matrix (I × I) Unit ℂ)) =
        coordinateCupColumn := by
      rw [cupCol, SymPlGH.Paper.LabelWirePasses.identityColumn_atoms D root, Matrix.mul_smul,
        ← Matrix.mul_assoc, bIso, Matrix.one_mul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_inv₀,
        αReal, inv_mul_cancel₀ αLive, one_smul]
      exact LabelWireRigidity.copy_mul_ones (Fin D.blockCount)
    rwa [read] at h
  · have h := R.currentCodeMapBank_series (B := H) (by convert hIso) paid paidAdj
    have read : (α⁻¹ • Δᴴ)ᴴ * (α⁻¹ • Δᴴ) = ((D.size root : ℕ) : ℂ)⁻¹ • (Δ * Δᴴ) := by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, star_inv₀, αReal, ← mul_inv, αSq]
    rw [read] at h
    exact ResiduePalette.currentCodeMapBank_of_invNatSmul (D.size_pos root).ne' h

end Word

section Passes

variable {A : NativePacketCut R P.field.complexEmbedding w p X} {J : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ}

local notation "pair" => orderedProductChart J J
local notation "bank" => R.currentCodeMapBank word word charge charge pair pair

/-- **Corollary 13.8(a) for a label wire on a string, closed under conjugation.** For the least
realisable expectation `E` of Theorem 13.6, with its split model `D` and the atom `root` whose
projection fixes `1`, the passage applied to both factors of `V ⊗ V` restricts, through the atom
chart, to a realisable passage `f` of the label wire of `V` through the wire, and the basis vector of
the label `root` passes unchanged. The mirror data `Mi` make adjoints of realisable maps realisable. -/
theorem exists_labelCodePassage_word [Nonempty X] (iso : Jᴴ * J = 1)
    (inhabited : Nonempty I)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank u u κ κ J J)
    (copy : copyingTensor I ∈ R.currentCodeMapBank u word κ charge J pair)
    (ones : (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) ∈
      R.currentCodeMapBank Fin.elim0 u 0 κ emptyPacketChart J)
    (conjugate : ∀ Y, Y ∈ bank → Y.map (starRingEnd ℂ) ∈ bank)
    (finite : FiniteLinesAt R word word charge charge)
    (Mi : BankAdjointData R) (W : LabelWordPassage A u κ J) :
    ∃ E, SupportedAnchoredExpectation (I := I) R word charge pair E ∧
      (∀ A', SupportedAnchoredExpectation (I := I) R word charge pair A' → E * A' = E ∧ A' * E = E) ∧
      ∃ D : SplitExpectationModel I E, (∀ a, D.multiplicity a = 1) ∧
        (∀ a b, D.size a = D.size b) ∧ D.commutantChannel ∈ bank ∧
        ∃ root : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0) ∧
          let T := successiveCablePassage W.operator W.operator
          let f := restrictToAtoms D root T
          T * (D.uniformAtomChart root ⊗ₖ (1 : Matrix X X ℂ)) =
              ((1 : Matrix X X ℂ) ⊗ₖ D.uniformAtomChart root) * f ∧
            CheckerboardBlockProjections f ∧
            (∀ k, passageBlock f k root = if k = root then 1 else 0) ∧
            f ∈ R.currentCodeMapBank (Fin.append word w) (Fin.append w word) (Fin.append charge p)
              (Fin.append p charge) (orderedProductChart (pair * D.uniformAtomChart root) A.chart)
              (orderedProductChart A.chart (pair * D.uniformAtomChart root)) := by
  have := inhabited
  have cup := wireCup_mem_bank_word J iso copy ones
  have cap : cupIᴴ ∈ R.currentCodeMapBank word Fin.elim0 charge 0 pair emptyPacketChart :=
    Mi.adjoint_mem cup
  obtain ⟨E, actual, common, transpose, D, one, size, placed, root, vac, _⟩ :=
    exists_supportedFineUniformCode_labels_of_conjugate_word J iso inhabited wire cup cap conjugate
      finite ⟨1, expectation_ofWire_word J wire⟩
  have uniform : ∀ a, D.size a = D.size root := fun a => size a root
  refine ⟨E, actual, common, D, one, size, placed, root, vac, ?_⟩
  intro T f
  set Q := D.commutantChannel
  have proj : IsOrthProjection Q := ⟨D.commutantChannel_idempotent.eq, D.commutantChannel_hermitian⟩
  have rays := W.finitePowerRays_transportedProjection Mi iso wire finite placed
  have hB := successiveCable_conj_projection (I := I) W.blocks proj (vector_identity_fixed D)
    (by exact rays)
  obtain ⟨conj, proj', _, traceEq⟩ := hB
  set Q' := transportedProjection (mirrorCable T) Q
  have bankQ' : Q' ∈ bank := W.transportedProjection_mem_bank Mi iso wire placed
  have choi := adjacentChoiOperator_four Q'
  obtain ⟨herm, idem, kraus, ident, unif⟩ :=
    SymPlGH.Paper.TransportedCommutant.transportedCommutant_expectation
      D one size W.blocks proj' conj actual.uniform _ choi
  have nI : Fintype.card I ≠ 0 := Fintype.card_ne_zero
  have nd : D.blockCount ≠ 0 := by
    intro z; exact (Fin.elim0 (z ▸ root))
  have turn : ∀ Y, Y ∈ bank → adjacentChoiOperator Y ∈ bank := fun Y hY =>
    adjacentChoi_mem_bank_word J iso wire cup cap hY
  have member : adjacentChoiOperator (adjacentChoiOperator (adjacentChoiOperator Q')) ∈ bank :=
    turn _ (turn _ (turn _ bankQ'))
  have mem := ratio_smul_mem_bank member nI nd
  have anchored : SupportedAnchoredExpectation (I := I) R word charge pair
      (((Fintype.card I : ℂ) / (D.blockCount : ℂ)) • adjacentChoiOperator
        (adjacentChoiOperator (adjacentChoiOperator Q'))) :=
    ⟨mem, herm, idem, kraus, ident, unif⟩
  have equal : Q' = Q := SymPlGH.Paper.TransportedCommutant.transportedCommutant_eq_of_absorbs
    D one size W.blocks proj' conj traceEq transpose _ choi (common _ anchored).1
  rw [equal] at conj
  obtain ⟨tB, blocks, rootRow⟩ :=
    labels_pass_of_transport D root one uniform W.operator W.blocks vac conj
  exact ⟨tB, blocks, rootRow, W.restrictToAtoms_mem_bank Mi iso wire D root one uniform placed⟩

end Passes

end SymPlGH.TwoSorted
