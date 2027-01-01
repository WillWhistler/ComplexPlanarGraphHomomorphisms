module

public import SymPlGH.Problem.Native.NativeBasedCurrentProduct
public import SymPlGH.Problem.Native.NativeCurrentOwnProduct
public import SymPlGH.Problem.Native.NativeCurrentProductPassage
public import SymPlGH.Problem.Native.NativeProbePlacement
public import SymPlGH.Problem.Native.NativeCurrentBankSupport
public import SymPlGH.Problem.Native.NativeBasedCurrentOpposite
public import SymPlGH.Core.RestrictedMixedProbeCable
public import SymPlGH.Core.RestrictedProbePassageUnitary
public import SymPlGH.Core.ProbeHalfBraidRangeChart
public import SymPlGH.Core.MixedProbeCableUnitary

/-!
# The two product squares in the chosen bank chart

The output's change of chart carries the two original
passages. Applying it after the normalized coisometry
preserves both squares and their genuine adjoints. The
same holds for the passage of every code through the strand,
restricted to the bank charts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Core SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

local notation "Id" => (1 : Matrix I I ℂ)
local notation "δ" => coordinateCopy (C := I)
local notation "μ" => (matrixHostProductMatrix : Matrix (I × I) ((I × I) × (I × I)) ℂ)

/-- The two lifts which read the own passage carry an
occupied unitary change of chart on the same physical host. -/
theorem currentOwnPassage_chartChange (s : ℂ)
    (J K : Matrix (I × I) G ℂ) (U : Matrix G G ℂ)
    (chart : K * U = J) (coiso : U * Uᴴ = 1) :
    checkerboardCurrentOppositePassage s K * (Id ⊗ₖ U) =
      (U ⊗ₖ Id) * checkerboardCurrentOppositePassage s J := by
  have leftRead (V : Matrix (I × I) G ℂ) :
      checkerboardCurrentLeftChart s V = s • (μ * (δ ⊗ₖ V)) := by
    calc
      _ = s • checkerboardCurrentLeftChart 1 V := by simp [checkerboardCurrentLeftChart]
      _ = _ := congrArg (s • ·) (matrixHostProduct_coordinateCopy_left V).symm
  have rightRead (V : Matrix (I × I) G ℂ) :
      checkerboardCurrentRightChart s V = s • (μ * (V ⊗ₖ δ)) := by
    calc
      _ = s • checkerboardCurrentRightChart 1 V := by simp [checkerboardCurrentRightChart]
      _ = _ := congrArg (s • ·) (matrixHostProduct_coordinateCopy_right V).symm
  have left : checkerboardCurrentLeftChart s K * (Id ⊗ₖ U) = checkerboardCurrentLeftChart s J := by
    rw [leftRead K, leftRead J, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      chart, Matrix.mul_one]
  have right : checkerboardCurrentRightChart s K * (U ⊗ₖ Id) = checkerboardCurrentRightChart s J := by
    rw [rightRead K, rightRead J, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      chart, Matrix.mul_one]
  have unit : (U ⊗ₖ Id) * (U ⊗ₖ Id)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      coiso, Matrix.mul_one, Matrix.one_kronecker_one]
  unfold checkerboardCurrentOppositePassage
  rw [Matrix.mul_assoc, left, ← right, Matrix.conjTranspose_mul]
  simp only [← Matrix.mul_assoc (U ⊗ₖ Id), unit, Matrix.one_mul]

omit [Fintype I] [DecidableEq I] in
/-- Restricting the same ambient cable commutes with an
occupied unitary change of chart. -/
theorem currentOppositePassage_chartChange {X E : Type} [Fintype X] [Fintype E] [DecidableEq E]
    (B : Matrix (X × E) (E × X) ℂ)
    (J K : Matrix X G ℂ) (U : Matrix G G ℂ)
    (chart : K * U = J) (coiso : U * Uᴴ = 1) :
    restrictProbePassage K B * ((1 : Matrix E E ℂ) ⊗ₖ U) =
      (U ⊗ₖ (1 : Matrix E E ℂ)) * restrictProbePassage J B := by
  rw [matrixCarrierNaturality_iff_block]
  intro a b
  simp only [restrictProbePassage_block]
  rw [← chart, Matrix.conjTranspose_mul]
  simp only [← Matrix.mul_assoc U, coiso, Matrix.one_mul, Matrix.mul_assoc]

omit [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G] in
/-- Natural carrier maps compose on each physical host block. -/
theorem compose_carrier_maps
    {X Y Z E : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype E] [DecidableEq E]
    (A : Matrix (X × E) (E × X) ℂ) (B : Matrix (Y × E) (E × Y) ℂ)
    (C : Matrix (Z × E) (E × Z) ℂ) (M : Matrix Y X ℂ) (N : Matrix Z Y ℂ)
    (first : B * ((1 : Matrix E E ℂ) ⊗ₖ M) = (M ⊗ₖ (1 : Matrix E E ℂ)) * A)
    (second : C * ((1 : Matrix E E ℂ) ⊗ₖ N) = (N ⊗ₖ (1 : Matrix E E ℂ)) * B) :
    C * ((1 : Matrix E E ℂ) ⊗ₖ (N * M)) = ((N * M) ⊗ₖ (1 : Matrix E E ℂ)) * A := by
  rw [matrixCarrierNaturality_iff_block] at first second ⊢
  intro a b
  rw [← Matrix.mul_assoc, second, Matrix.mul_assoc, first, ← Matrix.mul_assoc]

namespace NativeUniformCodeModel

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} [Nonempty I]
  {side oppositeSide : Bool} {colour oppositeColour : I ↪ (Fin l ⊕ Fin r)}
  {embed : P.field.K →+* ℂ} (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "A₀" => C.split.codeAtom
local notation "host" => neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour
local notation "oppositeSite" => (fun _ : Fin 1 => oppositeSide)
local notation "oppositeChart" => physicalPinChart (singleHostNumbering oppositeColour)
local notation "η" => (1 : I → ℂ)
local notation "SourceCrossing" => PlacedCheckerboardSource R side oppositeSide colour oppositeColour embed

variable {root : Fin C.split.blockCount} {classes : Setoid I}

omit [Fintype G] [DecidableEq G] in
/-- Same-shore multiplication and its adjoint intertwine the
own passages in the selected output coordinates. -/
theorem bankCurrentProduct_own
    (finite : (ResidueBoundaryGadget.rays R host).Finite)
    (line : A₀ root *ᵥ η = η)
    (size : ℕ) (live : 0 < size)
    (sizes : ∀ i, (matrixAverageClass classes i).card = size)
    (average : A₀ root = (matrixClassAverage classes).map Complex.ofReal)
    (M N Product T : NativeBasedCurrentPlacement C root classes)
    (product : Product.representative = M.representative * N.representative)
    (same : Product.occupiedRange = T.occupiedRange)
    (p q : Equiv.Perm Atom)
    (pAtoms : ∀ a, M.representative * A₀ a * M.representativeᴴ = A₀ (p a))
    (qAtoms : ∀ a, N.representative * A₀ a * N.representativeᴴ = A₀ (q a)) :
    let scale : ℂ := Real.sqrt (Fintype.card I : ℝ)
    let J := C.carriedAtomProbeChart Product.representative root
    let K := C.carriedAtomProbeChart T.representative root
    let U := Kᴴ * J
    let R₁₂ := U * permutedAtomProduct q
    let first := checkerboardCurrentOppositePassage scale (C.carriedAtomProbeChart M.representative root)
    let second := checkerboardCurrentOppositePassage scale (C.carriedAtomProbeChart N.representative root)
    let target := checkerboardCurrentOppositePassage scale K
    let input := successiveCarrierPassage first second
    target * (Id ⊗ₖ R₁₂) = (R₁₂ ⊗ₖ Id) * input ∧
      input * (Id ⊗ₖ R₁₂ᴴ) = (R₁₂ᴴ ⊗ₖ Id) * target := by
  intro scale J K U R₁₂ first second target input
  obtain ⟨chart,iso,coiso,_,_,_,_⟩ := Product.chartChange_sameRange T line same
  change K * U = J at chart
  change Uᴴ * U = 1 at iso
  change U * Uᴴ = 1 at coiso
  have inverseChart : J * Uᴴ = K := by rw [← chart, Matrix.mul_assoc, coiso, Matrix.mul_one]
  let actual := checkerboardCurrentOppositePassage scale J
  obtain ⟨forward,backward⟩ := C.carriedCurrentProduct_own root finite M.representative N.representative
    M.iso N.iso p q pAtoms qAtoms classes size live sizes average M.componentPermutation N.componentPermutation
    M.components N.components
  rw [← product] at forward backward
  have comparison := currentOwnPassage_chartChange scale J K U chart coiso
  have backwards := currentOwnPassage_chartChange scale K J Uᴴ inverseChart
    (by rw [Matrix.conjTranspose_conjTranspose, iso])
  refine ⟨compose_carrier_maps input actual target (permutedAtomProduct q) U forward comparison,?_⟩
  rw [show R₁₂ = U * permutedAtomProduct q from rfl, Matrix.conjTranspose_mul]
  exact compose_carrier_maps target actual input Uᴴ (permutedAtomProduct q)ᴴ backwards backward

local notation "cross[" v "]" => checkerboardSourceCrossing (PlacedCheckerboardSource.matrix v)

omit [Fintype G] [DecidableEq G] in
private theorem bankCurrent_oppositeRestriction
    (control : CheckerboardEncoderControl R side colour embed)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    (M : NativeBasedCurrentPlacement C root classes)
    (a b : SourceCrossing)
    (E : MarkedRectangularOperator R oppositeSite oppositeSite 0 0) (e : P.field.Kˣ)
    (readE : E.table.map embed = embed (e : P.field.K) • (oppositeChart * oppositeChartᴴ)) :
    let J := C.carriedAtomProbeChart M.representative root
    let B := mixedProbePassage cross[a] cross[b]
    let T := restrictProbePassage J B
    (∀ u v, passageBlock B u v * J = J * passageBlock T u v) ∧ CheckerboardBlockProjections T := by
  intro J B T
  let F := leftKrausFactor M.representative (C.codeAtomMatrix.submatrix Prod.swap id)
  obtain ⟨slides,blocks,_⟩ := C.checkerboard_mixed_source_restriction control a.hadamard b.hadamard
    finite F Nat.one_pos M.channel (C.carriedCurrent_absorption M.representative)
    J (C.carriedAtomProbeChart_isometry M.representative M.iso M.coiso root)
    (C.carriedCurrent_fullRank root M.representative M.iso M.coiso).2
    a.placed b.placed E M.projector a.scale b.scale e M.projectorScale a.read b.read readE M.projectorRead
  exact ⟨slides,blocks⟩

set_option maxHeartbeats 500000 in
omit [Fintype G] [DecidableEq G] in
/-- The two real source paths share their middle source. The
product and its adjoint intertwine the corresponding
opposite passages in the chosen bank chart. -/
theorem bankCurrentProduct_opposite
    (control : CheckerboardEncoderControl R side colour embed)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    (line : A₀ root *ᵥ η = η)
    (M N Product T : NativeBasedCurrentPlacement C root classes)
    (product : Product.representative = M.representative * N.representative)
    (same : Product.occupiedRange = T.occupiedRange)
    (q : Equiv.Perm Atom)
    (qAtoms : ∀ a, N.representative * A₀ a * N.representativeᴴ = A₀ (q a))
    (a b c : SourceCrossing)
    (E : MarkedRectangularOperator R oppositeSite oppositeSite 0 0) (e : P.field.Kˣ)
    (readE : E.table.map embed = embed (e : P.field.K) • (oppositeChart * oppositeChartᴴ)) :
    let J := C.carriedAtomProbeChart Product.representative root
    let K := C.carriedAtomProbeChart T.representative root
    let U := Kᴴ * J
    let R₁₂ := U * permutedAtomProduct q
    let first := restrictProbePassage (C.carriedAtomProbeChart M.representative root) (mixedProbePassage cross[a] cross[b])
    let second := restrictProbePassage (C.carriedAtomProbeChart N.representative root) (mixedProbePassage cross[b] cross[c])
    let target := restrictProbePassage K (mixedProbePassage cross[a] cross[c])
    let input := successiveCarrierPassage first second
    target * (Id ⊗ₖ R₁₂) = (R₁₂ ⊗ₖ Id) * input ∧
      input * (Id ⊗ₖ R₁₂ᴴ) = (R₁₂ᴴ ⊗ₖ Id) * target := by
  intro J K U R₁₂ first second target input
  obtain ⟨chart,iso,coiso,_,_,_,_⟩ := Product.chartChange_sameRange T line same
  change K * U = J at chart
  change Uᴴ * U = 1 at iso
  change U * Uᴴ = 1 at coiso
  have inverseChart : J * Uᴴ = K := by rw [← chart, Matrix.mul_assoc, coiso, Matrix.mul_one]
  obtain ⟨left,lBlocks⟩ := C.bankCurrent_oppositeRestriction control finite M a b E e readE
  obtain ⟨right,rBlocks⟩ := C.bankCurrent_oppositeRestriction control finite N b c E e readE
  obtain ⟨out,outBlocks⟩ := C.bankCurrent_oppositeRestriction control finite Product a c E e readE
  let actual := restrictProbePassage J (mixedProbePassage cross[a] cross[c])
  have resolution := passageBlock_rowResolution cross[b] (checkerboardSourceCrossing_unitary b.hadamard).2
    (checkerboardSourceCrossing_block_hermitian b.matrix)
  change ∀ u v, passageBlock (mixedProbePassage cross[a] cross[c]) u v *
      C.carriedAtomProbeChart Product.representative root =
    C.carriedAtomProbeChart Product.representative root * passageBlock actual u v at out
  rw [product] at out
  have natural := C.carriedCurrentProduct_opposite root M.representative N.representative q
    M.iso M.coiso N.iso N.coiso qAtoms cross[a] cross[b] cross[c] resolution first second actual left right out
  have unit := successiveCarrierPassage_unitary first second lBlocks.unitary.1 lBlocks.unitary.2
    rBlocks.unitary.1 rBlocks.unitary.2
  have naturalInv := carrierMap_adjoint input actual (permutedAtomProduct q) natural
    unit.2 outBlocks.unitary.1
  let B := mixedProbePassage cross[a] cross[c]
  have comparison := currentOppositePassage_chartChange B J K U chart coiso
  have backwards := currentOppositePassage_chartChange B K J Uᴴ inverseChart
    (by rw [Matrix.conjTranspose_conjTranspose, iso])
  refine ⟨compose_carrier_maps input actual target (permutedAtomProduct q) U natural comparison,?_⟩
  rw [show R₁₂ = U * permutedAtomProduct q from rfl, Matrix.conjTranspose_mul]
  exact compose_carrier_maps target actual input Uᴴ (permutedAtomProduct q)ᴴ backwards naturalInv

section Codes

variable {b : ℕ} {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {probe : Fin b → Bool}
  {Jp : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ}

omit [Fintype G] [DecidableEq G] in
/-- A code passes a bank current: the matrix cable of an actual probe placement of the code through
the strand keeps the range of the carried atom chart of the current, and its restriction is unitary. -/
theorem bankCurrent_codeRestriction
    (control : CheckerboardEncoderControl R side colour embed)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    (M : NativeBasedCurrentPlacement C root classes) (V : NativeProbePlacement R colour embed side probe Jp) :
    let J := C.carriedAtomProbeChart M.representative root
    let T := restrictProbePassage J V.matrixPassage
    (∀ u v, passageBlock V.matrixPassage u v * J = J * passageBlock T u v) ∧ Tᴴ * T = 1 ∧ T * Tᴴ = 1 := by
  intro J T
  have complete := control.complete
  have e (i j) := embed.injective ((control.edge i j).trans (control.compatible _).symm)
  have lft (m i) := embed.injective ((control.left m i).trans (control.compatible _).symm)
  have rgt (m i) := embed.injective ((control.right m i).trans (control.compatible _).symm)
  obtain ⟨L, lRead⟩ := V.exists_nativeMatrixProbe complete control.wire control.wireScale control.readWire
  have lLive := V.matrixPlacementScale_ne_zero control.wireScale.ne_zero
  have image := V.matrixProbe_image_saturated C complete finite
    (leftKrausFactor M.representative (C.codeAtomMatrix.submatrix Prod.swap id)) Nat.one_pos M.channel
    (C.carriedCurrent_absorption M.representative) L _ lLive lRead control.mirror control.conjugate
    control.compatible e lft rgt
  have chart := (C.carriedCurrent_fullRank root M.representative M.iso M.coiso).2
  have vIso := C.carriedAtomProbeChart_isometry M.representative M.iso M.coiso root
  have keeps := mixedProbePassage_restrict_keeps _ _ chart V.passage V.passage image
  have unitary := (mixedProbePassage_unitary V.passage V.passage V.iso V.coiso V.iso V.coiso).1
  exact ⟨restrictProbePassage_block_slide J vIso _ keeps, restrictProbePassage_unitary J vIso _ unitary keeps⟩

omit [Fintype G] [DecidableEq G] in
/-- **Products pass the codes** (for Lemma 14.13): the product of two bank currents and its
adjoint intertwine the passages of every code with an actual probe placement through the strand. -/
theorem bankCurrentProduct_code
    (control : CheckerboardEncoderControl R side colour embed)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    (line : A₀ root *ᵥ η = η)
    (M N Product T : NativeBasedCurrentPlacement C root classes)
    (product : Product.representative = M.representative * N.representative)
    (same : Product.occupiedRange = T.occupiedRange)
    (q : Equiv.Perm Atom)
    (qAtoms : ∀ a, N.representative * A₀ a * N.representativeᴴ = A₀ (q a))
    (V : NativeProbePlacement R colour embed side probe Jp) :
    let J := C.carriedAtomProbeChart Product.representative root
    let K := C.carriedAtomProbeChart T.representative root
    let U := Kᴴ * J
    let R₁₂ := U * permutedAtomProduct q
    let first := restrictProbePassage (C.carriedAtomProbeChart M.representative root) V.matrixPassage
    let second := restrictProbePassage (C.carriedAtomProbeChart N.representative root) V.matrixPassage
    let target := restrictProbePassage K V.matrixPassage
    let input := successiveCarrierPassage first second
    target * ((1 : Matrix D D ℂ) ⊗ₖ R₁₂) = (R₁₂ ⊗ₖ (1 : Matrix D D ℂ)) * input ∧
      input * ((1 : Matrix D D ℂ) ⊗ₖ R₁₂ᴴ) = (R₁₂ᴴ ⊗ₖ (1 : Matrix D D ℂ)) * target := by
  intro J K U R₁₂ first second target input
  obtain ⟨chart,iso,coiso,_,_,_,_⟩ := Product.chartChange_sameRange T line same
  change K * U = J at chart
  change Uᴴ * U = 1 at iso
  change U * Uᴴ = 1 at coiso
  have inverseChart : J * Uᴴ = K := by rw [← chart, Matrix.mul_assoc, coiso, Matrix.mul_one]
  obtain ⟨lSlide, lIso, lCoiso⟩ := C.bankCurrent_codeRestriction control finite M V
  obtain ⟨rSlide, rIso, rCoiso⟩ := C.bankCurrent_codeRestriction control finite N V
  obtain ⟨oSlide, oIso, _⟩ := C.bankCurrent_codeRestriction control finite Product V
  let actual := restrictProbePassage J V.matrixPassage
  have middle := passageBlock_rowResolution V.passage V.coiso V.hermitian_block
  change ∀ u v, passageBlock (mixedProbePassage V.passage V.passage) u v *
      C.carriedAtomProbeChart Product.representative root =
    C.carriedAtomProbeChart Product.representative root * passageBlock actual u v at oSlide
  rw [product] at oSlide
  have natural := C.carriedCurrentProduct_opposite root M.representative N.representative q
    M.iso M.coiso N.iso N.coiso qAtoms V.passage V.passage V.passage middle first second actual
    lSlide rSlide oSlide
  have unit := successiveCarrierPassage_unitary first second lIso lCoiso rIso rCoiso
  have inverse := matrixCarrierNaturality_inverse input actual (permutedAtomProduct q) natural
    unit.2 oIso
  unfold MatrixPassNatural at inverse
  have naturalInv : input * ((1 : Matrix D D ℂ) ⊗ₖ (permutedAtomProduct q)ᴴ) =
      ((permutedAtomProduct q)ᴴ ⊗ₖ (1 : Matrix D D ℂ)) * actual := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose] using (congrArg Matrix.conjTranspose inverse).symm
  have comparison := currentOppositePassage_chartChange V.matrixPassage J K U chart coiso
  have backwards := currentOppositePassage_chartChange V.matrixPassage K J Uᴴ inverseChart
    (by rw [Matrix.conjTranspose_conjTranspose, iso])
  refine ⟨compose_carrier_maps input actual target (permutedAtomProduct q) U natural comparison, ?_⟩
  rw [show R₁₂ = U * permutedAtomProduct q from rfl, Matrix.conjTranspose_mul]
  exact compose_carrier_maps target actual input Uᴴ (permutedAtomProduct q)ᴴ backwards naturalInv

end Codes

end NativeUniformCodeModel
end SymPlGH.TwoSorted
