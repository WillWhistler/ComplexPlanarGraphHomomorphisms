module

public import SymPlGH.Problem.Native.NativeBasedCurrentProduct
public import SymPlGH.Problem.Numbered.NumberedCarrierPassage
public import SymPlGH.Problem.Checkerboard.CheckerboardCurrentSourceCube
public import SymPlGH.Core.ProbeExchangeAdjointCopy

/-!
# A bank current used as a carrier on the other shore

The inverse of the original marked opposite passage is a
one-site passage for the other shore's transport. The same
physical cut and occupied current projection are retained.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Core SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side oppositeSide : Bool}
  {colour oppositeColour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}

local notation "host" => neutralChannelWord side
local notation "probe" => (fun _ : Fin 1 => oppositeSide)
local notation "pins" => physicalChannelNumbering colour
local notation "probePins" => singleHostNumbering oppositeColour
local notation "E" => physicalPinChart probePins
local notation "Sources" => PlacedCheckerboardSource R side oppositeSide colour oppositeColour embed
local notation "Mirrors" => PlacedCheckerboardSource R oppositeSide side oppositeColour colour embed

/-- Exchanging shores at the inverse unit gives the genuine
adjoint of the source crossing, in the reversed source bases. -/
theorem checkerboardSourceCrossing_conjTranspose (H : Matrix I I ℂ) :
    checkerboardSourceCrossing Hᴴ = (checkerboardSourceCrossing H)ᴴ := by
  ext ⟨x,z⟩ ⟨y,b⟩
  simp only [checkerboardSourceCrossing, Matrix.of_apply, checkerboardEncoderPhase_apply,
    Matrix.conjTranspose_apply, star_mul, star_star, star_inv₀, star_natCast]
  ring

/-- Take the genuine adjoint on the original marked source
and retain its encoded conjugate scale. -/
def PlacedCheckerboardSource.mirrorSource
    (a : Sources) (control : CheckerboardEncoderControl R side colour embed) : Mirrors where
  matrix := a.matrixᴴ
  hadamard := a.hadamard.conjTranspose
  placed := a.placed.adjoint control.mirror
  scale := Units.map control.conjugate.toMonoidHom a.scale
  read := by
    rw [a.placed.table_map_adjoint control.mirror embed control.edge control.left control.right, a.read,
      checkerboardSourceCrossing_conjTranspose, Matrix.conjTranspose_smul, ← control.compatible]
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

variable [Nonempty I] (C : NativeUniformCodeModel R side colour embed)
  {root : Fin C.split.blockCount} {classes : Setoid I}

local notation "Atom" => Fin C.split.blockCount
local notation "cross[" v "]" => checkerboardSourceCrossing (PlacedCheckerboardSource.matrix v)

/-- An actual based current supplies the old-word passage used
on the exchanged shore. The source cube uses the genuine
mirrors of the two original sources. -/
theorem NativeUniformCodeModel.exists_bankCurrent_asOldPassage_withBlocks
    (control : CheckerboardEncoderControl R side colour embed)
    (probeComplete : ∀ a, shoreSide a = oppositeSide → a ∈ Set.range oppositeColour)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    (finiteSite : (ResidueBoundaryGadget.rays R host).Finite)
    (size : ℕ) (sizeLive : 0 < size)
    (sizes : ∀ i, (matrixAverageClass classes i).card = size)
    (average : C.split.codeAtom root = (matrixClassAverage classes).map Complex.ofReal)
    (M : NativeBasedCurrentPlacement C root classes)
    (p : Equiv.Perm Atom)
    (atoms : ∀ a, M.representative * C.split.codeAtom a * M.representativeᴴ = C.split.codeAtom (p a))
    (a b : Sources)
    (identity : MarkedRectangularOperator R probe probe 0 0) (e : P.field.Kˣ)
    (readE : identity.table.map embed = embed (e : P.field.K) • (E * Eᴴ)) :
    let J := C.carriedAtomProbeChart M.representative root
    let own := checkerboardCurrentOppositePassage (Real.sqrt (Fintype.card I : ℝ) : ℂ) J
    let opposite := restrictProbePassage J (mixedProbePassage cross[a] cross[b])
    ∃ old : NativeOldWordPassage R oppositeSide oppositeColour embed host Atom,
      old.chart = C.physicalCarriedAtomChart M.representative root ∧
      old.passage = oppositeᴴ ∧
      OldCarrierSourceCube old.passage own cross[a.mirrorSource control] cross[b.mirrorSource control] ∧
      CheckerboardBlockProjections opposite := by
  intro J own opposite
  let scale : ℂ := Real.sqrt (Fintype.card I : ℝ)
  let F := leftKrausFactor M.representative (C.codeAtomMatrix.submatrix Prod.swap id)
  have jIso : Jᴴ * J = 1 := C.carriedAtomProbeChart_isometry M.representative M.iso M.coiso root
  obtain ⟨slides,blocks,placed,numbered⟩ := C.checkerboard_mixed_source_restriction control a.hadamard b.hadamard
    finite F Nat.one_pos M.channel (C.carriedCurrent_absorption M.representative)
    J jIso (C.carriedCurrent_fullRank root M.representative M.iso M.coiso).2
    a.placed b.placed identity M.projector a.scale b.scale e M.projectorScale
    a.read b.read readE M.projectorRead
  let s : P.field.Kˣ := (control.wireScale^2 * a.scale * b.scale) * (e * M.projectorScale)
  let K := C.physicalCarriedAtomChart M.representative root
  have numberedRead :
      (placed.table.submatrix (returnAppendPins pins probePins) (returnAppendPins probePins pins)).map embed =
        embed (s : P.field.K) • transportCodePassage J opposite := by
    simpa only [physicalChannelNumbering_append, Units.val_mul, Units.val_pow_eq_pow_val, s, opposite]
      using numbered
  have placedRead : placed.table.map embed = embed (s : P.field.K) •
      (orderedProductChart K E * opposite * (orderedProductChart E K)ᴴ) :=
    placed.table_map_numberedCarrierPassage probePins pins (singleHostNumbering_complete _ probeComplete)
      (physicalChannelNumbering_complete _ control.complete) embed J opposite s numberedRead
  let turned := placed.adjoint control.mirror
  let mate : MarkedRectangularOperator R (Fin.append host probe) (Fin.append probe host) 0 0 :=
    turned.castWordsAndCurrents rfl rfl
      (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
  have mateRead : mate.table.map embed = embed (control.conjugate (s : P.field.K)) •
      (orderedProductChart E K * oppositeᴴ * (orderedProductChart K E)ᴴ) := by
    rw [show mate.table = turned.table from table_castWordsAndCurrents _ _ _ _ _]
    change (placed.adjoint control.mirror).table.map embed = _
    rw [placed.table_map_adjoint control.mirror embed control.edge control.left control.right, placedRead,
      Matrix.conjTranspose_smul, ← control.compatible]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have chartIso : Kᴴ * K = 1 := by
    change (physicalPinChart pins * J)ᴴ * (physicalPinChart pins * J) = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Jᴴ,
      ← Matrix.mul_assoc (physicalPinChart pins)ᴴ (physicalPinChart pins),
      physicalPinChart_isometry, Matrix.one_mul, jIso]
  have oppositeBlocks : CheckerboardBlockProjections opposite := blocks
  obtain ⟨oIso,oCoiso⟩ := oppositeBlocks.unitary
  let old : NativeOldWordPassage R oppositeSide oppositeColour embed host Atom := {
    chart := K
    chartIso := chartIso
    wire := M.projector
    wireScale := M.projectorScale
    wireRead := M.projectorRead
    passage := oppositeᴴ
    iso := by rw [Matrix.conjTranspose_conjTranspose, oCoiso]
    coiso := by rw [Matrix.conjTranspose_conjTranspose, oIso]
    copyNatural := secondProbeExchange_adjoint_copyNatural opposite oIso oCoiso
      ((matrixPassNatural_copyProduct_iff opposite).2 oppositeBlocks.rowProduct) oppositeBlocks.rowSum
    placed := mate
    passageScale := Units.map control.conjugate.toMonoidHom s
    passageRead := mateRead }
  refine ⟨old,rfl,rfl,?_,oppositeBlocks⟩
  obtain ⟨chartRight,_,range⟩ := C.carriedAtomProbeChart_sameLiftRange_of_components root finiteSite
    M.representative M.iso p atoms classes size sizeLive sizes average M.componentPermutation M.components
  have cube := checkerboard_current_source_cube a.hadamard b.hadamard scale J opposite own slides chartRight
    (checkerboardCurrentOppositePassage_chart scale J chartRight range)
  change successiveCablePassage oppositeᴴᴴ own * (cross[a.mirrorSource control] ⊗ₖ (1 : Matrix Atom Atom ℂ)) =
    ((1 : Matrix Atom Atom ℂ) ⊗ₖ cross[b.mirrorSource control]) * successiveCablePassage own oppositeᴴᴴ
  rw [Matrix.conjTranspose_conjTranspose]
  have mirrors (v : Sources) : cross[v.mirrorSource control] = cross[v]ᴴ :=
    checkerboardSourceCrossing_conjTranspose v.matrix
  rw [mirrors a, mirrors b]
  have aIso := (checkerboardSourceCrossing_unitary a.hadamard).2
  have bIso := (checkerboardSourceCrossing_unitary b.hadamard).1
  let idAtom : Matrix Atom Atom ℂ := 1
  calc
    _ = ((idAtom ⊗ₖ cross[b]ᴴ) * (idAtom ⊗ₖ cross[b])) *
        (successiveCablePassage opposite own * (cross[a]ᴴ ⊗ₖ idAtom)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, bIso, Matrix.one_kronecker_one, Matrix.one_mul]
    _ = (idAtom ⊗ₖ cross[b]ᴴ) *
        ((successiveCablePassage own opposite * (cross[a] ⊗ₖ idAtom)) * (cross[a]ᴴ ⊗ₖ idAtom)) := by
      rw [Matrix.mul_assoc (idAtom ⊗ₖ cross[b]ᴴ), ← Matrix.mul_assoc (idAtom ⊗ₖ cross[b]),
        ← cube]
    _ = _ := by
      rw [Matrix.mul_assoc (successiveCablePassage own opposite), ← Matrix.mul_kronecker_mul,
        aIso, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]

/-- An actual based current supplies the old-word passage used
on the exchanged shore. The source cube uses the genuine
mirrors of the two original sources. -/
theorem NativeUniformCodeModel.exists_bankCurrent_asOldPassage
    (control : CheckerboardEncoderControl R side colour embed)
    (probeComplete : ∀ a, shoreSide a = oppositeSide → a ∈ Set.range oppositeColour)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    (finiteSite : (ResidueBoundaryGadget.rays R host).Finite)
    (size : ℕ) (sizeLive : 0 < size)
    (sizes : ∀ i, (matrixAverageClass classes i).card = size)
    (average : C.split.codeAtom root = (matrixClassAverage classes).map Complex.ofReal)
    (M : NativeBasedCurrentPlacement C root classes)
    (p : Equiv.Perm Atom)
    (atoms : ∀ a, M.representative * C.split.codeAtom a * M.representativeᴴ = C.split.codeAtom (p a))
    (a b : Sources)
    (identity : MarkedRectangularOperator R probe probe 0 0) (e : P.field.Kˣ)
    (readE : identity.table.map embed = embed (e : P.field.K) • (E * Eᴴ)) :
    let J := C.carriedAtomProbeChart M.representative root
    let own := checkerboardCurrentOppositePassage (Real.sqrt (Fintype.card I : ℝ) : ℂ) J
    let opposite := restrictProbePassage J (mixedProbePassage cross[a] cross[b])
    ∃ old : NativeOldWordPassage R oppositeSide oppositeColour embed host Atom,
      old.chart = C.physicalCarriedAtomChart M.representative root ∧
      old.passage = oppositeᴴ ∧
      OldCarrierSourceCube old.passage own cross[a.mirrorSource control] cross[b.mirrorSource control] := by
  intro J own opposite
  obtain ⟨old,chart,read,cube,_⟩ := C.exists_bankCurrent_asOldPassage_withBlocks control probeComplete
    finite finiteSite size sizeLive sizes average M p atoms a b identity e readE
  exact ⟨old,chart,read,cube⟩

end SymPlGH.TwoSorted
