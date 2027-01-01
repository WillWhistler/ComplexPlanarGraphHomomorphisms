module

public import SymPlGH.Problem.Marked.MarkedOldCarrierCable
public import SymPlGH.Problem.Native.NativeBasedCurrentOpposite
public import SymPlGH.Problem.Native.NativeCurrentOwnTransport
public import SymPlGH.Problem.Native.NativeCurrentTransportPlacement
public import SymPlGH.Problem.Native.NativeWholeCouponComparison

/-!
# Transport a placed based current and its two passages

The single placed passage of the old word supplies the two-rail
cable. Its restriction retains the marked vacuum, decoder and
both physical passage equations on the same transported current.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Core SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {side oppositeSide : Bool} {colour oppositeColour : I ↪ (Fin l ⊕ Fin r)}
  {embed : P.field.K →+* ℂ} {word : Fin b → Bool}

local notation "Colour" => Fin l ⊕ Fin r
local notation "η" => (1 : I → ℂ)
local notation "host" => neutralChannelWord side
local notation "oppositeSite" => (fun _ : Fin 1 => oppositeSide)
local notation "pins" => physicalChannelNumbering colour
local notation "K" => physicalPinChart pins
local notation "physicalSite[" s "]" => (fun _ : Fin 1 => s)
local notation "siteChart[" c "]" => physicalPinChart (singleHostNumbering c)
local notation "oppositeChart" => physicalPinChart (singleHostNumbering oppositeColour)
local notation "Id" => (1 : Matrix D D ℂ)
local notation "IdI" => (1 : Matrix I I ℂ)
local notation "δ" => coordinateCopy (C := I)
local notation "cable[" A "]" => mixedProbePassage A (oppositeProbePassage A)

variable (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "A₀" => C.split.codeAtom

/-- The native current and its support on the original physical
cut, with the original component permutation and field scale. -/
structure NativeBasedCurrentPlacement (root : Atom) (classes : Setoid I) where
  representative : Matrix I I ℂ
  iso : representativeᴴ * representative = 1
  coiso : representative * representativeᴴ = 1
  unit : representative *ᵥ η = η
  componentPermutation : Equiv.Perm (Quotient classes)
  components : ∀ i j, Quotient.mk classes i ≠ componentPermutation (Quotient.mk classes j) →
    representative i j = 0
  channel : NativeAnchoredChannel R host pins embed (C.carriedCurrentChannel representative)
  projector : MarkedRectangularOperator R host host 0 0
  projectorScale : P.field.Kˣ
  projectorRead : projector.table.map embed = embed (projectorScale : P.field.K) •
    (C.physicalCarriedAtomChart representative root * (C.physicalCarriedAtomChart representative root)ᴴ)

/-- The literal neutral identity and one physical passage of an
old word on its occupied chart. Its COPY equation is stated on
the physical colour indices. -/
structure NativeOldWordPassage (R : ResiduePalette P) (side : Bool) (colour : I ↪ Colour)
    (embed : P.field.K →+* ℂ) (word : Fin b → Bool) (D : Type) [Fintype D] [DecidableEq D] where
  chart : Matrix (Fin b → Colour) D ℂ
  chartIso : chartᴴ * chart = 1
  wire : MarkedRectangularOperator R word word 0 0
  wireScale : P.field.Kˣ
  wireRead : wire.table.map embed = embed (wireScale : P.field.K) • (chart * chartᴴ)
  passage : Matrix (I × D) (D × I) ℂ
  iso : passageᴴ * passage = 1
  coiso : passage * passageᴴ = 1
  copyNatural : let S := secondProbeExchange passage
    MatrixPassNatural (successiveCablePassage S S) S (δ)ᴴ
  placed : MarkedRectangularOperator R (Fin.append word physicalSite[side]) (Fin.append physicalSite[side] word) 0 0
  passageScale : P.field.Kˣ
  passageRead : placed.table.map embed = embed (passageScale : P.field.K) •
    (orderedProductChart siteChart[colour] chart * passage *
      (orderedProductChart chart siteChart[colour])ᴴ)

/-- A named checkerboard source with its original one-site cut
and exact field multiplier. -/
structure PlacedCheckerboardSource (R : ResiduePalette P) (side oppositeSide : Bool)
    (colour oppositeColour : I ↪ Colour) (embed : P.field.K →+* ℂ) where
  matrix : Matrix I I ℂ
  hadamard : matrix.IsHadamard
  placed : MarkedRectangularOperator R (Fin.append physicalSite[oppositeSide] physicalSite[side])
    (Fin.append physicalSite[side] physicalSite[oppositeSide]) 0 0
  scale : P.field.Kˣ
  read : placed.table.map embed = embed (scale : P.field.K) •
    (orderedProductChart siteChart[colour] siteChart[oppositeColour] * checkerboardSourceCrossing matrix *
      (orderedProductChart siteChart[oppositeColour] siteChart[colour])ᴴ)

local notation "OldPassage" => NativeOldWordPassage R side colour embed word D
local notation "SourceCrossing" => PlacedCheckerboardSource R side oppositeSide colour oppositeColour embed
local notation "own[" J "]" => checkerboardCurrentOppositePassage (Real.sqrt (Fintype.card I : ℝ) : ℂ) J
local notation "oppositeCurrent[" J "," S "]" => restrictProbePassage J
  (mixedProbePassage (checkerboardSourceCrossing (PlacedCheckerboardSource.matrix (S false)))
    (checkerboardSourceCrossing (PlacedCheckerboardSource.matrix (S true))))

/-- The exact outcome on the same old word and the original
current charts, with the literal transport and its adjoint. -/
structure NativeWholeCurrentTransport
    (control : CheckerboardEncoderControl R side colour embed)
    (root : Atom) (classes : Setoid I) (input : NativeBasedCurrentPlacement C root classes)
    (old : OldPassage) (opposite : Matrix (D × I) (I × D) ℂ)
    (incoming outgoing : Bool → SourceCrossing) where
  output : NativeBasedCurrentPlacement C root classes
  atomPermutation : Equiv.Perm Atom
  atoms : ∀ a, output.representative * A₀ a * output.representativeᴴ = A₀ (atomPermutation a)
  transport : Matrix (Atom × D) (D × Atom) ℂ
  iso : transportᴴ * transport = 1
  coiso : transport * transportᴴ = 1
  slide : cable[old.passage] * (Id ⊗ₖ C.carriedAtomProbeChart input.representative root) =
    (C.carriedAtomProbeChart output.representative root ⊗ₖ Id) * transport
  inverse : cable[old.passage]ᴴ * (C.carriedAtomProbeChart output.representative root ⊗ₖ Id) =
    (Id ⊗ₖ C.carriedAtomProbeChart input.representative root) * transportᴴ
  wholeCable : MarkedRectangularOperator R (Fin.append word host) (Fin.append host word) 0 0
  wholeScale : P.field.Kˣ
  wholeRead : wholeCable.table.map embed = embed (wholeScale : P.field.K) •
    (orderedProductChart K old.chart * cable[old.passage] * (orderedProductChart old.chart K)ᴴ)
  placed : MarkedRectangularOperator R (Fin.append word host) (Fin.append host word) 0 0
  scale : P.field.Kˣ
  read : placed.table.map embed = embed (scale : P.field.K) •
    (orderedProductChart (C.physicalCarriedAtomChart output.representative root) old.chart * transport *
      (orderedProductChart old.chart (C.physicalCarriedAtomChart input.representative root))ᴴ)
  adjointRead : (placed.adjoint control.mirror).table.map embed =
    embed (control.conjugate (scale : P.field.K)) •
      (orderedProductChart old.chart (C.physicalCarriedAtomChart input.representative root) * transportᴴ *
        (orderedProductChart (C.physicalCarriedAtomChart output.representative root) old.chart)ᴴ)
  vacuum : transport * cornerRegisterEmbedding (sourceVacuum (X := D) root) =
    cornerRegisterEmbedding (targetVacuum (X := D) root)
  decoder : old.passage * (Id ⊗ₖ ((δ)ᴴ * C.carriedAtomProbeChart input.representative root)) =
    (((δ)ᴴ * C.carriedAtomProbeChart output.representative root) ⊗ₖ Id) * transport
  ownSquare : successiveCarrierPassage transport old.passage *
      (Id ⊗ₖ own[C.carriedAtomProbeChart input.representative root]) =
    (own[C.carriedAtomProbeChart output.representative root] ⊗ₖ Id) *
      successiveCarrierPassage old.passage transport
  oppositeSquare : successiveCarrierPassage
      oppositeCurrent[C.carriedAtomProbeChart output.representative root,outgoing] opposite * (IdI ⊗ₖ transport) =
    (transport ⊗ₖ IdI) * successiveCarrierPassage opposite
      oppositeCurrent[C.carriedAtomProbeChart input.representative root,incoming]

namespace NativeUniformCodeModel

variable [Nonempty I]

/-- The chosen representative of an actual based current conjugates the
common code atoms by a permutation. -/
theorem carriedCurrent_atomPermutation_of_channel
    (control : CheckerboardEncoderControl R side colour embed)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    (root : Atom) (line : A₀ root *ᵥ η = η) {classes : Setoid I}
    (input : NativeBasedCurrentPlacement C root classes) :
    ∃ p : Equiv.Perm Atom,
      ∀ a, input.representative * A₀ a * input.representativeᴴ = A₀ (p a) := by
  let V := input.representative
  let F := leftKrausFactor V (C.codeAtomMatrix.submatrix Prod.swap id)
  obtain ⟨rank,inputRange⟩ := C.carriedCurrent_fullRank root V input.iso input.coiso
  have source : NativeAnchoredChannel R host pins embed (normalizedGramChannel F 1) := input.channel
  have mate := source.mate control.mirror control.conjugate control.compatible control.edge control.left control.right
  obtain ⟨W,wIso,wCoiso,wUnit,⟨p,perm⟩,_,outputRange⟩ :=
    C.exists_nativeFullRankOutputCurrent control.complete finite root F rank Nat.one_pos source mate
  let J := C.carriedAtomProbeChart V root
  let targetChart := C.carriedAtomProbeChart W root
  let U := targetChartᴴ * J
  have ki := C.carriedAtomProbeChart_isometry W wIso wCoiso root
  have ji := C.carriedAtomProbeChart_isometry V input.iso input.coiso root
  change targetChartᴴ * targetChart = 1 at ki
  change Jᴴ * J = 1 at ji
  have chart : targetChart * U = J := by
    ext i a
    obtain ⟨v,read⟩ := (outputRange (J.col a)).mp
      ((inputRange (J.col a)).mpr ⟨Pi.single a 1,Matrix.mulVec_single_one _ _⟩)
    change targetChart *ᵥ v = J.col a at read
    have keep : (targetChart * U).col a = J.col a := by
      rw [show U = targetChartᴴ * J from rfl, Matrix.col_mul_eq_mulVec_col, Matrix.col_mul_eq_mulVec_col,
        ← read, Matrix.mulVec_mulVec v targetChartᴴ targetChart, ki, Matrix.one_mulVec]
    exact congrFun keep i
  have iso : Uᴴ * U = 1 := by
    calc
      _ = (targetChart * U)ᴴ * (targetChart * U) := by
        rw [Matrix.conjTranspose_mul targetChart U, Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc targetChartᴴ,
          ki, Matrix.one_mul]
      _ = 1 := by rw [chart,ji]
  obtain ⟨diag,_,atoms⟩ := C.carriedCurrent_chartChange_atomReads root line V W wIso input.unit wUnit U chart
  exact ⟨p, fun a => (C.carriedCurrent_chartChange_conjugates V W U iso diag atoms a).trans (perm a)⟩

variable [Nonempty D]

/-- Start with the actual one-site passage, the based current and
the named source cubes. The native twirl produces the very current
whose projection is used throughout the exact placement and both
passage equations. -/
theorem exists_nativeWholeCurrentTransport
    (control : CheckerboardEncoderControl R side colour embed)
    (typed : ∀ i, shoreSide (colour i) = side)
    (finiteHost : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    (finiteSite : (ResidueBoundaryGadget.rays R host).Finite)
    (root : Atom) (line : ∀ a, A₀ a *ᵥ η = if a = root then η else 0)
    (classes : Setoid I) (size : ℕ) (sizeLive : 0 < size)
    (sizes : ∀ i, (matrixAverageClass classes i).card = size)
    (average : A₀ root = (matrixClassAverage classes).map Complex.ofReal)
    (input : NativeBasedCurrentPlacement C root classes)
    (old : OldPassage) (opposite : Matrix (D × I) (I × D) ℂ)
    (incoming outgoing : Bool → SourceCrossing)
    (cubes : ∀ rail, OldCarrierSourceCube old.passage opposite
      (checkerboardSourceCrossing (outgoing rail).matrix)
      (checkerboardSourceCrossing (incoming rail).matrix))
    (probeIdentity : MarkedRectangularOperator R oppositeSite oppositeSite 0 0)
    (e : P.field.Kˣ)
    (readE : probeIdentity.table.map embed = embed (e : P.field.K) • (oppositeChart * oppositeChartᴴ)) :
    Nonempty (NativeWholeCurrentTransport C control root classes input old opposite incoming outgoing) := by
  let A := old.passage
  let J := old.chart
  let V := input.representative
  let rawScale := (control.wireScale : P.field.K)^2 * (old.passageScale : P.field.K) * (old.passageScale : P.field.K)
  have rawLive : rawScale ≠ 0 := mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ control.wireScale.ne_zero) old.passageScale.ne_zero) old.passageScale.ne_zero
  obtain ⟨L,readL⟩ := exists_placedOldCarrierCable colour control.complete J old.chartIso A
    control.wire old.placed embed control.wireScale old.passageScale control.readWire old.passageRead
  have edge (x y) := embed.injective ((control.edge x y).trans (control.compatible _).symm)
  have left (i x) := embed.injective ((control.left i x).trans (control.compatible _).symm)
  have right (i x) := embed.injective ((control.right i x).trans (control.compatible _).symm)
  obtain ⟨barIso,barELive,barLLive,Lbar,Ebar,readEbar,readLbar⟩ :=
    exists_conjugatedMixedProbeResources colour J old.chartIso A (oppositeProbePassage A)
      L old.wire control.mirror embed control.conjugate control.compatible edge left right
      old.wireScale rawScale old.wireScale.ne_zero rawLive old.wireRead readL
  let S := secondProbeExchange A
  obtain ⟨sIso,sCoiso⟩ :=
    reindexPassage_unitary (Equiv.prodComm D I) (Equiv.prodComm I D) A old.iso old.coiso
  have proj := passageBlock_projection_of_copyNatural S sCoiso old.copyNatural
  have herm (z i : I) := (proj z i).1
  have idem (z i : I) := (proj z i).2
  have rows (z : I) : (∑ i, passageBlock S z i) = 1 := by
    simpa only [fun i => (idem z i).eq, ite_true] using passageBlock_rowResolution S sCoiso herm z z
  have columns := passageBlock_columnUnit S sIso herm rows
  obtain ⟨W,β,wIso,wCoiso,wUnit,⟨σ,atoms⟩,outputChannel,⟨π,components⟩,
      ⟨Q,q,qLive,readQ⟩,slide,bIso,bCoiso,inverse,vacuum,decoder⟩ :=
    C.exists_nativeBasedCurrentTransport root line typed control.complete finiteHost finiteSite
      V input.iso input.coiso input.unit input.channel classes size sizeLive sizes average
      input.componentPermutation input.components A old.iso old.coiso herm idem rows columns old.copyNatural
      (J.map (starRingEnd ℂ)) barIso Ebar Lbar control.mirror control.conjugate control.compatible
      control.edge control.left control.right (control.conjugate (old.wireScale : P.field.K))
      (control.conjugate rawScale) barELive barLLive readEbar readLbar
  let q₁ : P.field.Kˣ := Units.mk0 q qLive
  let output : NativeBasedCurrentPlacement C root classes := ⟨W,wIso,wCoiso,wUnit,π,components,
    outputChannel,Q,q₁,readQ⟩
  obtain ⟨live,_,G,readG,readMate⟩ :=
    C.exists_nativeCurrentTransportPlacement control root V W A β slide J old.chartIso old.wire
      input.projector L old.wireScale input.projectorScale rawScale old.wireScale.ne_zero
      input.projectorScale.ne_zero rawLive old.wireRead input.projectorRead readL
  have marked : A₀ root *ᵥ η = η := (line root).trans (ite_eq_left rfl)
  obtain ⟨ρ,sourceAtoms⟩ := C.carriedCurrent_atomPermutation_of_channel control finiteHost root marked input
  have ownSquare := C.carriedAtomProbeChart_ownTransport root finiteSite V W input.iso wIso ρ σ
    sourceAtoms atoms classes size sizeLive sizes average input.componentPermutation π
    input.components components A old.iso old.coiso herm old.copyNatural β slide
  obtain ⟨oppositeSquare,_,_,_⟩ := C.nativeBasedCurrentTransport_oppositeSquare control finiteHost root V W
    input.iso input.coiso wIso wCoiso input.channel outputChannel input.projector Q input.projectorScale q₁
    input.projectorRead readQ A opposite old.iso old.coiso herm β slide
    (outgoing false).hadamard (outgoing true).hadamard (incoming false).hadamard (incoming true).hadamard
    (cubes false) (cubes true) (outgoing false).placed (outgoing true).placed
    (incoming false).placed (incoming true).placed probeIdentity
    (outgoing false).scale (outgoing true).scale (incoming false).scale (incoming true).scale e
    (outgoing false).read (outgoing true).read (incoming false).read (incoming true).read readE
  exact ⟨{
    output := output
    atomPermutation := σ
    atoms := atoms
    transport := β
    iso := bIso
    coiso := bCoiso
    slide := slide
    inverse := inverse
    wholeCable := L
    wholeScale := Units.mk0 rawScale rawLive
    wholeRead := readL
    placed := G
    scale := Units.mk0 (rawScale * ((old.wireScale : P.field.K) * input.projectorScale)) live
    read := readG
    adjointRead := readMate
    vacuum := vacuum
    decoder := decoder
    ownSquare := ownSquare
    oppositeSquare := oppositeSquare }⟩

end NativeUniformCodeModel
end SymPlGH.TwoSorted
