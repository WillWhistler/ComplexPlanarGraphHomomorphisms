module

public import SymPlGH.Problem.Native.NativeOwnerBankEntry
public import SymPlGH.Problem.Native.NativeOwnerBankRows

/-!
# The two actual source-one banks

Each bank entry is the split of a marked projector. The two
product rows and the cross-shore row are genuine adjoints of
the marked maps, with naturality and vacuum equations proved
in the faithful numbered reads.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Core SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open CategoryTheory MonoidalCategory SymPlGH.TwoSorted.MarkedOwnerCut SymPlGH.TwoSorted.NativeBankShoreData
open SymPlGH.NativeOwner
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {leftColour rightColour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {L : NativeUniformCodeModel R false leftColour embed} {N : NativeUniformCodeModel R true rightColour embed}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData N)
  (source : PlacedCheckerboardSource R false true leftColour rightColour embed)

local notation "E" => MarkedOwnerCut.Category R embed
local notation "HL" => hostChart DL.control
local notation "HR" => hostChart DR.control
local notation "sourceR" => PlacedCheckerboardSource.mirrorSource source DL.control
local notation "leftPlaced[" x "]" => placedBankEntry DL (NativeBankShoreData.control DR) x source
local notation "rightPlaced[" x "]" => placedBankEntry DR (NativeBankShoreData.control DL) x sourceR
local notation "leftChart[" x "]" => labelChart DL x
local notation "rightChart[" x "]" => labelChart DR x

/-- The two original one-site host objects. -/
def bankHost : Bool → E
  | false => HL.1
  | true => HR.1

/-- The left entry has its own passage on the left site and
the source-one opposite passage on the right site. -/
def leftBankEntry (x : DL.Label) : CurrentEntry (bankHost DL DR) where
  carrier := (leftChart[x]).1
  passage := fun
    | false => (leftPlaced[x]).own
    | true => (leftPlaced[x]).opposite
  vacuum := (leftPlaced[x]).vacuum

/-- The mirrored source supplies the right bank's other passage. -/
def rightBankEntry (x : DR.Label) : CurrentEntry (bankHost DL DR) where
  carrier := (rightChart[x]).1
  passage := fun
    | false => (rightPlaced[x]).opposite
    | true => (rightPlaced[x]).own
  vacuum := (rightPlaced[x]).vacuum

private theorem adjoint_natural_of_forward {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]
    (P : Matrix (A × C) (C × A) ℂ) (Q : Matrix (B × C) (C × B) ℂ) (M : Matrix B A ℂ)
    (h : Q * ((1 : Matrix C C ℂ) ⊗ₖ M) = (M ⊗ₖ (1 : Matrix C C ℂ)) * P) :
    MatrixPassNatural Qᴴ Pᴴ Mᴴ := by
  simpa only [MatrixPassNatural, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one] using (congrArg Matrix.conjTranspose h).symm

private theorem natural_on_equal_reads {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]
    {p p' : Matrix (C × A) (A × C) ℂ} {q q' : Matrix (C × B) (B × C) ℂ}
    {f f' : Matrix B A ℂ}
    (source_read : p = p') (targetRead : q = q') (mapRead : f = f')
    (natural : MatrixPassNatural p' q' f') : MatrixPassNatural p q f := by
  rwa [source_read, targetRead, mapRead]

private theorem crossPair_read_of {A B H : E}
    (J : Chart R embed A) (K : Chart R embed B) (U : Chart R embed H)
    (p : A ⊗ H ⟶ H ⊗ A) (q : B ⊗ H ⟶ H ⊗ B)
    {X : Matrix (U.Index × J.Index) (J.Index × U.Index) ℂ}
    {Y : Matrix (U.Index × K.Index) (K.Index × U.Index) ℂ}
    (left : (J.tensor U).read (U.tensor J) p = X)
    (right : (K.tensor U).read (U.tensor K) q = Y) :
    ((J.tensor K).tensor U).read (U.tensor (J.tensor K)) (FixedReference.crossPair p q) =
      successiveCablePassage X Y :=
  (Chart.read_crossPair J K U p q).trans (congrArg₂ successiveCablePassage left right)

set_option backward.isDefEq.respectTransparency.types false in
/-- The left expansion row retains the marked product that
gives its supported read. -/
theorem left_bankProductRow (a b : DL.Label) :
    ∃ H : BankCurrentProduct L DL.control DL.root DL.classes a b source source source,
      ∃ f : CurrentEntry.Map (leftBankEntry DL DR source H.output)
        ((leftBankEntry DL DR source a).cat (leftBankEntry DL DR source b)),
        (leftChart[H.output]).2.read ((leftChart[a]).2.tensor (leftChart[b]).2) f.hom = H.productᴴ := by
  obtain ⟨H⟩ := L.exists_bankCurrentProduct DL.control DL.finiteHost DL.finiteSite DL.root DL.line
    DL.classes DL.size DL.sizeLive DL.sizes DL.average a b source source source
    DR.control.wire DR.control.wireScale (MarkedCheckerboardWrapper.table_map_encoderControlWire DR.control)
  obtain ⟨f,fRead⟩ := exists_placedBankProductRead DL a b source source source H
  let X := (leftChart[H.output]).2
  let Y := (leftChart[a]).2
  let Z := (leftChart[b]).2
  change X.read (Y.tensor Z) f = H.productᴴ at fRead
  refine ⟨H,⟨f,?_,?_⟩,fRead⟩
  · intro h
    cases h
    · apply X.passage_natural_of_read (Y.tensor Z) HL.2
      dsimp only [CurrentEntry.cat, PhysicalPassage.pair, leftBankEntry]
      apply natural_on_equal_reads (leftPlaced[H.output]).ownRead
        (crossPair_read_of Y Z HL.2 _ _ (leftPlaced[a]).ownRead (leftPlaced[b]).ownRead) fRead
      simpa only [successiveCarrierPassage_adjoint] using adjoint_natural_of_forward _ _ _ H.own.1
    · apply X.passage_natural_of_read (Y.tensor Z) HR.2
      dsimp only [CurrentEntry.cat, PhysicalPassage.pair, leftBankEntry]
      apply natural_on_equal_reads (leftPlaced[H.output]).oppositeRead
        (crossPair_read_of Y Z HR.2 _ _ (leftPlaced[a]).oppositeRead (leftPlaced[b]).oppositeRead) fRead
      simpa only [successiveCarrierPassage_adjoint] using adjoint_natural_of_forward _ _ _ H.opposite.1
  · apply X.vacuum_natural_of_read (Y.tensor Z)
    dsimp only [CurrentEntry.cat, leftBankEntry]
    rw [fRead, (leftPlaced[H.output]).vacuumRead,
      Chart.read_pairVacuum Y Z _ _ DL.root DL.root (leftPlaced[a]).vacuumRead (leftPlaced[b]).vacuumRead]
    exact Chart.mul_vacuumColumn _ _ _ H.adjointVacuum

set_option backward.isDefEq.respectTransparency.types false in
/-- The right expansion row retains the marked product on
the mirrored source. -/
theorem right_bankProductRow (a b : DR.Label) :
    ∃ H : BankCurrentProduct N DR.control DR.root DR.classes a b sourceR sourceR sourceR,
      ∃ f : CurrentEntry.Map (rightBankEntry DL DR source H.output)
        ((rightBankEntry DL DR source a).cat (rightBankEntry DL DR source b)),
        (rightChart[H.output]).2.read ((rightChart[a]).2.tensor (rightChart[b]).2) f.hom = H.productᴴ := by
  obtain ⟨H⟩ := N.exists_bankCurrentProduct DR.control DR.finiteHost DR.finiteSite DR.root DR.line
    DR.classes DR.size DR.sizeLive DR.sizes DR.average a b sourceR sourceR sourceR
    DL.control.wire DL.control.wireScale (MarkedCheckerboardWrapper.table_map_encoderControlWire DL.control)
  obtain ⟨f,fRead⟩ := exists_placedBankProductRead DR a b sourceR sourceR sourceR H
  let X := (rightChart[H.output]).2
  let Y := (rightChart[a]).2
  let Z := (rightChart[b]).2
  change X.read (Y.tensor Z) f = H.productᴴ at fRead
  refine ⟨H,⟨f,?_,?_⟩,fRead⟩
  · intro h
    cases h
    · apply X.passage_natural_of_read (Y.tensor Z) HL.2
      dsimp only [CurrentEntry.cat, PhysicalPassage.pair, rightBankEntry]
      apply natural_on_equal_reads (rightPlaced[H.output]).oppositeRead
        (crossPair_read_of Y Z HL.2 _ _ (rightPlaced[a]).oppositeRead (rightPlaced[b]).oppositeRead) fRead
      simpa only [successiveCarrierPassage_adjoint] using adjoint_natural_of_forward _ _ _ H.opposite.1
    · apply X.passage_natural_of_read (Y.tensor Z) HR.2
      dsimp only [CurrentEntry.cat, PhysicalPassage.pair, rightBankEntry]
      apply natural_on_equal_reads (rightPlaced[H.output]).ownRead
        (crossPair_read_of Y Z HR.2 _ _ (rightPlaced[a]).ownRead (rightPlaced[b]).ownRead) fRead
      simpa only [successiveCarrierPassage_adjoint] using adjoint_natural_of_forward _ _ _ H.own.1
  · apply X.vacuum_natural_of_read (Y.tensor Z)
    dsimp only [CurrentEntry.cat, rightBankEntry]
    rw [fRead, (rightPlaced[H.output]).vacuumRead,
      Chart.read_pairVacuum Y Z _ _ DR.root DR.root (rightPlaced[a]).vacuumRead (rightPlaced[b]).vacuumRead]
    exact Chart.mul_vacuumColumn _ _ _ H.adjointVacuum

set_option backward.isDefEq.respectTransparency.types false in
/-- The interchange row retains the exact physical transport
whose adjoint restores the original order. -/
theorem bank_interchange_row (a : DL.Label) (b : DR.Label) :
    ∃ H : BankCurrentInterchange L N DL.control DR.control a b source,
      ∃ f : CurrentEntry.Map
        ((rightBankEntry DL DR source H.output).cat (leftBankEntry DL DR source a))
        ((leftBankEntry DL DR source a).cat (rightBankEntry DL DR source b)),
        ((rightChart[H.output]).2.tensor (leftChart[a]).2).read
          ((leftChart[a]).2.tensor (rightChart[b]).2) f.hom = H.forwardᴴ := by
  obtain ⟨H⟩ := exists_bankCurrentInterchange L N DL.control DR.control DR.typed
    DL.finiteHost DL.finiteSite DR.finiteHost DR.finiteSite DL.root DR.root
    ((DL.line DL.root).trans (ite_eq_left rfl)) DR.line DL.classes DR.classes
    DL.size DR.size DL.sizeLive DR.sizeLive DL.sizes DR.sizes DL.average DR.average a b source
    DL.control.wire DR.control.wire DL.control.wireScale DR.control.wireScale
    (MarkedCheckerboardWrapper.table_map_encoderControlWire DL.control)
    (MarkedCheckerboardWrapper.table_map_encoderControlWire DR.control)
  obtain ⟨f,fRead⟩ := exists_placedBankInterchangeRead DL DR a b source H
  let X := (rightChart[H.output]).2
  let Y := (leftChart[a]).2
  let Z := (rightChart[b]).2
  change (X.tensor Y).read (Y.tensor Z) f = H.forwardᴴ at fRead
  refine ⟨H,⟨f,?_,?_⟩,fRead⟩
  · intro h
    cases h
    · apply (X.tensor Y).passage_natural_of_read (Y.tensor Z) HL.2
      dsimp only [CurrentEntry.cat, PhysicalPassage.pair, leftBankEntry, rightBankEntry]
      apply natural_on_equal_reads
        (crossPair_read_of X Y HL.2 _ _ (rightPlaced[H.output]).oppositeRead (leftPlaced[a]).ownRead)
        (crossPair_read_of Y Z HL.2 _ _ (leftPlaced[a]).ownRead (rightPlaced[b]).oppositeRead) fRead
      simpa only [successiveCarrierPassage_adjoint] using adjoint_natural_of_forward _ _ _ H.naturalLeft.1
    · apply (X.tensor Y).passage_natural_of_read (Y.tensor Z) HR.2
      dsimp only [CurrentEntry.cat, PhysicalPassage.pair, leftBankEntry, rightBankEntry]
      apply natural_on_equal_reads
        (crossPair_read_of X Y HR.2 _ _ (rightPlaced[H.output]).ownRead (leftPlaced[a]).oppositeRead)
        (crossPair_read_of Y Z HR.2 _ _ (leftPlaced[a]).oppositeRead (rightPlaced[b]).ownRead) fRead
      simpa only [successiveCarrierPassage_adjoint] using adjoint_natural_of_forward _ _ _ H.naturalRight.1
  · apply (X.tensor Y).vacuum_natural_of_read (Y.tensor Z)
    dsimp only [CurrentEntry.cat, leftBankEntry, rightBankEntry]
    rw [fRead, Chart.read_pairVacuum X Y _ _ DR.root DL.root (rightPlaced[H.output]).vacuumRead
        (leftPlaced[a]).vacuumRead,
      Chart.read_pairVacuum Y Z _ _ DL.root DR.root (leftPlaced[a]).vacuumRead (rightPlaced[b]).vacuumRead]
    exact Chart.mul_vacuumColumn _ _ _ H.adjointVacuum

/-- The physically placed bank entries and their actual
ordered expansion maps supply the owner constructor. -/
def placedCurrentBanks : CurrentBanks (bankHost DL DR) DR.Label DL.Label where
  left := leftBankEntry DL DR source
  right := rightBankEntry DL DR source
  leftProduct a b :=
    let p := left_bankProductRow DL DR source a b
    ⟨(Classical.choose p).output, Classical.choose (Classical.choose_spec p)⟩
  rightProduct a b :=
    let p := right_bankProductRow DL DR source a b
    ⟨(Classical.choose p).output, Classical.choose (Classical.choose_spec p)⟩
  interchange a b :=
    let p := bank_interchange_row DL DR source a b
    ⟨((Classical.choose p).output,a), Classical.choose (Classical.choose_spec p)⟩

end SymPlGH.TwoSorted
