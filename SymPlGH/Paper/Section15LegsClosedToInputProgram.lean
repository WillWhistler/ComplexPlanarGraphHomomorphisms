module

public import SymPlGH.Paper.Section15LegsClosedToInput
public import SymPlGH.Paper.Section15LegsClosedToDiagram
public import SymPlGH.Complexity.Structured.FiniteProgramSelection
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.NaturalMultiplication
public import SymPlGH.Complexity.Structured.UnaryArithmetic
public import SymPlGH.Complexity.Structured.UnaryMultiplication
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Statement.FieldPowerProgram

/-!
# A closed diagram is evaluated by one instance

The second clause of Lemma 15.6(a), from the closed diagrams to the instances. The record of the
instance of a closed diagram is written from the record of the diagram in polynomial time: the
numbers of its vertices, its rows of weights, and for each end of each wire a list of numbered
edges chosen by the degree of the wire and the kind of the tensor at the end. The value of the
diagram is the value of the instance divided by `(s_L^T)^{2 w_L} (s_R^T)^{2 w_R}`.

* `closedInputRawProgram`: the record of the instance of a closed diagram, from the record of the
  diagram;
* `ClosedLegDiagram.closedInputProgram`: the instance of a closed diagram;
* `ClosedLegDiagram.toClosedInputQuery`: the value of a closed diagram is read from the value of
  one instance.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH PlanarCounting.Statement
open SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open SymPlGH.TwoSorted.LegRelay
open scoped BigOperators

variable {T : ℕ}

/-! ### Arithmetic on a fixed input -/

section Arithmetic

variable {X : Type} {xBits : BitEncoding X}

/-- The sum of two numbers computed from the same input. -/
def closedAdd (p q : Program X ℕ xBits closedNatBits) : Program X ℕ xBits closedNatBits :=
  Structured.add.comp (p.fanout q)

@[simp] theorem closedAdd_run (p q : Program X ℕ xBits closedNatBits) (x : X) :
    (closedAdd p q).run x = p.run x + q.run x := by
  simp [closedAdd]

/-- A fixed multiple of a number computed from the input. -/
def closedScale (m : ℕ) (p : Program X ℕ xBits closedNatBits) : Program X ℕ xBits closedNatBits :=
  multiplication.comp ((constant xBits closedNatBits m).fanout p)

@[simp] theorem closedScale_run (m : ℕ) (p : Program X ℕ xBits closedNatBits) (x : X) :
    (closedScale m p).run x = m * p.run x := by
  simp [closedScale]

/-- The sum of two unary numbers computed from the same input. -/
def closedAddUnary (p q : Program X ℕ xBits unaryNatBitEncoding) : Program X ℕ xBits unaryNatBitEncoding :=
  addUnary.comp (p.fanout q)

@[simp] theorem closedAddUnary_run (p q : Program X ℕ xBits unaryNatBitEncoding) (x : X) :
    (closedAddUnary p q).run x = p.run x + q.run x := by
  simp [closedAddUnary]

/-- A unary number times a fixed number. -/
def closedMulUnary (p : Program X ℕ xBits unaryNatBitEncoding) (m : ℕ) : Program X ℕ xBits unaryNatBitEncoding :=
  mulUnary.comp (p.fanout (constant xBits unaryNatBitEncoding m))

@[simp] theorem closedMulUnary_run (p : Program X ℕ xBits unaryNatBitEncoding) (m : ℕ) (x : X) :
    (closedMulUnary p m).run x = p.run x * m := by
  simp [closedMulUnary]

end Arithmetic

/-! ### The numbered edges at the ends of wires -/

/-- The data of an end of a wire: six numbers. -/
abbrev ClosedPayload := ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))

/-- The encoding of the data of an end of a wire. -/
abbrev closedPayloadBits : BitEncoding ClosedPayload :=
  prodBitEncoding closedNatBits (prodBitEncoding closedNatBits (prodBitEncoding closedNatBits
    (prodBitEncoding closedNatBits (prodBitEncoding closedNatBits closedNatBits))))

section Payload

/-- The six numbers of the data of an end. -/
def closedPay0 : Program ClosedPayload ℕ closedPayloadBits closedNatBits := projectFirst _ _
def closedPay1 : Program ClosedPayload ℕ closedPayloadBits closedNatBits :=
  (projectFirst _ _).comp (projectSecond _ _)
def closedPay2 : Program ClosedPayload ℕ closedPayloadBits closedNatBits :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
def closedPay3 : Program ClosedPayload ℕ closedPayloadBits closedNatBits :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))
def closedPay4 : Program ClosedPayload ℕ closedPayloadBits closedNatBits :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    (projectSecond _ _))))
def closedPay5 : Program ClosedPayload ℕ closedPayloadBits closedNatBits :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    (projectSecond _ _))))

@[simp] theorem closedPay0_run (x : ClosedPayload) : closedPay0.run x = x.1 := by simp [closedPay0]
@[simp] theorem closedPay1_run (x : ClosedPayload) : closedPay1.run x = x.2.1 := by simp [closedPay1]
@[simp] theorem closedPay2_run (x : ClosedPayload) : closedPay2.run x = x.2.2.1 := by simp [closedPay2]
@[simp] theorem closedPay3_run (x : ClosedPayload) : closedPay3.run x = x.2.2.2.1 := by simp [closedPay3]
@[simp] theorem closedPay4_run (x : ClosedPayload) : closedPay4.run x = x.2.2.2.2.1 := by simp [closedPay4]
@[simp] theorem closedPay5_run (x : ClosedPayload) : closedPay5.run x = x.2.2.2.2.2 := by simp [closedPay5]

/-- The number `M + (j + tx)` of the bundle `j`, from the data `(…, M, tx)`. -/
def closedSlotProgram (j : ℕ) : Program ClosedPayload ℕ closedPayloadBits closedNatBits :=
  closedAdd closedPay4 (closedAdd (constant _ _ j) closedPay5)

@[simp] theorem closedSlotProgram_run (j : ℕ) (x : ClosedPayload) :
    (closedSlotProgram j).run x = x.2.2.2.2.1 + (j + x.2.2.2.2.2) := by
  simp [closedSlotProgram]

/-- The programs of the numbered edges at an end of a left wire, for the degree `g` and the kind
`k`, on the data `(mid, nearC, nearW, far, M, tx)`. -/
def closedLeftEndPrograms (g : Fin T) (k : Fin 3) (β : Bool) :
    List (Program ClosedPayload (ℕ × ℕ) closedPayloadBits closedEdgeBits) :=
  (if k = 1 then [closedPay0.fanout closedPay3] else []) ++ (List.finRange T).flatMap fun j =>
    List.replicate (if k ≠ 1 ∧ j.val < LegShape.relayCount g β then T - 1 else 0)
        ((if k = 0 then closedPay1 else closedPay2).fanout (closedSlotProgram j.val)) ++
      List.replicate (if k ≠ 1 ∧ j.val < LegShape.relayCount g β then 1 else T)
        (closedPay0.fanout (closedSlotProgram j.val))

theorem closedLeftEndPrograms_run (g : Fin T) (k : Fin 3) (β : Bool) (x : ClosedPayload) :
    (closedLeftEndPrograms g k β).map (fun p => p.run x) =
      closedLeftEndNum g k β x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  unfold closedLeftEndPrograms closedLeftEndNum
  rw [List.map_append, List.map_flatMap]
  congr 1
  · split_ifs <;> simp
  · refine List.flatMap_congr fun j _ => ?_
    rw [List.map_append, List.map_replicate, List.map_replicate]
    congr 2
    split_ifs <;> simp

/-- The programs of the numbered edges at an end of a right wire, on the data
`(vC, vW, vE, mid, M, tx)`. -/
def closedRightEndPrograms (g : Fin T) (k : Fin 3) (β : Bool) :
    List (Program ClosedPayload (ℕ × ℕ) closedPayloadBits closedEdgeBits) :=
  (List.finRange T).flatMap fun j =>
    List.replicate (if j.val < LegShape.relayCount g β then T - 1 else 0)
        ((closedSlotProgram j.val).fanout (if k = 0 then closedPay0 else if k = 2 then closedPay1 else closedPay2)) ++
      List.replicate (if j.val < LegShape.relayCount g β then 1 else T)
        ((closedSlotProgram j.val).fanout closedPay3)

theorem closedRightEndPrograms_run (g : Fin T) (k : Fin 3) (β : Bool) (x : ClosedPayload) :
    (closedRightEndPrograms g k β).map (fun p => p.run x) =
      closedRightEndNum g k β x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  unfold closedRightEndPrograms closedRightEndNum
  rw [List.map_flatMap]
  refine List.flatMap_congr fun j _ => ?_
  rw [List.map_append, List.map_replicate, List.map_replicate]
  congr 2
  split_ifs <;> simp

end Payload

/-- The key of an end: the degree of the wire and the kind of the tensor. -/
abbrev closedKeyBits (T : ℕ) : BitEncoding (Fin T × Fin 3) := prodBitEncoding (finBitEncoding T) (finBitEncoding 3)

/-- The numbered edges at an end of a left wire, chosen by its key. -/
def closedLeftEndProgram (β : Bool) :
    Program ((Fin T × Fin 3) × ClosedPayload) (List (ℕ × ℕ)) (prodBitEncoding (closedKeyBits T) closedPayloadBits)
      (listBitEncoding closedEdgeBits) :=
  selectFiniteProgram (closedKeyBits T) closedPayloadBits (listBitEncoding closedEdgeBits)
    (fun key => listFixedPrograms closedPayloadBits closedEdgeBits (closedLeftEndPrograms key.1 key.2 β)) []

@[simp] theorem closedLeftEndProgram_run (β : Bool) (g : Fin T) (k : Fin 3) (x : ClosedPayload) :
    (closedLeftEndProgram β).run ((g, k), x) =
      closedLeftEndNum g k β x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  rw [closedLeftEndProgram, selectFiniteProgram_run, listFixedPrograms_run, closedLeftEndPrograms_run]

/-- The numbered edges at an end of a right wire, chosen by its key. -/
def closedRightEndProgram (β : Bool) :
    Program ((Fin T × Fin 3) × ClosedPayload) (List (ℕ × ℕ)) (prodBitEncoding (closedKeyBits T) closedPayloadBits)
      (listBitEncoding closedEdgeBits) :=
  selectFiniteProgram (closedKeyBits T) closedPayloadBits (listBitEncoding closedEdgeBits)
    (fun key => listFixedPrograms closedPayloadBits closedEdgeBits (closedRightEndPrograms key.1 key.2 β)) []

@[simp] theorem closedRightEndProgram_run (β : Bool) (g : Fin T) (k : Fin 3) (x : ClosedPayload) :
    (closedRightEndProgram β).run ((g, k), x) =
      closedRightEndNum g k β x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  rw [closedRightEndProgram, selectFiniteProgram_run, listFixedPrograms_run, closedRightEndPrograms_run]

/-! ### The numbered edges of the wires -/

/-- The numbers of a diagram: copying tensors and weights of the left, wires of the left, copying
tensors, weights and edges of the right, wires of the right. -/
abbrev ClosedCounts := ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))))

abbrev closedCountsBits : BitEncoding ClosedCounts :=
  prodBitEncoding closedNatBits (prodBitEncoding closedNatBits (prodBitEncoding closedNatBits
    (prodBitEncoding closedNatBits (prodBitEncoding closedNatBits (prodBitEncoding closedNatBits closedNatBits)))))

/-- A wire with its number, with the numbers of the diagram. -/
abbrev ClosedWireInput (T : ℕ) := ClosedCounts × (ℕ × LegWireRecord T)

abbrev closedWireInputBits (T : ℕ) : BitEncoding (ClosedWireInput T) :=
  prodBitEncoding closedCountsBits (prodBitEncoding closedNatBits (legWireRecordBits T))

section WireInput

/-- Reading the components of a wire with the numbers of the diagram. -/
def closedCountsOf : Program (ClosedWireInput T) ClosedCounts (closedWireInputBits T) closedCountsBits :=
  projectFirst _ _
def closedRestOf : Program (ClosedWireInput T) (ℕ × LegWireRecord T) (closedWireInputBits T)
    (prodBitEncoding closedNatBits (legWireRecordBits T)) := projectSecond _ _

def closedCountA : Program (ClosedWireInput T) ℕ (closedWireInputBits T) closedNatBits :=
  (projectFirst _ _).comp closedCountsOf
def closedCountC : Program (ClosedWireInput T) ℕ (closedWireInputBits T) closedNatBits :=
  (projectFirst _ _).comp ((projectSecond _ _).comp closedCountsOf)
def closedCountNL : Program (ClosedWireInput T) ℕ (closedWireInputBits T) closedNatBits :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp closedCountsOf))
def closedCountB : Program (ClosedWireInput T) ℕ (closedWireInputBits T) closedNatBits :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp closedCountsOf)))
def closedCountD : Program (ClosedWireInput T) ℕ (closedWireInputBits T) closedNatBits :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp closedCountsOf))))
def closedCountE : Program (ClosedWireInput T) ℕ (closedWireInputBits T) closedNatBits :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp ((projectSecond _ _).comp closedCountsOf)))))
def closedCountNR : Program (ClosedWireInput T) ℕ (closedWireInputBits T) closedNatBits :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp ((projectSecond _ _).comp closedCountsOf)))))
def closedWireIndex : Program (ClosedWireInput T) ℕ (closedWireInputBits T) closedNatBits :=
  (projectFirst _ _).comp closedRestOf
def closedWireOf : Program (ClosedWireInput T) (LegWireRecord T) (closedWireInputBits T) (legWireRecordBits T) :=
  (projectSecond _ _).comp closedRestOf
def closedWireDegree : Program (ClosedWireInput T) (Fin T) (closedWireInputBits T) (finBitEncoding T) :=
  (projectFirst _ _).comp closedWireOf
def closedWireEnd (β : Bool) : Program (ClosedWireInput T) (Fin 3 × ℕ) (closedWireInputBits T)
    (prodBitEncoding (finBitEncoding 3) closedNatBits) :=
  if β then (projectSecond _ _).comp ((projectSecond _ _).comp closedWireOf)
  else (projectFirst _ _).comp ((projectSecond _ _).comp closedWireOf)
def closedEndKind (β : Bool) : Program (ClosedWireInput T) (Fin 3) (closedWireInputBits T) (finBitEncoding 3) :=
  (projectFirst _ _).comp (closedWireEnd β)
def closedEndIndex (β : Bool) : Program (ClosedWireInput T) ℕ (closedWireInputBits T) closedNatBits :=
  (projectSecond _ _).comp (closedWireEnd β)

variable (n : ClosedCounts) (w : ℕ) (x : LegWireRecord T)

@[simp] theorem closedCountA_run : closedCountA.run (n, (w, x)) = n.1 := by simp [closedCountA, closedCountsOf]
@[simp] theorem closedCountC_run : closedCountC.run (n, (w, x)) = n.2.1 := by simp [closedCountC, closedCountsOf]
@[simp] theorem closedCountNL_run : closedCountNL.run (n, (w, x)) = n.2.2.1 := by
  simp [closedCountNL, closedCountsOf]
@[simp] theorem closedCountB_run : closedCountB.run (n, (w, x)) = n.2.2.2.1 := by
  simp [closedCountB, closedCountsOf]
@[simp] theorem closedCountD_run : closedCountD.run (n, (w, x)) = n.2.2.2.2.1 := by
  simp [closedCountD, closedCountsOf]
@[simp] theorem closedCountE_run : closedCountE.run (n, (w, x)) = n.2.2.2.2.2.1 := by
  simp [closedCountE, closedCountsOf]
@[simp] theorem closedCountNR_run : closedCountNR.run (n, (w, x)) = n.2.2.2.2.2.2 := by
  simp [closedCountNR, closedCountsOf]
@[simp] theorem closedWireIndex_run : closedWireIndex.run (n, (w, x)) = w := by
  simp [closedWireIndex, closedRestOf]
@[simp] theorem closedWireDegree_run : closedWireDegree.run (n, (w, x)) = x.1 := by
  simp [closedWireDegree, closedWireOf, closedRestOf]
@[simp] theorem closedEndKind_run (β : Bool) :
    (closedEndKind β).run (n, (w, x)) = if β then x.2.2.1 else x.2.1.1 := by
  cases β <;> simp [closedEndKind, closedWireEnd, closedWireOf, closedRestOf]
@[simp] theorem closedEndIndex_run (β : Bool) :
    (closedEndIndex β).run (n, (w, x)) = if β then x.2.2.2 else x.2.1.2 := by
  cases β <;> simp [closedEndIndex, closedWireEnd, closedWireOf, closedRestOf]

/-- The offset `T (β + 2 w)` of the bundles at the end `β` of the wire `w`. -/
def closedTx (β : Bool) : Program (ClosedWireInput T) ℕ (closedWireInputBits T) closedNatBits :=
  closedScale T (closedAdd (constant _ _ β.toNat) (closedScale 2 closedWireIndex))

@[simp] theorem closedTx_run (β : Bool) : (closedTx β).run (n, (w, x)) = T * (β.toNat + 2 * w) := by
  simp [closedTx]

end WireInput

/-- The key and the data of the end `β` of a left wire. -/
def closedLeftEndInput (β : Bool) :
    Program (ClosedWireInput T) ((Fin T × Fin 3) × ClosedPayload) (closedWireInputBits T)
      (prodBitEncoding (closedKeyBits T) closedPayloadBits) :=
  let i := closedEndIndex β
  (closedWireDegree.fanout (closedEndKind β)).fanout
    ((closedAdd (closedAdd closedCountA closedCountC) closedWireIndex).fanout
      (i.fanout ((closedAdd closedCountA i).fanout ((closedAdd closedCountB (closedAdd closedCountD i)).fanout
        ((closedAdd (closedAdd closedCountB (closedAdd closedCountD closedCountE)) closedCountNR).fanout
          (closedTx β))))))

/-- The key and the data of the end `β` of a right wire. -/
def closedRightEndInput (β : Bool) :
    Program (ClosedWireInput T) ((Fin T × Fin 3) × ClosedPayload) (closedWireInputBits T)
      (prodBitEncoding (closedKeyBits T) closedPayloadBits) :=
  let i := closedEndIndex β
  (closedWireDegree.fanout (closedEndKind β)).fanout
    (i.fanout ((closedAdd closedCountB i).fanout ((closedAdd closedCountB (closedAdd closedCountD i)).fanout
      ((closedAdd (closedAdd closedCountB (closedAdd closedCountD closedCountE)) closedWireIndex).fanout
        ((closedAdd (closedAdd closedCountA closedCountC) closedCountNL).fanout (closedTx β))))))

/-- The numbered edges at the two ends of a left wire. -/
def closedLeftWireProgram :
    Program (ClosedWireInput T) (List (ℕ × ℕ)) (closedWireInputBits T) (listBitEncoding closedEdgeBits) :=
  (appendFramedList closedEdgeBits).comp
    (((closedLeftEndProgram false).comp (closedLeftEndInput false)).fanout
      ((closedLeftEndProgram true).comp (closedLeftEndInput true)))

theorem closedLeftWireProgram_run (n : ClosedCounts) (w : ℕ) (x : LegWireRecord T) :
    closedLeftWireProgram.run (n, (w, x)) =
      closedLeftWireNum n.1 n.2.1 n.2.2.2.1 n.2.2.2.2.1 n.2.2.2.2.2.1 n.2.2.2.2.2.2 w x := by
  simp [closedLeftWireProgram, closedLeftEndInput, closedLeftWireNum]

/-- The numbered edges at the two ends of a right wire. -/
def closedRightWireProgram :
    Program (ClosedWireInput T) (List (ℕ × ℕ)) (closedWireInputBits T) (listBitEncoding closedEdgeBits) :=
  (appendFramedList closedEdgeBits).comp
    (((closedRightEndProgram false).comp (closedRightEndInput false)).fanout
      ((closedRightEndProgram true).comp (closedRightEndInput true)))

theorem closedRightWireProgram_run (n : ClosedCounts) (w : ℕ) (x : LegWireRecord T) :
    closedRightWireProgram.run (n, (w, x)) =
      closedRightWireNum n.1 n.2.1 n.2.2.1 n.2.2.2.1 n.2.2.2.2.1 n.2.2.2.2.2.1 w x := by
  simp [closedRightWireProgram, closedRightEndInput, closedRightWireNum]

/-! ### The record of the instance of a closed diagram -/

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- The numbered edges of all the wires of one side, with the numbers of the diagram. -/
def closedWiresProgram
    (client : Program (ClosedWireInput T) (List (ℕ × ℕ)) (closedWireInputBits T) (listBitEncoding closedEdgeBits)) :
    Program (ClosedCounts × List (LegWireRecord T)) (List (ℕ × ℕ))
      (prodBitEncoding closedCountsBits (listBitEncoding (legWireRecordBits T))) (listBitEncoding closedEdgeBits) :=
  (flattenFramedList closedEdgeBits).comp ((retainedWordRow client).comp
    ((projectFirst _ _).fanout ((enumerateFramedList (legWireRecordBits T)).comp (projectSecond _ _))))

theorem closedWiresProgram_run
    (client : Program (ClosedWireInput T) (List (ℕ × ℕ)) (closedWireInputBits T) (listBitEncoding closedEdgeBits))
    (n : ClosedCounts) (wires : List (LegWireRecord T)) :
    (closedWiresProgram client).run (n, wires) = (wires.mapIdx fun w x => client.run (n, (w, x))).flatten := by
  simp only [closedWiresProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    enumerateFramedList_run, retainedWordRow_run, flattenFramedList_run]
  rw [closedMap_mapIdx_pair]

/-- The rows `[], …, []` of a unary number. -/
def closedEmptyRows {X A : Type} {xBits : BitEncoding X} (entry : BitEncoding A)
    (count : Program X ℕ xBits unaryNatBitEncoding) :
    Program X (List (List A)) xBits (listBitEncoding (listBitEncoding entry)) :=
  (mapFramedList (constant unitBitEncoding (listBitEncoding entry) [])).comp (unaryMarkers.comp count)

@[simp] theorem closedEmptyRows_run {X A : Type} {xBits : BitEncoding X} (entry : BitEncoding A)
    (count : Program X ℕ xBits unaryNatBitEncoding) (x : X) :
    (closedEmptyRows entry count).run x = List.replicate (count.run x) [] := by
  simp [closedEmptyRows, unaryMarkers]

/-- The graph code of a count of left vertices, a count of right vertices and a list of edges. -/
def closedGraphCodeProgram :
    Program (ℕ × (ℕ × List (ℕ × ℕ))) GraphCode TwoSortedNumericWriter.SourceBits graphNumericEncoding :=
  Program.ofPolytime _ _ (fun t => ⟨t.1, t.2.1, t.2.2⟩)
    (PolytimeComputable.transport_encoding (inputMap := id) _ (fun _ => rfl) (fun _ => rfl)
      (Program.identity TwoSortedNumericWriter.SourceBits).polytime)

@[simp] theorem closedGraphCodeProgram_run (t : ℕ × (ℕ × List (ℕ × ℕ))) :
    closedGraphCodeProgram.run t = ⟨t.1, t.2.1, t.2.2⟩ := rfl

/-- The encoding of the records of closed diagrams by the lists of their tensors, as a local name. -/
abbrev closedListedRecordBits (P : Presentation l r) (T : ℕ) := ClosedLegDiagram.legDiagramListedBits P T

section RecordReading

variable (P T)

def closedRecA : Program (LegDiagramRecord P T) ℕ (closedListedRecordBits P T) unaryNatBitEncoding :=
  (projectFirst _ _).comp (projectFirst _ _)
def closedRecB : Program (LegDiagramRecord P T) ℕ (closedListedRecordBits P T) unaryNatBitEncoding :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _))
def closedRecE : Program (LegDiagramRecord P T) ℕ (closedListedRecordBits P T) unaryNatBitEncoding :=
  (projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst _ _))
def closedRecLW : Program (LegDiagramRecord P T) (List (Fin P.leftFields.length × Fin T)) (closedListedRecordBits P T)
    (listBitEncoding (cyclicMarkEntryBits P.leftFields.length T)) :=
  (projectFirst _ _).comp ((projectFirst _ _).comp (projectSecond _ _))
def closedRecRW : Program (LegDiagramRecord P T) (List (Fin P.rightFields.length × Fin T)) (closedListedRecordBits P T)
    (listBitEncoding (cyclicMarkEntryBits P.rightFields.length T)) :=
  (projectSecond _ _).comp ((projectFirst _ _).comp (projectSecond _ _))
def closedRecLWires : Program (LegDiagramRecord P T) (List (LegWireRecord T)) (closedListedRecordBits P T)
    (listBitEncoding (legWireRecordBits T)) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
def closedRecRWires : Program (LegDiagramRecord P T) (List (LegWireRecord T)) (closedListedRecordBits P T)
    (listBitEncoding (legWireRecordBits T)) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))

variable (x : LegDiagramRecord P T)

@[simp] theorem closedRecA_run : (closedRecA (P := P) (T := T)).run x = x.1.1 := by simp [closedRecA]
@[simp] theorem closedRecB_run : (closedRecB (P := P) (T := T)).run x = x.1.2.1 := by simp [closedRecB]
@[simp] theorem closedRecE_run : (closedRecE (P := P) (T := T)).run x = x.1.2.2 := by simp [closedRecE]
@[simp] theorem closedRecLW_run : (closedRecLW (P := P) (T := T)).run x = x.2.1.1 := by simp [closedRecLW]
@[simp] theorem closedRecRW_run : (closedRecRW (P := P) (T := T)).run x = x.2.1.2 := by simp [closedRecRW]
@[simp] theorem closedRecLWires_run : (closedRecLWires (P := P) (T := T)).run x = x.2.2.1 := by simp [closedRecLWires]
@[simp] theorem closedRecRWires_run : (closedRecRWires (P := P) (T := T)).run x = x.2.2.2 := by simp [closedRecRWires]

/-- The numbers of a diagram, in binary, from its record. -/
def closedRecCounts : Program (LegDiagramRecord P T) ClosedCounts (closedListedRecordBits P T) closedCountsBits :=
  (unaryToBinary.comp (closedRecA (P := P) (T := T))).fanout
    (((lengthFramedList _).comp (closedRecLW (P := P) (T := T))).fanout
      (((lengthFramedList _).comp (closedRecLWires (P := P) (T := T))).fanout
        ((unaryToBinary.comp (closedRecB (P := P) (T := T))).fanout
          (((lengthFramedList _).comp (closedRecRW (P := P) (T := T))).fanout
            ((unaryToBinary.comp (closedRecE (P := P) (T := T))).fanout
              ((lengthFramedList _).comp (closedRecRWires (P := P) (T := T))))))))

@[simp] theorem closedRecCounts_run :
    (closedRecCounts (P := P) (T := T)).run x =
      (x.1.1, (x.2.1.1.length, (x.2.2.1.length, (x.1.2.1, (x.2.1.2.length, (x.1.2.2, x.2.2.2.length)))))) := by
  simp [closedRecCounts]

end RecordReading

/-- **The record of the instance of a closed diagram**, from the record of the diagram: the code
of its graph and its rows of weights. -/
def closedInputRawProgram (P : Presentation l r) (T : ℕ) :
    Program (LegDiagramRecord P T) (GraphCode × (CyclicMarkRows P.leftFields.length T × CyclicMarkRows P.rightFields.length T))
      (closedListedRecordBits P T) (prodBitEncoding publicGraphBits_twoSortedPublicSwapWriter (closedRowsBits P T)) :=
  let counts := closedRecCounts (P := P) (T := T)
  let cU := (framedListLengthUnary _).comp (closedRecLW (P := P) (T := T))
  let dU := (framedListLengthUnary _).comp (closedRecRW (P := P) (T := T))
  let nlU := (framedListLengthUnary _).comp (closedRecLWires (P := P) (T := T))
  let nrU := (framedListLengthUnary _).comp (closedRecRWires (P := P) (T := T))
  let leftCount := closedAddUnary (closedAddUnary (closedAddUnary (closedRecA (P := P) (T := T)) cU) nlU)
    (closedMulUnary (closedMulUnary nrU 2) T)
  let rightCount := closedAddUnary (closedAddUnary (closedAddUnary (closedRecB (P := P) (T := T)) (closedAddUnary dU (closedRecE (P := P) (T := T)))) nrU)
    (closedMulUnary (closedMulUnary nlU 2) T)
  let leftEdges := (closedWiresProgram closedLeftWireProgram).comp (counts.fanout (closedRecLWires (P := P) (T := T)))
  let rightEdges := (closedWiresProgram closedRightWireProgram).comp (counts.fanout (closedRecRWires (P := P) (T := T)))
  let edges := (appendFramedList closedEdgeBits).comp (leftEdges.fanout rightEdges)
  let graph := GraphCode.numericToPublicProgram.comp (closedGraphCodeProgram.comp (leftCount.fanout (rightCount.fanout edges)))
  let LE := cyclicMarkEntryBits P.leftFields.length T
  let RE := cyclicMarkEntryBits P.rightFields.length T
  let leftRows := (appendFramedList _).comp
    (((appendFramedList _).comp
      (((appendFramedList _).comp ((closedEmptyRows LE (closedRecA (P := P) (T := T))).fanout
          ((mapFramedList (singletonFramedList LE)).comp (closedRecLW (P := P) (T := T))))).fanout
        (closedEmptyRows LE nlU))).fanout
      (closedEmptyRows LE (closedMulUnary (closedMulUnary nrU 2) T)))
  let rightRows := (appendFramedList _).comp
    (((appendFramedList _).comp
      (((appendFramedList _).comp ((closedEmptyRows RE (closedRecB (P := P) (T := T))).fanout
          ((appendFramedList _).comp (((mapFramedList (singletonFramedList RE)).comp (closedRecRW (P := P) (T := T))).fanout
            (closedEmptyRows RE (closedRecE (P := P) (T := T))))))).fanout
        (closedEmptyRows RE nrU))).fanout
      (closedEmptyRows RE (closedMulUnary (closedMulUnary nlU 2) T)))
  graph.fanout (leftRows.fanout rightRows)

theorem closedInputRawProgram_run (P : Presentation l r) (T : ℕ) (x : LegDiagramRecord P T) :
    (closedInputRawProgram P T).run x =
      (closedInputGraph x, (LegShape.closedLeftRows (T := T) x.1.1 x.2.2.1.length x.2.2.2.length x.2.1.1,
        LegShape.closedRightRows (T := T) x.1.2.1 x.1.2.2 x.2.2.2.length x.2.2.1.length x.2.1.2)) := by
  simp only [closedInputRawProgram, Program.fanout_run, Program.comp_run, closedRecCounts_run,
    closedWiresProgram_run, closedLeftWireProgram_run, closedRightWireProgram_run, appendFramedList_run,
    closedAddUnary_run, closedMulUnary_run, framedListLengthUnary_run, closedRecA_run, closedRecB_run,
    closedRecE_run, closedRecLW_run, closedRecRW_run, closedRecLWires_run, closedRecRWires_run,
    closedGraphCodeProgram_run, GraphCode.numericToPublicProgram_run, closedEmptyRows_run, mapFramedList_run,
    singletonFramedList_run, closedInputGraph, LegShape.closedLeftRows, LegShape.closedRightRows]
  rfl

namespace ClosedLegDiagram

/-- The record of a closed diagram, read off its encoding by the lists of its tensors. -/
def listedRecordProgram (R : ResiduePalette P) (T : ℕ) :
    Program (ClosedLegDiagram R T) (LegDiagramRecord P T) (listedBits R T) (closedListedRecordBits P T) :=
  Program.ofPolytime _ _ record
    (PolytimeComputable.transport_encoding record record (fun _ => rfl) (fun _ => rfl)
      (Program.identity (closedListedRecordBits P T)).polytime)

@[simp] theorem listedRecordProgram_run (D : ClosedLegDiagram R T) :
    (listedRecordProgram R T).run D = D.record := rfl

/-- **The instance of a closed diagram**, written from the diagram in polynomial time. -/
def closedInputProgram (positive : 0 < T) :
    Program (ClosedLegDiagram R T) (CyclicTaggedInput R T) (listedBits R T) (CyclicTaggedInput.bits R T) :=
  Program.ofPolytime _ _ (closedInput positive)
    (PolytimeComputable.transport_encoding (inputMap := record) (closedInput positive)
      (fun _ => rfl)
      (fun D => by
        have h : (closedInputRawProgram P T).run D.record =
            ((D.closedInput positive).graph.val,
              (List.ofFn (D.closedInput positive).left, List.ofFn (D.closedInput positive).right)) := by
          rw [closedInputRawProgram_run, ← closedInput_left, ← closedInput_right, ← closedInput_graph]
        rw [h]
        rfl)
      (closedInputRawProgram P T).polytime)

@[simp] theorem closedInputProgram_run (positive : 0 < T) (D : ClosedLegDiagram R T) :
    (closedInputProgram (R := R) positive).run D = D.closedInput positive := rfl

/-- A fixed scalar to the power of a unary count. -/
def closedScalarPower {X : Type} {xBits : BitEncoding X} (F : ExactFieldPresentation) (scale : F.K)
    (count : Program X ℕ xBits unaryNatBitEncoding) :
    Program X F.K xBits (valueBitEncoding F.toValueCodecPresentation) := by
  let C := F.toValueCodecPresentation
  let base := constant xBits C.bitEncoding scale
  let markers := unaryMarkers.comp count
  let result := C.fieldPowerMarkersProgram.comp (base.fanout markers)
  exact (presentation_value_encoding_adapters C).toStatementProgram.comp result

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem closedScalarPower_run {X : Type} {xBits : BitEncoding X} (F : ExactFieldPresentation) (scale : F.K)
    (count : Program X ℕ xBits unaryNatBitEncoding) (x : X) :
    (closedScalarPower F scale count).run x = scale ^ count.run x := by
  change F.toValueCodecPresentation.fieldPowerMarkersProgram.run
    (scale, List.replicate (count.run x) ()) = _
  rw [SymPlGH.Statement.Presentation.fieldPowerMarkersProgram_run, List.length_replicate]

/-- The recovery: the answer times `((s_L^T)^2)^{-w_L} ((s_R^T)^2)^{-w_R}`. -/
def closedRecoverProgram (I : BundleIdentity P T) :
    Program (ClosedLegDiagram R T × P.field.K) P.field.K
      (prodBitEncoding (listedBits R T) (CyclicTaggedInput.closedValueBits P)) (CyclicTaggedInput.closedValueBits P) :=
  let first := (listedRecordProgram R T).comp (projectFirst (listedBits R T) (CyclicTaggedInput.closedValueBits P))
  let nl := (framedListLengthUnary _).comp ((closedRecLWires (P := P) (T := T)).comp first)
  let nr := (framedListLengthUnary _).comp ((closedRecRWires (P := P) (T := T)).comp first)
  let powL := closedScalarPower P.field ((I.leftScale ^ T) ^ 2)⁻¹ nl
  let powR := closedScalarPower P.field ((I.rightScale ^ T) ^ 2)⁻¹ nr
  (bitizedFieldMultiplicationProgram P.field.toValueCodecPresentation).comp
    (((bitizedFieldMultiplicationProgram P.field.toValueCodecPresentation).comp (powL.fanout powR)).fanout
      (projectSecond (listedBits R T) (CyclicTaggedInput.closedValueBits P)))

set_option backward.isDefEq.respectTransparency false in
theorem closedRecoverProgram_run (I : BundleIdentity P T) (D : ClosedLegDiagram R T) (answer : P.field.K) :
    (closedRecoverProgram (R := R) I).run (D, answer) =
      ((I.leftScale ^ T) ^ 2)⁻¹ ^ D.leftWireCount * ((I.rightScale ^ T) ^ 2)⁻¹ ^ D.rightWireCount * answer := by
  have h1 : ∀ a b : P.field.K, (bitizedFieldMultiplicationProgram P.field.toValueCodecPresentation).run (a, b) =
      a * b := fun _ _ => rfl
  simp only [closedRecoverProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    closedScalarPower_run, framedListLengthUnary_run, closedRecLWires_run, closedRecRWires_run,
    listedRecordProgram_run, h1, record, List.length_ofFn]

/-- **A closed diagram is evaluated by one instance**: the value of a closed diagram is the value
of its instance divided by `(s_L^T)^{2 w_L} (s_R^T)^{2 w_R}`. -/
def toClosedInputQuery (positive : 0 < T) (leftDivides : R.leftOrder ∣ T) (rightDivides : R.rightOrder ∣ T)
    (I : BundleIdentity P T) :
    StructuredFiniteQuery (listedBits R T) (CyclicTaggedInput.bits R T) (CyclicTaggedInput.closedValueBits P)
      (CyclicTaggedInput.closedValueBits P) ClosedLegDiagram.value CyclicTaggedInput.value :=
  (ProgramRecovery.toStructuredFiniteQuery
    { transformProgram := closedInputProgram positive
      recoverProgram := closedRecoverProgram I
      correct := fun D => by
        change (closedRecoverProgram (R := R) I).run (D, (D.closedInput positive).value) = D.value
        rw [closedRecoverProgram_run, closedInput_value positive leftDivides rightDivides I]
        have hl : ((I.leftScale ^ T) ^ 2)⁻¹ ^ D.leftWireCount * (I.leftScale ^ T) ^ (2 * D.leftWireCount) = 1 := by
          rw [pow_mul, ← mul_pow, inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ I.leftScale_ne)), one_pow]
        have hr : ((I.rightScale ^ T) ^ 2)⁻¹ ^ D.rightWireCount * (I.rightScale ^ T) ^ (2 * D.rightWireCount) = 1 := by
          rw [pow_mul, ← mul_pow, inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ I.rightScale_ne)), one_pow]
        calc _ = (((I.leftScale ^ T) ^ 2)⁻¹ ^ D.leftWireCount * (I.leftScale ^ T) ^ (2 * D.leftWireCount)) *
              (((I.rightScale ^ T) ^ 2)⁻¹ ^ D.rightWireCount * (I.rightScale ^ T) ^ (2 * D.rightWireCount)) *
                D.value := by ring
          _ = D.value := by rw [hl, hr, one_mul, one_mul] } 0)

end ClosedLegDiagram

end SymPlGH.TwoSorted
