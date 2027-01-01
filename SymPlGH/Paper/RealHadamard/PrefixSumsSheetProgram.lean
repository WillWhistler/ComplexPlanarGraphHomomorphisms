module

public import SymPlGH.Paper.RealHadamard.PrefixSumsLabelEval
public import SymPlGH.Paper.RealHadamard.EulerRunProgram
public import SymPlGH.Paper.Witnesses.ProperShoreProgram

/-!
# The pinned value of the zero sheet as a program

For Lemma 49.4: the label stage. The pinned value `sheetFormula` of the zero sheet at a
boundary of the greedy run is computed in polynomial time from the plane input, the pins of the
two shores (as lists of optional colours), the boundary, the two-power labels and the unread
vertices (`sheetFormulaProgram`, `sheetFormulaProgram_run`).

Every vertex contributes its pin code and degree residue. A fixed table gives the product of
its reference divisor and its vertex scalar, and another the field of the pinned completed
input there; the scalar split computes the odd quadratic sum of that input, and the core prefix
sum is computed on the one-sorted code of the graph along its greedy run.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.Paper.Witnesses
open SymPlGH.Complexity.Structured SymPlGH.Bridge SymPlGH.Paper.Example
open scoped BigOperators

/-! ### Pins from optional colours -/

/-- The pin read from an optional colour: the colour if it is below `l`, else no pin. -/
def pinOfCode (l : ℕ) (o : Option ℕ) : Option (Fin l) :=
  o.bind fun x => if h : x < l then some ⟨x, h⟩ else none

/-- The pins of `n` vertices read from a list of optional colours (missing entries are free). -/
def pinsOfList (l n : ℕ) (os : List (Option ℕ)) : Fin n → Option (Fin l) :=
  fun i => pinOfCode l (os[i.val]?.getD none)

theorem pinsOfList_ofFn {l n : ℕ} (p : Fin n → Option (Fin l)) :
    pinsOfList l n (List.ofFn fun i => (p i).map Fin.val) = p := by
  funext i
  unfold pinsOfList pinOfCode
  rw [List.getElem?_ofFn]
  cases h : p i with
  | none => simp [i.isLt, h]
  | some x => simp [i.isLt, h, x.isLt]

/-! ### The pin code of an optional colour -/

section Code

open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines

/-- The pin code of an optional colour is computed in polynomial time. -/
theorem fp_pinCode (l : ℕ) :
    FP (optionBits BitEncoding.nat 0) BitEncoding.nat
      (fun o => (pinMarkCode (pinOfCode l o)).val) := by
  have hb : FP (BitEncoding.bool.prod BitEncoding.nat) BitEncoding.bool
      (fun p : Bool × ℕ => decide (p.1 = true)) :=
    (fp_fst _ _).congr fun p => by simp
  have hl : FP (BitEncoding.bool.prod BitEncoding.nat) BitEncoding.bool
      (fun p : Bool × ℕ => decide (p.2 < l)) :=
    PlanarHom.RadialPotts.Numeric.fp_lt (fp_snd _ _) (fp_const _ _ l)
  have hs : FP (BitEncoding.bool.prod BitEncoding.nat) BitEncoding.nat
      (fun p : Bool × ℕ => p.2 + 1) :=
    PlanarHom.RadialPotts.Numeric.fp_add (fp_snd _ _) (fp_const _ _ 1)
  have h := FP.ite hb (FP.ite hl hs (fp_const _ _ 0)) (fp_const _ _ 0)
  refine (FP.transportInput (ea := optionBits BitEncoding.nat 0)
    (fun o : Option ℕ => match o with
      | none => (false, 0)
      | some a => (true, a)) (fun o => by cases o <;> rfl) h).congr fun o => ?_
  cases o with
  | none => rfl
  | some x =>
    simp only [Function.comp_apply, pinOfCode, Option.bind_some]
    by_cases hx : x < l
    · simp [hx, pinMarkCode]
    · simp [hx, pinMarkCode]

end Code

/-! ### Fixed tables on pin codes and residues -/

abbrev N_prefixSumsSheetProgram := natBitEncoding
abbrev U_prefixSumsSheetProgram := unaryNatBitEncoding
abbrev B_prefixSumsSheetProgram := boolBitEncoding
abbrev L_prefixSumsSheetProgram {α : Type} (e : BitEncoding α) := listBitEncoding e
abbrev P_prefixSumsSheetProgram {α β : Type} (a : BitEncoding α) (b : BitEncoding β) := prodBitEncoding a b
abbrev O_prefixSumsSheetProgram := (optionBits PlanarHom.Complexity.BitEncoding.nat 0).toFinEncoding
abbrev V_prefixSumsSheetProgram (K : ExactFieldPresentation) := valueBitEncoding K.toValueCodecPresentation
abbrev Pub := SymPlGH.TwoSorted.publicInputBits

/-- The pin code of an optional colour as a program. -/
def pinCodeProgram (l : ℕ) : Program (Option ℕ) ℕ O_prefixSumsSheetProgram N_prefixSumsSheetProgram :=
  (fp_pinCode l).toLocalProgram N_prefixSumsSheetProgram (fun _ => rfl)

@[simp] theorem pinCodeProgram_run (l : ℕ) (o : Option ℕ) :
    (pinCodeProgram l).run o = (pinMarkCode (pinOfCode l o)).val :=
  PlanarHom.Complexity.FP.toLocalProgram_run N_prefixSumsSheetProgram (fp_pinCode l) (fun _ => rfl) o

/-- A function of a pin code and a residue, extended by `d` to all pairs of numbers. -/
def codeTable {α : Type} {l p : ℕ} (f : Fin (l + 1) → Fin p → α) (d : α) (key : ℕ × ℕ) : α :=
  if h : key.1 < l + 1 ∧ key.2 < p then f ⟨key.1, h.1⟩ ⟨key.2, h.2⟩ else d

/-- All pairs of a pin code below `l + 1` and a residue below `p`. -/
def codeKeys (l p : ℕ) : List (ℕ × ℕ) :=
  (List.range (l + 1)).flatMap fun c => (List.range p).map fun j => (c, j)

/-- The fixed table of a function of a pin code and a residue. -/
def codeTableProgram {α : Type} (e : BitEncoding α) {l p : ℕ} (f : Fin (l + 1) → Fin p → α)
    (d : α) : Program (ℕ × ℕ) α (P_prefixSumsSheetProgram N_prefixSumsSheetProgram N_prefixSumsSheetProgram) e :=
  fixedFiniteValueTableProgram (P_prefixSumsSheetProgram N_prefixSumsSheetProgram N_prefixSumsSheetProgram) e (codeKeys l p) (codeTable f d) d

theorem codeTableProgram_run {α : Type} (e : BitEncoding α) {l p : ℕ}
    (f : Fin (l + 1) → Fin p → α) (d : α) (c : Fin (l + 1)) (j : Fin p) :
    (codeTableProgram e f d).run (c.val, j.val) = f c j := by
  unfold codeTableProgram
  rw [fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (by simp [codeKeys, j.isLt]; omega)]
  simp [codeTable, c.isLt, j.isLt]

/-! ### The vertices of one shore -/

/-- The pin code and the degree residue of a vertex, from its unary degree and optional colour. -/
def shoreKeyProgram (l p : ℕ) : Program (ℕ × Option ℕ) (ℕ × ℕ) (P_prefixSumsSheetProgram U_prefixSumsSheetProgram O_prefixSumsSheetProgram) (P_prefixSumsSheetProgram N_prefixSumsSheetProgram N_prefixSumsSheetProgram) :=
  ((pinCodeProgram l).comp (projectSecond U_prefixSumsSheetProgram O_prefixSumsSheetProgram)).fanout
    ((projectSecond N_prefixSumsSheetProgram N_prefixSumsSheetProgram).comp (naturalDivMod.comp
      ((unaryToBinary.comp (projectFirst U_prefixSumsSheetProgram O_prefixSumsSheetProgram)).fanout (constant (P_prefixSumsSheetProgram U_prefixSumsSheetProgram O_prefixSumsSheetProgram) N_prefixSumsSheetProgram p))))

@[simp] theorem shoreKeyProgram_run (l p d : ℕ) (o : Option ℕ) :
    (shoreKeyProgram l p).run (d, o) = ((pinMarkCode (pinOfCode l o)).val, d % p) := by
  simp [shoreKeyProgram]

/-- The pin codes and degree residues of the vertices of a shore. -/
def shoreKeysProgram (l p : ℕ) :
    Program (List ℕ × List (Option ℕ)) (List (ℕ × ℕ)) (P_prefixSumsSheetProgram (L_prefixSumsSheetProgram U_prefixSumsSheetProgram) (L_prefixSumsSheetProgram O_prefixSumsSheetProgram)) (L_prefixSumsSheetProgram (P_prefixSumsSheetProgram N_prefixSumsSheetProgram N_prefixSumsSheetProgram)) :=
  (mapFramedList (shoreKeyProgram l p)).comp (zipFramedListsWithDefault U_prefixSumsSheetProgram O_prefixSumsSheetProgram none)

theorem shoreKeysProgram_run (l p n : ℕ) (ds : Fin n → ℕ) (os : List (Option ℕ)) :
    (shoreKeysProgram l p).run (List.ofFn ds, os) =
      List.ofFn fun i => ((pinMarkCode (pinsOfList l n os i)).val, ds i % p) := by
  simp only [shoreKeysProgram, Program.comp_run, zipFramedListsWithDefault_run, mapFramedList_run]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [pinsOfList]

/-- The product over the vertices of a shore of a fixed table of the pin code and the residue. -/
def shoreProductProgram (K : ExactFieldPresentation) {l p : ℕ} (f : Fin (l + 1) → Fin p → K.K) :
    Program (List ℕ × List (Option ℕ)) K.K (P_prefixSumsSheetProgram (L_prefixSumsSheetProgram U_prefixSumsSheetProgram) (L_prefixSumsSheetProgram O_prefixSumsSheetProgram)) (V_prefixSumsSheetProgram K) :=
  (bitizedFieldListProductProgram K.toValueCodecPresentation).comp
    ((mapFramedList (codeTableProgram (V_prefixSumsSheetProgram K) f 0)).comp (shoreKeysProgram l p))

theorem shoreProductProgram_run (K : ExactFieldPresentation) {l p : ℕ} (hp : 0 < p)
    (f : Fin (l + 1) → Fin p → K.K) (n : ℕ) (ds : Fin n → ℕ) (os : List (Option ℕ)) :
    (shoreProductProgram K f).run (List.ofFn ds, os) =
      ∏ i, f (pinMarkCode (pinsOfList l n os i)) ⟨ds i % p, Nat.mod_lt _ hp⟩ := by
  simp only [shoreProductProgram, Program.comp_run, shoreKeysProgram_run, mapFramedList_run,
    bitizedFieldListProductProgram_run, List.map_ofFn]
  rw [List.prod_ofFn]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact codeTableProgram_run (V_prefixSumsSheetProgram K) f 0 (pinMarkCode (pinsOfList l n os i))
      ⟨ds i % p, Nat.mod_lt _ hp⟩

/-- The rows of fields of a shore: a fixed table of the pin code and the residue at every vertex. -/
def pinShoreRowsProgram {l p : ℕ} (f : Fin (l + 1) → Fin p → List ℕ) :
    Program (List ℕ × List (Option ℕ)) (List (List ℕ)) (P_prefixSumsSheetProgram (L_prefixSumsSheetProgram U_prefixSumsSheetProgram) (L_prefixSumsSheetProgram O_prefixSumsSheetProgram)) (L_prefixSumsSheetProgram (L_prefixSumsSheetProgram N_prefixSumsSheetProgram)) :=
  (mapFramedList (codeTableProgram (L_prefixSumsSheetProgram N_prefixSumsSheetProgram) f [])).comp (shoreKeysProgram l p)

theorem pinShoreRowsProgram_run {l p : ℕ} (hp : 0 < p) (f : Fin (l + 1) → Fin p → List ℕ) (n : ℕ)
    (ds : Fin n → ℕ) (os : List (Option ℕ)) :
    (pinShoreRowsProgram f).run (List.ofFn ds, os) =
      List.ofFn fun i => f (pinMarkCode (pinsOfList l n os i)) ⟨ds i % p, Nat.mod_lt _ hp⟩ := by
  simp only [pinShoreRowsProgram, Program.comp_run, shoreKeysProgram_run, mapFramedList_run,
    List.map_ofFn]
  refine List.ofFn_inj.mpr (funext fun i => ?_)
  exact codeTableProgram_run (L_prefixSumsSheetProgram N_prefixSumsSheetProgram) f [] (pinMarkCode (pinsOfList l n os i))
      ⟨ds i % p, Nat.mod_lt _ hp⟩

/-! ### Reading the input -/

/-- The input of the program: a plane input with the optional colours of its two shores, and a
boundary of the greedy run with the two-power labels and the unread vertices. -/
abbrev SheetInput := (PlaneInput × (List (Option ℕ) × List (Option ℕ))) × (ℕ × (List ℕ × List ℕ))

/-- The encoding of `SheetInput`. -/
abbrev sheetInputEncoding : BitEncoding SheetInput :=
  P_prefixSumsSheetProgram (P_prefixSumsSheetProgram Pub (P_prefixSumsSheetProgram (L_prefixSumsSheetProgram O_prefixSumsSheetProgram) (L_prefixSumsSheetProgram O_prefixSumsSheetProgram))) (P_prefixSumsSheetProgram N_prefixSumsSheetProgram (P_prefixSumsSheetProgram (L_prefixSumsSheetProgram N_prefixSumsSheetProgram) (L_prefixSumsSheetProgram N_prefixSumsSheetProgram)))

abbrev IE := sheetInputEncoding

/-- The plane input of a program input. -/
def sheetGraph : Program SheetInput PlaneInput IE Pub :=
  (projectFirst Pub (P_prefixSumsSheetProgram (L_prefixSumsSheetProgram O_prefixSumsSheetProgram) (L_prefixSumsSheetProgram O_prefixSumsSheetProgram))).comp (projectFirst _ _)

/-- The optional colours of the two shores. -/
def sheetPins : Program SheetInput (List (Option ℕ) × List (Option ℕ)) IE (P_prefixSumsSheetProgram (L_prefixSumsSheetProgram O_prefixSumsSheetProgram) (L_prefixSumsSheetProgram O_prefixSumsSheetProgram)) :=
  (projectSecond Pub (P_prefixSumsSheetProgram (L_prefixSumsSheetProgram O_prefixSumsSheetProgram) (L_prefixSumsSheetProgram O_prefixSumsSheetProgram))).comp (projectFirst _ _)

/-- The boundary, the two-power labels and the unread vertices. -/
def sheetRest : Program SheetInput (ℕ × (List ℕ × List ℕ)) IE (P_prefixSumsSheetProgram N_prefixSumsSheetProgram (P_prefixSumsSheetProgram (L_prefixSumsSheetProgram N_prefixSumsSheetProgram) (L_prefixSumsSheetProgram N_prefixSumsSheetProgram))) :=
  projectSecond _ _

/-- The unary degrees and the optional colours of the left shore. -/
def leftShoreInput : Program SheetInput (List ℕ × List (Option ℕ)) IE (P_prefixSumsSheetProgram (L_prefixSumsSheetProgram U_prefixSumsSheetProgram) (L_prefixSumsSheetProgram O_prefixSumsSheetProgram)) :=
  ((projectFirst (L_prefixSumsSheetProgram U_prefixSumsSheetProgram) (L_prefixSumsSheetProgram U_prefixSumsSheetProgram)).comp (OneClassIsingGrid.unaryDegreeRowsProgram.comp
      sheetGraph)).fanout
    ((projectFirst (L_prefixSumsSheetProgram O_prefixSumsSheetProgram) (L_prefixSumsSheetProgram O_prefixSumsSheetProgram)).comp sheetPins)

/-- The unary degrees and the optional colours of the right shore. -/
def rightShoreInput : Program SheetInput (List ℕ × List (Option ℕ)) IE (P_prefixSumsSheetProgram (L_prefixSumsSheetProgram U_prefixSumsSheetProgram) (L_prefixSumsSheetProgram O_prefixSumsSheetProgram)) :=
  ((projectSecond (L_prefixSumsSheetProgram U_prefixSumsSheetProgram) (L_prefixSumsSheetProgram U_prefixSumsSheetProgram)).comp (OneClassIsingGrid.unaryDegreeRowsProgram.comp
      sheetGraph)).fanout
    ((projectSecond (L_prefixSumsSheetProgram O_prefixSumsSheetProgram) (L_prefixSumsSheetProgram O_prefixSumsSheetProgram)).comp sheetPins)

theorem leftShoreInput_run (z : SheetInput) :
    leftShoreInput.run z = (List.ofFn z.1.1.val.leftDegree, z.1.2.1) := by
  simp [leftShoreInput, sheetGraph, sheetPins, OneClassIsingGrid.unaryDegreeRowsProgram_run]

theorem rightShoreInput_run (z : SheetInput) :
    rightShoreInput.run z = (List.ofFn z.1.1.val.rightDegree, z.1.2.2) := by
  simp [rightShoreInput, sheetGraph, sheetPins, OneClassIsingGrid.unaryDegreeRowsProgram_run]

/-! ### The pinned completed input -/

section Pinned

variable {F : ExactFieldPresentation} {l' r' q : ℕ} (D : TwinPhaseCompletionData F l' r' q q)

/-- The pinned input read from a program input. -/
def sheetPinned (z : SheetInput) : PinnedInput D :=
  pinInput D z.1.1 (pinsOfList l' _ z.1.2.1) (pinsOfList r' _ z.1.2.2)

/-- The row of fields at a left vertex with pin code `c` and degree residue `j`. -/
def leftMarkRow (c : Fin (l' + 1)) (j : Fin D.period) : List ℕ := [(leftMark D c j).val]

/-- The row of fields at a right vertex with pin code `c` and degree residue `j`. -/
def rightMarkRow (c : Fin (r' + 1)) (j : Fin D.period) : List ℕ := [(rightMark D c j).val]

/-- The numeric record of the pinned completed input. -/
def pinnedRecordProgram : Program SheetInput (PlaneInput × (MarkRows × MarkRows)) IE
    canonicalRecordBits :=
  sheetGraph.fanout (((pinShoreRowsProgram (leftMarkRow D)).comp leftShoreInput).fanout
    ((pinShoreRowsProgram (rightMarkRow D)).comp rightShoreInput))

theorem pinnedRecordProgram_run (z : SheetInput) :
    (pinnedRecordProgram D).run z = (pinnedResidueInput D (sheetPinned D z)).val.publicRecord := by
  simp only [pinnedRecordProgram, Program.comp_run, Program.fanout_run, leftShoreInput_run,
    rightShoreInput_run]
  rw [pinShoreRowsProgram_run D.period_pos, pinShoreRowsProgram_run D.period_pos]
  simp only [FieldedInput.publicRecord, pinnedResidueInput, sheetPinned, leftMarkRow, rightMarkRow,
    sheetGraph, Program.comp_run, projectFirst_run, List.map_cons, List.map_nil]
  refine Prod.ext rfl (Prod.ext (List.ofFn_inj.mpr (funext fun v => ?_))
    (List.ofFn_inj.mpr (funext fun v => ?_)))
  · rw [leftPin_pinInput]
    rfl
  · rw [rightPin_pinInput]
    rfl

theorem pinnedRecord_valid (z : SheetInput) :
    FieldedRecordValid (pinnedPresentation D) ((pinnedRecordProgram D).run z) := by
  rw [pinnedRecordProgram_run]
  exact FieldedInput.publicRecord_valid _

/-- The pinned completed input, as a fielded input. -/
def pinnedFieldedProgram : Program SheetInput (FieldedInput (pinnedPresentation D)) IE
    (fieldedInputBits (pinnedPresentation D)) :=
  (certifiedRecordToFieldedProgram (pinnedPresentation D)).comp
    ((pinnedRecordProgram D).certifyOutput (pinnedRecord_valid D))

theorem pinnedFieldedProgram_run (z : SheetInput) :
    (pinnedFieldedProgram D).run z = (pinnedResidueInput D (sheetPinned D z)).val := by
  simp only [pinnedFieldedProgram, Program.comp_run, certifiedRecordToFieldedProgram_run]
  have h : ((pinnedRecordProgram D).certifyOutput (pinnedRecord_valid D)).run z =
      (pinnedResidueInput D (sheetPinned D z)).val.certifiedRecord :=
    Subtype.ext (pinnedRecordProgram_run D z)
  rw [h, FieldedInput.certifiedRecord_toFieldedInput]

theorem pinnedFielded_law (z : SheetInput) :
    (pinnedPalette D).Law ((pinnedFieldedProgram D).run z) := by
  rw [pinnedFieldedProgram_run]
  exact (pinnedResidueInput D (sheetPinned D z)).property

/-- The pinned completed input, as a residue input. -/
def pinnedResidueProgram : Program SheetInput (ResidueInput (pinnedPalette D)) IE
    (residueInputBits (pinnedPalette D)) :=
  (pinnedFieldedProgram D).certifyOutput (pinnedFielded_law D)

theorem pinnedResidueProgram_run (z : SheetInput) :
    (pinnedResidueProgram D).run z = pinnedResidueInput D (sheetPinned D z) :=
  Subtype.ext (pinnedFieldedProgram_run D z)

end Pinned

/-! ### The core prefix sum -/

/-- The shore counts and the edge list of a plane input. -/
def numericGraphProgram :
    Program PlaneInput (ℕ × (ℕ × List (ℕ × ℕ))) Pub (P_prefixSumsSheetProgram U_prefixSumsSheetProgram (P_prefixSumsSheetProgram U_prefixSumsSheetProgram (L_prefixSumsSheetProgram (P_prefixSumsSheetProgram N_prefixSumsSheetProgram N_prefixSumsSheetProgram)))) :=
  Program.ofPolytime _ _ (fun g => (g.val.leftVertices, (g.val.rightVertices, g.val.edges)))
    (SymPlGH.Complexity.PolytimeComputable.transport_encoding (inputMap := id)
      (function := fun g : PlaneInput => (g.val.leftVertices, (g.val.rightVertices, g.val.edges)))
      (fun _ => rfl) (fun _ => rfl) PlaneInput.public_to_numericBitized_polytime)

theorem ofFn_flatSide (g : SymPlGH.TwoSorted.GraphCode) :
    List.ofFn (flatSide g) =
      List.replicate g.leftVertices false ++ List.replicate g.rightVertices true := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_ofFn, flatSide, List.getElem_append, List.length_replicate,
    List.getElem_replicate]
  split_ifs <;> simp <;> omega

/-- The shores of the one-sorted code: `false` on the left vertices, then `true`. -/
def flatSidesProgram :
    Program (ℕ × (ℕ × List (ℕ × ℕ))) (List Bool) (P_prefixSumsSheetProgram U_prefixSumsSheetProgram (P_prefixSumsSheetProgram U_prefixSumsSheetProgram (L_prefixSumsSheetProgram (P_prefixSumsSheetProgram N_prefixSumsSheetProgram N_prefixSumsSheetProgram)))) (L_prefixSumsSheetProgram B_prefixSumsSheetProgram) :=
  let T := P_prefixSumsSheetProgram U_prefixSumsSheetProgram (P_prefixSumsSheetProgram U_prefixSumsSheetProgram (L_prefixSumsSheetProgram (P_prefixSumsSheetProgram N_prefixSumsSheetProgram N_prefixSumsSheetProgram)))
  (appendFramedList B_prefixSumsSheetProgram).comp
    (((repeatFramedListByUnary B_prefixSumsSheetProgram).comp ((constant T (L_prefixSumsSheetProgram B_prefixSumsSheetProgram) [false]).fanout
        (projectFirst U_prefixSumsSheetProgram (P_prefixSumsSheetProgram U_prefixSumsSheetProgram (L_prefixSumsSheetProgram (P_prefixSumsSheetProgram N_prefixSumsSheetProgram N_prefixSumsSheetProgram)))))).fanout
      ((repeatFramedListByUnary B_prefixSumsSheetProgram).comp ((constant T (L_prefixSumsSheetProgram B_prefixSumsSheetProgram) [true]).fanout
        ((projectFirst U_prefixSumsSheetProgram (L_prefixSumsSheetProgram (P_prefixSumsSheetProgram N_prefixSumsSheetProgram N_prefixSumsSheetProgram))).comp (projectSecond U_prefixSumsSheetProgram (P_prefixSumsSheetProgram U_prefixSumsSheetProgram (L_prefixSumsSheetProgram (P_prefixSumsSheetProgram N_prefixSumsSheetProgram N_prefixSumsSheetProgram))))))))

theorem flatSidesProgram_run (t : ℕ × (ℕ × List (ℕ × ℕ))) :
    flatSidesProgram.run t = List.replicate t.1 false ++ List.replicate t.2.1 true := by
  simp [flatSidesProgram]

/-- The input of the core prefix sum: the one-sorted code with its shores, the greedy run, the
boundary, the two-power labels and the unread vertices. -/
def prefixInputProgram : Program SheetInput PrefixInput IE prefixInputEncoding :=
  let t := numericGraphProgram.comp sheetGraph
  let ord := numericOrdinaryCodeProgram.comp t
  (((projectSecond U_prefixSumsSheetProgram (L_prefixSumsSheetProgram (P_prefixSumsSheetProgram N_prefixSumsSheetProgram N_prefixSumsSheetProgram))).comp ord).fanout (flatSidesProgram.comp t)).fanout
    ((greedyRunProgram.comp ord).fanout sheetRest)

theorem prefixInputProgram_run (z : SheetInput) :
    prefixInputProgram.run z = (((flatCode z.1.1.val).edges, List.ofFn (flatSide z.1.1.val)),
      (greedyRun (flatCode z.1.1.val).vertices (flatCode z.1.1.val).edges, z.2)) := by
  rw [ofFn_flatSide]
  simp only [prefixInputProgram, Program.comp_run, Program.fanout_run, flatSidesProgram_run,
    numericOrdinaryCodeProgram_run, sheetGraph, sheetRest, projectFirst_run,
    projectSecond_run]
  rfl

/-- The inclusion of the integers in the field, on value words. -/
def intValueProgram (K : ExactFieldPresentation) : Program ℤ K.K intBitEncoding (V_prefixSumsSheetProgram K) :=
  (Program.ofPolytime K.toValueCodecPresentation.bitEncoding (V_prefixSumsSheetProgram K) id
    (coordinates_to_bitized_value_polytime _)).comp
    K.toValueCodecPresentation.integerScalarProgram

theorem intValueProgram_run (K : ExactFieldPresentation) (x : ℤ) :
    (intValueProgram K).run x = (x : K.K) := by
  simp [intValueProgram]
  rfl

/-! ### The program -/

section Program

variable {F : ExactFieldPresentation} {l' r' q m n : ℕ} {D : TwinPhaseCompletionData F l' r' q q}
  {row column : Fin q ≃ Fin m × Fin n} {H : Matrix (Fin n) (Fin n) ℤ}
  (SP : ScalarSplit D row column H) (hH : IsRealHadamard H)

/-- The factor of a left vertex with pin code `c` and degree residue `j`: its reference divisor
times its vertex scalar. -/
def leftVertexFactor (c : Fin (l' + 1)) (j : Fin D.period) : F.K :=
  shoreDivisor D.leftResidueDivisor c j *
    Fin.cases (motive := fun _ => F.K) (SP.sL j)
      (fun x => (D.leftPhase x ^ j.val) ^ SP.lift.period.power) c

/-- The factor of a right vertex with pin code `c` and degree residue `j`. -/
def rightVertexFactor (c : Fin (r' + 1)) (j : Fin D.period) : F.K :=
  shoreDivisor D.rightResidueDivisor c j *
    Fin.cases (motive := fun _ => F.K) (SP.sR j)
      (fun x => (D.rightPhase x ^ j.val) ^ SP.lift.period.power) c

theorem prod_leftVertexFactor (g : PlaneInput) (pL : Fin g.val.leftVertices → Option (Fin l'))
    (pR : Fin g.val.rightVertices → Option (Fin r')) :
    ∏ i, leftVertexFactor SP (pinMarkCode (pL i))
        ⟨g.val.leftDegree i % D.period, Nat.mod_lt _ D.period_pos⟩ =
      (∏ i, shoreDivisor D.leftResidueDivisor (pinMarkCode (leftPin D (pinInput D g pL pR).val i))
          (degreeResidue' D ((pinInput D g pL pR).val.graph.val.leftDegree i))) *
        ∏ i, leftScalar D SP.lift.period.power SP.sL (pinInput D g pL pR) i := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold leftVertexFactor leftScalar
  rw [leftPin_pinInput]
  cases pL i <;> rfl

theorem prod_rightVertexFactor (g : PlaneInput) (pL : Fin g.val.leftVertices → Option (Fin l'))
    (pR : Fin g.val.rightVertices → Option (Fin r')) :
    ∏ j, rightVertexFactor SP (pinMarkCode (pR j))
        ⟨g.val.rightDegree j % D.period, Nat.mod_lt _ D.period_pos⟩ =
      (∏ j, shoreDivisor D.rightResidueDivisor (pinMarkCode (rightPin D (pinInput D g pL pR).val j))
          (degreeResidue' D ((pinInput D g pL pR).val.graph.val.rightDegree j))) *
        ∏ j, rightScalar D SP.lift.period.power SP.sR (pinInput D g pL pR) j := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold rightVertexFactor rightScalar
  rw [rightPin_pinInput]
  cases pR j <;> rfl

/-- The product of the factors of the sheet: the left and right vertex factors, the odd
quadratic sum of the pinned completed input and the core prefix sum. -/
def sheetProductProgram : Program SheetInput F.K IE (V_prefixSumsSheetProgram F) :=
  (bitizedFieldMultiplicationProgram F.toValueCodecPresentation).comp
    (((shoreProductProgram F (leftVertexFactor SP)).comp leftShoreInput).fanout
      ((bitizedFieldMultiplicationProgram F.toValueCodecPresentation).comp
        (((shoreProductProgram F (rightVertexFactor SP)).comp rightShoreInput).fanout
          ((bitizedFieldMultiplicationProgram F.toValueCodecPresentation).comp
            ((SP.program.comp (pinnedResidueProgram D)).fanout
              ((intValueProgram F).comp ((prefixSumProgram hH).comp prefixInputProgram)))))))

theorem sheetProductProgram_run (z : SheetInput) :
    (sheetProductProgram SP hH).run z =
      (shoreProductProgram F (leftVertexFactor SP)).run (leftShoreInput.run z) *
        ((shoreProductProgram F (rightVertexFactor SP)).run (rightShoreInput.run z) *
          (SP.program.run ((pinnedResidueProgram D).run z) *
            (intValueProgram F).run ((prefixSumProgram hH).run (prefixInputProgram.run z)))) :=
  rfl

theorem sheetProductProgram_eq (z : SheetInput) :
    (sheetProductProgram SP hH).run z =
      sheetFormula SP hH z.1.1 (pinsOfList l' _ z.1.2.1) (pinsOfList r' _ z.1.2.2) z.2.1
        z.2.2.1 z.2.2.2 := by
  obtain ⟨⟨g, oL, oR⟩, k, βl, Ul⟩ := z
  rw [sheetProductProgram_run, leftShoreInput_run, rightShoreInput_run, pinnedResidueProgram_run,
    prefixInputProgram_run, intValueProgram_run,
    shoreProductProgram_run F D.period_pos, shoreProductProgram_run F D.period_pos,
    prod_leftVertexFactor SP g _ (pinsOfList r' _ oR),
    prod_rightVertexFactor SP g (pinsOfList l' _ oL)]
  unfold sheetFormula corePrefix pinnedFactor sheetPinned
  change _ = (_ : F.K) * ((_ : F.K) * _)
  rw [← SP.program_run]
  set X := pinInput D g (pinsOfList l' _ oL) (pinsOfList r' _ oR)
  generalize (∏ i, shoreDivisor D.leftResidueDivisor (pinMarkCode (leftPin D X.val i))
    (degreeResidue' D (X.val.graph.val.leftDegree i))) = a1
  generalize (∏ i, shoreDivisor D.rightResidueDivisor (pinMarkCode (rightPin D X.val i))
    (degreeResidue' D (X.val.graph.val.rightDegree i))) = a2
  generalize (∏ i, leftScalar D SP.lift.period.power SP.sL X i) = a3
  generalize (∏ i, rightScalar D SP.lift.period.power SP.sR X i) = a4
  generalize SP.program.run (pinnedResidueInput D X) = a5
  generalize (((prefixSumProgram hH).run _ : ℤ) : F.K) = a6
  ring

/-- **The pinned value of the zero sheet as a program** (for Lemma 49.4, the label stage): on
a plane input, the optional colours of the pins of its two shores, a boundary `k` of the greedy
run, the two-power labels `βl` and the unread vertices `Ul`, the value `sheetFormula`. -/
def sheetFormulaProgram :
    Program ((PlaneInput × (List (Option ℕ) × List (Option ℕ))) × (ℕ × (List ℕ × List ℕ))) F.K
      (prodBitEncoding (prodBitEncoding SymPlGH.TwoSorted.publicInputBits
          (prodBitEncoding
            (listBitEncoding (optionBits PlanarHom.Complexity.BitEncoding.nat 0).toFinEncoding)
            (listBitEncoding (optionBits PlanarHom.Complexity.BitEncoding.nat 0).toFinEncoding)))
        (prodBitEncoding natBitEncoding
          (prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding))))
      (valueBitEncoding F.toValueCodecPresentation) :=
  (sheetProductProgram SP hH).transport
    (fun z => sheetFormula SP hH z.1.1 (pinsOfList l' _ z.1.2.1) (pinsOfList r' _ z.1.2.2) z.2.1
      z.2.2.1 z.2.2.2) (sheetProductProgram_eq SP hH)

/-- **The run of the sheet program** (for Lemma 49.4, the label stage): with the pins given as
lists of optional colours, the program computes `sheetFormula`. -/
theorem sheetFormulaProgram_run (g : PlaneInput) (pL : Fin g.val.leftVertices → Option (Fin l'))
    (pR : Fin g.val.rightVertices → Option (Fin r')) (k : ℕ) (βl Ul : List ℕ) :
    (sheetFormulaProgram SP hH).run ((g, (List.ofFn (fun i => (pL i).map Fin.val),
        List.ofFn (fun j => (pR j).map Fin.val))), (k, (βl, Ul))) =
      sheetFormula SP hH g pL pR k βl Ul := by
  change sheetFormula SP hH g (pinsOfList l' _ _) (pinsOfList r' _ _) k βl Ul = _
  rw [pinsOfList_ofFn, pinsOfList_ofFn]

end Program

end SymPlGH.Paper.RealHadamard
