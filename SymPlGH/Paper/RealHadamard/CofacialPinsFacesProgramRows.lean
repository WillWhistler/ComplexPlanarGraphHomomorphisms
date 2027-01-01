module

public import SymPlGH.Paper.RealHadamard.CofacialPinsProgramAssembly
public import SymPlGH.Paper.RealHadamard.CofacialPinsProgramFacesDefs
public import SymPlGH.Complexity.Structured.FramedListCons

/-!
# The sector systems of the evaluation with pins on several faces as programs

Standard polynomial-time programs for the numeric data of the evaluation with `k`
specified faces. The colours of the pins are their states modulo `64`. The row of a
group and bit is the XOR, over the vertices whose pin lies in the group, of the
adjacency rows placed in the block of the bit; it is written by a fold over these
block rows. For a fixed sector, the group rows form a fixed list of such programs,
and the value of the sector system is read off the elimination of the one-face
label rows of the colours together with the group rows, as for one face.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Algorithm.Pfaffian SymPlGH.Problem.GraphMatrix
open SymPlGH.Bridge.FiniteNetworkCyclicSmith

noncomputable section

abbrev N_cofacialPinsFacesProgramRows := natBitEncoding
abbrev U_cofacialPinsFacesProgramRows := unaryNatBitEncoding
abbrev B_cofacialPinsFacesProgramRows := boolBitEncoding
abbrev CofacialPinsFacesProgramRows.Z := intBitEncoding
open CofacialPinsFacesProgramRows
abbrev L_cofacialPinsFacesProgramRows {α : Type} (e : BitEncoding α) := listBitEncoding e
abbrev P_cofacialPinsFacesProgramRows {α β : Type} (a : BitEncoding α) (b : BitEncoding β) := prodBitEncoding a b
abbrev E_cofacialPinsFacesProgramRows := P_cofacialPinsFacesProgramRows N_cofacialPinsFacesProgramRows N_cofacialPinsFacesProgramRows
abbrev CofacialPinsFacesProgramRows.ON := optionBitEncoding N_cofacialPinsFacesProgramRows
abbrev R_cofacialPinsFacesProgramRows := P_cofacialPinsFacesProgramRows (L_cofacialPinsFacesProgramRows B_cofacialPinsFacesProgramRows) B_cofacialPinsFacesProgramRows
abbrev CofacialPinsFacesProgramRows.OR := optionBitEncoding R_cofacialPinsFacesProgramRows
abbrev OB_cofacialPinsFacesProgramRows := optionBitEncoding (L_cofacialPinsFacesProgramRows OR)
abbrev CofacialPinsFacesProgramRows.GE := pinnedNumericGraphEncoding

/-! ### The colours of the pins -/

/-- The colour of a state: the state modulo `64`. -/
def stateColourProgram : Program ℕ ℕ N_cofacialPinsFacesProgramRows N_cofacialPinsFacesProgramRows :=
  subtract.comp ((Program.identity N_cofacialPinsFacesProgramRows).fanout
    (multiplication.comp ((stateShiftProgram 6).fanout (constant N_cofacialPinsFacesProgramRows N_cofacialPinsFacesProgramRows 64))))

@[simp] theorem stateColourProgram_run (s : ℕ) : stateColourProgram.run s = s % 64 := by
  simp [stateColourProgram]
  omega

def colourPinProgram : Program (ℕ × ℕ) (ℕ × ℕ) E_cofacialPinsFacesProgramRows E_cofacialPinsFacesProgramRows :=
  (projectFirst N_cofacialPinsFacesProgramRows N_cofacialPinsFacesProgramRows).fanout (stateColourProgram.comp (projectSecond N_cofacialPinsFacesProgramRows N_cofacialPinsFacesProgramRows))

/-- The numeric pinned graph with the faces of the pins forgotten. -/
def colourInputProgram : Program PinnedNumericGraph PinnedNumericGraph GE GE :=
  ((projectFirst (P_cofacialPinsFacesProgramRows U_cofacialPinsFacesProgramRows (L_cofacialPinsFacesProgramRows E_cofacialPinsFacesProgramRows)) (L_cofacialPinsFacesProgramRows E_cofacialPinsFacesProgramRows)).fanout
    ((mapFramedList colourPinProgram).comp (projectSecond (P_cofacialPinsFacesProgramRows U_cofacialPinsFacesProgramRows (L_cofacialPinsFacesProgramRows E_cofacialPinsFacesProgramRows)) (L_cofacialPinsFacesProgramRows E_cofacialPinsFacesProgramRows)))).transport
    (fun g => (g.1, colourPins g.2)) (by
      rintro ⟨⟨n, edges⟩, pins⟩
      simp [colourPins, colourPinProgram])

@[simp] theorem colourInputProgram_run (n : ℕ) (edges pins : List (ℕ × ℕ)) :
    colourInputProgram.run ((n, edges), pins) = ((n, edges), colourPins pins) := rfl

/-! ### Membership in a group -/

/-- Whether a state belongs to a fixed group. -/
def stateInGroupProgram (key : ℕ × Bool × (Bool × Bool)) : Program ℕ Bool N_cofacialPinsFacesProgramRows B_cofacialPinsFacesProgramRows :=
  (ofFiniteDomain (P_cofacialPinsFacesProgramRows B_cofacialPinsFacesProgramRows (P_cofacialPinsFacesProgramRows B_cofacialPinsFacesProgramRows (P_cofacialPinsFacesProgramRows B_cofacialPinsFacesProgramRows B_cofacialPinsFacesProgramRows))) B_cofacialPinsFacesProgramRows fun p : Bool × Bool × Bool × Bool =>
      p.1 && (p.2.1 == key.2.1) && (p.2.2.1 == key.2.2.1) && (p.2.2.2 == key.2.2.2)).comp
    ((equal.comp ((stateShiftProgram 6).fanout (constant N_cofacialPinsFacesProgramRows N_cofacialPinsFacesProgramRows key.1))).fanout
      ((stateBitProgram 5).fanout ((stateBitProgram 2).fanout (stateBitProgram 1))))

@[simp] theorem stateInGroupProgram_run (key : ℕ × Bool × (Bool × Bool)) (s : ℕ) :
    (stateInGroupProgram key).run s = stateInGroup key s := by
  simp [stateInGroupProgram, stateInGroup]

/-- Whether a table entry is a pin of a fixed group. -/
def entryInGroupProgram (key : ℕ × Bool × (Bool × Bool)) : Program (Option ℕ) Bool ON B_cofacialPinsFacesProgramRows :=
  (selectByBool B_cofacialPinsFacesProgramRows).comp ((optionIsSome N_cofacialPinsFacesProgramRows).fanout
    (((stateInGroupProgram key).comp (optionGetD N_cofacialPinsFacesProgramRows 0)).fanout (constant ON B_cofacialPinsFacesProgramRows false)))

@[simp] theorem entryInGroupProgram_run (key : ℕ × Bool × (Bool × Bool)) (entry : Option ℕ) :
    (entryInGroupProgram key).run entry = match entry with
      | none => false
      | some s => stateInGroup key s := by
  cases entry <;> simp [entryInGroupProgram]

/-! ### The XOR of a list of rows -/

private theorem boolList_size (l : List Bool) : (L_cofacialPinsFacesProgramRows B_cofacialPinsFacesProgramRows).size l = 2 * (2 * l.length + 1) := by
  rw [listBitEncoding_size]
  congr 1
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [listEncodingTokenCount, boolBitEncoding_size, ih, List.length_cons]; ring

private theorem foldl_xorPadded_length : ∀ (consumed : List (List Bool)) (acc : List Bool),
    (consumed.foldl (fun state entry => boolRowXorPadded state entry) acc).length = acc.length
  | [], _ => rfl
  | e :: rest, acc => by
    rw [List.foldl_cons, foldl_xorPadded_length rest]
    simp [boolRowXorPadded]

theorem xorRow_prefixBound :
    IntermediateStateSizeBound (L_cofacialPinsFacesProgramRows B_cofacialPinsFacesProgramRows) (L_cofacialPinsFacesProgramRows B_cofacialPinsFacesProgramRows) boolRowXorPaddedProgram.run (monomialMajorant 1 1) := by
  intro initial entries consumed remaining _
  simp only [monomialMajorant_eval]
  change (L_cofacialPinsFacesProgramRows B_cofacialPinsFacesProgramRows).size (consumed.foldl (fun state entry => boolRowXorPadded state entry) initial) ≤ _
  rw [boolList_size, foldl_xorPadded_length, ← boolList_size]
  simp only [inputEncoding, prodBitEncoding_size, pow_one, one_mul]
  omega

/-- The componentwise XOR of a list of words onto a first word. -/
def xorRowsProgram : Program (List Bool × List (List Bool)) (List Bool) (P_cofacialPinsFacesProgramRows (L_cofacialPinsFacesProgramRows B_cofacialPinsFacesProgramRows) (L_cofacialPinsFacesProgramRows (L_cofacialPinsFacesProgramRows B_cofacialPinsFacesProgramRows))) (L_cofacialPinsFacesProgramRows B_cofacialPinsFacesProgramRows) :=
  threadedListFold (L_cofacialPinsFacesProgramRows B_cofacialPinsFacesProgramRows) (L_cofacialPinsFacesProgramRows B_cofacialPinsFacesProgramRows) boolRowXorPaddedProgram 1 1 xorRow_prefixBound

@[simp] theorem xorRowsProgram_run (initial : List Bool) (rows : List (List Bool)) :
    xorRowsProgram.run (initial, rows) = rows.foldl boolRowXorPadded initial := rfl

/-! ### The row of a group and bit -/

/-- An adjacency row placed in a block, given the zero word of width `n`. -/
def CofacialPinsFacesProgramRows.blockProgram (c : Bool) :
    Program (List Bool × List Bool) (List Bool) (P_cofacialPinsFacesProgramRows (L_cofacialPinsFacesProgramRows B_cofacialPinsFacesProgramRows) (L_cofacialPinsFacesProgramRows B_cofacialPinsFacesProgramRows)) (L_cofacialPinsFacesProgramRows B_cofacialPinsFacesProgramRows) :=
  if c then (appendFramedList B_cofacialPinsFacesProgramRows).comp (swapProduct (L_cofacialPinsFacesProgramRows B_cofacialPinsFacesProgramRows) (L_cofacialPinsFacesProgramRows B_cofacialPinsFacesProgramRows)) else appendFramedList B_cofacialPinsFacesProgramRows

theorem CofacialPinsFacesProgramRows.blockProgram_run (n : ℕ) (c : Bool) (row : List Bool) :
    (blockProgram c).run (row, List.replicate n false) = blockRow n c row := by
  cases c <;> simp [blockProgram, blockRow]

def CofacialPinsFacesProgramRows.vertexDataPart :
    Program PinnedNumericGraph (List (List Bool × Option ℕ)) GE (L_cofacialPinsFacesProgramRows (P_cofacialPinsFacesProgramRows (L_cofacialPinsFacesProgramRows B_cofacialPinsFacesProgramRows) ON)) :=
  (zipFramedListsWithDefault (L_cofacialPinsFacesProgramRows B_cofacialPinsFacesProgramRows) ON none).comp (adjacencyRowsProgram.fanout pinTableProgram)

theorem CofacialPinsFacesProgramRows.mapIdx_eq_range {α β : Type} (n : ℕ) (a : List α) (b : List β) (d : β)
    (ha : a.length = n) (da : α) :
    a.mapIdx (fun i x => (x, b[i]?.getD d)) =
      (List.range n).map fun v => (a.getD v da, b.getD v d) := by
  subst ha
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    have hi : i < a.length := by simpa using h₁
    simp [hi, List.getD_eq_getElem?_getD]

private theorem foldl_xorPadded_eq {α : Type} (g : α → List Bool) (m : ℕ) :
    ∀ (l : List α) (acc : List Bool), acc.length = m → (∀ v ∈ l, (g v).length = m) →
      l.foldl (fun a v => boolRowXorPadded a (g v)) acc =
        l.foldl (fun a v => boolRowXor a (g v)) acc
  | [], _, _, _ => rfl
  | v :: rest, acc, hacc, hg => by
    have hv := hg v List.mem_cons_self
    rw [List.foldl_cons, List.foldl_cons,
      boolRowXorPadded_eq_boolRowXor _ _ (by rw [hacc, hv])]
    exact foldl_xorPadded_eq g m rest _ (by simp [boolRowXor, hacc, hv])
      (fun w hw => hg w (List.mem_cons_of_mem _ hw))

theorem foldl_filter_xor {α : Type} (p q : α → Bool) (hpq : ∀ v, p v = q v)
    (g h : α → List Bool) (hgh : ∀ v, g v = h v) (m : ℕ) (l : List α)
    (hl : ∀ v ∈ l, (h v).length = m) (acc : List Bool) (hacc : acc.length = m) :
    (l.filter p).foldl (fun a v => boolRowXorPadded a (g v)) acc =
      (l.filter q).foldl (fun a v => boolRowXor a (h v)) acc := by
  have hp : p = q := funext hpq
  have hg : g = h := funext hgh
  subst hp hg
  exact foldl_xorPadded_eq g m _ acc hacc (fun v hv => hl v (List.mem_filter.mp hv).1)

theorem blockRow_length (n : ℕ) (c : Bool) {row : List Bool} (h : row.length = n) :
    (blockRow n c row).length = 2 * n := by
  cases c <;> simp [blockRow, h] <;> omega

/-- The row of a fixed group and bit, with a fixed target, of a numeric pinned
graph whose pin table holds the states. -/
def groupRowProgram (key : ℕ × Bool × (Bool × Bool)) (c target : Bool) :
    Program PinnedNumericGraph BoolParityRow GE R_cofacialPinsFacesProgramRows := by
  let members := (filterFramedList ((entryInGroupProgram key).comp (projectSecond (L_cofacialPinsFacesProgramRows B_cofacialPinsFacesProgramRows) ON))).comp
    vertexDataPart
  let rows := (mapFramedList (projectFirst (L_cofacialPinsFacesProgramRows B_cofacialPinsFacesProgramRows) ON)).comp members
  let zeros := (mapFramedList (constant unitBitEncoding B_cofacialPinsFacesProgramRows false)).comp
    (unaryMarkers.comp numericVertexCountProgram)
  let blocks := (mapFramedList (blockProgram c)).comp
    ((attachRetainedToFramedList (L_cofacialPinsFacesProgramRows B_cofacialPinsFacesProgramRows) (L_cofacialPinsFacesProgramRows B_cofacialPinsFacesProgramRows)).comp (rows.fanout zeros))
  let initial := (mapFramedList (constant unitBitEncoding B_cofacialPinsFacesProgramRows false)).comp
    (unaryMarkers.comp (doubleUnary.comp numericVertexCountProgram))
  let word := xorRowsProgram.comp (initial.fanout blocks)
  exact (word.fanout (constant GE B_cofacialPinsFacesProgramRows target)).transport
    (fun g => groupRow g.1.1 (adjacencyRows g.1.1 g.1.2) (pinTable g.1.1 g.2) key c target) (by
      rintro ⟨⟨n, edges⟩, pins⟩
      simp only [word, initial, blocks, zeros, rows, members, vertexDataPart,
        numericVertexCountProgram,
        Program.comp_run, Program.fanout_run, xorRowsProgram_run, mapFramedList_run,
        attachRetainedToFramedList_run, filterFramedList_run, zipFramedListsWithDefault_run,
        adjacencyRowsProgram_run, pinTableProgram_run, projectFirst_run,
        constant_run, doubleUnary_run, unaryMarkers, List.map_replicate, groupRow]
      rw [mapIdx_eq_range n _ _ _ (adjacencyRows_length n edges) [], List.filter_map]
      simp only [List.map_map, List.foldl_map]
      congr 1
      refine foldl_filter_xor _ _ (fun v => ?_) _ _ (fun v => ?_) (2 * n) _
        (fun v hv => blockRow_length n c (adjacencyRows_getD_length edges (List.mem_range.mp hv)))
        _ List.length_replicate
      · simp only [Program.comp_run, Function.comp_apply, projectSecond_run,
          entryInGroupProgram_run]
        cases (pinTable n pins).getD v none <;> rfl
      · simp [blockProgram_run])

@[simp] theorem groupRowProgram_run (key : ℕ × Bool × (Bool × Bool)) (c target : Bool) (n : ℕ)
    (edges pins : List (ℕ × ℕ)) :
    (groupRowProgram key c target).run ((n, edges), pins) =
      groupRow n (adjacencyRows n edges) (pinTable n pins) key c target := rfl

/-! ### The group rows of a sector -/

/-- A fixed list of programs on one input, as one program writing the list of
their outputs. -/
def programList {I O : Type} {eI : BitEncoding I} {eO : BitEncoding O} :
    List (Program I O eI eO) → Program I (List O) eI (L_cofacialPinsFacesProgramRows eO)
  | [] => constant eI (L_cofacialPinsFacesProgramRows eO) []
  | p :: ps => (consFramedList eO).comp (p.fanout (programList ps))

@[simp] theorem programList_run {I O : Type} {eI : BitEncoding I} {eO : BitEncoding O}
    (ps : List (Program I O eI eO)) (x : I) :
    (programList ps).run x = ps.map fun p => p.run x := by
  induction ps with
  | nil => simp [programList]
  | cons p ps ih => simp [programList, ih]

/-- The group rows of a fixed sector of `k` faces. -/
def groupRowsProgram (k : ℕ) (sector : List (Bool × Bool)) :
    Program PinnedNumericGraph (List BoolParityRow) GE (L_cofacialPinsFacesProgramRows R_cofacialPinsFacesProgramRows) :=
  (programList (((groupKeys k).zip sector).flatMap fun entry =>
      [groupRowProgram entry.1 false entry.2.1, groupRowProgram entry.1 true entry.2.2])).transport
    (fun g => groupRows k g.1.1 g.1.2 (pinTable g.1.1 g.2) sector) (by
      rintro ⟨⟨n, edges⟩, pins⟩
      simp [groupRows, List.map_flatMap])

@[simp] theorem groupRowsProgram_run (k : ℕ) (sector : List (Bool × Bool)) (n : ℕ)
    (edges pins : List (ℕ × ℕ)) :
    (groupRowsProgram k sector).run ((n, edges), pins) =
      groupRows k n edges (pinTable n pins) sector := rfl

/-! ### Widths of the rows of a sector system -/

private theorem foldl_xor_length {α : Type} (g : α → List Bool) (m : ℕ) :
    ∀ (l : List α) (acc : List Bool), acc.length = m → (∀ v ∈ l, (g v).length = m) →
      (l.foldl (fun a v => boolRowXor a (g v)) acc).length = m
  | [], _, hacc, _ => hacc
  | v :: rest, acc, hacc, hg => by
    have hv := hg v List.mem_cons_self
    rw [List.foldl_cons]
    exact foldl_xor_length g m rest _ (by simp [boolRowXor, hacc, hv])
      (fun w hw => hg w (List.mem_cons_of_mem _ hw))

private theorem groupRow_width (n : ℕ) (edges : List (ℕ × ℕ)) (table : List (Option ℕ))
    (key : ℕ × Bool × (Bool × Bool)) (c target : Bool) :
    (groupRow n (adjacencyRows n edges) table key c target).1.length = 2 * n :=
  foldl_xor_length _ (2 * n) _ _ List.length_replicate (fun _ hv =>
    blockRow_length n c (adjacencyRows_getD_length edges
      (List.mem_range.mp (List.mem_filter.mp hv).1)))

private theorem groupRows_width (k n : ℕ) (edges : List (ℕ × ℕ)) (table : List (Option ℕ))
    (sector : List (Bool × Bool)) :
    ∀ row ∈ groupRows k n edges table sector, row.1.length = 2 * n := by
  intro row hrow
  simp only [groupRows, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hrow
  obtain ⟨_, _, rfl | rfl⟩ := hrow <;> exact groupRow_width _ _ _ _ _ _

/-! ### The value of a sector system -/

/-- The rows of a sector system: the label rows of the colours, then the group rows. -/
def sectorRowsProgram (k : ℕ) (sector : List (Bool × Bool)) :
    Program PinnedNumericGraph (List BoolParityRow) GE (L_cofacialPinsFacesProgramRows R_cofacialPinsFacesProgramRows) :=
  (appendFramedList R_cofacialPinsFacesProgramRows).comp
    ((labelRowsProgram.comp colourInputProgram).fanout (groupRowsProgram k sector))

@[simp] theorem sectorRowsProgram_run (k : ℕ) (sector : List (Bool × Bool)) (n : ℕ)
    (edges pins : List (ℕ × ℕ)) :
    (sectorRowsProgram k sector).run ((n, edges), pins) =
      labelRows n edges (pinTable n (colourPins pins)) ++
        groupRows k n edges (pinTable n pins) sector := by
  simp [sectorRowsProgram]

def sectorBasisPart (k : ℕ) (sector : List (Bool × Bool)) :
    Program PinnedNumericGraph (Option BoolParityBasis) GE OB_cofacialPinsFacesProgramRows :=
  boolAddRowsOptionProgram.comp (initialLabelBasisProgram.fanout (sectorRowsProgram k sector))

theorem sectorBasisPart_run (k : ℕ) (sector : List (Bool × Bool)) (n : ℕ)
    (edges pins : List (ℕ × ℕ)) :
    (sectorBasisPart k sector).run ((n, edges), pins) =
      boolBasisAddRows (List.replicate (2 * n) none)
        (labelRows n edges (pinTable n (colourPins pins)) ++
          groupRows k n edges (pinTable n pins) sector) := by
  simp only [sectorBasisPart, Program.comp_run, Program.fanout_run, sectorRowsProgram_run,
    boolAddRowsOptionProgram_run, initialLabelBasisProgram_run]
  exact boolAddRowsOptionFold_eq_basisAddRows _ _ (boolBasisWellShaped_replicate_none _) (by
    intro row hrow
    rw [List.length_replicate]
    rcases List.mem_append.mp hrow with h | h
    · exact length_of_mem_labelRows n edges _ row h
    · exact groupRows_width k n edges _ sector row h)

def CofacialPinsFacesProgramRows.phaseDataPart :
    Program PinnedNumericGraph CofacialGraphData GE cofacialGraphDataEncoding :=
  (unaryToBinary.comp numericVertexCountProgram).fanout
    (numericEdgesProgram.fanout (pinFrequencyBitsProgram.comp colourInputProgram))

theorem CofacialPinsFacesProgramRows.phaseDataPart_run (n : ℕ) (edges pins : List (ℕ × ℕ)) :
    phaseDataPart.run ((n, edges), pins) =
      (n, (edges, pinFrequencyBits (pinTable n (colourPins pins)))) := by
  simp [phaseDataPart, numericVertexCountProgram, numericEdgesProgram]

/-- The value of the system of a fixed sector of `k` faces. -/
def sectorSystemValueProgram (k : ℕ) (sector : List (Bool × Bool)) :
    Program PinnedNumericGraph ℤ GE Z :=
  (cofacialBasisValueProgram.comp ((sectorBasisPart k sector).fanout phaseDataPart)).transport
    (fun g => sectorSystemValue k g.1.1 g.1.2 g.2 sector) (by
      rintro ⟨⟨n, edges⟩, pins⟩
      simp only [Program.comp_run, Program.fanout_run, sectorBasisPart_run, phaseDataPart_run,
        cofacialBasisValueProgram_run]
      rfl)

@[simp] theorem sectorSystemValueProgram_run (k : ℕ) (sector : List (Bool × Bool)) (n : ℕ)
    (edges pins : List (ℕ × ℕ)) :
    (sectorSystemValueProgram k sector).run ((n, edges), pins) =
      sectorSystemValue k n edges pins sector := rfl

end

end SymPlGH.Paper.RealHadamard
