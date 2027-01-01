module

public import SymPlGH.Paper.Witnesses.PinnedShoreBridge
public import SymPlGH.Paper.Witnesses.PinnedShores
public import SymPlGH.Paper.Witnesses.RankOneProgram
public import SymPlGH.Paper.Witnesses.PinnedFacePin

/-!
# The machine for pinned inputs with shores

Pinned one-face evaluation of sorted sheets, for the one-face theorem of Section 48. From the
multigraph code, the pins and the
shore pairs of a pinned input with shores, a polynomial-time machine computes
the numbered two-sorted graph of the proper shore (`numericCode`), the point
indicator rows of the pins (`rowsOf`) and the tests that the shore is proper,
that every pin names a colour of its shore and that the pins agree.

* `fp_raw`: the record of a pinned input with shores is read in polynomial time.
* `fp_numericCode`, `fp_rowsOf`, `fp_validTest`: the computed parts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.PlanarityParitySolver
open scoped BigOperators

abbrev N_pinnedShoreProgram := BitEncoding.nat
abbrev PinnedShoreProgram.NP := N_pinnedShoreProgram.prod N_pinnedShoreProgram
open PinnedShoreProgram

/-! ### The raw record -/

/-- The raw record of a pinned input with shores: its edge list, its pins and
its shore pairs. -/
abbrev ShoreRecord := List (ℕ × ℕ) × (List (ℕ × ℕ) × List (ℕ × ℕ))

abbrev shoreRecordBits : PlanarHom.Complexity.BitEncoding ShoreRecord := NP.list.prod
    (NP.list.prod NP.list)

variable {l r : ℕ}

/-- The raw record of a pinned input with shores. -/
def PinnedShoreInput.raw (si : PinnedShoreInput l r) : ShoreRecord :=
  (si.input.graph.edges, (si.input.pinPairs, shorePairs si.shore))

theorem fp_recordOf {q : ℕ} :
    FP (pinnedBits q) (bz recordWord recordWord_injective) (PinnedFaceInput.record (q := q)) := by
  refine tm2_pullback (fp_id (bz recordWord recordWord_injective)) PinnedFaceInput.record
    (fun input => ?_) (fun _ => rfl)
  change SymPlGH.Bridge.encodeAlphabetWord (encodePinnedFaceInput input) =
    SymPlGH.Bridge.encodeAlphabetWord (recordWord input.record)
  rw [encodePinnedFaceInput_eq_record]

theorem fp_raw : FP (shoreBits l r) shoreRecordBits (PinnedShoreInput.raw (l := l) (r := r)) := by
  have hpins := fp_recordPinsWord.comp fp_readPins
  have hedges := fp_recordGraphWord.comp fp_graphEdges
  have h1 := (fp_shoreInput (l := l) (r := r)).comp fp_recordOf
  exact ((h1.comp hedges).pair ((h1.comp hpins).pair fp_shorePairs)).congr fun _ => rfl

/-! ### The computed parts -/

/-- The side table of the shore pairs: `true` on the right shore. -/
def sideTable (pairs : List (ℕ × ℕ)) : PlanarHom.PlanarityParitySolver.Assignment :=
  pairs.map fun p => (p.1, decide (p.2 = 0))

/-- The vertices below `n` of one side, in increasing order. -/
def sideList (n : ℕ) (asg : PlanarHom.PlanarityParitySolver.Assignment) (b : Bool) : List ℕ :=
  (List.range n).filter fun v => lookup asg v == b

/-- The numbering context of the shore pairs. -/
def sideContext (n : ℕ) (pairs : List (ℕ × ℕ)) :
    PlanarHom.PlanarityParitySolver.Assignment × (List ℕ × List ℕ) :=
  (sideTable pairs, (sideList n (sideTable pairs) false, sideList n (sideTable pairs) true))

/-- The numbered two-sorted graph code of a raw record. -/
def numericCode (s : ShoreRecord) : SymPlGH.TwoSorted.GraphCode where
  leftVertices := (sideList s.2.2.length (sideTable s.2.2) false).length
  rightVertices := (sideList s.2.2.length (sideTable s.2.2) true).length
  edges := s.1.map (bipartiteNumberEdge (sideContext s.2.2.length s.2.2))

/-- The row of a left vertex: the first prescribed colour, if it is a left colour. -/
def leftRow (cs : List ℕ) : List ℕ := (cs.take 1).filter fun c => decide (c < l)

/-- The row of a right vertex: the first prescribed colour, if it is a right
colour, shifted to the right colours. -/
def rightRow (cs : List ℕ) : List ℕ := ((cs.take 1).filter fun c => decide (l ≤ c)).map (· - l)

/-- The mark rows of a raw record, in the order of the numbered vertices. -/
def rowsOf (s : ShoreRecord) : MarkRows × MarkRows :=
  ((sideList s.2.2.length (sideTable s.2.2) false).map fun v => leftRow (l := l)
      (pinColours s.2.1 v),
    (sideList s.2.2.length (sideTable s.2.2) true).map fun v => rightRow (l := l)
        (pinColours s.2.1 v))

/-- The edges of a raw record joining two vertices of one side. -/
def badEdges (s : ShoreRecord) : List (ℕ × ℕ) :=
  s.1.filter fun e => lookup (sideTable s.2.2) e.1 == lookup (sideTable s.2.2) e.2

/-- The pins of a raw record naming a colour of the other shore. -/
def badPins (s : ShoreRecord) : List (ℕ × ℕ) :=
  s.2.1.filter fun p => decide (p.2 < l) == lookup (sideTable s.2.2) p.1

/-- The pins of a raw record whose colour is not the colour of the first pin
at their vertex. -/
def clashPins (s : ShoreRecord) : List (ℕ × ℕ) :=
  s.2.1.filter fun p => !decide ((pinColours s.2.1 p.1).headD 0 = p.2)

/-- The tests of a raw record: the shore is proper, every pin names a colour of
the shore of its vertex, and the pins agree. -/
def validTest (s : ShoreRecord) : Bool :=
  decide (badEdges s = []) && decide (badPins (l := l) s = []) && decide (clashPins s = [])

/-! ### Polynomial time of the computed parts -/

abbrev PinnedShoreProgram.Ctx := assignmentCode.prod (N_pinnedShoreProgram.list.prod N_pinnedShoreProgram.list)
private abbrev U := BitEncoding.ofLocal SymPlGH.unaryNatBitEncoding
private abbrev LocalEdge := PlanarHom.LocalProductRecode.localProductEncoding N_pinnedShoreProgram N_pinnedShoreProgram
private abbrev LocalEdges := PlanarHom.LocalListRecode.localListEncoding LocalEdge
private abbrev LocalInner := PlanarHom.LocalProductRecode.localProductEncoding U LocalEdges

theorem fp_recordEdges : FP shoreRecordBits NP.list (fun s : ShoreRecord => s.1) :=
  fp_fst NP.list (NP.list.prod NP.list)

theorem fp_recordPins : FP shoreRecordBits NP.list (fun s : ShoreRecord => s.2.1) :=
  (fp_snd NP.list (NP.list.prod NP.list)).comp (fp_fst NP.list NP.list)

theorem fp_recordPairs : FP shoreRecordBits NP.list (fun s : ShoreRecord => s.2.2) :=
  (fp_snd NP.list (NP.list.prod NP.list)).comp (fp_snd NP.list NP.list)

theorem fp_sideTable : FP NP.list assignmentCode sideTable := by
  have hf : FP NP (N_pinnedShoreProgram.prod BitEncoding.bool) (fun p : ℕ × ℕ => (p.1, decide (p.2 = 0))) :=
    (fp_fst N_pinnedShoreProgram N_pinnedShoreProgram).pair (PlanarHom.RadialPotts.Numeric.fp_eq (fp_snd N_pinnedShoreProgram N_pinnedShoreProgram) (fp_const NP N_pinnedShoreProgram 0))
  exact PlanarHom.ListMapMachines.fp_map NP (N_pinnedShoreProgram.prod BitEncoding.bool) _ hf

theorem fp_recordTable : FP shoreRecordBits assignmentCode
    (fun s : ShoreRecord => sideTable s.2.2) :=
  fp_recordPairs.comp fp_sideTable

theorem fp_lookupAt : FP (assignmentCode.prod N_pinnedShoreProgram) BitEncoding.bool
    (fun input : PlanarHom.PlanarityParitySolver.Assignment × ℕ => lookup input.1 input.2) :=
  ((fp_snd assignmentCode N_pinnedShoreProgram).pair (fp_fst assignmentCode N_pinnedShoreProgram)).comp fp_lookup

theorem fp_sideList (b : Bool) :
    FP shoreRecordBits N_pinnedShoreProgram.list (fun s : ShoreRecord => sideList s.2.2.length
        (sideTable s.2.2) b) := by
  have htest : FP (assignmentCode.prod N_pinnedShoreProgram) BitEncoding.bool
      (fun input : PlanarHom.PlanarityParitySolver.Assignment × ℕ => lookup input.1 input.2 == b) :=
    fp_lookupAt.comp (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_unary BitEncoding.bool
        (fun bit => bit == b))
  have hrange : FP shoreRecordBits N_pinnedShoreProgram.list (fun s : ShoreRecord => List.range s.2.2.length) :=
    (fp_recordPairs.comp (PlanarHom.ListUnaryLengthMachine.fp_length NP)).comp
      PlanarHom.UnaryArithmeticMachines.fp_range
  exact (fp_recordTable.pair hrange).comp
    (PlanarHom.ListContextFilterMachines.fp_filterWithContext assignmentCode N_pinnedShoreProgram _ htest)

theorem fp_sideContext :
    FP shoreRecordBits Ctx (fun s : ShoreRecord => sideContext s.2.2.length s.2.2) :=
  fp_recordTable.pair ((fp_sideList false).pair (fp_sideList true))

theorem fp_numericEdges :
    FP shoreRecordBits NP.list
      (fun s : ShoreRecord => s.1.map (bipartiteNumberEdge (sideContext s.2.2.length s.2.2))) :=
  (fp_sideContext.pair fp_recordEdges).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext Ctx NP NP
      (fun pair : (PlanarHom.PlanarityParitySolver.Assignment × (List ℕ × List ℕ)) × (ℕ × ℕ) =>
        bipartiteNumberEdge pair.1 pair.2) bipartiteNumberEdge_fp)

theorem fp_numericCode :
    FP shoreRecordBits (BitEncoding.ofLocal SymPlGH.TwoSorted.graphNumericEncoding)
        numericCode := by
  have hleft : FP shoreRecordBits U (fun s : ShoreRecord =>
      (sideList s.2.2.length (sideTable s.2.2) false).length) :=
    ((fp_sideList false).comp (PlanarHom.ListUnaryLengthMachine.fp_length N_pinnedShoreProgram)).comp
      PlanarHom.LocalUnaryRecode.fp_recode
  have hright : FP shoreRecordBits U (fun s : ShoreRecord =>
      (sideList s.2.2.length (sideTable s.2.2) true).length) :=
    ((fp_sideList true).comp (PlanarHom.ListUnaryLengthMachine.fp_length N_pinnedShoreProgram)).comp
      PlanarHom.LocalUnaryRecode.fp_recode
  have hitem : FP NP LocalEdge (id : ℕ × ℕ → ℕ × ℕ) := PlanarHom.LocalProductRecode.fp_recode N_pinnedShoreProgram N_pinnedShoreProgram
  have hmap := (fp_numericEdges.comp (PlanarHom.ListMapMachines.fp_map NP LocalEdge id hitem)).congr
    (g := fun s : ShoreRecord => s.1.map (bipartiteNumberEdge (sideContext s.2.2.length s.2.2)))
    (fun s => by simp)
  have hedges := hmap.comp (PlanarHom.LocalListRecode.fp_recode LocalEdge)
  have hinner := (hright.pair hedges).comp (PlanarHom.LocalProductRecode.fp_recode U LocalEdges)
  have houter := (hleft.pair hinner).comp (PlanarHom.LocalProductRecode.fp_recode U LocalInner)
  exact houter.transportOutput (ec := BitEncoding.ofLocal SymPlGH.TwoSorted.graphNumericEncoding)
    (g := numericCode) (fun _ => rfl)

theorem fp_isEmpty {α : Type} (e : PlanarHom.Complexity.BitEncoding α) :
    FP e.list BitEncoding.bool (fun xs : List α => decide (xs = [])) :=
  ((ListCodecMachines.fp_length e).comp PlanarHom.RationalCircuits.fp_nat_isZero).congr
      (fun xs => by simp)

theorem fp_colours : FP (NP.list.prod N_pinnedShoreProgram) N_pinnedShoreProgram.list
    (fun p : List (ℕ × ℕ) × ℕ => pinColours p.1 p.2) := by
  have hp : FP (N_pinnedShoreProgram.prod NP) BitEncoding.bool (fun q : ℕ × (ℕ × ℕ) => decide (q.2.1 = q.1)) :=
    (((fp_snd N_pinnedShoreProgram NP).comp (fp_fst N_pinnedShoreProgram N_pinnedShoreProgram)).pair (fp_fst N_pinnedShoreProgram NP)).comp
        PlanarHom.NatListSumMachines.fp_equal
  have hfilter := ((fp_snd NP.list N_pinnedShoreProgram).pair (fp_fst NP.list N_pinnedShoreProgram)).comp
    (PlanarHom.ListContextFilterMachines.fp_filterWithContext N_pinnedShoreProgram NP _ hp)
  exact hfilter.comp (PlanarHom.ListMapMachines.fp_map NP N_pinnedShoreProgram Prod.snd (fp_snd N_pinnedShoreProgram N_pinnedShoreProgram))

theorem fp_takeOne : FP N_pinnedShoreProgram.list N_pinnedShoreProgram.list (fun cs : List ℕ => cs.take 1) :=
  ((fp_id N_pinnedShoreProgram.list).pair (fp_const N_pinnedShoreProgram.list N_pinnedShoreProgram 1)).comp (PlanarHom.ListPrefixMachines.fp_take N_pinnedShoreProgram)

theorem fp_leftRow : FP N_pinnedShoreProgram.list N_pinnedShoreProgram.list (leftRow (l := l)) :=
  fp_takeOne.comp (PlanarHom.ListFilterMachines.fp_filter N_pinnedShoreProgram _
    (PlanarHom.RadialPotts.Numeric.fp_lt (fp_id N_pinnedShoreProgram) (fp_const N_pinnedShoreProgram N_pinnedShoreProgram l)))

theorem fp_rightRow : FP N_pinnedShoreProgram.list N_pinnedShoreProgram.list (rightRow (l := l)) := by
  have hle : FP N_pinnedShoreProgram BitEncoding.bool (fun c : ℕ => decide (l ≤ c)) :=
    (PlanarHom.RadialPotts.Numeric.fp_lt (fp_id N_pinnedShoreProgram) (fp_const N_pinnedShoreProgram N_pinnedShoreProgram l)).comp
      (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_unary BitEncoding.bool Bool.not) |>.congr
      (fun c => by
          rcases Nat.lt_or_ge c l with h | h <;> simp [h, Nat.not_le_of_lt, Nat.not_lt_of_le])
  have hsub : FP N_pinnedShoreProgram N_pinnedShoreProgram (fun c : ℕ => c - l) :=
    ((fp_id N_pinnedShoreProgram).pair (fp_const N_pinnedShoreProgram N_pinnedShoreProgram l)).comp PlanarHom.BinaryArithmetic.fp_subtraction
  exact (fp_takeOne.comp (PlanarHom.ListFilterMachines.fp_filter N_pinnedShoreProgram _ hle)).comp
    (PlanarHom.ListMapMachines.fp_map N_pinnedShoreProgram N_pinnedShoreProgram _ hsub)

theorem fp_rowsOf : FP shoreRecordBits (N_pinnedShoreProgram.list.list.prod N_pinnedShoreProgram.list.list) (rowsOf (l := l)) := by
  have hL := (fp_recordPins.pair (fp_sideList false)).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext NP.list N_pinnedShoreProgram N_pinnedShoreProgram.list
      (fun p : List (ℕ × ℕ) × ℕ => leftRow (l := l) (pinColours p.1 p.2))
          (fp_colours.comp fp_leftRow))
  have hR := (fp_recordPins.pair (fp_sideList true)).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext NP.list N_pinnedShoreProgram N_pinnedShoreProgram.list
      (fun p : List (ℕ × ℕ) × ℕ => rightRow (l := l) (pinColours p.1 p.2))
          (fp_colours.comp fp_rightRow))
  exact hL.pair hR

theorem fp_validTest : FP shoreRecordBits BitEncoding.bool (validTest (l := l)) := by
  have hedge : FP (assignmentCode.prod NP) BitEncoding.bool
      (fun q : PlanarHom.PlanarityParitySolver.Assignment ×
          (ℕ × ℕ) => lookup q.1 q.2.1 == lookup q.1 q.2.2) := by
    have h1 : FP (assignmentCode.prod NP) BitEncoding.bool
        (fun q : PlanarHom.PlanarityParitySolver.Assignment × (ℕ × ℕ) => lookup q.1 q.2.1) :=
      ((fp_fst assignmentCode NP).pair ((fp_snd assignmentCode NP).comp (fp_fst N_pinnedShoreProgram N_pinnedShoreProgram))).comp
          fp_lookupAt
    have h2 : FP (assignmentCode.prod NP) BitEncoding.bool
        (fun q : PlanarHom.PlanarityParitySolver.Assignment × (ℕ × ℕ) => lookup q.1 q.2.2) :=
      ((fp_fst assignmentCode NP).pair ((fp_snd assignmentCode NP).comp (fp_snd N_pinnedShoreProgram N_pinnedShoreProgram))).comp
          fp_lookupAt
    exact (h1.pair h2).comp (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_gate fun b => b.1 == b.2)
  have hpin : FP (assignmentCode.prod NP) BitEncoding.bool
      (fun q : PlanarHom.PlanarityParitySolver.Assignment × (ℕ × ℕ) => decide
          (q.2.2 < l) == lookup q.1 q.2.1) := by
    have h1 : FP (assignmentCode.prod NP) BitEncoding.bool
        (fun q : PlanarHom.PlanarityParitySolver.Assignment × (ℕ × ℕ) => decide (q.2.2 < l)) :=
      PlanarHom.RadialPotts.Numeric.fp_lt ((fp_snd assignmentCode NP).comp (fp_snd N_pinnedShoreProgram N_pinnedShoreProgram))
        (fp_const _ N_pinnedShoreProgram l)
    have h2 : FP (assignmentCode.prod NP) BitEncoding.bool
        (fun q : PlanarHom.PlanarityParitySolver.Assignment × (ℕ × ℕ) => lookup q.1 q.2.1) :=
      ((fp_fst assignmentCode NP).pair ((fp_snd assignmentCode NP).comp (fp_fst N_pinnedShoreProgram N_pinnedShoreProgram))).comp
          fp_lookupAt
    exact (h1.pair h2).comp (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_gate fun b => b.1 == b.2)
  have hclash : FP (NP.list.prod NP) BitEncoding.bool
      (fun q : List (ℕ × ℕ) × (ℕ × ℕ) => !decide ((pinColours q.1 q.2.1).headD 0 = q.2.2)) := by
    have hc : FP (NP.list.prod NP) N_pinnedShoreProgram.list (fun q : List (ℕ × ℕ) ×
        (ℕ × ℕ) => pinColours q.1 q.2.1) :=
      ((fp_fst NP.list NP).pair ((fp_snd NP.list NP).comp (fp_fst N_pinnedShoreProgram N_pinnedShoreProgram))).comp fp_colours
    have hh := hc.comp (PlanarHom.ListDecompositionMachines.fp_headD N_pinnedShoreProgram 0)
    have he := PlanarHom.RadialPotts.Numeric.fp_eq hh ((fp_snd NP.list NP).comp (fp_snd N_pinnedShoreProgram N_pinnedShoreProgram))
    exact (he.comp (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_unary BitEncoding.bool
        Bool.not)).congr
      (fun q => rfl)
  have hbadE := ((fp_recordTable.pair fp_recordEdges).comp
    (PlanarHom.ListContextFilterMachines.fp_filterWithContext assignmentCode NP _ hedge)).comp
        (fp_isEmpty NP)
  have hbadP := ((fp_recordTable.pair fp_recordPins).comp
    (PlanarHom.ListContextFilterMachines.fp_filterWithContext assignmentCode NP _ hpin)).comp
        (fp_isEmpty NP)
  have hclashP := ((fp_recordPins.pair fp_recordPins).comp
    (PlanarHom.ListContextFilterMachines.fp_filterWithContext NP.list NP _ hclash)).comp
        (fp_isEmpty NP)
  have hand := ((hbadE.pair hbadP).comp (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_gate fun b =>
      b.1 && b.2))
  exact ((hand.pair hclashP).comp (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_gate fun b => b.1
      && b.2)).congr
    (fun s => rfl)

end SymPlGH.Paper.Witnesses
