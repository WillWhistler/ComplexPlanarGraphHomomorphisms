module

public import SymPlGH.Evaluation.Odd.Record.StepFourRecord
public import SymPlGH.Evaluation.Odd.Record.PhaseAssemblyRead
public import SymPlGH.Evaluation.Odd.Phase.CheckEntriesProgram
public import SymPlGH.Evaluation.Odd.Record.RootCoefficient
public import SymPlGH.Complexity.Structured.FiniteProgramSelection
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Evaluation.Odd.Phase.SolveZero
public import SymPlGH.Complexity.Structured.FramedListAnyBool

/-!
# The program of Lemma 15.24 at the record from the corner tables

See Section 15.

* `CornerTablesProgramL`: **the compression of Steps 1–3** at the record: one program from the tree input
  of a gated shaped input of the realization read at every position, whose tree and cup tree are both actual,
  to the compressed
  corner tables in a chart over the record field (`CornerTablesAtL`), the two checking tuples `s_x`, `s_y`
  (at which the two products of block spinors do not vanish, when they do not vanish identically), the word
  of pieces and the codes of the colour class map `i ↦ (U_i, (s_x)_i, (s_y)_i)`, for a corner projection of
  that class map.
* `TreeEncoding.ActualTreesTest`: a program of the tree input which is `false` only when both trees are
  actual, and at whose value `true` the coefficient of the tree input is zero (a tree whose term vanishes at an
  inner step is printed as the zero tree).
* `ProductValuesProgramAt`: the coordinates of the two block products of the pair of a gated read input at
  two basis tuples
  (Lemma 15.24: the nonzero coordinates of the disjoint blocks are concatenated and the prescribed graded
  permutation applied, including its sign).
* `OverlapProgramAt`: the overlap `ψ_Q^* ψ_P` of the pair of every gated read shaped input by a program
  of the raw pair (Section 15).
* `physPhaseProgram_of_cornerTables`: **the program of Lemma 15.24 on the read inputs whose tree has a given top
  label `g`**: `0` where the test of the actual trees answers `true`, otherwise the solve of Step 4 with the
  reading carried to the member `ζ_α(α_g⁻¹ 1_α)` after the tables program assembled from these programs and
  the checking entries program (`exists_checkEntriesProgram`), under the physical identities of Step 4 at every
  input of label `g` (`PhysicalPhaseAt`) and the spanning family at the colour alphabet inside the realized
  domain. Where a product of block spinors vanishes identically the solve returns `0`
  (`Phase.Solve.phaseSolveProgram_run_of_psi_zero`), and so does the reading, since the overlap vanishes.
* `physPhaseProgram_of_labels`: the program on all read inputs from one program for each top label and a
  program reading the code of the top label (Lemma 15.24: each label is computed at its own member of
  the slot orbit).
* `recordReadEntryExistsV_of_programs`: the entry calculation on the read records from a program of
  Lemma 15.24 for one phase recipe and tree format.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open SymPlGH.Evaluation.Odd.Overlap (RawProductPair rawProductPairBits)
open SymPlGH.Evaluation.Odd.Phase (PhysTreeInput PhysTreeValid physTreeInputBits PhysPhaseProgram
  physTreeCoefficient StepFourTables)
open RecordDatum
open scoped BigOperators Matrix

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerificationData R laws} {P : PhaseRecipe R laws} {E : TreeEncoding P}

/-! ## Codes of the colours -/

namespace VerShared

variable (V : VerShared R laws)

/-- The code of a colour `(a, r, c)`: `pair a (pair r c)`. -/
def colourCode (c : V.Colour) : ℕ := Nat.pair c.1.val (Nat.pair c.2.1.val c.2.2.val)

/-- The colour code of the verification data is injective. -/
theorem colourCode_injective : Function.Injective V.colourCode := by
  rintro ⟨a, r, c⟩ ⟨a', r', c'⟩ h
  unfold colourCode at h
  obtain ⟨ha, h2⟩ := Nat.pair_eq_pair.mp h
  obtain ⟨hr, hc⟩ := Nat.pair_eq_pair.mp h2
  obtain rfl : a = a' := Fin.ext ha
  obtain rfl : r = r' := Fin.ext hr
  obtain rfl : c = c' := Fin.ext hc
  rfl

end VerShared

/-! ## The statements -/

/-- The bit encoding of the output of the compression program. -/
abbrev cornerTablesBitsL (P : PhaseRecipe R laws) :=
  prodBitEncoding (cornerTablesBits P)
    (prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding))

/-- **The compression of Lemma 15.24 at the record** (statement): one program from the tree input of
a gated shaped input of the realization (`inputs`) read at every position, whose tree and cup tree are both actual,
to the compressed corner
tables of its word of pieces in a chart over the record field, the two checking tuples, the word of pieces and
the codes of the colour class map, for a corner projection of the colour class map, the cut tree and cup states
of the realization condition and the block components `1_α M_0`. -/
def CornerTablesProgramL (Rl : P.Realizes V E) (gens : List (V.ColouredGen V.Colour V.colourLetter))
    (bs : List (V.Colour → Bool)) {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K) : Prop :=
  ∃ program : Program (PhysTreeInput (F := E.frame) E.T P.spinors.size)
      ((((List (List P.L'.K) × List (List P.L'.K)) × (List P.L'.K × List P.L'.K)) × (List ℕ × List ℕ)) ×
        (List ℕ × List ℕ))
      (physTreeInputBits (F := E.frame) E.T P.spinors.size) (cornerTablesBitsL P),
    ∀ x : ShapedInput R, x.gate → x.IsRead → Rl.inputs x → V.LiveWord (Rl.pieceWord x) →
      (R.treeOf laws x.tree x.treeLabels).isSome ∧ (R.cupTreeOf laws x.caps x.capLabels).isSome →
      ∃ (sx sy : WordIdx V.spin (Rl.pieceWord x)) (D : V.NMor [] (Rl.pieceWord x)),
        (program.run (E.raw x)).1.2 = (wordIdxNats sx, wordIdxNats sy) ∧
        (program.run (E.raw x)).2 = ((Rl.pieceWord x).map Fin.val,
          List.ofFn fun i => V.colourCode (V.colourOf (Rl.pieceWord x) sx sy i)) ∧
        ((∃ s, Rl.treeSpinor x s ≠ 0) → Rl.treeSpinor x sx ≠ 0) ∧
        ((∃ s, Rl.capSpinor x s ≠ 0) → Rl.capSpinor x sy ≠ 0) ∧
        D.ω = V.opCoords _ (V.classAverageOp _ (V.colourOf (Rl.pieceWord x) sx sy)) ∧
        CornerTablesAtL Rl.realization gens bs (Rl.pieceWord x) (V.colourOf _ sx sy) D
          (V.cornerCut D (Rl.treeState x)).1 (V.cornerCut D (Rl.capState x)).1
          (fun α => cornerBlockComponent x (Rl.pieceWord x) (Rl.pieceWord_base x) D (blockIdem α))
          (program.run (E.raw x)).1.1

/-- **The coordinates of the two block products** of the pair of every gated read shaped input whose word of pieces
is live, at two basis tuples of its word of pieces, as a program of the raw pair and the two index lists
(Theorem 15.20 and Lemma 15.24). -/
def ProductValuesProgramAt (Rl : P.Realizes V E) : Prop :=
  ∃ program : Program (RawProductPair P.sites P.spinors.size × (List ℕ × List ℕ)) (P.L'.K × P.L'.K)
      (prodBitEncoding (rawProductPairBits P.sites P.spinors.size)
        (prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding)))
      (prodBitEncoding P.L'.toValueCodecPresentation.bitEncoding P.L'.toValueCodecPresentation.bitEncoding),
    ∀ x : ShapedInput R, x.gate → x.IsRead → V.LiveWord (Rl.pieceWord x) → ∀ s s' : WordIdx V.spin (Rl.pieceWord x),
      program.run (P.overlapInput x, (wordIdxNats s, wordIdxNats s')) = (Rl.treeSpinor x s, Rl.capSpinor x s')

/-- **The overlap of the two block products of the record** (Lemma 15.21 at the pairs of the record): a
program of the raw pair returning `ψ_Q^* ψ_P` at every gated read shaped input whose word of pieces is live. -/
def OverlapProgramAt (Rl : P.Realizes V E) : Prop :=
  ∃ program : Program (RawProductPair P.sites P.spinors.size) P.L'.K
      (rawProductPairBits P.sites P.spinors.size) P.L'.toValueCodecPresentation.bitEncoding,
    ∀ x : ShapedInput R, x.gate → x.IsRead → V.LiveWord (Rl.pieceWord x) →
      program.run (P.overlapInput x) = Rl.pairOverlap x

/-! ## The tables program -/

local notation "NL" => listBitEncoding natBitEncoding

/-- **The tables program of Step 4 exists** from the compression program, the checking entries program,
the coordinates program and the overlap program: its value at the tree input of a gated read shaped input of the
realization with a live word of pieces and both trees actual is the corner tables, the three checking lists at the
tuples printed by the compression, the two coordinates and the overlap. -/
theorem exists_tablesProgram (D : RealizationData V P) (Rl : P.Realizes V E)
    (gens : List (V.ColouredGen V.Colour V.colourLetter)) (hgens : ∀ g ∈ gens, g.state.1 ∈ D.dom [] g.word)
    (bs : List (V.Colour → Bool)) {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K)
    (hcorner : CornerTablesProgramL Rl gens bs blockIdem) (hcoord : ProductValuesProgramAt Rl)
    (hov : OverlapProgramAt Rl) :
    ∃ tables : Program (PhysTreeInput (F := E.frame) E.T P.spinors.size) (Phase.Solve.Tables P.L'.K)
        (physTreeInputBits (F := E.frame) E.T P.spinors.size)
        (Phase.Solve.tablesBits P.L'.toValueCodecPresentation),
      ∀ x : ShapedInput R, x.gate → x.IsRead → Rl.inputs x → V.LiveWord (Rl.pieceWord x) →
        (R.treeOf laws x.tree x.treeLabels).isSome ∧ (R.cupTreeOf laws x.caps x.capLabels).isSome →
        ∃ (sx sy : WordIdx V.spin (Rl.pieceWord x)) (Dst : V.NMor [] (Rl.pieceWord x))
          (tab : (List (List P.L'.K) × List (List P.L'.K)) × (List P.L'.K × List P.L'.K)),
          ((∃ s, Rl.treeSpinor x s ≠ 0) → Rl.treeSpinor x sx ≠ 0) ∧
          ((∃ s, Rl.capSpinor x s ≠ 0) → Rl.capSpinor x sy ≠ 0) ∧
          Dst.ω = V.opCoords _ (V.classAverageOp _ (V.colourOf (Rl.pieceWord x) sx sy)) ∧
          CornerTablesAtL Rl.realization gens bs (Rl.pieceWord x) (V.colourOf _ sx sy) Dst
            (V.cornerCut Dst (Rl.treeState x)).1 (V.cornerCut Dst (Rl.capState x)).1
            (fun α => cornerBlockComponent x (Rl.pieceWord x) (Rl.pieceWord_base x) Dst (blockIdem α)) tab ∧
          tables.run (E.raw x) = (tab.1, (tab.2,
            (((familyIndex gens.length (Rl.pieceWord x).length bs).map fun nb =>
                checkEntry D.toPhaseRealization gens _ (V.colourOf _ sx sy) nb sx sx,
              ((familyIndex gens.length (Rl.pieceWord x).length bs).map fun nb =>
                  checkEntry D.toPhaseRealization gens _ (V.colourOf _ sx sy) nb sy sy,
                (familyIndex gens.length (Rl.pieceWord x).length bs).map fun nb =>
                  checkEntry D.toPhaseRealization gens _ (V.colourOf _ sx sy) nb sx sy)),
              (Rl.treeSpinor x sx, (Rl.capSpinor x sy, Rl.pairOverlap x))))) := by
  obtain ⟨corner, hcp⟩ := hcorner
  obtain ⟨coord, hco⟩ := hcoord
  obtain ⟨ovp, hovp⟩ := hov
  obtain ⟨chk, hchk⟩ := exists_checkEntriesProgram D gens hgens V.colourCode
    V.colourCode_injective bs
  let KB := P.L'.toValueCodecPresentation.bitEncoding
  let KL := listBitEncoding KB
  let KLL := listBitEncoding KL
  let tabB := prodBitEncoding (prodBitEncoding KLL KLL) (prodBitEncoding KL KL)
  let SB := prodBitEncoding NL NL
  let OutB := prodBitEncoding (prodBitEncoding tabB SB) SB
  let RawB := physTreeInputBits (F := E.frame) E.T P.spinors.size
  let PairB := rawProductPairBits P.sites P.spinors.size
  -- projections of the compression output
  let tabP := (projectFirst tabB SB).comp ((projectFirst (prodBitEncoding tabB SB) SB).comp corner)
  let sxyP := (projectSecond tabB SB).comp ((projectFirst (prodBitEncoding tabB SB) SB).comp corner)
  let ucP := (projectSecond (prodBitEncoding tabB SB) SB).comp corner
  let sxP := (projectFirst NL NL).comp sxyP
  let syP := (projectSecond NL NL).comp sxyP
  let uP := (projectFirst NL NL).comp ucP
  let cP := (projectSecond NL NL).comp ucP
  let pairP : Program (PhysTreeInput (F := E.frame) E.T P.spinors.size) (RawProductPair P.sites P.spinors.size)
      RawB PairB :=
    (projectSecond (listBitEncoding (finBitEncoding E.T.nodes)) PairB).comp
      (projectSecond (listBitEncoding (finBitEncoding E.T.nodes))
        (prodBitEncoding (listBitEncoding (finBitEncoding E.T.nodes)) PairB))
  let chkAtP := fun (sP s'P : Program (PhysTreeInput (F := E.frame) E.T P.spinors.size) (List ℕ) RawB NL) =>
    chk.comp (uP.fanout (cP.fanout (sP.fanout s'P)))
  let coordP := coord.comp (pairP.fanout (sxP.fanout syP))
  let ψP := (projectFirst KB KB).comp coordP
  let ψQ := (projectSecond KB KB).comp coordP
  let ovP := ovp.comp pairP
  let tables := ((projectFirst (prodBitEncoding KLL KLL) (prodBitEncoding KL KL)).comp tabP).fanout
    (((projectSecond (prodBitEncoding KLL KLL) (prodBitEncoding KL KL)).comp tabP).fanout
      (((chkAtP sxP sxP).fanout ((chkAtP syP syP).fanout (chkAtP sxP syP))).fanout
        (ψP.fanout (ψQ.fanout ovP))))
  refine ⟨tables, fun x hx hr hin hl hact => ?_⟩
  obtain ⟨sx, sy, Dst, hs, huc, hnx, hny, hD, htab⟩ := hcp x hx hr hin hl hact
  refine ⟨sx, sy, Dst, (corner.run (E.raw x)).1.1, hnx, hny, hD, htab, ?_⟩
  have hpair : pairP.run (E.raw x) = P.overlapInput x := E.raw_pair x
  have hsx : sxP.run (E.raw x) = wordIdxNats sx := congrArg Prod.fst hs
  have hsy : syP.run (E.raw x) = wordIdxNats sy := congrArg Prod.snd hs
  have hu : uP.run (E.raw x) = (Rl.pieceWord x).map Fin.val := congrArg Prod.fst huc
  have hc : cP.run (E.raw x) = List.ofFn fun i => V.colourCode (V.colourOf (Rl.pieceWord x) sx sy i) :=
    congrArg Prod.snd huc
  have hchkAt : ∀ (sP s'P : Program (PhysTreeInput (F := E.frame) E.T P.spinors.size) (List ℕ) RawB NL)
      (s s' : WordIdx V.spin (Rl.pieceWord x)), sP.run (E.raw x) = wordIdxNats s →
      s'P.run (E.raw x) = wordIdxNats s' →
      (chkAtP sP s'P).run (E.raw x) = (familyIndex gens.length (Rl.pieceWord x).length bs).map fun nb =>
        checkEntry D.toPhaseRealization gens _ (V.colourOf _ sx sy) nb s s' := by
    intro sP s'P s s' h1 h2
    change chk.run (uP.run (E.raw x), (cP.run (E.raw x), (sP.run (E.raw x), s'P.run (E.raw x)))) = _
    rw [hu, hc, h1, h2]
    exact hchk (Rl.pieceWord x) (V.colourOf _ sx sy) (fun i => rfl) s s'
  have hcoordr : coordP.run (E.raw x) = (Rl.treeSpinor x sx, Rl.capSpinor x sy) := by
    change coord.run (pairP.run (E.raw x), (sxP.run (E.raw x), syP.run (E.raw x))) = _
    rw [hpair, hsx, hsy, hco x hx hr hl sx sy]
  change ((corner.run (E.raw x)).1.1.1, ((corner.run (E.raw x)).1.1.2,
    (((chkAtP sxP sxP).run (E.raw x), ((chkAtP syP syP).run (E.raw x), (chkAtP sxP syP).run (E.raw x))),
      ((coordP.run (E.raw x)).1, ((coordP.run (E.raw x)).2, ovp.run (pairP.run (E.raw x))))))) = _
  rw [hchkAt sxP sxP sx sx hsx hsx, hchkAt syP syP sy sy hsy hsy, hchkAt sxP syP sx sy hsx hsy, hcoordr,
    hpair, hovp x hx hr hl]

/-! ## The program of Lemma 15.24 on the read inputs -/

/-- **The entry of a gated shaped input of a domain is the reading of its coefficient** (Lemma 15.24,
`recordOf_shaped`): under the identity of the coefficient of the two trees with the entry on the read inputs of the
domain, the coefficient of the tree input is `ι(ζ_α(v^* u))`. -/
theorem physTreeCoefficient_eqOn {D : ShapedInput R → Prop} (hcorrect : E.CorrectReadOn D) (x : ShapedInput R)
    (hD : D x) (hx : x.gate) (hr : x.IsRead) :
    physTreeCoefficient (F := E.frame) E.T P.conj' E.reading (E.raw x) =
      P.ι (∑ i, R.reading i * R.shapedCoeff laws x.tree x.caps x.treeLabels x.capLabels i) := by
  rw [hcorrect x hD hx hr]
  congr 1
  change R.recordOf laws (Expr.comp x.tree x.caps) (x.rootLabel, x.treeLabels, x.capLabels) = _
  rw [R.recordOf_shaped laws x.tree x.caps x.treeLabels x.capLabels x.rootLabel]
  exact ite_eq_left_of_eq_true _ _ (eq_true hx)

/-- **The entry of a gated shaped input is the reading of its coefficient** at a tree format correct on all read
inputs. -/
theorem physTreeCoefficient_eq (hcorrect : E.CorrectRead) (x : ShapedInput R) (hx : x.gate) (hr : x.IsRead) :
    physTreeCoefficient (F := E.frame) E.T P.conj' E.reading (E.raw x) =
      P.ι (∑ i, R.reading i * R.shapedCoeff laws x.tree x.caps x.treeLabels x.capLabels i) :=
  physTreeCoefficient_eqOn (D := fun _ => True) (fun x _ => hcorrect x) x trivial hx hr

/-- **The read inputs whose tree has the top label `g`.** -/
def TreeEncoding.AdmissibleReadAt (E : TreeEncoding P) (g : R.Perms)
    (raw : PhysTreeInput (F := E.frame) E.T P.spinors.size) : Prop :=
  ∃ x : ShapedInput R, x.gate ∧ x.IsRead ∧ R.topLabel x.tree x.treeLabels = g ∧ E.raw x = raw

/-- **The read inputs of a domain whose tree has the top label `g`.** -/
def TreeEncoding.AdmissibleReadAtOn (E : TreeEncoding P) (D : ShapedInput R → Prop) (g : R.Perms)
    (raw : PhysTreeInput (F := E.frame) E.T P.spinors.size) : Prop :=
  ∃ x : ShapedInput R, D x ∧ x.gate ∧ x.IsRead ∧ R.topLabel x.tree x.treeLabels = g ∧ E.raw x = raw

/-- **A test of the actual trees on the tree inputs** (Lemma 15.24: a tree whose term vanishes at an inner step
by rule 1 is printed as the zero tree): a program of the tree input which is `false` at a gated read shaped input
only when its tree and its cup tree are both actual, and at whose value `true` the coefficient of the tree input
is zero. -/
def TreeEncoding.ActualTreesTest (E : TreeEncoding P) : Prop :=
  ∃ test : Program (PhysTreeInput (F := E.frame) E.T P.spinors.size) Bool
      (physTreeInputBits (F := E.frame) E.T P.spinors.size) boolBitEncoding,
    ∀ x : ShapedInput R, x.gate → x.IsRead →
      (test.run (E.raw x) = false →
        (R.treeOf laws x.tree x.treeLabels).isSome ∧ (R.cupTreeOf laws x.caps x.capLabels).isSome) ∧
      (test.run (E.raw x) = true → physTreeCoefficient (F := E.frame) E.T P.conj' E.reading (E.raw x) = 0)

/-- **A test of the live words on the tree inputs**: a program of the tree input which is `false` at a gated read
shaped input exactly when its word of pieces is live. -/
def LiveTestAt (Rl : P.Realizes V E) : Prop :=
  ∃ test : Program (PhysTreeInput (F := E.frame) E.T P.spinors.size) Bool
      (physTreeInputBits (F := E.frame) E.T P.spinors.size) boolBitEncoding,
    ∀ x : ShapedInput R, x.gate → x.IsRead → (test.run (E.raw x) = false ↔ V.LiveWord (Rl.pieceWord x))

/-- **Lemma 15.24 at the record on the read inputs of one top label, from the corner tables**: for a realization
given by an embedding of `L′` (`RealizationData`) at the member
of the slot orbit reached by the top label `g`, the program of Lemma 15.24 exists on the tree inputs of gated
shaped inputs read at every position whose tree has the top label `g`, all of them inputs of the realization,
from the test of the actual trees, the test of the live words (`LiveTestAt`), the vanishing of the entry at the
inputs whose word of pieces is not live, the
compression program (`CornerTablesProgramL`), the coordinates and overlap programs, the spanning family at the
colour alphabet inside the realized domain with every transposition variant, and the physical identities of the
linear equations at every such input and every pair of checking tuples (`PhysicalPhaseAt`). The weights of the solve are
the reading carried to the member, `ζ_α(α_g⁻¹ 1_α)`. Where one of the two tests answers `true` the program
returns `0`; where a product of block spinors vanishes identically the solve returns `0`, and so does the reading,
since the overlap vanishes (Lemma 15.24). -/
theorem physPhaseProgram_of_cornerTables (D : RealizationData V P) (Rl : P.Realizes V E)
    (hRl : Rl.realization = D.toPhaseRealization) (hcorrect : E.CorrectRead)
    (gens : List (V.ColouredGen V.Colour V.colourLetter))
    (hsp : V.SpanningForIn (fun U => (D.dom [] U : Set (R.OMap (R.jflat V.base []) (R.jflat V.base U)))) gens)
    (bs : List (V.Colour → Bool)) (hbs : ∀ b, b ∈ bs) {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K)
    (g : R.Perms) (hin : ∀ x : ShapedInput R, x.gate → x.IsRead → R.topLabel x.tree x.treeLabels = g → Rl.inputs x)
    (htest : E.ActualTreesTest) (hlive : LiveTestAt Rl)
    (hdead : ∀ x : ShapedInput R, x.gate → x.IsRead → R.topLabel x.tree x.treeLabels = g →
      ¬ V.LiveWord (Rl.pieceWord x) →
        ∑ i, R.reading i * R.shapedCoeff laws x.tree x.caps x.treeLabels x.capLabels i = 0)
    (hcorner : CornerTablesProgramL Rl gens bs blockIdem) (hcoord : ProductValuesProgramAt Rl)
    (hov : OverlapProgramAt Rl)
    (hphys : ∀ x : ShapedInput R, x.gate → x.IsRead → R.topLabel x.tree x.treeLabels = g →
      ∀ (sx sy : WordIdx V.spin (Rl.pieceWord x)) (Dst : V.NMor [] (Rl.pieceWord x)),
      Dst.ω = V.opCoords _ (V.classAverageOp _ (V.colourOf (Rl.pieceWord x) sx sy)) →
        PhysicalPhaseAt Rl gens bs blockIdem x sx sy Dst) :
    Nonempty (PhysPhaseProgram (F := E.frame) E.T P.spinors P.conj' E.reading (E.AdmissibleReadAt g)) := by
  obtain ⟨tables, htables⟩ := exists_tablesProgram D Rl gens hsp.1 bs blockIdem hcorner hcoord hov
  obtain ⟨test, htest⟩ := htest
  obtain ⟨ltest, hltest⟩ := hlive
  refine ⟨Phase.physPhaseProgram_of_testedTables (F := E.frame) E.T P.spinors P.conj' E.reading
    (E.AdmissibleReadAt g) a' (fun α => P.ι (∑ i, R.reading i * (R.slotAction g⁻¹ *ᵥ blockIdem α) i))
    (orBoolProgram.comp (test.fanout ltest)) tables ?_ ?_⟩
  · rintro raw - ⟨x, hx, hr, htop, rfl⟩ ht
    have ht' : test.run (E.raw x) = true ∨ ltest.run (E.raw x) = true := by
      change (test.run (E.raw x) || ltest.run (E.raw x)) = true at ht
      simpa only [Bool.or_eq_true] using ht
    rcases ht' with ht' | ht'
    · exact (htest x hx hr).2 ht'
    · have hl : ¬ V.LiveWord (Rl.pieceWord x) := fun hl => by
        rw [(hltest x hx hr).2 hl] at ht'
        exact Bool.false_ne_true ht'
      rw [physTreeCoefficient_eq hcorrect x hx hr, hdead x hx hr htop hl, map_zero]
  · rintro raw - ⟨x, hx, hr, rfl, rfl⟩ ht
    have ht' : test.run (E.raw x) = false ∧ ltest.run (E.raw x) = false := by
      change (test.run (E.raw x) || ltest.run (E.raw x)) = false at ht
      simpa only [Bool.or_eq_false_iff] using ht
    have hl := (hltest x hx hr).1 ht'.2
    obtain ⟨sx, sy, Dst, tab, hnx, hny, hD, htab, htr⟩ :=
      htables x hx hr (hin x hx hr rfl) hl ((htest x hx hr).1 ht'.1)
    have hph := hphys x hx hr rfl sx sy Dst hD
    rw [htr, physTreeCoefficient_eq hcorrect x hx hr]
    by_cases hψ : Rl.treeSpinor x sx = 0 ∨ Rl.capSpinor x sy = 0
    · refine (Phase.phaseSolveProgram_run_of_psi_zero' P.conj' a' _ _ _ _ _ _ _ hψ).trans ?_
      have hov0 : Rl.pairOverlap x = 0 := by
        unfold PhaseRecipe.Realizes.pairOverlap
        rcases hψ with h | h
        · have hall : ∀ s, Rl.treeSpinor x s = 0 := fun s => by
            by_contra hs
            exact hnx ⟨s, hs⟩ h
          simp [hall]
        · have hall : ∀ s, Rl.capSpinor x s = 0 := fun s => by
            by_contra hs
            exact hny ⟨s, hs⟩ h
          simp [hall]
      obtain ⟨γ, hζ, -, h0, -, -⟩ := hph
      rw [hζ, h0 hov0]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, map_zero]
      rfl
    · push Not at hψ
      exact Phase.phaseSolveProgram_of_stepFour _ _ _ _
        (stepFourTables_at D Rl hRl gens hsp bs hbs blockIdem x (hin x hx hr rfl) sx sy Dst hD tab htab hph hψ.1
          hψ.2)

end SymPlGH.Evaluation.Odd.Record
