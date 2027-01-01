module

public import SymPlGH.Evaluation.Odd.Record.ReadCupRows
public import SymPlGH.Evaluation.Odd.Record.Bent.BentCorner
public import SymPlGH.Evaluation.Odd.Record.ReaderCorner
public import SymPlGH.Evaluation.Odd.Record.Cut.CutPassExpands
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalReadCups
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalReadCaps
public import SymPlGH.Evaluation.Odd.Record.SnakeGenuine
public import SymPlGH.Evaluation.Odd.Record.WordSnake
public import SymPlGH.Evaluation.Odd.Record.PassageTwo
public import SymPlGH.Evaluation.Odd.Record.LetterMapUnit
public import SymPlGH.Evaluation.Odd.Record.RowsSelectedOut

@[expose] public section

attribute [local simp] Function.swap

/-!
# The zigzag of a letter and the rows of its read cup and read cap

Section 14 (the read cups: selection at `i, j` vanishes for `i ≠ j`, and summing the equal-index terms returns the
cup), Section 12 (the cup of `U` at the right block `u(c)` is a nonzero multiple of an isomorphism, Lemma 13.23),
Lemma 13.23 (the zigzag identity of the opened cup and cap of `Y`, restricted to the left label `u` and the right
label `w`, is the identity of `z_u F(Y) z_w`; so where `z_u F(Y) z_w` is nonzero at a pair of blocks, the restricted
cap is nonzero there).

Over a datum with genuine cups and caps (`CupsGenuine`, `CapsGenuine`), a single datum letter `b` is the word of one
name read as `b`, its dual orientation as `bᵛ` (`singleLo`). On the diagonal its read cup is its opened cup read on the
first leg and its read cap is its opened cap read on the second leg (`readCupT_single_diag`, `readCapT_single_diag`),
when the transported readers at two different slots kill the cups and the caps (`CupOffDiag`, `CapOffDiag`). Along
the snake (`R.Snake`, from the genuine cups and caps by `snake_of_cupsCapsGenuine`) the two compose to the reader
(`zigzag_reads`). As an expression, the zigzag `(cup_b ⊗ 1_b) ; (1_b ⊗ cap_b)` read at the slot `i` of `b` and of
`bᵛ` (`zigE`, `zigLabels`) has the row of the identity (`zig_row_ne_zero_iff`): it is nonzero at a column exactly
when `(b, i)` has a left block there. The rules of the rows of composites and tensor products then make the read cup
nonzero at that left block (`cupRow_of_zig`) and the read cap nonzero at the column (`capRow_of_zig`).

The rows of the read cups and the read caps of the single letters follow (`MoritaLines.cupVecRows_single`, when every
block is a left block of every line letter at every slot, and `WordLines.capVecRows_single`), and with them the
transposed lines of the duals and the rows of the turns and the cap turns of all words (`MoritaLines.dualLines_of_zig`,
`MoritaLines.cupVecRows_of_zig`, `WordLines.capVecRows_of_zig`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (Letter Word dualLetter letterCupOf letterCapOf CupsGenuine CapsGenuine readsPos wordCup
  wordCap cupRep capRep)
open RecordDatum
open SymPlGH.NativeOwner
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The transported readers at two different slots kill the cup of every letter** (Section 14 and Lemma 13.23). -/
def CupOffDiag : Prop :=
  ∀ (b : Fin R.letters) (i j : ℕ), i ≠ j →
    R.selAt laws [b, R.dual b] (fun k => if k = 0 then i else j) *
      ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ (Matrix.of fun p q => R.cup b p q)) = 0

/-- **The cap of every letter kills the transported readers at two different slots** (Section 14 and Lemma 13.23). -/
def CapOffDiag : Prop :=
  ∀ (b : Fin R.letters) (i j : ℕ), i ≠ j →
    ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ (Matrix.of fun p q => R.cap b p q)) *
      R.selAt laws [R.dual b, b] (fun k => if k = 0 then i else j) = 0

/-- **Genuine cups and caps satisfy the snake identities** when the duals have the dimensions of the letters. -/
theorem snake_of_cupsCapsGenuine (hdim : ∀ a, R.letterDim (R.dual a) = R.letterDim a) (genuine : CupsGenuine R)
    (genuineC : CapsGenuine R) : R.Snake :=
  R.snake_of_genuine hdim (fun a x y => by
      rw [genuine a x y]
      exact if_congr (by rw [Fin.ext_iff, Fin.val_cast, eq_comm]) rfl rfl)
    (fun a y x => by
      rw [genuineC a y x]
      exact if_congr (by rw [Fin.ext_iff, Fin.val_cast]) rfl rfl)

/-- The letter map reading every name as one datum letter, and its dual orientation as the dual letter. -/
def singleLo (b : Fin R.letters) : Letter → Fin R.letters := fun x => if x.2 then R.dual b else b

/-- For an involutive dual, the letter of the dual of `x` is the dual of the letter of `x`. -/
theorem singleLo_dual (hdd : ∀ a, R.dual (R.dual a) = a) (b : Fin R.letters) (x : Letter) :
    singleLo b (dualLetter x) = R.dual (singleLo b x) := by
  rcases x with ⟨k, _ | _⟩ <;> simp [singleLo, hdd]

/-- **The transported readers of a letter at all its slots sum to the identity.** -/
theorem sum_selAt_single (a : Fin R.letters) :
    ∑ j : Fin (R.readerCount a), R.selAt laws [a] (fun _ => j.val) = 1 := by
  have hterm : ∀ j : Fin (R.readerCount a), R.selAt laws [a] (fun _ => j.val) =
      firstOn (R.reader a j) (WordIdx R.letterDim []) * passOn (R.refPassage laws a) 1 := by
    intro j
    change firstOn (R.readerAt a j.val) _ * passOn _ (R.selAt laws [] _) = _
    have hr : R.readerAt a j.val = R.reader a j := by simp [RecordDatum.readerAt]
    rw [hr]
    rfl
  simp only [hterm, passOn_one, Matrix.mul_one]
  rw [← RecordDatum.firstOn_sum, laws.reader_sum, RecordDatum.firstOn_one]

/-- **The opened readers of a letter at all its slots sum to the opened identity.** -/
theorem sum_oreadsAt_single (a : Fin R.letters) :
    ∑ j : Fin (R.readerCount a), oreadsAt laws [a] (fun _ => j.val) = oid laws [a] := by
  unfold oreadsAt
  rw [← Expr.leftExtend_sum, sum_selAt_single, oid_eq_leftExtend]

variable (hdd : ∀ a, R.dual (R.dual a) = a) (b : Fin R.letters)

/-- **The genuine cup of the single letter is the opened cup of the letter.** -/
theorem cupT_single (genuine : CupsGenuine R) :
    (cupT laws (singleLo b) (letterCupOf (singleLo b) (singleLo_dual hdd b))
      (forced_letterCupOf laws _ (singleLo_dual hdd b)) [((0 : ℕ), false)] : R.OMap [] [b, R.dual b]) =
      ocup laws b := by
  refine eq_of_atUnit laws (R.term_leftLinear laws _ _) (obimod_ocup laws b).1 ?_
  have hc := (exists_consistent_forced (laws := laws) _ (forced_wordCup_of (singleLo b)
    (letterCupOf (singleLo b) (singleLo_dual hdd b)) (forced_letterCupOf laws _ (singleLo_dual hdd b))
      [((0 : ℕ), false)])).choose_spec
  have hu := unitOf_forced (laws := laws) _ _ (forced_wordCup_of (singleLo b)
    (letterCupOf (singleLo b) (singleLo_dual hdd b)) (forced_letterCupOf laws _ (singleLo_dual hdd b))
      [((0 : ℕ), false)]) hc
  change R.unitOf laws (wordCup _ _ [((0 : ℕ), false)]) _ = _
  rw [hu]
  have key : (Expr.value R.letterDim R.signatureMat (wordCup (singleLo b)
      (letterCupOf (singleLo b) (singleLo_dual hdd b)) [((0 : ℕ), false)]) :
        Matrix (WordIdx R.letterDim [b, R.dual b]) (WordIdx R.letterDim []) L.K) = R.cup b := by
    ext y x
    refine (SymPlGH.Record.Direct.mapRep_wordCup (mapRep_letterCupOf _ (singleLo_dual hdd b) genuine)
      [((0 : ℕ), false)] y x).trans ?_
    obtain ⟨y0, y1, ⟨⟩⟩ := y
    obtain ⟨⟩ := x
    show cupRep 1 [y0.val, y1.val] [] = R.cup b (y0, (y1, ())) ()
    rw [genuine b y0 y1]
    simp [cupRep, eq_comm]
  show conjugate (wordPassage (R.refPassage laws) []) (wordPassage (R.refPassage laws) [b, R.dual b])
      (Expr.value R.letterDim R.signatureMat (wordCup (singleLo b)
        (letterCupOf (singleLo b) (singleLo_dual hdd b)) [((0 : ℕ), false)])) =
    atUnit (R.regAlgebra laws) (ocomplete laws (R.cup b))
  rw [key]
  unfold ocomplete
  rw [completion_eq_leftExtend, atUnit_leftExtend]

/-- **The genuine cap of the single letter is the opened cap of the letter.** -/
theorem capT_single (genuine : CapsGenuine R) :
    (capT laws (singleLo b) (letterCapOf (singleLo b) (singleLo_dual hdd b))
      (forced_letterCapOf (laws := laws) _ (singleLo_dual hdd b)) [((0 : ℕ), false)] : R.OMap [R.dual b, b] []) =
      ocap laws b := by
  refine eq_of_atUnit laws (R.term_leftLinear laws _ _) (obimod_ocap laws b).1 ?_
  have hc := (exists_consistent_forced (laws := laws) _ (forced_wordCap_of (singleLo b)
    (letterCapOf (singleLo b) (singleLo_dual hdd b)) (forced_letterCapOf (laws := laws) _ (singleLo_dual hdd b))
      [((0 : ℕ), false)])).choose_spec
  have hu := unitOf_forced (laws := laws) _ _ (forced_wordCap_of (singleLo b)
    (letterCapOf (singleLo b) (singleLo_dual hdd b)) (forced_letterCapOf (laws := laws) _ (singleLo_dual hdd b))
      [((0 : ℕ), false)]) hc
  change R.unitOf laws (wordCap _ _ [((0 : ℕ), false)]) _ = _
  rw [hu]
  have key : (Expr.value R.letterDim R.signatureMat (wordCap (singleLo b)
      (letterCapOf (singleLo b) (singleLo_dual hdd b)) [((0 : ℕ), false)]) :
        Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim [R.dual b, b]) L.K) = R.cap b := by
    ext y x
    refine (SymPlGH.Record.Direct.mapRep_wordCap (mapRep_letterCapOf _ (singleLo_dual hdd b) genuine)
      [((0 : ℕ), false)] y x).trans ?_
    obtain ⟨x0, x1, ⟨⟩⟩ := x
    obtain ⟨⟩ := y
    show capRep 1 [] [x0.val, x1.val] = R.cap b () (x0, (x1, ()))
    rw [genuine b x0 x1]
    simp [capRep, eq_comm]
  show conjugate (wordPassage (R.refPassage laws) [R.dual b, b]) (wordPassage (R.refPassage laws) [])
      (Expr.value R.letterDim R.signatureMat (wordCap (singleLo b)
        (letterCapOf (singleLo b) (singleLo_dual hdd b)) [((0 : ℕ), false)])) =
    atUnit (R.regAlgebra laws) (ocomplete laws (R.cap b))
  rw [key]
  unfold ocomplete
  rw [completion_eq_leftExtend, atUnit_leftExtend]

/-- **The read cup of the single letter on the diagonal is its cup read on the first leg** (Section 14: selection at
`i, j` vanishes for `i ≠ j`, and summing the equal-index terms returns the cup). -/
theorem readCupT_single_diag (genuine : CupsGenuine R) (cupDiagR : CupOffDiag laws)
    (p : ℕ → ℕ) (hp : p 0 = p 1) (h1 : p 1 < R.readerCount (R.dual b)) :
    (readCupT laws (singleLo b) (letterCupOf (singleLo b) (singleLo_dual hdd b))
      (forced_letterCupOf laws _ (singleLo_dual hdd b)) [((0 : ℕ), false)] p : R.OMap [] [b, R.dual b]) =
    ocomp laws (otensor laws (oreadsAt laws [b] p) (oid laws [R.dual b])) (ocup laws b) := by
  have hterm : ∀ j : ℕ, (readCupT laws (singleLo b) (letterCupOf (singleLo b) (singleLo_dual hdd b))
      (forced_letterCupOf laws _ (singleLo_dual hdd b)) [((0 : ℕ), false)] (R.appendPos [b] p (fun _ => j)) :
        R.OMap [] [b, R.dual b]) =
      ocomp laws (otensor laws (oreadsAt laws [b] p) (oreadsAt laws [R.dual b] (fun _ => j))) (ocup laws b) := by
    intro j
    unfold readCupT
    rw [cupT_single laws hdd b genuine, ← oreadsAt_append]
    rfl
  rw [← sum_oreadsAt_single laws (R.dual b), otensor_sum_right, ocomp_sum_left,
    Finset.sum_eq_single ⟨p 1, h1⟩]
  · rw [← hterm]
    unfold readCupT
    congr 1
  · intro j _ hj
    rw [← hterm]
    refine readCupT_letter_eq_zero (singleLo b) (singleLo_dual hdd b) genuine cupDiagR _ _ ?_
    simp only [RecordDatum.appendPos]
    intro h
    apply hj
    ext
    simpa [hp] using h.symm
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The read cap of the single letter on the diagonal is its cap read on the second leg** (Section 14). -/
theorem readCapT_single_diag (genuine : CapsGenuine R) (capDiagR : CapOffDiag laws)
    (p : ℕ → ℕ) (hp : p 0 = p 1) (h0 : p 0 < R.readerCount (R.dual b)) :
    (readCapT laws (singleLo b) (letterCapOf (singleLo b) (singleLo_dual hdd b))
      (forced_letterCapOf (laws := laws) _ (singleLo_dual hdd b)) [((0 : ℕ), false)] p : R.OMap [R.dual b, b] []) =
    ocomp laws (ocap laws b) (otensor laws (oid laws [R.dual b]) (oreadsAt laws [b] (fun k => p (k + 1)))) := by
  have hterm : ∀ j : ℕ, (readCapT laws (singleLo b) (letterCapOf (singleLo b) (singleLo_dual hdd b))
      (forced_letterCapOf (laws := laws) _ (singleLo_dual hdd b)) [((0 : ℕ), false)]
        (R.appendPos [R.dual b] (fun _ => j) (fun k => p (k + 1))) : R.OMap [R.dual b, b] []) =
      ocomp laws (ocap laws b) (otensor laws (oreadsAt laws [R.dual b] (fun _ => j))
        (oreadsAt laws [b] (fun k => p (k + 1)))) := by
    intro j
    unfold readCapT
    rw [capT_single laws hdd b genuine, ← oreadsAt_append]
    rfl
  rw [← sum_oreadsAt_single laws (R.dual b), otensor_sum_left, ocomp_sum_right,
    Finset.sum_eq_single ⟨p 0, h0⟩]
  · rw [← hterm]
    unfold readCapT
    congr 1
  · intro j _ hj
    rw [← hterm]
    refine readCapT_letter_eq_zero (singleLo b) (singleLo_dual hdd b) genuine capDiagR _ _ ?_
    simp only [RecordDatum.appendPos]
    intro h
    apply hj
    ext
    simpa [hp] using h
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- An opened reader layer is idempotent. -/
theorem ocomp_oreadsAt_self (u : List (Fin R.letters)) (q : ℕ → ℕ) :
    ocomp laws (oreadsAt laws u q) (oreadsAt laws u q) = oreadsAt laws u q := by
  refine eq_of_atUnit laws (R.leftLinear_compNode laws (obimod_oreadsAt laws u q).1 _)
    (obimod_oreadsAt laws u q).1 ?_
  rw [ocomp, atUnit_compNode, atUnit_oreadsAt, R.selAt_idem laws]

/-- The cup of a letter read on its first leg. -/
def cupRead1 (q : ℕ → ℕ) : R.OMap [] ([b] ++ [R.dual b]) :=
  ocomp laws (otensor laws (oreadsAt laws [b] q) (oid laws [R.dual b])) (ocup laws b)

/-- The cap of a letter read on its second leg. -/
def capRead2 (q : ℕ → ℕ) : R.OMap ([R.dual b] ++ [b]) [] :=
  ocomp laws (ocap laws b) (otensor laws (oid laws [R.dual b]) (oreadsAt laws [b] q))

/-- The cup side of the zigzag. -/
def zigCup (q : ℕ → ℕ) : R.OMap ([] ++ [b]) (([b] ++ [R.dual b]) ++ [b]) :=
  otensor laws (cupRead1 laws b q) (oid laws [b])

/-- The cap side of the zigzag. -/
def zigCap (q : ℕ → ℕ) : R.OMap ([b] ++ ([R.dual b] ++ [b])) ([b] ++ []) :=
  otensor laws (oid laws [b]) (capRead2 laws b q)

/-- **The zigzag of a letter with its readers is the reader** (Lemma 13.23; the zigzag identity of the opened cup and
cap of `Y`, restricted to labels, is the identity of `z_u F(Y) z_w`): the cup read on its first leg and the cap read
on its second leg, composed along the snake, give the reader. -/
theorem zigzag_reads (snake : R.Snake) (q : ℕ → ℕ) :
    ocomp laws (zigCap laws b q) (zigCup laws b q) = (oreadsAt laws [b] q : R.OMap ([] ++ [b]) ([b] ++ [])) := by
  have hΘ := obimod_oreadsAt laws [b] q
  have hL : R.OBimod laws (cupRead1 laws b q) :=
    obimod_ocomp (obimod_otensor hΘ (obimod_oid laws _)) (obimod_ocup laws b)
  have hB : (otensor laws (oid laws [b]) (otensor laws (oid laws [R.dual b]) (oreadsAt laws [b] q)) :
      R.OMap ([b] ++ ([R.dual b] ++ [b])) ([b] ++ ([R.dual b] ++ [b]))) =
      otensor laws (oid laws ([b] ++ [R.dual b])) (oreadsAt laws [b] q) := by
    rw [← otensor_oid_oid, otensor_assoc]
    rfl
  have hM : (ocomp laws (otensor laws (oid laws [b]) (otensor laws (oid laws [R.dual b]) (oreadsAt laws [b] q)))
      (zigCup laws b q) : R.OMap ([] ++ [b]) ([b] ++ ([R.dual b] ++ [b]))) =
      ocomp laws (zigCup laws b q) (oreadsAt laws [b] q) := by
    calc (ocomp laws (otensor laws (oid laws [b]) (otensor laws (oid laws [R.dual b]) (oreadsAt laws [b] q)))
          (zigCup laws b q) : R.OMap ([] ++ [b]) ([b] ++ ([R.dual b] ++ [b])))
        = ocomp laws (otensor laws (oid laws ([b] ++ [R.dual b])) (oreadsAt laws [b] q)) (zigCup laws b q) :=
          congrArg (fun X => ocomp laws X (zigCup laws b q)) hB
      _ = otensor laws (ocomp laws (oid laws ([b] ++ [R.dual b])) (cupRead1 laws b q))
            (ocomp laws (oreadsAt laws [b] q) (oid laws [b])) :=
          otensor_ocomp_obimod laws _ _ _ _ hL hΘ
      _ = otensor laws (cupRead1 laws b q) (oreadsAt laws [b] q) := by
          rw [ocomp_oid_left laws _ hL.1, ocomp_oid_right]
      _ = ocomp laws (otensor laws (cupRead1 laws b q) (oid laws [b]))
            (otensor laws (oid laws []) (oreadsAt laws [b] q)) :=
          (otensor_oid_comp_oid_otensor _ _ hΘ.1).symm
      _ = ocomp laws (zigCup laws b q) (oreadsAt laws [b] q) := by
          rw [oid_nil_otensor laws _ hΘ.1]
          rfl
  have hbend : ocomp laws (otensor laws (oid laws [b]) (ocap laws b)) (zigCup laws b q) = oreadsAt laws [b] q := by
    have h := bend_unbendMap laws snake [b] (oreadsAt laws [b] q) hΘ
    rw [capWord_single] at h
    unfold unbendMap at h
    rw [cupWord_single] at h
    exact h
  calc ocomp laws (zigCap laws b q) (zigCup laws b q)
      = ocomp laws (ocomp laws (otensor laws (oid laws [b]) (ocap laws b))
          (otensor laws (oid laws [b]) (otensor laws (oid laws [R.dual b]) (oreadsAt laws [b] q))))
          (zigCup laws b q) := by
        unfold zigCap capRead2
        rw [oid_otensor_ocomp _ _ (obimod_ocap laws b) [b]]
    _ = ocomp laws (otensor laws (oid laws [b]) (ocap laws b))
          (ocomp laws (zigCup laws b q) (oreadsAt laws [b] q)) := by
        rw [← ocomp_assoc, hM]
    _ = oreadsAt laws [b] q := by
        rw [ocomp_assoc, hbend, ocomp_oreadsAt_self]

/-! ## The zigzag as an expression -/

section ZigzagExpr

open SymPlGH.Record.Direct (OExpr readCup readCap readsOn)

/-- **The read cup of a single letter.** -/
abbrev letterReadCup :=
  readCup (singleLo b) (letterCupOf (singleLo b) (singleLo_dual hdd b)) [((0 : ℕ), false)]

/-- **The read cap of a single letter.** -/
abbrev letterReadCap :=
  readCap (singleLo b) (letterCapOf (singleLo b) (singleLo_dual hdd b)) [((0 : ℕ), false)]

variable (i : Fin (R.readerCount b)) (i' : Fin (R.readerCount (R.dual b)))

/-- The labels of the read cup of a letter at the slot `i` of the letter and `i'` of its dual. -/
abbrev cupLabels1 : Expr.Labels R.Perms R.readerCount (letterReadCup hdd b) :=
  readCupLabels (singleLo b) (letterCupOf (singleLo b) (singleLo_dual hdd b))
    (forced_letterCupOf laws _ (singleLo_dual hdd b)) [((0 : ℕ), false)] [⟨b, i⟩, ⟨R.dual b, i'⟩] rfl

/-- The labels of the read cap of a letter at the slot `i'` of its dual and `i` of the letter. -/
abbrev capLabels1 : Expr.Labels R.Perms R.readerCount (letterReadCap hdd b) :=
  readCapLabels (singleLo b) (letterCapOf (singleLo b) (singleLo_dual hdd b))
    (forced_letterCapOf (laws := laws) _ (singleLo_dual hdd b)) [((0 : ℕ), false)] [⟨R.dual b, i'⟩, ⟨b, i⟩] rfl

/-- The first arm of the zigzag: the read cup of the letter beside its identity. -/
abbrev zigCupArm := Expr.tensor (letterReadCup hdd b) (Expr.id (S := R.signature) [b])

/-- The second arm of the zigzag: the identity of the letter beside its read cap. -/
abbrev zigCapArm := Expr.tensor (Expr.id (S := R.signature) [b]) (letterReadCap hdd b)

/-- **The zigzag of a letter as an expression** (Lemma 13.23): its read cup beside its identity, followed by its
identity beside its read cap. -/
abbrev zigE : Expr R.signature [b] [b] :=
  Expr.comp (zigCupArm hdd b) (zigCapArm hdd b)

/-- The labels of the zigzag at the slot `i` of the letter and `i'` of its dual. -/
abbrev zigLabels : Expr.Labels R.Perms R.readerCount (zigE hdd b) :=
  (1, (1, cupLabels1 laws hdd b i i', 1), (1, 1, capLabels1 laws hdd b i i'))

/-- The zigzag labels are consistent at the zigzag expression: the read cup and the read cap carry consistent labels.
-/
theorem consistent_zigLabels : R.ConsistentNode laws (zigE hdd b) (zigLabels laws hdd b i i') :=
  ⟨⟨consistent_readCupLabels (singleLo b) (letterCupOf (singleLo b) (singleLo_dual hdd b))
      (forced_letterCupOf laws _ (singleLo_dual hdd b)) [((0 : ℕ), false)] [⟨b, i⟩, ⟨R.dual b, i'⟩] rfl, rfl,
      (mul_one _).symm⟩,
    ⟨rfl, consistent_readCapLabels (singleLo b) (letterCapOf (singleLo b) (singleLo_dual hdd b))
      (forced_letterCapOf (laws := laws) _ (singleLo_dual hdd b)) [((0 : ℕ), false)] [⟨R.dual b, i'⟩, ⟨b, i⟩] rfl,
      (mul_one _).symm⟩, (mul_one _).symm⟩

/-- The slots of the reader layer of the read cup of a letter at its labels. -/
theorem readsPos_cupLabels1 :
    readsPos _ (cupLabels1 laws hdd b i i').2.2 = R.posOf [⟨b, i⟩, ⟨R.dual b, i'⟩] :=
  (readsPos_eq_posOf (fun _ _ s => s) _ (cupLabels1 laws hdd b i i').2.2 [⟨b, i⟩, ⟨R.dual b, i'⟩] rfl).trans
    (congrArg R.posOf (outSel_readsLabelsOf (fun _ _ s => s) _ [⟨b, i⟩, ⟨R.dual b, i'⟩] rfl _ rfl))

/-- The slots of the reader layer of the read cap of a letter at its labels. -/
theorem readsPos_capLabels1 :
    readsPos _ (capLabels1 laws hdd b i i').2.1 = R.posOf [⟨R.dual b, i'⟩, ⟨b, i⟩] :=
  (readsPos_eq_posOf (fun _ _ s => s) _ (capLabels1 laws hdd b i i').2.1 [⟨R.dual b, i'⟩, ⟨b, i⟩] rfl).trans
    (congrArg R.posOf (outSel_readsLabelsOf (fun _ _ s => s) _ [⟨R.dual b, i'⟩, ⟨b, i⟩] rfl _ rfl))

/-- The term of the read cup of a letter at its labels. -/
theorem termOf_letterReadCup :
    R.termOf laws (letterReadCup hdd b) (cupLabels1 laws hdd b i i') =
      readCupT laws (singleLo b) (letterCupOf (singleLo b) (singleLo_dual hdd b))
        (forced_letterCupOf laws _ (singleLo_dual hdd b)) [((0 : ℕ), false)]
          (R.posOf [⟨b, i⟩, ⟨R.dual b, i'⟩]) := by
  have hc := consistent_readCupLabels (singleLo b) (letterCupOf (singleLo b) (singleLo_dual hdd b))
    (forced_letterCupOf laws _ (singleLo_dual hdd b)) [((0 : ℕ), false)] [⟨b, i⟩, ⟨R.dual b, i'⟩] rfl
  change R.termOf laws (Expr.comp _ _) _ = _
  rw [termOf_comp_of laws _ _ _ hc, termOf_readsOn_of laws _ _ hc.2.1, ← readsPos_cupLabels1 laws hdd b i i']
  rfl

/-- The term of the read cap of a letter at its labels. -/
theorem termOf_letterReadCap :
    R.termOf laws (letterReadCap hdd b) (capLabels1 laws hdd b i i') =
      readCapT laws (singleLo b) (letterCapOf (singleLo b) (singleLo_dual hdd b))
        (forced_letterCapOf (laws := laws) _ (singleLo_dual hdd b)) [((0 : ℕ), false)]
          (R.posOf [⟨R.dual b, i'⟩, ⟨b, i⟩]) := by
  have hc := consistent_readCapLabels (singleLo b) (letterCapOf (singleLo b) (singleLo_dual hdd b))
    (forced_letterCapOf (laws := laws) _ (singleLo_dual hdd b)) [((0 : ℕ), false)] [⟨R.dual b, i'⟩, ⟨b, i⟩] rfl
  change R.termOf laws (Expr.comp _ _) _ = _
  rw [termOf_comp_of laws _ _ _ hc, termOf_readsOn_of laws _ _ hc.1, ← readsPos_capLabels1 laws hdd b i i']
  rfl

/-- **The term of the zigzag of a letter is its reader** at the slot (Lemma 13.23). -/
theorem termOf_zig (genuine : CupsGenuine R) (genuineC : CapsGenuine R) (snake : R.Snake)
    (cupDiagR : CupOffDiag laws) (capDiagR : CapOffDiag laws) (hii : i.val = i'.val) :
    R.termOf laws (zigE hdd b) (zigLabels laws hdd b i i') =
      (oreadsAt laws [b] (fun _ => i.val) : R.OMap ([] ++ [b]) ([b] ++ [])) := by
  have hc := consistent_zigLabels laws hdd b i i'
  have hC : R.termOf laws (letterReadCup hdd b) (cupLabels1 laws hdd b i i') = cupRead1 laws b (fun _ => i.val) := by
    rw [termOf_letterReadCup, readCupT_single_diag laws hdd b genuine cupDiagR _
      (by simpa [RecordDatum.posOf] using hii) (by simp [RecordDatum.posOf])]
    unfold cupRead1
    rw [oreadsAt_congr laws [b] (q := fun _ => i.val) (fun k hk => by
      obtain rfl : k = 0 := by simpa using hk
      rfl)]
  have hK : R.termOf laws (letterReadCap hdd b) (capLabels1 laws hdd b i i') = capRead2 laws b (fun _ => i.val) := by
    rw [termOf_letterReadCap, readCapT_single_diag laws hdd b genuineC capDiagR _
      (by simpa [RecordDatum.posOf] using hii.symm) (by simp [RecordDatum.posOf])]
    unfold capRead2
    rw [oreadsAt_congr laws [b] (q := fun _ => i.val) (fun k hk => by
      obtain rfl : k = 0 := by simpa using hk
      rfl)]
  have hG : R.termOf laws (zigCapArm hdd b) (zigLabels laws hdd b i i').2.2 =
      otensor laws (oid laws [b]) (capRead2 laws b (fun _ => i.val)) := by
    rw [termOf_tensor_of laws _ _ _ hc.2.1, termOf_id_of laws [b] _ hc.2.1.1]
    exact congrArg (otensor laws (oid laws [b])) hK
  have hF : R.termOf laws (zigCupArm hdd b) (zigLabels laws hdd b i i').2.1 =
      otensor laws (cupRead1 laws b (fun _ => i.val)) (oid laws [b]) := by
    rw [termOf_tensor_of laws _ _ _ hc.1, termOf_id_of laws [b] _ hc.1.2.1]
    exact congrArg (fun X => otensor laws X (oid laws [b])) hC
  calc R.termOf laws (zigE hdd b) (zigLabels laws hdd b i i')
      = ocomp laws (R.termOf laws (zigCapArm hdd b) (zigLabels laws hdd b i i').2.2)
          (R.termOf laws (zigCupArm hdd b) (zigLabels laws hdd b i i').2.1) :=
        termOf_comp_of laws _ _ _ hc
    _ = ocomp laws (zigCap laws b (fun _ => i.val)) (zigCup laws b (fun _ => i.val)) :=
        congrArg₂ (ocomp laws) hG hF
    _ = oreadsAt laws [b] (fun _ => i.val) := zigzag_reads laws b snake _

end ZigzagExpr

/-! ## The rows of the zigzag -/

section ZigzagRows

open SymPlGH.Record.Direct (OExpr readCup readCap readsOn)

variable (i : Fin (R.readerCount b)) (i' : Fin (R.readerCount (R.dual b)))
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut k g su).letters = R.signature.output k)

include couponLetters in
/-- The output selected word of the first arm of the zigzag: the slots of its read cup before the input. -/
theorem outSel_zigCupArm (su : SelWord R) :
    outSel couponOut (zigCupArm hdd b) (zigLabels laws hdd b i i').2.1 su = [⟨b, i⟩, ⟨R.dual b, i'⟩] ++ su := by
  change outSel couponOut (letterReadCup hdd b) (cupLabels1 laws hdd b i i') [] ++ su = _
  rw [outSel_readCupLabels (singleLo b) (letterCupOf (singleLo b) (singleLo_dual hdd b))
    (forced_letterCupOf laws _ (singleLo_dual hdd b)) couponLetters [((0 : ℕ), false)] [⟨b, i⟩, ⟨R.dual b, i'⟩] rfl
    [] rfl]

include couponLetters in
/-- **The output selected word of the zigzag** is the selected letter. -/
theorem outSel_zig (su : SelWord R) (hsu : su.letters = [b]) :
    outSel couponOut (zigE hdd b) (zigLabels laws hdd b i i') su = [⟨b, i⟩] := by
  have h1 : outSel couponOut (zigE hdd b) (zigLabels laws hdd b i i') su =
      outSel couponOut (zigCapArm hdd b) (zigLabels laws hdd b i i').2.2
        (outSel couponOut (zigCupArm hdd b) (zigLabels laws hdd b i i').2.1 su) := rfl
  have h3 : ∀ X : SelWord R, outSel couponOut (zigCapArm hdd b) (zigLabels laws hdd b i i').2.2 X =
      SelWord.move (R.topLabel (letterReadCap hdd b) (capLabels1 laws hdd b i i')) (X.take [b].length) ++
        outSel couponOut (letterReadCap hdd b) (capLabels1 laws hdd b i i') (X.drop [b].length) := fun _ => rfl
  have ht : R.topLabel (letterReadCap hdd b) (capLabels1 laws hdd b i i') = 1 := rfl
  have h2 : outSel couponOut (letterReadCap hdd b) (capLabels1 laws hdd b i i')
      ((([⟨b, i⟩, ⟨R.dual b, i'⟩] : SelWord R) ++ su).drop [b].length) = [] :=
    outSel_nil_target couponLetters _ _ _ (by rw [SelWord.letters_drop, SelWord.letters_append, hsu]; rfl)
  rw [h1, outSel_zigCupArm laws hdd b i i' couponLetters su, h3, ht, SelWord.move_one, h2]
  rfl

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M) (hsize : ∀ b, 0 < M.size b)

/-- A full row vanishes where the value at the unit vanishes. -/
theorem fullRowOf_eq_zero_of_unitOf {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u)
    (ev : sv.letters = v) (hz : R.unitOf laws e ℓ = 0) (c : Fin M.blocks) :
    W.fullRowOf hsize e ℓ h su sv eu ev c = 0 := by
  funext q
  simp [WordLines.fullRowOf, WordLines.trueRow, WordLines.coefOf, hz, RecordDatum.inner]

include couponLetters in
/-- **The row of the zigzag of a letter is the row of its identity** (Lemma 13.23; the restricted zigzag is the
identity of `z_u F(Y) z_w`): nonzero at a column exactly when the selected letter has a left block there. -/
theorem zig_row_ne_zero_iff (genuine : CupsGenuine R) (genuineC : CapsGenuine R) (snake : R.Snake)
    (cupDiagR : CupOffDiag laws) (capDiagR : CapOffDiag laws) (hii : i.val = i'.val) (hb : M.isLine b)
    (c : Fin M.blocks)
    (ev : (outSel couponOut (zigE hdd b) (zigLabels laws hdd b i i') (SelWord.move 1 [⟨b, i⟩])).letters = [b]) :
    W.fullRowOf hsize (zigE hdd b) (zigLabels laws hdd b i i') 1 [⟨b, i⟩] _ rfl ev c ≠ 0 ↔
      (M.leftOf [⟨b, i⟩] c).isSome := by
  have hsv : outSel couponOut (zigE hdd b) (zigLabels laws hdd b i i') (SelWord.move 1 [⟨b, i⟩]) = [⟨b, i⟩] := by
    rw [SelWord.move_one]
    exact outSel_zig laws hdd b i i' couponLetters _ rfl
  have hunit : R.unitOf laws (zigE hdd b) (zigLabels laws hdd b i i') = R.selAt laws [b] (fun _ => i.val) := by
    change atUnit _ (R.termOf laws _ _) = _
    rw [termOf_zig laws hdd b i i' genuine genuineC snake cupDiagR capDiagR hii, atUnit_oreadsAt]
  have hq : R.selAt laws [b] (R.posOf (SelWord.move 1 [⟨b, i⟩])) = R.selAt laws [b] (fun _ => i.val) := by
    rw [SelWord.move_one]
    exact selAt_congr laws [b] (fun k hk => by
      obtain rfl : k = 0 := by simpa using hk
      rfl)
  have he : R.selAt laws [b] (R.posOf (outSel couponOut (zigE hdd b) (zigLabels laws hdd b i i')
        (SelWord.move 1 [⟨b, i⟩]))) * R.unitOf laws (zigE hdd b) (zigLabels laws hdd b i i') *
        R.selAt laws [b] (R.posOf (SelWord.move 1 [⟨b, i⟩])) =
      R.selAt laws [b] (R.posOf (outSel couponOut (zigE hdd b) (zigLabels laws hdd b i i')
        (SelWord.move 1 [⟨b, i⟩]))) * R.unitOf laws (Expr.id (S := R.signature) [b]) (1 : R.Perms) *
        R.selAt laws [b] (R.posOf (SelWord.move 1 [⟨b, i⟩])) := by
    rw [hunit, R.unitOf_id laws [b] 1 rfl, Matrix.mul_one, hq, Matrix.mul_assoc, R.selAt_idem laws]
  rw [W.fullRowOf_congr_selOut hsize 1 [⟨b, i⟩] _ rfl ev he c]
  exact W.fullRowOf_id_ne_zero_iff' hsize [b] hsv rfl ev (fun s hs => by
    rw [List.mem_singleton.mp hs]
    exact hb) c

include couponLetters in
/-- **The read cup of a letter is nonzero at every left block of the letter** (Section 12 and Lemma 13.23): the zigzag
is nonzero at a column where `(b, i)` has a left block, and its first arm is read at that left block. -/
theorem cupRow_of_zig (genuine : CupsGenuine R) (genuineC : CapsGenuine R) (snake : R.Snake)
    (cupDiagR : CupOffDiag laws) (capDiagR : CapOffDiag laws) (hii : i.val = i'.val) (hb : M.isLine b)
    (hbv : M.isLine (R.dual b)) (c c₁ : Fin M.blocks) (hc₁ : M.leftOf [⟨b, i⟩] c = some c₁)
    (ev : (outSel couponOut (letterReadCup hdd b) (cupLabels1 laws hdd b i i') []).letters =
      ([((0 : ℕ), false)] ++ WordNode.dualWord [((0 : ℕ), false)]).map (singleLo b)) :
    W.fullRowOf hsize (letterReadCup hdd b) (cupLabels1 laws hdd b i i') 1 [] _ rfl ev c₁ ≠ 0 := by
  have hc := consistent_zigLabels laws hdd b i i'
  have hsRC : KeepsSel laws couponOut (letterReadCup hdd b) := keepsSel_readCup _ _ couponLetters _
  have hsRK : KeepsSel laws couponOut (letterReadCap hdd b) := keepsSel_readCap _ _ couponLetters _
  have hL : ∀ (x : SelWord R) (v : List (Fin R.letters)), x.letters = v → (∀ a ∈ v, M.isLine a) →
      ∀ s ∈ x, M.isLine s.1 := fun x v hx hv s hs => hv s.1 (hx ▸ List.mem_map.mpr ⟨s, hs, rfl⟩)
  have evZ := letters_outSel couponLetters (zigE hdd b) (zigLabels laws hdd b i i') (SelWord.move 1 [⟨b, i⟩]) rfl
  have hZ := (W.zig_row_ne_zero_iff laws hdd b i i' couponLetters hsize genuine genuineC snake cupDiagR capDiagR
    hii hb c evZ).mpr (by rw [hc₁]; rfl)
  have em := letters_outSel couponLetters (zigCupArm hdd b) (zigLabels laws hdd b i i').2.1
    (SelWord.move 1 [⟨b, i⟩]) rfl
  obtain ⟨hF, -⟩ := (W.fullRowOf_comp_ne_zero_iff hsize _ _ _ hc
    (keepsSel_tensor couponLetters hsRC (keepsSel_id _)) (keepsSel_tensor couponLetters (keepsSel_id _) hsRK)
    [⟨b, i⟩] rfl em evZ (hL _ [b, R.dual b, b] em (by simp [hb, hbv])) (hL _ [b] evZ (by simp [hb])) c).mp hZ
  obtain ⟨-, c₂, hc₂, hrow⟩ := (W.fullRowOf_tensor_ne_zero_iff hsize _ _ _ hc.1 hsRC (keepsSel_id _) [⟨b, i⟩] rfl
    rfl rfl rfl (letters_outSel couponLetters _ _ _ rfl) (letters_outSel couponLetters _ _ _ rfl) em
    (hL _ [] rfl (by simp)) (hL _ [] rfl (by simp))
    (hL _ [b, R.dual b] (letters_outSel couponLetters _ _ _ rfl) (by simp [hb, hbv]))
    (hL _ [b] (letters_outSel couponLetters _ _ _ rfl) (by simp [hb])) c).mp hF
  have hc₂' : M.leftOf [⟨b, i⟩] c = some c₂ := by
    have h := hc₂
    change M.leftOf (SelWord.move 1 [⟨b, i⟩]) c = some c₂ at h
    rwa [SelWord.move_one] at h
  obtain rfl : c₂ = c₁ := Option.some_inj.mp (hc₂'.symm.trans hc₁)
  exact hrow

include couponLetters in
/-- **The read cap of a letter is nonzero at every column where the letter has a left block** (Lemma 13.23; where
`z_u F(Y) z_w` is nonzero at a pair of blocks, the restricted cap is nonzero there): the zigzag is nonzero at the
column, and its second arm is read there. -/
theorem capRow_of_zig (genuine : CupsGenuine R) (genuineC : CapsGenuine R) (snake : R.Snake)
    (cupDiagR : CupOffDiag laws) (capDiagR : CapOffDiag laws) (hii : i.val = i'.val) (hb : M.isLine b)
    (hbv : M.isLine (R.dual b)) (c : Fin M.blocks) (hcs : (M.leftOf [⟨b, i⟩] c).isSome)
    (ev : (outSel couponOut (letterReadCap hdd b) (capLabels1 laws hdd b i i')
      (SelWord.move 1 [⟨R.dual b, i'⟩, ⟨b, i⟩])).letters = []) :
    W.fullRowOf hsize (letterReadCap hdd b) (capLabels1 laws hdd b i i') 1 [⟨R.dual b, i'⟩, ⟨b, i⟩] _ rfl ev c ≠
      0 := by
  have hc := consistent_zigLabels laws hdd b i i'
  have hsRC : KeepsSel laws couponOut (letterReadCup hdd b) := keepsSel_readCup _ _ couponLetters _
  have hsRK : KeepsSel laws couponOut (letterReadCap hdd b) := keepsSel_readCap _ _ couponLetters _
  have hL : ∀ (x : SelWord R) (v : List (Fin R.letters)), x.letters = v → (∀ a ∈ v, M.isLine a) →
      ∀ s ∈ x, M.isLine s.1 := fun x v hx hv s hs => hv s.1 (hx ▸ List.mem_map.mpr ⟨s, hs, rfl⟩)
  have evZ := letters_outSel couponLetters (zigE hdd b) (zigLabels laws hdd b i i') (SelWord.move 1 [⟨b, i⟩]) rfl
  have hZ := (W.zig_row_ne_zero_iff laws hdd b i i' couponLetters hsize genuine genuineC snake cupDiagR capDiagR
    hii hb c evZ).mpr hcs
  have em := letters_outSel couponLetters (zigCupArm hdd b) (zigLabels laws hdd b i i').2.1
    (SelWord.move 1 [⟨b, i⟩]) rfl
  have hy : outSel couponOut (zigCupArm hdd b) (zigLabels laws hdd b i i').2.1 (SelWord.move 1 [⟨b, i⟩]) =
      [⟨b, i⟩, ⟨R.dual b, i'⟩] ++ [⟨b, i⟩] :=
    (outSel_zigCupArm laws hdd b i i' couponLetters _).trans (by rw [SelWord.move_one])
  obtain ⟨-, hG⟩ := (W.fullRowOf_comp_ne_zero_iff hsize _ _ _ hc
    (keepsSel_tensor couponLetters hsRC (keepsSel_id _)) (keepsSel_tensor couponLetters (keepsSel_id _) hsRK)
    [⟨b, i⟩] rfl em evZ (hL _ [b, R.dual b, b] em (by simp [hb, hbv])) (hL _ [b] evZ (by simp [hb])) c).mp hZ
  have hsvG : outSel couponOut (zigE hdd b) (zigLabels laws hdd b i i') (SelWord.move 1 [⟨b, i⟩]) =
      outSel couponOut (zigCapArm hdd b) (zigLabels laws hdd b i i').2.2
        (SelWord.move 1 (outSel couponOut (zigCupArm hdd b) (zigLabels laws hdd b i i').2.1
          (SelWord.move 1 [⟨b, i⟩]))) := by
    show outSel couponOut (zigCapArm hdd b) (zigLabels laws hdd b i i').2.2
        (outSel couponOut (zigCupArm hdd b) (zigLabels laws hdd b i i').2.1 (SelWord.move 1 [⟨b, i⟩])) = _
    rw [SelWord.move_one (outSel couponOut (zigCupArm hdd b) (zigLabels laws hdd b i i').2.1
      (SelWord.move 1 [⟨b, i⟩]))]
  have e₁ := letters_take_of (u := [b]) (u' := [R.dual b, b]) em
  have e₂ := letters_drop_of (u := [b]) (u' := [R.dual b, b]) em
  have ev' : (outSel couponOut (zigCapArm hdd b) (zigLabels laws hdd b i i').2.2
      (SelWord.move 1 (outSel couponOut (zigCupArm hdd b) (zigLabels laws hdd b i i').2.1
        (SelWord.move 1 [⟨b, i⟩])))).letters = [b] ++ [] :=
    letters_outSel couponLetters _ _ _ ((SelWord.letters_move _ _).trans em)
  have hG' : W.fullRowOf hsize (zigCapArm hdd b) (zigLabels laws hdd b i i').2.2 1
      (outSel couponOut (zigCupArm hdd b) (zigLabels laws hdd b i i').2.1 (SelWord.move 1 [⟨b, i⟩]))
      (outSel couponOut (zigCapArm hdd b) (zigLabels laws hdd b i i').2.2
        (SelWord.move 1 (outSel couponOut (zigCupArm hdd b) (zigLabels laws hdd b i i').2.1
          (SelWord.move 1 [⟨b, i⟩])))) em ev' c ≠ 0 :=
    fun h => hG ((W.fullRowOf_sel_congr hsize (zigCapArm hdd b) (zigLabels laws hdd b i i').2.2 1 rfl hsvG em evZ
      c).trans h)
  obtain ⟨hK, -⟩ := (W.fullRowOf_tensor_ne_zero_iff hsize _ _ _ hc.2.1 (keepsSel_id _) hsRK _ em e₁ e₂
    ((SelWord.letters_move _ _).trans e₁) (letters_outSel couponLetters _ _ _ ((SelWord.letters_move _ _).trans e₁))
    (letters_outSel couponLetters _ _ _ ((SelWord.letters_move _ _).trans e₂)) ev'
    (hL _ [b] e₁ (by simp [hb])) (hL _ [b] ((SelWord.letters_move _ _).trans e₁) (by simp [hb]))
    (hL _ [b] (letters_outSel couponLetters _ _ _ ((SelWord.letters_move _ _).trans e₁)) (by simp [hb]))
    (hL _ [] (letters_outSel couponLetters _ _ _ ((SelWord.letters_move _ _).trans e₂)) (by simp)) c).mp hG'
  have hd : (outSel couponOut (zigCupArm hdd b) (zigLabels laws hdd b i i').2.1
      (SelWord.move 1 [⟨b, i⟩])).drop [b].length = [⟨R.dual b, i'⟩, ⟨b, i⟩] :=
    (congrArg (fun x : SelWord R => x.drop [b].length) hy).trans rfl
  exact fun h => hK ((W.fullRowOf_sel_congr hsize (letterReadCap hdd b) (capLabels1 laws hdd b i i') 1 hd
    (congrArg (fun x => outSel couponOut (letterReadCap hdd b) (capLabels1 laws hdd b i i') (SelWord.move 1 x)) hd)
    e₂ (letters_outSel couponLetters _ _ _ ((SelWord.letters_move _ _).trans e₂)) c).trans h)

end WordLines

end ZigzagRows

/-! ## The rows of the read cups and the read caps of the letters -/

section LetterRows

open SymPlGH.Record.Direct (OExpr readCup readCap readsOn)

namespace MoritaLines

variable {M : MoritaLines R laws}

include hdd in
/-- **The rows of the read cup of a single letter** (at a letter; Sections 12 and 14, Lemma 13.23): off the diagonal
the transported readers kill the cup; a nonzero read cup returns its column (`WordLines.leftOf_eq_of_fullRowOf_nil`);
on the diagonal the zigzag makes the read cup nonzero at every left block of the letter, which is every block when
every block is a left block of every line letter at every slot. -/
theorem cupVecRows_single (W : WordLines M) (hpos : ∀ a, 0 < R.readerCount a) (genuine : CupsGenuine R)
    (genuineC : CapsGenuine R) (snake : R.Snake) (cupDiagR : CupOffDiag laws) (capDiagR : CapOffDiag laws)
    (hrow : ∀ x, M.isLine x → ∀ (j : Fin (R.readerCount x)) (c : Fin M.blocks), ∃ c', 0 < M.mult x j c c') :
    M.CupVecRows [b] := by
  intro w₀ hw₀ sv hsv hl c
  have hw : w₀ = [b, R.dual b] := hw₀
  subst hw
  let couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R :=
    fun k _ _ => (R.signature.output k).map fun a => ⟨a, ⟨0, hpos a⟩⟩
  have couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k := fun k _ _ _ => by
    simp only [couponOut, SelWord.letters, List.map_map]
    exact List.map_id _
  rcases sv with _ | ⟨⟨x, i⟩, _ | ⟨⟨y, i'⟩, _ | ⟨s, rest⟩⟩⟩
  · exact absurd hsv (by simp)
  · exact absurd hsv (by simp)
  · obtain ⟨hx, hy⟩ : x = b ∧ y = R.dual b := by simpa using hsv
    have hx' := hx.symm
    subst hx' hy
    have hb : M.isLine b := hl ⟨b, i⟩ (by simp)
    have hbv : M.isLine (R.dual b) := hl ⟨R.dual b, i'⟩ (by simp)
    have hc := consistent_readCupLabels (singleLo b) (letterCupOf (singleLo b) (singleLo_dual hdd b))
      (forced_letterCupOf laws _ (singleLo_dual hdd b)) [((0 : ℕ), false)] [⟨b, i⟩, ⟨R.dual b, i'⟩] rfl
    have houts : outSel couponOut (letterReadCup hdd b) (cupLabels1 laws hdd b i i') [] =
        [⟨b, i⟩, ⟨R.dual b, i'⟩] :=
      outSel_readCupLabels (singleLo b) (letterCupOf (singleLo b) (singleLo_dual hdd b))
        (forced_letterCupOf laws _ (singleLo_dual hdd b)) couponLetters [((0 : ℕ), false)]
        [⟨b, i⟩, ⟨R.dual b, i'⟩] rfl [] rfl
    have ev : (outSel couponOut (letterReadCup hdd b) (cupLabels1 laws hdd b i i') []).letters =
        ([((0 : ℕ), false)] ++ WordNode.dualWord [((0 : ℕ), false)]).map (singleLo b) :=
      letters_outSel couponLetters _ _ _ rfl
    have hl' : ∀ s ∈ outSel couponOut (letterReadCup hdd b) (cupLabels1 laws hdd b i i') [], M.isLine s.1 := by
      rw [houts]
      exact hl
    have key := W.readCupRow_ne_zero_iff M.size_pos couponLetters (singleLo b)
      (letterCupOf (singleLo b) (singleLo_dual hdd b)) (forced_letterCupOf laws _ (singleLo_dual hdd b))
      (mapRep_letterCupOf _ (singleLo_dual hdd b) genuine) [((0 : ℕ), false)] (cupLabels1 laws hdd b i i') hc ev hl'
      c [b, R.dual b] rfl
    have hrowIff : W.fullRowOf M.size_pos (letterReadCup hdd b) (cupLabels1 laws hdd b i i') 1 [] _ rfl ev c ≠ 0 ↔
        TurnDiag [b].length (R.posOf [⟨b, i⟩, ⟨R.dual b, i'⟩]) ∧
          (M.leftOf (([⟨b, i⟩, ⟨R.dual b, i'⟩] : SelWord R).drop [b].length) c).isSome := by
      constructor
      · intro hne
        refine ⟨fun k hk => ?_, ?_⟩
        · obtain rfl : k = 0 := by simpa using hk
          by_contra hne'
          apply hne
          refine W.fullRowOf_eq_zero_of_unitOf laws M.size_pos _ _ _ _ _ _ _ ?_ c
          change atUnit _ (R.termOf laws _ _) = 0
          rw [termOf_letterReadCup laws hdd b i i',
            readCupT_letter_eq_zero (singleLo b) (singleLo_dual hdd b) genuine cupDiagR _ _ hne']
          ext p q
          simp [atUnit]
        · have hret := W.leftOf_eq_of_fullRowOf_nil M.size_pos _ _ hc
            (topLabel_readCup _ _ (forced_letterCupOf laws _ (singleLo_dual hdd b)) _ _ hc)
            (keepsSel_readCup _ _ couponLetters _) ev hl' c hne
          change M.leftOf (outSel couponOut _ _ []) c = some c at hret
          rw [houts] at hret
          change M.leftOf ([⟨b, i⟩] ++ [⟨R.dual b, i'⟩]) c = some c at hret
          rw [MoritaLines.leftOf_append] at hret
          change (M.leftOf [⟨R.dual b, i'⟩] c).isSome
          cases h : M.leftOf [⟨R.dual b, i'⟩] c with
          | none =>
              rw [h] at hret
              exact absurd hret (by simp)
          | some _ => rfl
      · rintro ⟨hdiag, -⟩
        have hii : i.val = i'.val := by simpa [RecordDatum.posOf] using hdiag 0 (by simp)
        obtain ⟨c'', hm⟩ := hrow b hb i c
        exact W.cupRow_of_zig laws hdd b i i' couponLetters M.size_pos genuine genuineC snake cupDiagR capDiagR hii hb
          hbv c'' c (M.leftOf_single hb i hm) ev
    have k := key.symm.trans hrowIff
    rw [houts] at k
    exact k
  · exact absurd hsv (by simp)

end MoritaLines

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M)

include hdd in
/-- **The rows of the read cap of a single letter** (at a letter; Section 14 and Lemma 13.23): the cap off the
diagonal kills the transported readers; on the diagonal the zigzag makes the read cap nonzero at every column where
the letter has a left block. -/
theorem capVecRows_single (hpos : ∀ a, 0 < R.readerCount a) (genuine : CupsGenuine R) (genuineC : CapsGenuine R)
    (snake : R.Snake) (cupDiagR : CupOffDiag laws) (capDiagR : CapOffDiag laws) : W.CapVecRows [b] := by
  intro w₀ hw₀ sv e hl c
  have hw : w₀ = [R.dual b, b] := hw₀
  subst hw
  let couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R :=
    fun k _ _ => (R.signature.output k).map fun a => ⟨a, ⟨0, hpos a⟩⟩
  have couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k := fun k _ _ _ => by
    simp only [couponOut, SelWord.letters, List.map_map]
    exact List.map_id _
  rcases sv with _ | ⟨⟨x, i'⟩, _ | ⟨⟨y, i⟩, _ | ⟨s, rest⟩⟩⟩
  · exact absurd e (by simp)
  · exact absurd e (by simp)
  · obtain ⟨hx, hy⟩ : x = R.dual b ∧ y = b := by simpa using e
    have hy' := hy.symm
    subst hx hy'
    have hb : M.isLine b := hl ⟨b, i⟩ (by simp)
    have hbv : M.isLine (R.dual b) := hl ⟨R.dual b, i'⟩ (by simp)
    have hc := consistent_readCapLabels (singleLo b) (letterCapOf (singleLo b) (singleLo_dual hdd b))
      (forced_letterCapOf (laws := laws) _ (singleLo_dual hdd b)) [((0 : ℕ), false)] [⟨R.dual b, i'⟩, ⟨b, i⟩] rfl
    have ev : (outSel couponOut (letterReadCap hdd b) (capLabels1 laws hdd b i i')
        (SelWord.move 1 [⟨R.dual b, i'⟩, ⟨b, i⟩])).letters = [] :=
      letters_outSel couponLetters _ _ _ ((SelWord.letters_move _ _).trans rfl)
    have key := W.readCapRow_ne_zero_iff M.size_pos couponLetters (singleLo b)
      (letterCapOf (singleLo b) (singleLo_dual hdd b)) (forced_letterCapOf (laws := laws) _ (singleLo_dual hdd b))
      (mapRep_letterCapOf _ (singleLo_dual hdd b) genuineC) [((0 : ℕ), false)] (capLabels1 laws hdd b i i') hc
      [⟨R.dual b, i'⟩, ⟨b, i⟩] rfl ev c
    have hagree : R.Agree (([((0 : ℕ), false)].map (singleLo b)).map R.dual ++
        [((0 : ℕ), false)].map (singleLo b)) (readsPos _ (capLabels1 laws hdd b i i').2.1)
        (R.posOf [⟨R.dual b, i'⟩, ⟨b, i⟩]) := fun k _ => congrFun (readsPos_capLabels1 laws hdd b i i') k
    refine ⟨fun hne => ?_, fun ⟨hdiag, hsome⟩ => ?_⟩
    · have hrow := key.mpr ⟨hagree, hne⟩
      refine ⟨fun k hk => ?_, ?_⟩
      · obtain rfl : k = 0 := by simpa using hk
        by_contra hne'
        apply hrow
        refine W.fullRowOf_eq_zero_of_unitOf laws M.size_pos _ _ _ _ _ _ _ ?_ c
        change atUnit _ (R.termOf laws _ _) = 0
        rw [termOf_letterReadCap laws hdd b i i',
          readCapT_letter_eq_zero (singleLo b) (singleLo_dual hdd b) genuineC capDiagR _ _ hne']
        ext p q
        simp [atUnit]
      · obtain ⟨b₀, hb₀, -⟩ := hne
        change (M.leftOf [⟨b, i⟩] c).isSome
        change M.leftOf ([⟨R.dual b, i'⟩] ++ [⟨b, i⟩]) c = some b₀ at hb₀
        rw [MoritaLines.leftOf_append] at hb₀
        cases h : M.leftOf [⟨b, i⟩] c with
        | none =>
            rw [h] at hb₀
            exact absurd hb₀ (by simp)
        | some _ => rfl
    · have hii : i.val = i'.val := by
        have := hdiag 0 (by simp)
        simp [RecordDatum.posOf] at this
        exact this.symm
      exact (key.mp (W.capRow_of_zig laws hdd b i i' couponLetters M.size_pos genuine genuineC snake cupDiagR
        capDiagR hii hb hbv c hsome ev)).2
  · exact absurd e (by simp)

end WordLines

namespace MoritaLines

variable {M : MoritaLines R laws}

include hdd in
/-- **The transposed lines of the duals** (Lemma 13.23; the dual corner `z_w F(Y^dual) z_u` is the inverse partial
Morita line), from the rows of the read cups of the letters given by their zigzags. -/
theorem dualLines_of_zig (W : WordLines M) (hpos : ∀ a, 0 < R.readerCount a) (genuine : CupsGenuine R)
    (genuineC : CapsGenuine R) (snake : R.Snake) (cupDiagR : CupOffDiag laws) (capDiagR : CapOffDiag laws)
    (hrow : ∀ x, M.isLine x → ∀ (j : Fin (R.readerCount x)) (c : Fin M.blocks), ∃ c', 0 < M.mult x j c c') :
    M.DualLines :=
  dualLines_of_cupVecRows W hpos hdd genuine fun a =>
    cupVecRows_single laws hdd a W hpos genuine genuineC snake cupDiagR capDiagR hrow

include hdd in
/-- **The rows of the read cups of the turns of all words** (U5c over the datum), from the zigzags of the letters. -/
theorem cupVecRows_of_zig (W : WordLines M) (hpos : ∀ a, 0 < R.readerCount a) (genuine : CupsGenuine R)
    (genuineC : CapsGenuine R) (snake : R.Snake) (cupDiagR : CupOffDiag laws) (capDiagR : CapOffDiag laws)
    (hrow : ∀ x, M.isLine x → ∀ (j : Fin (R.readerCount x)) (c : Fin M.blocks), ∃ c', 0 < M.mult x j c c') :
    ∀ Wd, M.CupVecRows Wd :=
  cupVecRows_of_letters W hpos hdd genuine
    (dualLines_of_zig laws hdd W hpos genuine genuineC snake cupDiagR capDiagR hrow) fun a =>
      cupVecRows_single laws hdd a W hpos genuine genuineC snake cupDiagR capDiagR hrow

end MoritaLines

include hdd in
/-- **The rows of the read caps of the cap turns of all words** (U5d over the datum), from the zigzags of the
letters. -/
theorem WordLines.capVecRows_of_zig {M : MoritaLines R laws} (W : WordLines M) (hpos : ∀ a, 0 < R.readerCount a)
    (genuine : CupsGenuine R) (genuineC : CapsGenuine R) (snake : R.Snake) (cupDiagR : CupOffDiag laws)
    (capDiagR : CapOffDiag laws)
    (hrow : ∀ x, M.isLine x → ∀ (j : Fin (R.readerCount x)) (c : Fin M.blocks), ∃ c', 0 < M.mult x j c c') :
    ∀ Wd, W.CapVecRows Wd :=
  W.capVecRows_of_letters hpos hdd genuineC
    (MoritaLines.dualLines_of_zig laws hdd W hpos genuine genuineC snake cupDiagR capDiagR hrow) fun a =>
      W.capVecRows_single laws hdd a hpos genuine genuineC snake cupDiagR capDiagR

end LetterRows

end SymPlGH.Evaluation.Odd.Record
