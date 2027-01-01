module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkWordP
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkSelect

/-!
# The blocks of the walk as one program

See Section 12. The occurrences
and readers are read in their fixed tables at their variable, the twist and their input (`occBlockProgram`, `rdBlockProgram`); a
reader layer by its letters (`selBlockProgram`); an occurrence read at its output by its fixed table and the output of its
layer at the output of the occurrence (`orBlockProgram`). The block at a token is chosen by its tag (`leafRP`), a table
entry by its label (`tableBlockProgram`: a transport by a program of the transports, a strip by a program of the strips,
the others of kind F); the output-only block is the block at the twist `1` without its column (`leafOP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CToken ctokenBits Word)
open SymPlGH.Record.Direct.CompileProg (NB BB RB ifProgram ifProgram_run)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## Small programs -/

section Small

/-- The length of the input word of a coupon, as a program. -/
def inKP : Program ℕ ℕ NB NB :=
  fixedFiniteValueTableProgram NB NB (List.range R.signature.coupons) (inK (R := R)) 0

/-- The program of the input length of a coupon returns `inK`. -/
@[simp] theorem inKP_run (k : ℕ) : (inKP (R := R)).run k = inK (R := R) k := by
  by_cases hk : k < R.signature.coupons
  · exact fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (List.mem_range.mpr hk)
  · rw [inKP, table_run_of_not_mem _ _ _ _ _ _ (by simpa using hk)]
    simp [inK, hk]

/-- The letter of a number, when it is one. -/
def letterOf? (n : ℕ) : Option (Fin R.letters) := if h : n < R.letters then some ⟨n, h⟩ else none

/-- The letter of a number as a program. -/
def letterOfProgram : Program ℕ (Option (Fin R.letters)) NB (optionBitEncoding (finBitEncoding R.letters)) :=
  fixedFiniteValueTableProgram NB _ (List.range R.letters) (letterOf? (R := R)) none

/-- The program of the letter of a token number returns `letterOf?`. -/
@[simp] theorem letterOfProgram_run (n : ℕ) : (letterOfProgram (R := R)).run n = letterOf? (R := R) n := by
  by_cases hn : n < R.letters
  · exact fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (List.mem_range.mpr hn)
  · rw [letterOfProgram, table_run_of_not_mem _ _ _ _ _ _ (by simpa using hn)]
    simp [letterOf?, hn]

open Classical in
/-- **The letters of the tokens of a reader layer**, as a program. -/
def lettersP : Program (List CToken) (List (Fin R.letters)) (listBitEncoding ctokenBits)
    (listBitEncoding (finBitEncoding R.letters)) :=
  if hS : Nonempty (Fin R.letters) then
    (compactOptionFramedList (finBitEncoding R.letters) (Classical.choice hS)).comp
      (mapFramedList ((letterOfProgram (R := R)).comp ((projectFirst _ _).comp (projectSecond _ _))))
  else constant _ _ []

/-- The program of the letters of tokens returns the letters of the letter tokens. -/
@[simp] theorem lettersP_run (ts : List CToken) :
    (lettersP (R := R)).run ts = ts.filterMap fun t => letterOf? (R := R) t.2.1 := by
  unfold lettersP
  split_ifs with hS
  · simp [List.filterMap_map, Function.comp_def]
  · simp only [constant_run]
    symm
    rw [List.filterMap_eq_nil_iff]
    intro t _
    rcases e : letterOf? (R := R) t.2.1 with _ | a
    · rfl
    · exact absurd ⟨a⟩ hS

/-- The letters of the letter tokens of a word are the word. -/
theorem letters_letterToks (ls : List (Fin R.letters)) :
    (ls.map SymPlGH.Record.Direct.CExpr.letterTok).filterMap (fun t => letterOf? (R := R) t.2.1) = ls := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
      rw [List.map_cons, List.filterMap_cons, ih]
      simp [letterOf?, a.isLt]

end Small

/-! ## The blocks -/

section Blocks

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) {d : ℕ}
  (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (X : SymPlGH.Record.Direct.CompressedExpansion R.signature) (mI mO : ℕ)

local notation "XB" => linBits T LB Gl d
local notation "I" => LIn T Gl d

/-- The selected word of the prefix of a term at the positions given. -/
def denOfProgram (ts : Program I (List (Tok R)) XB (termBits R)) (rng : Program I (List ℕ) XB (listBitEncoding NB)) :
    Program I (SelWord R) XB swBits :=
  denPrefixProgram.comp ((((lC T LB Gl d).fanout (lSl T LB Gl d)).fanout ts).fanout rng)

/-- The program of the selected words of a prefix returns `denPrefix` of the term at the range. -/
@[simp] theorem denOfProgram_run (ts : Program I (List (Tok R)) XB (termBits R))
    (rng : Program I (List ℕ) XB (listBitEncoding NB)) (x : I) :
    (denOfProgram T LB Gl ts rng).run x = denPrefix x.1.2.1.1.1 x.1.2.1.1.2.1 (ts.run x) (rng.run x) := by
  simp [denOfProgram]

/-- The positions below a number, at most `m` of them. -/
def rangeP (n : Program I ℕ XB NB) (m : ℕ) : Program I (List ℕ) XB (listBitEncoding NB) :=
  (framedPrefixRange NB).comp (n.fanout (constant _ (listBitEncoding NB) (List.range m)))

/-- The range program returns the numbers below the minimum of the value and `m`. -/
@[simp] theorem rangeP_run (n : Program I ℕ XB NB) (m : ℕ) (x : I) :
    (rangeP T LB Gl n m).run x = List.range (min (n.run x) m) := by
  simp [rangeP]

/-- The tokens of an explicit word. -/
def litOneProgram (w : Program I (SelWord R) XB swBits) : Program I (List (Tok R)) XB (termBits R) :=
  singleProgram (mkTok (constant _ NB 0) w (constant _ NB 0) (constant _ permsBits default) (constant _ BB false))

/-- The program of a literal term returns the one-token term of the literal. -/
@[simp] theorem litOneProgram_run (w : Program I (SelWord R) XB swBits) (x : I) :
    (litOneProgram T LB Gl w).run x = [litTok (w.run x)] := by
  simp [litOneProgram, litTok]

/-- **An occurrence**: its column and output in its table, at the variable read, the twist and the input. -/
def occBlockProgram : Program I (WRs (R := R) T) XB (wrsBits (R := R) T LB) :=
  let k := tNum T LB Gl d (tokP T LB Gl d)
  let su := denOfProgram T LB Gl (lSig T LB Gl d) (rangeP T LB Gl ((inKP (R := R)).comp k) mI)
  let r := (occTabProgram code T LB couponOut leaf mI).comp (k.fanout ((lYAt T LB Gl d (lYv T LB Gl d)).fanout
    ((lH T LB Gl d).fanout su)))
  ((projectFirst _ _).comp r).fanout ((litOneProgram T LB Gl ((projectSecond _ _).comp r)).fanout (constant _ NB 0))

/-- The block program of an occurrence returns the column and the output of the occurrence table at the coupon, the
variable read, the twist and the input word, with the length `0`. -/
theorem occBlockProgram_run (x : I) : (occBlockProgram T LB Gl code couponOut leaf mI).run x =
    let r := (occTabProgram code T LB couponOut leaf mI).run ((tokAt x.1.1.1.1 x.2.2.1).2.1, x.1.1.2[x.2.2.2.1]?,
      x.2.2.2.2.2.1, denPrefix x.1.2.1.1.1 x.1.2.1.1.2.1 x.2.2.2.2.2.2
        (List.range (min (inK (R := R) (tokAt x.1.1.1.1 x.2.2.1).2.1) mI)))
    (r.1, [litTok r.2], 0) := by
  simp [occBlockProgram]

/-- **A reader**: its column and output in its table, at the variable read, the twist and the input. -/
def rdBlockProgram : Program I (WRs (R := R) T) XB (wrsBits (R := R) T LB) :=
  let su := denOfProgram T LB Gl (lSig T LB Gl d) (constant _ (listBitEncoding NB) [0])
  let r := (rdTabProgram T LB leaf).comp ((tNum T LB Gl d (tokP T LB Gl d)).fanout
    ((lYAt T LB Gl d (lYv T LB Gl d)).fanout ((lH T LB Gl d).fanout su)))
  ((projectFirst _ _).comp r).fanout ((litOneProgram T LB Gl ((projectSecond _ _).comp r)).fanout (constant _ NB 0))

/-- The block program of a reader returns the column and the output of the reader table at the reader, the variable
read, the twist and the first input letter, with the length `0`. -/
theorem rdBlockProgram_run (x : I) : (rdBlockProgram T LB Gl leaf).run x =
    let r := (rdTabProgram T LB leaf).run ((tokAt x.1.1.1.1 x.2.2.1).2.1, x.1.1.2[x.2.2.2.1]?,
      x.2.2.2.2.2.1, denPrefix x.1.2.1.1.1 x.1.2.1.1.2.1 x.2.2.2.2.2.2 [0])
    (r.1, [litTok r.2], 0) := by
  simp [rdBlockProgram]

/-- The letters of the reader layer whose root token is at a position, from the first token of the layer. -/
def layerProgram (p start : Program I ℕ XB NB) : Program I (List (Fin R.letters)) XB
    (listBitEncoding (finBitEncoding R.letters)) :=
  (lettersP (R := R)).comp ((takeFramedList _).comp ((subP p start).fanout ((dropVariableFramedList _).comp
    ((addP start (constant _ NB 1)).fanout (lToks T LB Gl d)))))

/-- The program of the letters of a layer returns the letters of the tokens between the start and the position. -/
@[simp] theorem layerProgram_run (p start : Program I ℕ XB NB) (x : I) : (layerProgram T LB Gl p start).run x =
    ((x.1.1.1.1.drop (start.run x + 1)).take (p.run x - start.run x)).filterMap
      (fun t => letterOf? (R := R) t.2.1) := by
  simp [layerProgram]

/-- **A reader layer**: the fold of its letters when they read, its slots, no word node. -/
def selBlockProgram : Program I (WRs (R := R) T) XB (wrsBits (R := R) T LB) :=
  let ls := layerProgram T LB Gl (lProgram T LB Gl d) (rStart T LB Gl d (lRec T LB Gl d (lProgram T LB Gl d)))
  let n : Program I ℕ XB NB := (lengthFramedList _).comp ls
  let ys := lYs T LB Gl d (lYv T LB Gl d) n
  let su := denOfProgram T LB Gl (lSig T LB Gl d) ((framedPrefixRange (finBitEncoding R.letters)).comp (n.fanout ls))
  let trips := (selTripsProgram (R := R) (d := d)).comp (ls.fanout (ys.fanout su))
  (ifProgram ((okProgram (R := R) (d := d)).comp trips) ((selColProgram T LB leaf).comp ((lH T LB Gl d).fanout trips))
      (constant _ (colBits T LB) (noneCol T))).fanout
    ((litOneProgram T LB Gl ((selOutProgram (R := R) (d := d)).comp ((ls.fanout ys).fanout (constant _ swBits [])))).fanout
      (constant _ NB 0))

/-- The letters of the reader layer at the frame, from the record of its root token. -/
def selLsF (x : I) : List (Fin R.letters) :=
  ((x.1.1.1.1.drop ((recAt x.1.1.1.2 x.2.2.1).1 + 1)).take (x.2.2.1 - (recAt x.1.1.1.2 x.2.2.1).1)).filterMap
    (fun t => letterOf? (R := R) t.2.1)

/-- The block program of a reader layer returns the selection column of its triples when they are all in order, and
the empty column otherwise, with the output literal and the length `0`. -/
theorem selBlockProgram_run (x : I) : (selBlockProgram T LB Gl leaf).run x =
    let ls := selLsF T Gl x
    let ys := (x.1.1.2.drop x.2.2.2.1).take ls.length
    let trips := selTrips ls ys (denPrefix x.1.2.1.1.1 x.1.2.1.1.2.1 x.2.2.2.2.2.2 (List.range ls.length))
    (if trips.all (fun t => pairOk t.1) then selColF T leaf x.2.2.2.2.2.1 trips else noneCol T,
      [litTok (selOutF ls ys [])], 0) := by
  simp only [selBlockProgram, Program.fanout_run, Program.comp_run, ifProgram_run, okProgram_run, selTripsProgram_run, layerProgram_run,
    lProgram_run, rStart_run, lRec_run, lengthFramedList_run, lYs_run, lYv_run, denOfProgram_run, lSig_run,
    framedPrefixRange_run, min_self, litOneProgram_run, selOutProgram_run, constant_run, lH_run, selLsF]
  split_ifs with hok
  · simp only [hok, ↓reduceIte, selColProgram_run T LB leaf _ _ (selTrips_snd _ _ _)]
  · simp only [hok, Bool.false_eq_true, ↓reduceIte]

/-- **An occurrence read at its output**: its column in its table (none at a layer longer than the outputs of the
coupons), the output of its layer at the output of the occurrence, no word node. -/
def orBlockProgram : Program I (WRs (R := R) T) XB (wrsBits (R := R) T LB) :=
  let pg : Program I ℕ XB NB := subP (lProgram T LB Gl d) (constant _ NB 1)
  let startG := rStart T LB Gl d (lRec T LB Gl d pg)
  let k := tNum T LB Gl d (lTok T LB Gl d (subP startG (constant _ NB 1)))
  let ls := layerProgram T LB Gl pg startG
  let n : Program I ℕ XB NB := (lengthFramedList _).comp ls
  let ys := lYs T LB Gl d (lYv T LB Gl d) (addP n (constant _ NB 1))
  let su := denOfProgram T LB Gl (lSig T LB Gl d) (rangeP T LB Gl ((inKP (R := R)).comp k) mI)
  let col : Program I (Fin M.blocks → T.Entry) XB (colBits T LB) :=
    ifProgram (leP n (constant _ NB mO)) ((orcTabProgram code hr T LB leaf X mI mO).comp (k.fanout (ls.fanout (ys.fanout
      ((lH T LB Gl d).fanout su))))) (constant _ (colBits T LB) (noneCol T))
  let w : Program I (SelWord R) XB swBits := (projectSecond _ _).comp ((occTabProgram code T LB couponOut leaf mI).comp
    (k.fanout ((lYAt T LB Gl d (lYv T LB Gl d)).fanout ((lH T LB Gl d).fanout su))))
  let rest : Program I (SelWord R) XB swBits := (dropVariableFramedList _).comp (n.fanout w)
  let ysg : Program I (List (Fin d)) XB (listBitEncoding (finBitEncoding d)) := (dropFirstFramedList _).comp ys
  col.fanout ((litOneProgram T LB Gl ((selOutProgram (R := R) (d := d)).comp ((ls.fanout ysg).fanout rest))).fanout
    (constant _ NB 0))

/-- The coupon of the occurrence read at its output at the frame. -/
def orKF (x : I) : ℕ := (tokAt x.1.1.1.1 ((recAt x.1.1.1.2 (x.2.2.1 - 1)).1 - 1)).2.1

/-- The letters of the layer of the occurrence read at its output at the frame. -/
def orLsF (x : I) : List (Fin R.letters) :=
  ((x.1.1.1.1.drop ((recAt x.1.1.1.2 (x.2.2.1 - 1)).1 + 1)).take
    (x.2.2.1 - 1 - (recAt x.1.1.1.2 (x.2.2.1 - 1)).1)).filterMap (fun t => letterOf? (R := R) t.2.1)

/-- The block program of an occurrence with its reader layer returns the column of the combined table when the layer
is short enough, with the output literal and the length `0`. -/
theorem orBlockProgram_run (x : I) : (orBlockProgram T LB Gl code hr couponOut leaf X mI mO).run x =
    let ls := orLsF T Gl x
    let k := orKF T Gl x
    let ys := (x.1.1.2.drop x.2.2.2.1).take (ls.length + 1)
    let su := denPrefix x.1.2.1.1.1 x.1.2.1.1.2.1 x.2.2.2.2.2.2 (List.range (min (inK (R := R) k) mI))
    let w := ((occTabProgram code T LB couponOut leaf mI).run (k, x.1.1.2[x.2.2.2.1]?, x.2.2.2.2.2.1, su)).2
    (if ls.length ≤ mO then (orcTabProgram code hr T LB leaf X mI mO).run (k, ls, ys, x.2.2.2.2.2.1, su) else noneCol T,
      [litTok (selOutF ls (ys.drop 1) (w.drop ls.length))], 0) := by
  simp only [orBlockProgram, Program.fanout_run, Program.comp_run, ifProgram_run, leP_run, constant_run, layerProgram_run, subP_run,
    lProgram_run, rStart_run, lRec_run, lengthFramedList_run, lYs_run, lYv_run, addP_run, denOfProgram_run, lSig_run,
    rangeP_run, inKP_run, tNum_run, lTok_run, lYAt_run, lH_run, projectSecond_run, dropVariableFramedList_run,
    dropFirstFramedList_run, litOneProgram_run, selOutProgram_run, orLsF, orKF, decide_eq_true_eq, List.drop_one]
  rfl

end Blocks

/-! ## The block at a token -/

section Dispatch

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) {d : ℕ}
  (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (X : SymPlGH.Record.Direct.CompressedExpansion R.signature) (mI mO : ℕ)
  (cupFbP : Program (Word × R.Perms × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits T LB))
  (capFbP : Program (Word × R.Perms × SelWord R × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits T LB))
  (leafP : Program (R.Perms × SelWord R) (Fin M.blocks → T.Entry) (prodBitEncoding permsBits swBits)
    (colBits T LB)) (LK : ℕ) (KFE : List (ℕ × Word × Word)) (KT K trLabel : ℕ)
  (isStripP : Program ℕ Bool NB BB)

local notation "XB" => linBits T LB Gl d
local notation "I" => LIn T Gl d

/-- **A table entry**: a transport, a strip, or an entry of kind F, by its label. -/
def tableBlockProgram (trBlkP stripP : Program I (WRs (R := R) T) XB (wrsBits (R := R) T LB)) :
    Program I (WRs (R := R) T) XB (wrsBits (R := R) T LB) :=
  ifProgram (isNatProgram (tNum T LB Gl d (tokP T LB Gl d)) trLabel) trBlkP
    (ifProgram (isStripP.comp (tNum T LB Gl d (tokP T LB Gl d))) stripP
      (kfBlockProgram (laws := laws) T LB Gl hr couponOut carries leaf X KFE KT K))

/-- **The block at the token of the frame**, by its tag: an occurrence, a reader, a table entry, an identity, a read
cup, a read cap, an occurrence read at its output, a reader layer. -/
def leafRP (trBlkP stripP : Program I (WRs (R := R) T) XB (wrsBits (R := R) T LB)) :
    Program I (WRs (R := R) T) XB (wrsBits (R := R) T LB) :=
  let tag := tTag T LB Gl d (tokP T LB Gl d)
  ifProgram (isNatProgram tag 0) (occBlockProgram T LB Gl code couponOut leaf mI)
    (ifProgram (isNatProgram tag 1) (rdBlockProgram T LB Gl leaf)
      (ifProgram (isNatProgram tag 2) (tableBlockProgram (laws := laws) T LB Gl hr couponOut carries leaf X KFE KT K trLabel
          isStripP trBlkP stripP)
        (ifProgram (isNatProgram tag 3) (idBlockProgram T LB Gl d leafP LK)
          (ifProgram (isNatProgram tag 4) (cupBlockProgram T LB Gl d cupFbP leafP LK)
            (ifProgram (isNatProgram tag 5) (capBlockProgram T LB Gl d capFbP leafP LK)
              (ifProgram (isNatProgram tag 8) (orBlockProgram T LB Gl code hr couponOut leaf X mI mO)
                (selBlockProgram T LB Gl leaf)))))))

/-- **The output-only block**: the block without its column. -/
def leafOP (trBlkP stripP : Program I (WRs (R := R) T) XB (wrsBits (R := R) T LB)) :
    Program I (WRs (R := R) T) XB (wrsBits (R := R) T LB) :=
  (constant _ (colBits T LB) (noneCol T)).fanout ((projectSecond _ _).comp
    (leafRP (laws := laws) T LB Gl code hr couponOut carries leaf X mI mO cupFbP capFbP leafP LK KFE KT K
      trLabel isStripP trBlkP stripP))

end Dispatch

end SymPlGH.Evaluation.Odd.Record.EvenProg
