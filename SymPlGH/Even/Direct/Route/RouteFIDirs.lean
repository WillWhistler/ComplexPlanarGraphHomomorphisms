module

public import SymPlGH.Even.Direct.TD.TDVisitFrames
public import SymPlGH.Even.Direct.RouteStrip.RouteStripSupport
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeKeyedPL
public import SymPlGH.Even.Direct.TD.TDWordPrograms

/-!
# The labels of the directions of the bent strips at the frames of the walk at the lifts

For Lemma 14.36: the direction fibres at a column are the fibres of the map sending a tuple to the representative of
the direction there, computed at a complete tuple by Lemma 14.37; at the lifts of the letters (Lemma 14.24).

At a query of a label, a context, a token and a tuple of the record, the codes of the variables are read off the tuple
(`codesP`), and the walk at the lifts at these codes gives the environment at the lifts and the frame of the node at the
token (`tdVisitFrameP`); read by the programs of the untyped walk on the base of the environment and the frame,
whose one token carries the port of the key of the decorated input word (`wBridgeProgram` at `wTrTokProgram`), these are the input
of the label program of the bent transports (`dirInP`, `dirInP_run`). The direction of a column is that program at the
input (`routeDirP`). The segment
of the directions (`dirSeg`) has `nb` labels per token of the count `tokCountProgram` of the tokens of an environment and
reads them at the tokens passing the transport test `trProgram` of that environment (`envTrProgram`); at such a token and a column
the label is the code of the representative of the probe entry of the bent transport (`routeDirSeg_lab`), and the code
of the direction of a represented row in a reduced bank (`routeDirSeg_lab_stripDir`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB WInfo wIsB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  WRes wgRsBits LIn linBits LInL linLBits)

/-! ## The count and the test of the tokens of an environment -/

section Tokens

variable {I E A : Type} {eI : BitEncoding I} {eE : BitEncoding E} {eA : BitEncoding A}
  (envProgram : Program I E eI eE) (toksP : Program E (List A) eE (listBitEncoding eA))
  (trProgram : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)

/-- The number of the tokens of the environment of a context. -/
def tokCountProgram : Program I ℕ eI NB := (lengthFramedList eA).comp (toksP.comp envProgram)

/-- Running the program `tokCountProgram envProgram toksP` on `x` returns `(toksP.run (envProgram.run x)).length`. -/
@[simp] theorem tokCountProgram_run (x : I) : (tokCountProgram envProgram toksP).run x = (toksP.run (envProgram.run x)).length := by
  simp [tokCountProgram, Program.comp_run, lengthFramedList_run]

/-- The transport test of the environment of a context at a token. -/
def envTrProgram : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB :=
  trProgram.comp ((envProgram.comp (projectFirst _ _)).fanout (projectSecond _ _))

/-- Running the program `envTrProgram envProgram trProgram` on `(x, t)` returns `trProgram.run (envProgram.run x, t)`. -/
@[simp] theorem envTrProgram_run (x : I) (t : ℕ) : (envTrProgram envProgram trProgram).run (x, t) = trProgram.run (envProgram.run x, t) := by
  simp [envTrProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]

end Tokens

/-! ## The input of the label program of the bent transports at a query -/

section Input

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (leafRP leafOP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (WRes (Fin M.blocks → Tb.Entry) (List (Tok RT × (H × H))))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H)))
    (wgRsBits (aToksBits RT H) Tb LB))
  (islandColP : Program (WEnvL Tb Gl R₀ H d × (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))) ×
      List (Tok RT × (H × H)))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H))
      (aToksBits RT H))) (colBits Tb LB))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin R₀.signature.coupons → Bool)
  {I : Type} (eI : BitEncoding I)
  (envInP : Program (I × List (Fin d)) (((CExpr R₀.signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (EvenProg.envLInBits Tb LB Gl (R₀ := R₀) (d := d)))
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d) {d₀ : ℕ}
  (code₀ : R₀.Perms ↪ Fin d₀) (mvProgram : ATokMoveEP T readers hreaders un hun act (wenvLBits Tb LB Gl R₀ H d))
  (Cw ew : ℕ) (trLabel : ℕ)
  {q : ℕ}
  (codesP : Program (I × List (Fin q)) (List (Fin d)) (prodBitEncoding eI (listBitEncoding (finBitEncoding q)))
    (listBitEncoding (finBitEncoding d)))

set_option hygiene false in
/-- The environment of the walk at the lifts at codes. -/
local notation "𝔈" => (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).comp envInP

set_option hygiene false in
/-- The frame of the node at a token at codes. -/
local notation "𝔉" => tdVisitFrameP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram
  carriesC eI envInP X letterP letter_run code code₀ mvProgram Cw ew

/-- **The input of the label program of the bent transports at a query** (Lemmas 14.36 and 14.37): at a context, a
token and a tuple of the record, the environment at the lifts at the codes read off the tuple and the frame of the
node at the token there, read on the base of the environment with the token of the port of the key of the frame. -/
def dirInP : Program ((I × ℕ) × List (Fin q)) (LIn Tb Gl d) (labelQueryBits eI q) (linBits Tb LB Gl d) :=
  let y : Program ((I × ℕ) × List (Fin q)) (I × List (Fin d)) (labelQueryBits eI q)
      (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) :=
    ((projectFirst _ _).comp (projectFirst _ _)).fanout
      (codesP.comp (((projectFirst _ _).comp (projectFirst _ _)).fanout (projectSecond _ _)))
  let t : Program ((I × ℕ) × List (Fin q)) ℕ (labelQueryBits eI q) NB := (projectSecond _ _).comp (projectFirst _ _)
  (wBridgeProgram Tb LB Gl R₀ d (wTrTokProgram Tb LB Gl R₀ d trLabel)).comp (((𝔈).comp y).fanout ((𝔉).comp (y.fanout t)))

variable (Pt : ProbeTables M hsize Λ val)
  (clP : Program ℕ (Fin RT.letters) NB (finBitEncoding RT.letters))
  (trT : Program (Letter × ℕ) ℕ (prodBitEncoding EvenProg.letterBits NB) NB)
  (gateEP : Program (Letter × ℕ × RT.Perms) Pt.LEntry
    (prodBitEncoding EvenProg.letterBits (prodBitEncoding NB EvenProg.permsBits)) (EvenProg.plBits Pt LB))
  (idEP : Program ((Σ a : Fin RT.letters, Fin (RT.readerCount a)) × RT.Perms × Fin M.blocks) Pt.Entry
    (prodBitEncoding EvenProg.slotBits (prodBitEncoding EvenProg.permsBits (finBitEncoding M.blocks)))
    (EvenProg.peBits Pt LB))
  (s₀ : Σ a : Fin RT.letters, Fin (RT.readerCount a)) (WG WI : ℕ) {r : ℕ} (enc : Fin (Pt.n + 1) → Fin r)

/-- **The direction of the bent strip at a column, at a query** (Lemma 14.36): the label program of the bent transports
(`tbStripDirP`) at the input of the query (`dirInP`). -/
def routeDirP (c : Fin M.blocks) :
    Program ((I × ℕ) × List (Fin q)) (Fin r) (labelQueryBits eI q) (finBitEncoding r) :=
  (EvenProg.tbStripDirP Tb LB Gl d Pt clP trT gateEP idEP s₀ WG WI r enc c).comp
    (dirInP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP X
      letterP letter_run code code₀ mvProgram Cw ew trLabel codesP)

set_option hygiene false in
/-- The directions at the columns. -/
local notation "𝔇𝔓" => routeDirP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram
  carriesC eI envInP X letterP letter_run code code₀ mvProgram Cw ew trLabel codesP Pt clP trT gateEP idEP s₀ WG WI enc

variable {E A : Type} {eE : BitEncoding E} {eA : BitEncoding A} (envProgram : Program I E eI eE)
  (toksP : Program E (List A) eE (listBitEncoding eA)) (trProgram : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (arity : I → ℕ) (c₀ : Fin r)

end Input

end SymPlGH.Record.Direct
