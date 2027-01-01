module

public import SymPlGH.Even.Direct.TD.TDVisitFrames
public import SymPlGH.Evaluation.Odd.Record.WalkIslandOutputs
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandLiftedP

/-!
# The input of the hook of an island core at a tuple

Lemma 14.37 (the hook of an island core), at the lifts of the letters (Section 14).

On the environment of the walk at the lifts read off an input and a tuple, the hook of an island core is read at the
frame of the core (`tdVisitFrameP`) and the output selected word of the core, read off the walk from the root
(`tdIslandSvProgram`, by `EvenProg.islandSvProgram`): the program `tdIslandInP` is the input of the hook at the typed datum
(`EvenProg.islandInLP`) at the frame of the end of the core and its output selected word. At every island core reached
from the root, it is the input of the hook at the frame of the core and the output selected word of the core at its
codes, offset, right lift and input selection (`tdIslandInP_run_visit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  SmallToks ntok WgSt wgStBits WRes wgRsBits SubAt yseg)

section Island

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
  (code₀ : R₀.Perms ↪ Fin d₀)
  (mvProgram : ATokMoveEP T readers hreaders un hun act (wenvLBits Tb LB Gl R₀ H d))
variable (PT : DecoProgram) {Z : Type} (DZ : Z → DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hconsZ : ∀ z (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT (DZ z) (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT (DZ z) (.ref a m b))).map un) (refLift T un PT (DZ z) a b))


  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (Im : T.CouponImage mat) (Tab : EvenTables M hsize Λ val)
  (sliceLP : Program (WEnvL Tb Gl R₀ H d × ℕ) (List CToken) (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB)
    (listBitEncoding ctokenBits))
  (inPP outPP : Program (WEnvL Tb Gl R₀ H d × ℕ) H (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) (liftBits H))
  (tabLP : Program (WEnvL Tb Gl R₀ H d) (List (H × H)) (wenvLBits Tb LB Gl R₀ H d) (liftTableBits H))
  (ysLP : Program (WEnvL Tb Gl R₀ H d × (ℕ × ℕ)) (List (Fin d))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding NB NB)) (listBitEncoding (finBitEncoding d)))
  (baseLP : Program (WEnvL Tb Gl R₀ H d) (EvenProg.TDBase Tab Gl) (wenvLBits Tb LB Gl R₀ H d)
    (EvenProg.tdBaseBits Tab LB Gl))
  (denLP : Program (WEnvL Tb Gl R₀ H d × List (Tok RT × (H × H))) (TSel readers)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (aToksBits RT H)) (listBitEncoding (EvenProg.tslotBits readers)))

local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "ELB" => wenvLBits Tb LB Gl R₀ H d
/-- The encoding of an input with a tuple and a token. -/
local notation "XT" => prodBitEncoding (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) NB

/-- **The output selected word of the island core at a token of the expression of an input, at a tuple**: on the
environment of the walk at the lifts, from the initial state of the walk with the fuel of the expression, the output of
the first result after the visit of the core and its output-only walk (`EvenProg.islandSvProgram`). -/
def tdIslandSvProgram (Cw ew : ℕ) : Program ((I × List (Fin d)) × ℕ) (List (Tok RT × (H × H))) XT (aToksBits RT H) :=
  let e : Program _ EL XT ELB :=
    ((EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).comp envInP).comp (projectFirst _ _)
  (EvenProg.islandSvProgram (aToksBits RT H) Tb LB ELB act (EvenProg.tagELP Tb LB Gl R₀ H d)
    (EvenProg.startELP Tb LB Gl R₀ H d) (EvenProg.nVELP Tb LB Gl R₀ H d) (EvenProg.iLELP Tb LB Gl R₀ H d)
    (EvenProg.islELP Tb LB Gl R₀ H d islandTokProgram) (EvenProg.occELP Tb LB Gl R₀ H d carriesC)
    (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)) (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d))
    (EvenProg.liftTopProgram (EvenProg.elLRecs Tb LB Gl R₀ H d)) mvProgram leafRP leafOP
    islandColP (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT))
    (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)) (catAP (RT := RT) (H := H)) ((default : EL), ([], [])) Cw ew
    sliceLP).comp (((e.fanout ((tdStartProgram Tb LB Gl R₀ H d T un).comp e)).fanout
      ((tdFuelProgram Tb LB Gl R₀ H d).comp e)).fanout (projectSecond _ _))

section Alg

variable (A : Z → LiftSelAlg R₀.letters readers RT.Perms H (T.moveSel readers hreaders))
  (tm : (z : Z) → (A z).Sel → DecoSel RT RT.Perms)

/-- The selected words at the lifts at the readings of the tuples, with their terms `tm`. -/
local notation "ALZ" => A


end Alg

section Typed

/-- The selected words at the lifts as typed terms at the readings of the tuples. -/
local notation "ALZ" => fun z => liftSelTyped T readers hreaders un hun act PT (DZ z) hunlo hS (hconsZ z)

end Typed

end Island

end SymPlGH.Record.Direct
