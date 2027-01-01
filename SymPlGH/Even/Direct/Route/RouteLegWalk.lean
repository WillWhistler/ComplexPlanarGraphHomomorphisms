module

public import SymPlGH.Even.Direct.Route.RouteLegSegment

/-!
# The walk facts of the frames of the walk at the lifts at a tuple

Lemmas 14.36 and 14.37: the facts of the frames of the walk at the lifts at a tuple
(`TDLegFrames`) split into the facts of the walk at an environment `e` (`TDLegWalk`: the leaf functions, the term
operations, the traces, the condition at the root and the cap of the program of an entry) and the facts of the
environment (the run of the environment program, the bound of the tuple, the context of the typed program with its
slot data); `TDLegWalk.frames` puts them together.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  SmallToks ntok WRes wgRsBits)

section Frames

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
  (PT : DecoProgram) {Z : Type} (DZ : Z → DecoReading RT)
  (A : Z → LiftSelAlg R₀.letters readers RT.Perms H (T.moveSel readers hreaders))
  (tm : (z : Z) → (A z).Sel → DecoSel RT RT.Perms)
  (Cw ew : ℕ)

local notation "EL" => WEnvL Tb Gl R₀ H d

/-- The selected words at the lifts at the readings of the tuples, with their terms `tm`. -/
local notation "ALZ" => A

/-- **The facts of the walk at the lifts at a tuple at an environment `e`** (Section 12): the leaf programs
compute the leaf functions of the walk (`lv`), the term operations of the annotated tokens are those of the typed terms
(`ops`), the traces stay small (`so`), the condition of the walk holds at the root (`hfl`), and the cap is that of the
program of an entry (`hCw`, `hew`, `hLW`, `hJB`, `hKn`). -/
structure TDLegWalk (y : List (Fin d)) (c : CExpr R₀.signature) (P₀ : DecoProgram)
    (z : Z)
    (HoutL : (z : Z) → CExpr R₀.signature → List (Fin d) → ℕ → H → ((ALZ) z).Sel → ((ALZ) z).Sel)
    (isIslandC : CExpr R₀.signature → Bool) (e : EL) : Type where
  K0 : ℕ
  K1 : ℕ
  HL : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → ((ALZ) z).Sel → Fin M.blocks → Tb.Entry
  hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s
  C : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → ((ALZ) z).Sel → Prop
  C' : CExpr R₀.signature → List (Fin d) → ℕ → H → ((ALZ) z).Sel → Prop
  LW : ℕ
  JB : ℕ
  Kn : ℕ
  lv : EvenProg.WalkLeavesL code act (EvenProg.inPC T X (eraseDecorated P₀))
    (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) ((ALZ) z) (HoutL z) Tb HL carriesC isIslandC
    (fun σ : ((ALZ) z).Sel => encTyped T un e.2.1.2 (tm z σ)) (fun _ => True) C C' y
    (fun p yv off h σ => leafRP.run (e, (0, p, yv, off, h, σ)))
    (fun p yv off h σ => leafOP.run (e, (5, p, yv, off, h, σ)))
    (fun p yv off h σ sv => islandColP.run (e, ((10, p, yv, off, h, σ), sv))) c
  ops : EvenProg.WalkOpsL act ((ALZ) z) (HoutL z) (fun σ : ((ALZ) z).Sel => encTyped T un e.2.1.2 (tm z σ))
    (fun _ => True) T.σ (fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)).run (e, (σ, k)))
    (fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)).run (e, (σ, k)))
    (fun g l τ => mvProgram.run (e, (g, (l, τ))))
    (fun a b => (catAP (RT := RT) (H := H)).run (a, b))
  so : EvenProg.TraceOpsL code act (EvenProg.inPC T X (eraseDecorated P₀))
    (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) ((ALZ) z) (HoutL z) carriesC isIslandC
    (fun _ => True) (fun σ : ((ALZ) z).Sel => SmallToks LW JB (tm z σ)) (fun σ : ((ALZ) z).Sel => ntok (tm z σ)) Kn C
      C' T.σ y c
  hfl : EvenProg.FlowIL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
    (eraseDecorated P₀) ((ALZ) z) (HoutL z) carriesC isIslandC C C' T.σ c y 0 1 1 1 (((ALZ) z).lit [])
  hCw : Cw = walkFoldCL RT Tb LB H K0 (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP)
    (EvenProg.progOutC islandColP) (EvenProg.progOutE islandColP) * (K1 + 1 + 1) ^ walkFoldEL RT Tb LB H K0
      (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP) (EvenProg.progOutC islandColP)
      (EvenProg.progOutE islandColP)
  hew : ew = walkFoldEL RT Tb LB H K0 (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP)
    (EvenProg.progOutC islandColP) (EvenProg.progOutE islandColP)
  hLW : LW ≤ 3 * ((wenvLBits Tb LB Gl R₀ H d).size e + K1) + K0
  hJB : Nat.size JB ≤ (wenvLBits Tb LB Gl R₀ H d).size e + K1
  hKn : Kn ≤ 20 * ((wenvLBits Tb LB Gl R₀ H d).size e + K1) + 6
  hmv₀ : ∀ l, ((ALZ) z).move 1 l (((ALZ) z).lit []) = ((ALZ) z).lit []
  hone : EvenProg.CompRelifts code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
    (eraseDecorated P₀) ((ALZ) z) (HoutL z) carriesC isIslandC (fun _ => True) C C' T.σ

variable {Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP X letterP
  letter_run code code₀ mvProgram PT DZ A tm Cw ew}

/-- **The frames of the walk at the lifts at a tuple from the walk facts and the facts of the environment**: the
environment program reads off the expression, the program and the base, the tuple has at most the variables of the
expression, `e` is the environment of the leaves at them, and its context carries the typed program fitting the
reading with its slot data. -/
def TDLegWalk.frames {x : I} {y : List (Fin d)} {c : CExpr R₀.signature} {P₀ : DecoProgram}
    {b : EvenProg.TDBase Tb Gl} {z : Z}
    {HoutL : (z : Z) → CExpr R₀.signature → List (Fin d) → ℕ → H → ((ALZ) z).Sel → ((ALZ) z).Sel}
    {isIslandC : CExpr R₀.signature → Bool} {e : EL}
    (W : TDLegWalk Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC X code
      mvProgram A
      tm Cw ew y c P₀ z HoutL isIslandC e)
    (henv : envInP.run (x, y) = (((c, P₀), y), b)) (hy : y.length ≤ nVars c)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    (hact1 : ∀ t, act t 1 = 1) (hact' : ∀ g, act 1 g = g) {K : ℕ} (hK : 1 ≤ K) {lens : List ℕ} {vals : List RT.Perms}
    (hctx : e.2.2.1.1.1 = (PT, lens, vals)) (hC : EvenProg.DCtx.Fits (PT, lens, vals) (DZ z))
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots K (DZ z) (PT.word j)) :
    TDLegFrames Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP X
      letterP letter_run code code₀ mvProgram PT DZ A tm Cw ew x y c P₀ b z HoutL isIslandC where
  K0 := W.K0
  K1 := W.K1
  HL := W.HL
  hisl := W.hisl
  C := W.C
  C' := W.C'
  LW := W.LW
  JB := W.JB
  Kn := W.Kn
  lv := W.lv
  ops := W.ops
  so := W.so
  hfl := W.hfl
  hCw := W.hCw
  hew := W.hew
  hLW := W.hLW
  hJB := W.hJB
  hKn := W.hKn
  henv := henv
  hy := hy
  e := e
  he := he
  hact1 := hact1
  hact' := hact'
  hmv₀ := W.hmv₀
  hone := W.hone
  K := K
  hK := hK
  lens := lens
  vals := vals
  hctx := hctx
  hC := hC
  hsl := hsl

/-- **The frames of the walk at the lifts at a tuple from the walk facts and the base of the environment**: the
context, the fit of the reading and the slot data of the environment of the leaves are those of the base of the
environment of an expression at its tuple (`EnvBase`, `envLP_run`), whose base is the base `b` the environment
program reads off. -/
def TDLegWalk.framesOfBase {x : I} {y : List (Fin d)} {c : CExpr R₀.signature} {P₀ : DecoProgram}
    {b : EvenProg.TDBase Tb Gl} {z : Z}
    {HoutL : (z : Z) → CExpr R₀.signature → List (Fin d) → ℕ → H → ((ALZ) z).Sel → ((ALZ) z).Sel}
    {isIslandC : CExpr R₀.signature → Bool}
    (W : TDLegWalk Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC X code
      mvProgram A
      tm Cw ew y c P₀ z HoutL isIslandC
      ((EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b)))
    (henv : envInP.run (x, y) = (((c, P₀), y), b)) (hy : y.length ≤ nVars c) (hact1 : ∀ t, act t 1 = 1)
    (hact' : ∀ g, act 1 g = g) {y' : List (Fin d)} {c' : CExpr RT.signature} {P' : DecoProgram} {K : ℕ} {lens : List
      ℕ} {vals : List RT.Perms}
    (hEB : EvenProg.EnvBase Tb Gl code y' c' PT (DZ z) lens vals K (EvenProg.tdEnv Tb Gl code P' c' y' b)) :
    TDLegFrames Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI
      envInP X letterP letter_run code code₀ mvProgram PT DZ A tm Cw ew x y c P₀ b z HoutL isIslandC :=
  W.frames henv hy rfl hact1 hact' hEB.ks (by rw [EvenProg.envLP_run]; exact hEB.ctx) hEB.fits
    (fun j => by rw [EvenProg.envLP_run]; exact hEB.slots j)

end Frames

end SymPlGH.Record.Direct
