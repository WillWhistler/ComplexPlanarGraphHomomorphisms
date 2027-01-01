module

public import SymPlGH.Even.Direct.Route.RouteLegWalk
public import SymPlGH.Even.Direct.Route.RouteKeptExpansion

/-!
# The walk facts of the frames at an expansion with the same letters

Lemma 14.37: the facts of the walk at the lifts at a tuple (`TDLegWalk`) read the
expansion only through the permutations of the input and output words of the subterms, so they hold at every
expansion with the same letters (`TDLegWalk.congrX`); the facts at one tuple indexed by the one point are the facts
of a family at that tuple (`TDLegWalk.ofUnit`).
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

variable {Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP X letterP
  letter_run code code₀ mvProgram PT DZ A tm Cw ew}

/-- **The facts of the walk at an expansion with the same letters** (Section 12): the facts of the walk at the
lifts read the expansion only through the permutations of the input and output words of the subterms, which depend
on its letters only (`inPC_congr`, `outPC_congr`). -/
def TDLegWalk.congrX {y : List (Fin d)} {c : CExpr R₀.signature} {P₀ : DecoProgram} {z : Z}
    {HoutL : (z : Z) → CExpr R₀.signature → List (Fin d) → ℕ → H → ((ALZ) z).Sel → ((ALZ) z).Sel}
    {isIslandC : CExpr R₀.signature → Bool} {e : EL} {X' : CompressedExpansion R₀.signature}
    (h : X.letterOf = X'.letterOf)
    (W : TDLegWalk Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC X code mvProgram
      A tm Cw ew y c P₀ z HoutL isIslandC e) :
    TDLegWalk Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC X' code mvProgram
      A tm Cw ew y c P₀ z HoutL isIslandC e where
  K0 := W.K0
  K1 := W.K1
  HL := W.HL
  hisl := W.hisl
  C := W.C
  C' := W.C'
  LW := W.LW
  JB := W.JB
  Kn := W.Kn
  lv := by
    rw [← inPC_congr (eraseDecorated P₀) T h, ← outPC_congr (eraseDecorated P₀) T h]
    exact W.lv
  ops := W.ops
  so := by
    rw [← inPC_congr (eraseDecorated P₀) T h, ← outPC_congr (eraseDecorated P₀) T h]
    exact W.so
  hfl := by
    rw [← inPC_congr (eraseDecorated P₀) T h, ← outPC_congr (eraseDecorated P₀) T h]
    exact W.hfl
  hCw := W.hCw
  hew := W.hew
  hLW := W.hLW
  hJB := W.hJB
  hKn := W.hKn
  hmv₀ := W.hmv₀
  hone := by
    rw [← inPC_congr (eraseDecorated P₀) T h, ← outPC_congr (eraseDecorated P₀) T h]
    exact W.hone

/-- **The facts of the walk at one tuple read at a family of tuples** (Section 12): the facts of the walk at the
algebra, the terms and the output handle of the tuple `z`, indexed by the one point, are the facts of the walk of the
family at `z`. -/
def TDLegWalk.ofUnit {y : List (Fin d)} {c : CExpr R₀.signature} {P₀ : DecoProgram} {z : Z}
    {HoutL : (z : Z) → CExpr R₀.signature → List (Fin d) → ℕ → H → ((ALZ) z).Sel → ((ALZ) z).Sel}
    {isIslandC : CExpr R₀.signature → Bool} {e : EL}
    (W : TDLegWalk Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC X code mvProgram
      (fun _ : Unit => A z) (fun _ σ => tm z σ) Cw ew y c P₀ () (fun _ : Unit => HoutL z) isIslandC e) :
    TDLegWalk Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC X code mvProgram
      A tm Cw ew y c P₀ z HoutL isIslandC e where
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
  hmv₀ := W.hmv₀
  hone := W.hone

end Frames

end SymPlGH.Record.Direct
