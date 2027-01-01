module

public import SymPlGH.Even.Direct.TD.TDVisitFrames
public import SymPlGH.Even.Direct.TD.TDLastLetter

/-!
# The last letter of the input of a node of the walk at the lifts, as a program

Lemma 14.37 (the bounded read of the new current at the old
current, the last letter of the input of a transport), Lemmas 14.36 and 14.37.

At the frame of kind `0` of a node at a token, the program of the last letter returns the code of the slot of the
last letter of the input selection of the node (`tdLastP`, `tdLastP_run_visit`, by the single-letter cut at the
position before the length, `tdDenLastLP_run`), and at a token that is the root of no node reached from the root the
default (`tdLastProgram_run_idle`).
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

section Visit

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

local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "ELB" => wenvLBits Tb LB Gl R₀ H d
/-- The encoding of an input with a tuple and a token. -/
local notation "XT" => prodBitEncoding (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) NB
/-- The encoding of the data of a node: its part of the tuple, its offset, its right lift and its input selection. -/
local notation "VDB" => prodBitEncoding (listBitEncoding (finBitEncoding d)) (prodBitEncoding NB
  (prodBitEncoding (liftBits H) (aToksBits RT H)))

variable (PT : DecoProgram) {Z : Type} (DZ : Z → DecoReading RT)
  (A : Z → LiftSelAlg R₀.letters readers RT.Perms H (T.moveSel readers hreaders))
  (tm : (z : Z) → (A z).Sel → DecoSel RT RT.Perms)

/-- The selected words at the lifts at the readings of the tuples, with their terms `tm`. -/
local notation "ALZ" => A

/-- **The last letter of the input of the node at a token, as a program** (Lemma 14.37: the old current of a
transport, read at the bounded end): at the frame of kind `0` of a node at the token, the code of the slot of the last
letter of its input selection (`lastValue`); `dflt` at the idle frame. -/
def tdLastP (Cw ew rV : ℕ) (hs : Fintype.card (Σ a : Fin R₀.letters, Fin (readers a)) ≤ rV)
    (dflt : Fin rV) (eSl : BitEncoding (Σ a : Fin R₀.letters, Fin (readers a))) :
    Program (((I × List (Fin d)) × ℕ) × ℕ) (Fin rV) (prodBitEncoding XT NB) (finBitEncoding rV) :=
  let J := prodBitEncoding XT NB
  let pp : Program _ ((I × List (Fin d)) × ℕ) J XT := projectFirst _ _
  let fr : Program _ (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))) J
      (wgFrBits (liftStBits RT H) (aToksBits RT H)) :=
    (tdVisitFrameP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI
      envInP X letterP letter_run code code₀ mvProgram Cw ew).comp pp
  let dat : Program _ (List (Fin d) × ℕ × H × List (Tok RT × (H × H))) J VDB :=
    (tdVisitDataP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP X
      letterP letter_run code code₀ mvProgram Cw ew).comp pp
  let e : Program _ EL J ELB :=
    ((EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).comp envInP).comp ((projectFirst _ _).comp pp)
  let σs : Program _ (List (Tok RT × (H × H))) J (aToksBits RT H) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp dat))
  let sl : Program _ (List (Fin rV)) J (listBitEncoding (finBitEncoding rV)) :=
    (mapFramedList (ofFiniteDomain eSl (finBitEncoding rV) (slotLegCode hs))).comp
      ((tdDenLastLP Tb LB Gl R₀ d readers un hun eSl).comp (e.fanout σs))
  ifProgram (EvenProg.isNatProgram ((projectFirst _ _).comp fr) 0) (EvenProg.getDP (constant _ NB 0) sl dflt)
    (constant _ _ dflt)

/-- **The program of the last letter returns the code of the last letter of the input of the node at the token of its
root** (Lemma 14.37), under the hypotheses
of `tdVisitFrameP_frames`, with the environment carrying the typed program `PT` fitting the reading `DZ z` with its
slot data. -/
theorem tdLastP_run_visit (hlit : ∀ z, tm z ((ALZ z).lit []) = DecoSel.lit (retypeSel T readers hreaders []))
    (hdenT : ∀ z σ, (ALZ z).den σ = untypeSel readers un hun (DecoSel.den PT (DZ z) (tm z σ)))
    (hnd : ∀ z σ, EvenProg.NoDupRef (tm z σ)) {K : ℕ} (hK : 1 ≤ K) (lens : List ℕ) (vals : List RT.Perms)
    (rV : ℕ) (hs : Fintype.card (Σ a : Fin R₀.letters, Fin (readers a)) ≤ rV) (dflt : Fin rV)
    (eSl : BitEncoding (Σ a : Fin R₀.letters, Fin (readers a))) (K0 K1 Cw ew : ℕ) (x : I) (y : List (Fin d))
    (c : CExpr R₀.signature)
    (P₀ : DecoProgram) (b : EvenProg.TDBase Tb Gl) (henv : envInP.run (x, y) = (((c, P₀), y), b))
    (hy : y.length ≤ nVars c) (e : EL)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e) (z : Z)
    (HoutL : (z : Z) → CExpr R₀.signature → List (Fin d) → ℕ → H → (ALZ z).Sel → (ALZ z).Sel)
    (HL : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (ALZ z).Sel → Fin M.blocks → Tb.Entry)
    (isIslandC : CExpr R₀.signature → Bool)
    (hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s)
    (C : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (ALZ z).Sel → Prop)
    (C' : CExpr R₀.signature → List (Fin d) → ℕ → H → (ALZ z).Sel → Prop) {LW JB Kn : ℕ}
    (lv : EvenProg.WalkLeavesL code act (EvenProg.inPC T X (eraseDecorated P₀))
      (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (ALZ z) (HoutL z) Tb HL carriesC isIslandC
      (fun σ : (ALZ z).Sel => encTyped T un e.2.1.2 (tm z σ)) (fun _ => True) C C' y
      (fun p yv off h σ => leafRP.run (e, (0, p, yv, off, h, σ)))
      (fun p yv off h σ => leafOP.run (e, (5, p, yv, off, h, σ)))
      (fun p yv off h σ sv => islandColP.run (e, ((10, p, yv, off, h, σ), sv))) c)
    (ops : EvenProg.WalkOpsL act (ALZ z) (HoutL z) (fun σ : (ALZ z).Sel => encTyped T un e.2.1.2 (tm z σ)) (fun _ =>
      True)
      T.σ (fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)).run (e, (σ, k)))
      (fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)).run (e, (σ, k)))
      (fun g l τ => mvProgram.run (e, (g, (l, τ))))
      (fun a b => (catAP (RT := RT) (H := H)).run (a, b)))
    (so : EvenProg.TraceOpsL code act (EvenProg.inPC T X (eraseDecorated P₀))
      (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (ALZ z) (HoutL z) carriesC isIslandC (fun _ => True)
      (fun σ : (ALZ z).Sel => SmallToks LW JB (tm z σ)) (fun σ : (ALZ z).Sel => ntok (tm z σ)) Kn C C' T.σ y c)
    (hfl : EvenProg.FlowIL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) (ALZ z) (HoutL z) carriesC isIslandC C C' T.σ c y 0 1 1 1 ((ALZ z).lit []))
    (hCw : Cw = walkFoldCL RT Tb LB H K0 (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP)
      (EvenProg.progOutC islandColP) (EvenProg.progOutE islandColP) * (K1 + 1 + 1) ^ walkFoldEL RT Tb LB H K0
        (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP) (EvenProg.progOutC islandColP)
        (EvenProg.progOutE islandColP))
    (hew : ew = walkFoldEL RT Tb LB H K0 (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP)
      (EvenProg.progOutC islandColP) (EvenProg.progOutE islandColP))
    (hLW : LW ≤ 3 * ((wenvLBits Tb LB Gl R₀ H d).size e + K1) + K0)
    (hJB : Nat.size JB ≤ (wenvLBits Tb LB Gl R₀ H d).size e + K1)
    (hKn : Kn ≤ 20 * ((wenvLBits Tb LB Gl R₀ H d).size e + K1) + 6) (hact1 : ∀ t, act t 1 = 1)
    (hact' : ∀ g, act 1 g = g)
    (hmv₀ : ∀ l, (ALZ z).move 1 l ((ALZ z).lit []) = (ALZ z).lit [])
    (hone : EvenProg.CompRelifts code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated
      P₀))
      (eraseDecorated P₀) (ALZ z) (HoutL z) carriesC isIslandC (fun _ => True) C C' T.σ)
    (v₀ : RowVisit R₀.signature H Z (fun z => (ALZ z).Sel) d) (hv₀ : v₀.node = c) (hoff₀ : v₀.off = 0)
    (hρ₀ : v₀.ρ = 1) (hy₀ : v₀.y z = y) (hσ₀ : v₀.σ z = (ALZ z).lit [])
    (hctx : e.2.2.1.1.1 = (PT, lens, vals)) (hC : EvenProg.DCtx.Fits (PT, lens, vals) (DZ z))
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots K (DZ z) (PT.word j))
    {v : RowVisit R₀.signature H Z (fun z => (ALZ z).Sel) d} {q : ℕ}
    (hv : RowVisitsAt code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) (ALZ) HoutL carriesC isIslandC v₀ v q) (j : ℕ) :
    (tdLastP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP X
        letterP letter_run code code₀ mvProgram Cw ew rV hs dflt eSl).run (((x, y), EvenProg.rootAt q v.node), j) =
      lastValue hs dflt ((ALZ z).den (v.σ z)) := by
  obtain ⟨vb, st, σ, hfr, -⟩ := (tdVisitFrameP_frames_alg Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP
    islandColP islandTokProgram carriesC eI envInP X letterP letter_run code code₀ mvProgram A tm hlit K0 K1 Cw ew x y c
    P₀ b henv hy e he z HoutL HL isIslandC hisl C C' lv ops so hfl hCw hew hLW hJB hKn hact1 hact' hmv₀ hone v₀ hv₀
      hoff₀ hρ₀ hy₀
    hσ₀).1 v q hv
  have hdat := tdVisitDataP_run_visit_alg Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP
    islandTokProgram
    carriesC eI envInP X letterP letter_run code code₀ mvProgram A tm hlit K0 K1 Cw ew x y c P₀ b henv hy e he z HoutL
    HL isIslandC hisl C C' lv ops so hfl hCw hew hLW hJB hKn hact1 hact' hmv₀ hone v₀ hv₀ hoff₀ hρ₀ hy₀ hσ₀ hv
  have henvP : ((EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).comp envInP).run (x, y) = e := by
    rw [Program.comp_run, henv, he]
  have hden := tdDenLastLP_run Tb LB Gl R₀ d T readers un hun hK PT (DZ z) lens vals e hctx hC hsl e.2.1.2
    (tm z (v.σ z)) (hnd z (v.σ z)) eSl
  have hSl : (ofFiniteDomain eSl (finBitEncoding rV) (slotLegCode hs)).run = slotLegCode hs :=
    funext (ofFiniteDomain_run _ _ _)
  unfold tdLastP
  simp only [ifProgram_run, EvenProg.isNatProgram_run, EvenProg.getDP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, constant_run, mapFramedList_run, hSl]
  simp only [hfr, hdat, decide_true, ↓reduceIte]
  simp only [← Program.comp_run, henvP, hden]
  rw [hdenT]
  simp only [untypeSel, lastValue]
  rw [List.map_map, List.getLast?_map, Option.map_map]
  exact getD_take_drop_last _ _ _

/-- **At a token that is the root of no node reached from the root, the program of the last letter returns `dflt`.**
-/
theorem tdLastProgram_run_idle (hlit : ∀ z, tm z ((ALZ z).lit []) = DecoSel.lit (retypeSel T readers hreaders [])) (rV : ℕ)
    (hs : Fintype.card (Σ a : Fin R₀.letters, Fin (readers a)) ≤ rV) (dflt : Fin rV)
    (eSl : BitEncoding (Σ a : Fin R₀.letters, Fin (readers a))) (K0 K1 Cw ew : ℕ) (x : I) (y : List (Fin d))
    (c : CExpr R₀.signature)
    (P₀ : DecoProgram) (b : EvenProg.TDBase Tb Gl) (henv : envInP.run (x, y) = (((c, P₀), y), b))
    (hy : y.length ≤ nVars c) (e : EL)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e) (z : Z)
    (HoutL : (z : Z) → CExpr R₀.signature → List (Fin d) → ℕ → H → (ALZ z).Sel → (ALZ z).Sel)
    (HL : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (ALZ z).Sel → Fin M.blocks → Tb.Entry)
    (isIslandC : CExpr R₀.signature → Bool)
    (hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s)
    (C : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (ALZ z).Sel → Prop)
    (C' : CExpr R₀.signature → List (Fin d) → ℕ → H → (ALZ z).Sel → Prop) {LW JB Kn : ℕ}
    (lv : EvenProg.WalkLeavesL code act (EvenProg.inPC T X (eraseDecorated P₀))
      (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (ALZ z) (HoutL z) Tb HL carriesC isIslandC
      (fun σ : (ALZ z).Sel => encTyped T un e.2.1.2 (tm z σ)) (fun _ => True) C C' y
      (fun p yv off h σ => leafRP.run (e, (0, p, yv, off, h, σ)))
      (fun p yv off h σ => leafOP.run (e, (5, p, yv, off, h, σ)))
      (fun p yv off h σ sv => islandColP.run (e, ((10, p, yv, off, h, σ), sv))) c)
    (ops : EvenProg.WalkOpsL act (ALZ z) (HoutL z) (fun σ : (ALZ z).Sel => encTyped T un e.2.1.2 (tm z σ)) (fun _ =>
      True)
      T.σ (fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)).run (e, (σ, k)))
      (fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)).run (e, (σ, k)))
      (fun g l τ => mvProgram.run (e, (g, (l, τ))))
      (fun a b => (catAP (RT := RT) (H := H)).run (a, b)))
    (so : EvenProg.TraceOpsL code act (EvenProg.inPC T X (eraseDecorated P₀))
      (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (ALZ z) (HoutL z) carriesC isIslandC (fun _ => True)
      (fun σ : (ALZ z).Sel => SmallToks LW JB (tm z σ)) (fun σ : (ALZ z).Sel => ntok (tm z σ)) Kn C C' T.σ y c)
    (hfl : EvenProg.FlowIL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) (ALZ z) (HoutL z) carriesC isIslandC C C' T.σ c y 0 1 1 1 ((ALZ z).lit []))
    (hCw : Cw = walkFoldCL RT Tb LB H K0 (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP)
      (EvenProg.progOutC islandColP) (EvenProg.progOutE islandColP) * (K1 + 1 + 1) ^ walkFoldEL RT Tb LB H K0
        (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP) (EvenProg.progOutC islandColP)
        (EvenProg.progOutE islandColP))
    (hew : ew = walkFoldEL RT Tb LB H K0 (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP)
      (EvenProg.progOutC islandColP) (EvenProg.progOutE islandColP))
    (hLW : LW ≤ 3 * ((wenvLBits Tb LB Gl R₀ H d).size e + K1) + K0)
    (hJB : Nat.size JB ≤ (wenvLBits Tb LB Gl R₀ H d).size e + K1)
    (hKn : Kn ≤ 20 * ((wenvLBits Tb LB Gl R₀ H d).size e + K1) + 6) (hact1 : ∀ t, act t 1 = 1)
    (hact' : ∀ g, act 1 g = g)
    (hmv₀ : ∀ l, (ALZ z).move 1 l ((ALZ z).lit []) = (ALZ z).lit [])
    (hone : EvenProg.CompRelifts code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated
      P₀))
      (eraseDecorated P₀) (ALZ z) (HoutL z) carriesC isIslandC (fun _ => True) C C' T.σ)
    (v₀ : RowVisit R₀.signature H Z (fun z => (ALZ z).Sel) d) (hv₀ : v₀.node = c) (hoff₀ : v₀.off = 0)
    (hρ₀ : v₀.ρ = 1) (hy₀ : v₀.y z = y) (hσ₀ : v₀.σ z = (ALZ z).lit [])
    (p : ℕ) (hp : ∀ (v : RowVisit R₀.signature H Z (fun z => (ALZ z).Sel) d) (q : ℕ),
      RowVisitsAt code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
        (eraseDecorated P₀) (ALZ) HoutL carriesC isIslandC v₀ v q → EvenProg.rootAt q v.node ≠ p) (j : ℕ) :
    (tdLastP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP X
        letterP letter_run code code₀ mvProgram Cw ew rV hs dflt eSl).run (((x, y), p), j) = dflt := by
  have hfr := (tdVisitFrameP_frames_alg Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP
    islandTokProgram
    carriesC eI envInP X letterP letter_run code code₀ mvProgram A tm hlit K0 K1 Cw ew x y c P₀ b henv hy e he z HoutL
    HL isIslandC hisl C C' lv ops so hfl hCw hew hLW hJB hKn hact1 hact' hmv₀ hone v₀ hv₀ hoff₀ hρ₀ hy₀ hσ₀).2 p hp
  unfold tdLastP
  simp only [ifProgram_run, EvenProg.isNatProgram_run, Program.comp_run, projectFirst_run, constant_run]
  simp [hfr, EvenProg.idleFrame]

end Visit

end SymPlGH.Record.Direct
