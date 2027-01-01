module

public import SymPlGH.Even.Direct.TD.TDIslandInputs

/-!
# The input of the hook of an island core at a tuple, at the lifts

Lemma 14.37 (the hook of an island core), at the lifts of the
letters (Section 14).

On the environment of the walk at the lifts read off an input and a tuple, the input of the hook of the island core at a
token at the lifts is the environment, the frame of the core (`tdVisitFrameP`) and the output selected word of the core
(`tdIslandSvProgram`), before the core is read at the typed datum: the program `tdIslandInLP`. At every island core reached
from the root it is the environment of the input, the frame of the core and the output selected word of the core at its
codes, offset, right lift and input selection (`tdIslandInLP_run_visit`); the input of the hook at the typed datum is
`EvenProg.islandInLP` on it (`tdIslandInP_eq_comp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  SmallToks ntok WgSt wgStBits WRes wgRsBits SubAt yseg)

section IslandL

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

/-- **The input of the hook of the island core at a token at the lifts, at a tuple**: the environment of the walk at the
lifts, the frame of the core (`tdVisitFrameP`) at the tag of the hook and its output selected word (`tdIslandSvProgram`). -/
def tdIslandInLP (Cw ew : ℕ) : Program ((I × List (Fin d)) × ℕ)
    (EL × (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))) × List (Tok RT × (H × H)))) XT
    (prodBitEncoding ELB (prodBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H)) (aToksBits RT H))) :=
  let e : Program _ EL XT ELB :=
    ((EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).comp envInP).comp (projectFirst _ _)
  let fr := tdVisitFrameP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI
    envInP X letterP letter_run code code₀ mvProgram Cw ew
  e.fanout (((constant _ NB 10).fanout ((projectSecond _ _).comp fr)).fanout
    (tdIslandSvProgram Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI
      envInP X letterP letter_run code code₀ mvProgram sliceLP Cw ew))

section Alg

variable (A : Z → LiftSelAlg R₀.letters readers RT.Perms H (T.moveSel readers hreaders))
  (tm : (z : Z) → (A z).Sel → DecoSel RT RT.Perms)

/-- The selected words at the lifts at the readings of the tuples, with their terms `tm`. -/
local notation "ALZ" => A

/-- **The program of the input of the hook at the lifts returns, at an island core reached from the root, the
environment, the frame of the core and its output selected word** (Lemma 14.37): under the hypotheses of the
program of the frame of a node (`tdVisitFrameP_frames`), at the token of the root of an island core reached from the
root whose tokens are read off the environment, at the codes, offset, right lift and input selection of the core. -/
theorem tdIslandInLP_run_visit_alg (hlit : ∀ z, tm z ((ALZ z).lit []) = DecoSel.lit (retypeSel T readers hreaders []))
    (K0 K1 Cw ew : ℕ) (x : I) (y : List (Fin d)) (c : CExpr R₀.signature)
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
    (hone : EvenProg.CompRelifts code act (EvenProg.inPC T X (eraseDecorated P₀))
      (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (ALZ z) (HoutL z) carriesC isIslandC
      (fun _ => True) C C' T.σ)
    (v₀ : RowVisit R₀.signature H Z (fun z => (ALZ z).Sel) d) (hv₀ : v₀.node = c) (hoff₀ : v₀.off = 0)
    (hρ₀ : v₀.ρ = 1) (hy₀ : v₀.y z = y) (hσ₀ : v₀.σ z = (ALZ z).lit [])
    {v : RowVisit R₀.signature H Z (fun z => (ALZ z).Sel) d} {q : ℕ}
    (hv : RowVisitsAt code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) (ALZ) HoutL carriesC isIslandC v₀ v q) {f g : CExpr R₀.signature}
    (hn : v.node = .comp f g) (hI : isIslandC (.comp f g) = true)
    (hslice : sliceLP.run (e, EvenProg.rootAt q v.node) = v.node.tokens) :
    ∃ (vb : ℕ) (st : LiftSt H RT.Perms) (σ : (ALZ z).Sel),
      EvenProg.VisitAt (EvenProg.inPC T X (eraseDecorated P₀)) (ALZ) v₀ z (fun _ => True) y v q vb st σ ∧
      (tdIslandInLP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI
          envInP X letterP letter_run code code₀ mvProgram sliceLP Cw ew).run ((x, y), EvenProg.rootAt q v.node) =
        (e, ((10, EvenProg.rootAt q v.node, vb, v.off, st, encTyped T un e.2.1.2 (tm z σ)),
          encTyped T un e.2.1.2 (tm z (outOL code act (EvenProg.inPC T X (eraseDecorated P₀))
            (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (ALZ z) (HoutL z) v.node (v.y z) v.off v.ρ
              (v.σ z))))) := by
  obtain ⟨vb, st, σ, hfr, hvis⟩ := (tdVisitFrameP_frames_alg Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP
    islandColP islandTokProgram carriesC eI envInP X letterP letter_run code code₀ mvProgram A tm hlit K0 K1 Cw ew x y c P₀
    b henv hy e he z HoutL HL isIslandC hisl C C' lv ops so hfl hCw hew hLW hJB hKn hact1 hact' hmv₀ hone v₀ hv₀ hoff₀
    hρ₀ hy₀ hσ₀).1 v q hv
  obtain ⟨hlay, h₀, hfl₀, hus, hfold⟩ := tdWalk_fold_alg Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP
    islandColP islandTokProgram carriesC X letterP letter_run code code₀ mvProgram A tm hlit K0 K1 Cw ew y c P₀ b hy e he z
    HoutL HL isIslandC hisl C C' lv ops so hfl hCw hew hLW hJB hKn hmv₀ hone v₀ hv₀ hoff₀ hρ₀ hy₀ hσ₀
  subst hv₀
  have hc : e.1.1.1 = v₀.node.tokens := by
    rw [← he, EvenProg.envLP_run]
  have hinit : (tdStartProgram Tb LB Gl R₀ H d T un).run e =
      ([(0, EvenProg.rootAt 0 v₀.node, 0, v₀.off, ((1, 1, 1) : LiftSt H RT.Perms),
        encTyped T un e.2.1.2 (tm z ((ALZ z).lit [])))], []) := by
    rw [tdStartProgram_run, hc, hoff₀]
    simp only [EvenProg.rootAt, Nat.zero_add]
    rw [hlit z]
    rfl
  have hsv := EvenProg.islandSvP_run_visit (aToksBits RT H) Tb LB (wenvLBits Tb LB Gl R₀ H d) act
    (EvenProg.tagELP Tb LB Gl R₀ H d) (EvenProg.startELP Tb LB Gl R₀ H d) (EvenProg.nVELP Tb LB Gl R₀ H d)
    (EvenProg.iLELP Tb LB Gl R₀ H d) (EvenProg.islELP Tb LB Gl R₀ H d islandTokProgram)
    (EvenProg.occELP Tb LB Gl R₀ H d carriesC) (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d))
    (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d)) (EvenProg.liftTopProgram (EvenProg.elLRecs Tb LB Gl R₀ H d))
    mvProgram leafRP leafOP islandColP
    (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)) (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT))
    (catAP (RT := RT) (H := H)) ((default : EL), ([], [])) Cw ew sliceLP e hlay lv ops hact1 hact'
    hone h₀
    (by rw [hoff₀]; exact hfl₀) _ hus hfold hv hn hI hslice
  refine ⟨vb, st, σ, hvis, ?_⟩
  simp only [tdIslandInLP, tdIslandSvProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, henv, he, hinit, hfr, hsv]

end Alg

section Typed

/-- The selected words at the lifts as typed terms at the readings of the tuples. -/
local notation "ALZ" => fun z => liftSelTyped T readers hreaders un hun act PT (DZ z) hunlo hS (hconsZ z)

end Typed

end IslandL

end SymPlGH.Record.Direct
