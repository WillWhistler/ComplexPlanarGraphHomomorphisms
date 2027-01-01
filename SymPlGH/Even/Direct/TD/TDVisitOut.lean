module

public import SymPlGH.Even.Direct.TD.TDVisitFrames
public import SymPlGH.Even.Direct.TermRouteVisit
public import SymPlGH.Even.Direct.Compile.CompileProgramWindowsFold
public import SymPlGH.Even.Direct.Compile.CompileProgramPieceStep

/-!
# The outputs of the leaves at the tokens of the text, at the typed datum

Lemmas 14.36 and 14.37, at the lifts of the letters (Section 12).
At the token of the root of every node reached from the root, the program of the frame of a node returns a frame of
kind `0` holding the node, with the condition of the walk there (`tdVisitFrameP_frames_fl`). Read by the leaf program
of the walk, the frame of a leaf gives the output of the leaf at its input selection (`tdVisitOutP`,
`tdVisitOutP_run_visit`): the leaf program computes the result of the walk at the frame, whose output is the output of
the leaf at the word of the frame moved by its label at the left lift of the input, which is the input selection of the
node. The leaves reached from the root are the tokens at which the frame has kind `0` and the tag is neither that of a
composite nor that of a tensor product (`tdWordTokP`, `tdWordTokP_visit`, `tdWordTokP_leaf`). With the right lift and
the input selection of `tdVisitDataP`, the right lift, the input selection and the output of a leaf at the token of its
root are read by one program (`termVisP`, `termVisP_run_visit`), the program of the data of the word nodes of the term
tables. The statements hold for any representation of the selected words at the lifts with a term of every selection
(`A`, `tm`) whose empty word has the literal term (the `_alg` forms), as the typed terms of the walk (`liftSelTyped`)
do.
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

section Leaves

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr S → H}
  {ws : WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {AL : LiftSelAlg n readers R.Perms H mv} {HoutL : CExpr S → List (Fin d) → ℕ → H → AL.Sel → AL.Sel}
  {carries : Fin S.coupons → Bool} {isIslandC : CExpr S → Bool}
  {C : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Prop}
  {C' : CExpr S → List (Fin d) → ℕ → H → AL.Sel → Prop} {lift : Fin n → H}

/-- **At a leaf the condition of the walk at the lifts is the condition of the leaf.** -/
theorem flowIL_leaf : ∀ {s : CExpr S}, IsLeafC s → ∀ {y' : List (Fin d)} {off : ℕ} {ρ : H} {h : R.Perms} {t : H}
    {σ : AL.Sel}, EvenProg.FlowIL code act inProgram outP ws AL HoutL carries isIslandC C C' lift s y' off ρ h t σ →
      C s y' off ρ h t σ
  | .comp _ _, hs, _, _, _, _, _, _, _ => hs.elim
  | .tensor _ _, hs, _, _, _, _, _, _, _ => hs.elim
  | .occ _, _, _, _, _, _, _, _, h => h
  | .read _, _, _, _, _, _, _, _, h => h
  | .table _ _ _, _, _, _, _, _, _, _, h => h
  | .identity _, _, _, _, _, _, _, _, h => h
  | .cup _, _, _, _, _, _, _, _, h => h
  | .cap _, _, _, _, _, _, _, _, h => h
  | .select _, _, _, _, _, _, _, _, h => h

omit [Group H] in
/-- **A leaf is read as one block by the walk at the lifts.** -/
theorem blockL_of_leaf : ∀ {s : CExpr S}, IsLeafC s → EvenProg.BlockL carries isIslandC s
  | .comp _ _, hs => hs.elim
  | .tensor _ _, hs => hs.elim
  | .occ _, _ => trivial
  | .read _, _ => trivial
  | .table _ _ _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial
  | .select _, _ => trivial

end Leaves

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

set_option quotPrecheck false in
/-- The environment of the walk at the lifts on an input with a tuple. -/
local notation "ENVP" => ((EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).comp envInP)

set_option quotPrecheck false in
/-- The program of the frame of a node. -/
local notation "FRP" mv:max Cw:max ew:max => tdVisitFrameP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP
  islandColP islandTokProgram carriesC eI envInP X letterP letter_run code code₀ mv Cw ew

set_option quotPrecheck false in
/-- The program of the data of a node. -/
local notation "DATAP" mv:max Cw:max ew:max => tdVisitDataP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP
  islandColP islandTokProgram carriesC eI envInP X letterP letter_run code code₀ mv Cw ew

/-- **The output of the leaf at a token of the expression of an input, at a tuple** (Lemmas 14.36 and 14.37):
the output part of the result of the leaf program of the walk at the frame of the node at the token
(`tdVisitFrameP`). -/
def tdVisitOutP (Cw ew : ℕ) : Program ((I × List (Fin d)) × ℕ) (List (Tok RT × (H × H))) XT (aToksBits RT H) :=
  let e : Program _ EL XT ELB := (ENVP).comp (projectFirst _ _)
  (projectFirst _ _).comp ((projectSecond _ _).comp (leafRP.comp (e.fanout
    (tdVisitFrameP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP
      X letterP letter_run code code₀ mvProgram Cw ew))))

/-- **The token of a leaf reached from the root, as a program** (for Lemma 12.4): the frame of the
node at the token has kind
`0` and the tag of the token is neither that of a composite (`8`) nor that of a tensor product (`9`). -/
def tdWordTokP (Cw ew : ℕ) : Program ((I × List (Fin d)) × ℕ) Bool XT BB :=
  let e : Program _ EL XT ELB := (ENVP).comp (projectFirst _ _)
  let tag : Program _ ℕ XT NB := (EvenProg.tagELP Tb LB Gl R₀ H d).comp (e.fanout (projectSecond _ _))
  CompileProg.andP (CompileProg.eqP ((projectFirst _ _).comp
    (tdVisitFrameP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP
      X letterP letter_run code code₀ mvProgram Cw ew)) (constant _ NB 0))
    (CompileProg.andP (CompileProg.notP (CompileProg.eqP tag (constant _ NB 8)))
      (CompileProg.notP (CompileProg.eqP tag (constant _ NB 9))))

set_option quotPrecheck false in
/-- The program of the output of a leaf. -/
local notation "OUTP" mv:max Cw:max ew:max => tdVisitOutP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP
  islandColP islandTokProgram carriesC eI envInP X letterP letter_run code code₀ mv Cw ew

set_option quotPrecheck false in
/-- The program of the token of a leaf. -/
local notation "TOKP" mv:max Cw:max ew:max => tdWordTokP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP
  islandColP islandTokProgram carriesC eI envInP X letterP letter_run code code₀ mv Cw ew

/-- The program of the token of a leaf reads the kind of the frame and the tag of the token. -/
theorem tdWordTokProgram_run (Cw ew : ℕ) (x : I) (y : List (Fin d)) (p : ℕ) :
    (TOKP mvProgram Cw ew).run ((x, y), p) =
      (decide (((FRP mvProgram Cw ew).run ((x, y), p)).1 = 0) &&
        (!decide ((EvenProg.tagELP Tb LB Gl R₀ H d).run ((ENVP).run (x, y), p) = 8) &&
        !decide ((EvenProg.tagELP Tb LB Gl R₀ H d).run ((ENVP).run (x, y), p) = 9))) := by
  simp only [tdWordTokP, CompileProg.andP_run, CompileProg.eqP_run, CompileProg.notP_run, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run, constant_run]
  rfl
section Alg

variable (PT : DecoProgram) {Z : Type} (DZ : Z → DecoReading RT)
  (A : Z → LiftSelAlg R₀.letters readers RT.Perms H (T.moveSel readers hreaders))
  (tm : (z : Z) → (A z).Sel → DecoSel RT RT.Perms)

/-- The selected words at the lifts at the readings of the tuples, with their terms `tm`. -/
local notation "ALZ" => A

/-- **The program of the output of a leaf returns the output of the leaf at its input selection**
(Lemmas 14.36 and 14.37): under the hypotheses of the program of the frame of a node
(`tdVisitFrameP_frames_fl_alg`), at the
token of the root of every leaf reached from the root, the leaf program of the walk at the frame of the leaf returns the
annotated tokens of the output of the leaf at its part of the tuple, its offset, its right lift and its input
selection. -/
theorem tdVisitOutP_run_visit_alg (hlit : ∀ z, tm z ((ALZ z).lit []) = DecoSel.lit (retypeSel T readers hreaders []))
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
    (ops : EvenProg.WalkOpsL act (ALZ z) (HoutL z) (fun σ : (ALZ z).Sel => encTyped T un e.2.1.2 (tm z σ))
      (fun _ => True) T.σ (fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)).run (e, (σ, k)))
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
    {v : RowVisit R₀.signature H Z (fun z => (ALZ z).Sel) d} {q : ℕ}
    (hv : RowVisitsAt code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) (ALZ) HoutL carriesC isIslandC v₀ v q) (hleaf : IsLeafC v.node) :
    (OUTP mvProgram Cw ew).run ((x, y), EvenProg.rootAt q v.node) =
      encTyped T un e.2.1.2 (tm z (HoutL z v.node (v.y z) v.off v.ρ (v.σ z))) := by
  have hF := tdVisitFrameP_frames_fl_alg Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP
      islandTokProgram carriesC eI envInP X letterP letter_run code code₀ mvProgram A tm hlit K0 K1 Cw ew x y c P₀ b henv hy e
      he z HoutL HL isIslandC hisl C C' lv ops so hfl hCw hew hLW hJB hKn hact1 hact' hmv₀ hone v₀ hv₀ hoff₀ hρ₀ hy₀ hσ₀
  obtain ⟨vb, st, σ, hfrP, ⟨hs, hρ, -, hmv, hys⟩, hfl'⟩ := hF.1 v q hv
  subst hv₀
  have henvP : (ENVP).run (x, y) = e := by
    rw [Program.comp_run, henv, he]
  have hl := lv.leafF v.node q vb hs (blockL_of_leaf hleaf) v.off st σ trivial (flowIL_leaf hleaf hfl')
  unfold tdVisitOutP
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]
  rw [hfrP]
  simp only [henv, he]
  rw [hl]
  simp only [EvenProg.resFL]
  rw [hmv, hys, hρ, outOL_leaf code act _ _ _ (ALZ z) (HoutL z) v.node hleaf]

/-- **The program of the token of a leaf is true only at the tokens of the roots of the leaves reached from the root**
(for Lemma 12.4): at any other token the frame of a node is the idle frame, of kind `1`, and at the
root of a composite or a
tensor product the tag is `8` or `9`. -/
theorem tdWordTokP_visit_alg (hlit : ∀ z, tm z ((ALZ z).lit []) = DecoSel.lit (retypeSel T readers hreaders []))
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
    (ops : EvenProg.WalkOpsL act (ALZ z) (HoutL z) (fun σ : (ALZ z).Sel => encTyped T un e.2.1.2 (tm z σ))
      (fun _ => True) T.σ (fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)).run (e, (σ, k)))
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
    (hρ₀ : v₀.ρ = 1) (hy₀ : v₀.y z = y) (hσ₀ : v₀.σ z = (ALZ z).lit []) {p : ℕ}
    (hp : (TOKP mvProgram Cw ew).run ((x, y), p) = true) :
    ∃ (v : RowVisit R₀.signature H Z (fun z => (ALZ z).Sel) d) (q : ℕ),
      RowVisitsAt code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
        (eraseDecorated P₀) (ALZ) HoutL carriesC isIslandC v₀ v q ∧ IsLeafC v.node ∧ p = EvenProg.rootAt q v.node := by
  have hF := tdVisitFrameP_frames_fl_alg Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP
      islandTokProgram carriesC eI envInP X letterP letter_run code code₀ mvProgram A tm hlit K0 K1 Cw ew x y c P₀ b henv hy e
      he z HoutL HL isIslandC hisl C C' lv ops so hfl hCw hew hLW hJB hKn hact1 hact' hmv₀ hone v₀ hv₀ hoff₀ hρ₀ hy₀ hσ₀
  subst hv₀
  have henvP : (ENVP).run (x, y) = e := by
    rw [Program.comp_run, henv, he]
  have hlay := EvenProg.walkLayoutL_envL (T := Tb) (LB := LB) (Gl := Gl) (TL := T) (X := X) (letterP := letterP)
    (letter_run := letter_run) (code := code) (act := act) (code₀ := code₀) v₀.node P₀ y b carriesC isIslandC
    islandTokProgram hisl
  rw [he] at hlay
  rw [tdWordTokProgram_run, henvP] at hp
  by_cases hex : ∃ (v : RowVisit R₀.signature H Z (fun z => (ALZ z).Sel) d) (q : ℕ),
      RowVisitsAt code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
        (eraseDecorated P₀) (ALZ) HoutL carriesC isIslandC v₀ v q ∧ EvenProg.rootAt q v.node = p
  · obtain ⟨v, q, hv, rfl⟩ := hex
    refine ⟨v, q, hv, ?_, rfl⟩
    obtain ⟨vb, hs⟩ := hv.subAt
    revert hs hp
    cases v.node with
    | comp f g =>
        intro hp hs
        have h8 := hlay.tag_comp f g q vb hs
        simp only [EvenProg.tagELP_run] at h8
        simp [h8] at hp
    | tensor f g =>
        intro hp hs
        have h9 := hlay.tag_tensor f g q vb hs
        simp only [EvenProg.tagELP_run] at h9
        simp [h9] at hp
    | occ _ => intros; trivial
    | read _ => intros; trivial
    | table _ _ _ => intros; trivial
    | identity _ => intros; trivial
    | cup _ => intros; trivial
    | cap _ => intros; trivial
    | select _ => intros; trivial
  · rw [hF.2 p (fun v q hv h => hex ⟨v, q, hv, h⟩)] at hp
    simp [EvenProg.idleFrame] at hp

/-- **The program of the token of a leaf is true at the token of the root of every leaf reached from the root**
(Lemma 14.36). -/
theorem tdWordTokP_leaf_alg (hlit : ∀ z, tm z ((ALZ z).lit []) = DecoSel.lit (retypeSel T readers hreaders []))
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
    (ops : EvenProg.WalkOpsL act (ALZ z) (HoutL z) (fun σ : (ALZ z).Sel => encTyped T un e.2.1.2 (tm z σ))
      (fun _ => True) T.σ (fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)).run (e, (σ, k)))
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
    {v : RowVisit R₀.signature H Z (fun z => (ALZ z).Sel) d} {q : ℕ}
    (hv : RowVisitsAt code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) (ALZ) HoutL carriesC isIslandC v₀ v q) (hleaf : IsLeafC v.node) :
    (TOKP mvProgram Cw ew).run ((x, y), EvenProg.rootAt q v.node) = true := by
  have hF := tdVisitFrameP_frames_fl_alg Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP
      islandTokProgram carriesC eI envInP X letterP letter_run code code₀ mvProgram A tm hlit K0 K1 Cw ew x y c P₀ b henv hy e
      he z HoutL HL isIslandC hisl C C' lv ops so hfl hCw hew hLW hJB hKn hact1 hact' hmv₀ hone v₀ hv₀ hoff₀ hρ₀ hy₀ hσ₀
  obtain ⟨vb, st, σ, hfrP, ⟨hs, -⟩, -⟩ := hF.1 v q hv
  subst hv₀
  have henvP : (ENVP).run (x, y) = e := by
    rw [Program.comp_run, henv, he]
  have hlay := EvenProg.walkLayoutL_envL (T := Tb) (LB := LB) (Gl := Gl) (TL := T) (X := X) (letterP := letterP)
    (letter_run := letter_run) (code := code) (act := act) (code₀ := code₀) v₀.node P₀ y b carriesC isIslandC
    islandTokProgram hisl
  rw [he] at hlay
  obtain ⟨h8, h9⟩ := hlay.tag_leaf v.node q vb hs hleaf
  simp only [EvenProg.tagELP_run] at h8 h9
  rw [tdWordTokProgram_run, henvP, hfrP]
  simp [h8, h9]

variable {Context : Type} {bits : BitEncoding Context} {q : ℕ}
  (yP : Program (Context × List (Fin q)) (I × List (Fin d)) (prodBitEncoding bits (listBitEncoding (finBitEncoding q)))
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))))

/-- **The data of a word node at a token, as a program** (for Lemma 12.4): on a context and a tuple, read by `yP`
as an input with its codes, the right lift and the input selection of the node at the token (`tdVisitDataP`) and the
output of the leaf there (`tdVisitOutP`). -/
def termVisP (Cw ew : ℕ) : Program ((Context × List (Fin q)) × ℕ)
    (H × List (Tok RT × (H × H)) × List (Tok RT × (H × H)))
    (prodBitEncoding (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) NB)
    (prodBitEncoding (liftBits H) (prodBitEncoding (aToksBits RT H) (aToksBits RT H))) :=
  let inp : Program ((Context × List (Fin q)) × ℕ) ((I × List (Fin d)) × ℕ)
      (prodBitEncoding (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) NB) XT :=
    (yP.comp (projectFirst _ _)).fanout (projectSecond _ _)
  let dat := (DATAP mvProgram Cw ew).comp inp
  ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp dat))).fanout
    (((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp dat))).fanout
      ((OUTP mvProgram Cw ew).comp inp))

/-- The program of the data of a word node reads the data of the node and the output of the leaf at the input of
`yP`. -/
theorem termVisProgram_run (Cw ew : ℕ) (xc : Context) (l : List (Fin q)) (p : ℕ) :
    (termVisP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP X
      letterP letter_run code code₀ mvProgram yP Cw ew).run ((xc, l), p) =
      (((DATAP mvProgram Cw ew).run (yP.run (xc, l), p)).2.2.1,
        ((DATAP mvProgram Cw ew).run (yP.run (xc, l), p)).2.2.2,
        (OUTP mvProgram Cw ew).run (yP.run (xc, l), p)) := by
  simp only [termVisP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]

/-- **The program of the data of a word node at the token of the root of a leaf reached from the root**
(for Lemma 12.4): on a context and a tuple whose input with its codes is `(x, y)`, the right lift, the annotated
tokens of the input selection and those of the output of the leaf at the tuple `z`. -/
theorem termVisP_run_visit_alg (hlit : ∀ z, tm z ((ALZ z).lit []) = DecoSel.lit (retypeSel T readers hreaders []))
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
    (ops : EvenProg.WalkOpsL act (ALZ z) (HoutL z) (fun σ : (ALZ z).Sel => encTyped T un e.2.1.2 (tm z σ))
      (fun _ => True) T.σ (fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)).run (e, (σ, k)))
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
    {v : RowVisit R₀.signature H Z (fun z => (ALZ z).Sel) d} {q' : ℕ}
    (hv : RowVisitsAt code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) (ALZ) HoutL carriesC isIslandC v₀ v q') (hleaf : IsLeafC v.node) (xc : Context)
    (l : List (Fin q)) (hyP : yP.run (xc, l) = (x, y)) :
    (termVisP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP X
      letterP letter_run code code₀ mvProgram yP Cw ew).run ((xc, l), EvenProg.rootAt q' v.node) =
      (v.ρ, encTyped T un e.2.1.2 (tm z (v.σ z)), encTyped T un e.2.1.2 (tm z (HoutL z v.node (v.y z) v.off v.ρ (v.σ
  z)))) := by rw [termVisProgram_run, hyP,
    tdVisitDataP_run_visit_alg Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram
      carriesC eI envInP X letterP letter_run code code₀ mvProgram A tm hlit K0 K1 Cw ew x y c P₀ b henv hy e he z
      HoutL HL isIslandC hisl C C' lv ops so hfl hCw hew hLW hJB hKn hact1 hact' hmv₀ hone v₀ hv₀ hoff₀ hρ₀ hy₀ hσ₀ hv,
    tdVisitOutP_run_visit_alg Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC
      eI envInP X letterP letter_run code code₀ mvProgram A tm hlit K0 K1 Cw ew x y c P₀ b henv hy e he z
      HoutL HL isIslandC hisl C C' lv ops so hfl hCw hew hLW hJB hKn hact1 hact' hmv₀ hone v₀ hv₀ hoff₀ hρ₀ hy₀ hσ₀ hv
        hleaf]


end Alg

section Typed

variable (PT : DecoProgram) {Z : Type} (DZ : Z → DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hconsZ : ∀ z (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT (DZ z) (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT (DZ z) (.ref a m b))).map un) (refLift T un PT (DZ z) a b))

/-- The selected words at the lifts as typed terms at the readings of the tuples. -/
local notation "ALZ" => fun z => liftSelTyped T readers hreaders un hun act PT (DZ z) hunlo hS (hconsZ z)

variable {Context : Type} {bits : BitEncoding Context} {q : ℕ}
  (yP : Program (Context × List (Fin q)) (I × List (Fin d)) (prodBitEncoding bits (listBitEncoding (finBitEncoding q)))
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))))

end Typed

end Visit

end SymPlGH.Record.Direct
