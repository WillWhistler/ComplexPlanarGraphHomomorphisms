module

public import SymPlGH.Even.Direct.Route.RouteLegSegment
public import SymPlGH.Even.Direct.RouteCore.RouteCoreTensorLines
public import SymPlGH.Evaluation.Odd.Record.Even.EvenFlowOutLetters

/-!
# The length of the output of a visited island core

Lemmas 14.36 and 14.37. Every subterm of an expression that expands
expands (`expands_of_subAt`). At a node reached from the root under the facts of the frames of the walk at a tuple,
the frame of the node carries the flow condition of the walk (`tdVisitFrameP_frames_fl_alg`); at an island core this
is the condition `C'` along the output of the core at its input selection, so when every leaf outputs the output
letters of its expansion under `C'`, the output selected word of the core has the length of its output word
(`TDLegFrames.length_outOL_core`, `length_outOL_flowOut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record

/-- **Every subterm of an expression that expands expands** (`expands_comp_arms`, `expands_tensor_arms`). -/
theorem expands_of_subAt {n : ℕ} {S : CouponSignature n} {X : CompressedExpansion S} {ws : WordProgram}
    {c : CExpr S} {q₀ v₀ : ℕ} (hc : ∃ (E : Σ u v, OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws c = some (E, ps))
    {s : CExpr S} {q v : ℕ} (h : EvenProg.SubAt c q₀ v₀ s q v) :
    ∃ (E : Σ u v, OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws s = some (E, ps) := by
  induction h with
  | refl => exact hc
  | compL _ ih => exact (expands_comp_arms ih).1
  | compR _ ih => exact (expands_comp_arms ih).2
  | tens_l _ ih => exact (expands_tensor_arms ih).1
  | tens_r _ ih => exact (expands_tensor_arms ih).2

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

local notation "ALZ" => A

variable {Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP X letterP
  letter_run code code₀ mvProgram PT DZ A tm Cw ew}

/-- **The output selected word of a visited island core has the length of its output word** (Section 14): at a node
reached from the root that is an island core, under the facts of the frames of the walk at a tuple (the flow
condition at the frame of the node, `tdVisitFrameP_frames_fl_alg`), when the expression expands and every leaf
outputs under the condition `C'` of the frames the output letters of its expansion (`length_outOL_flowOut`). -/
theorem TDLegFrames.length_outOL_core
    (hlit : ∀ z, tm z (((ALZ) z).lit []) = DecoSel.lit (retypeSel T readers hreaders [])) {x : I} {y : List (Fin d)}
    {c : CExpr R₀.signature} {P₀ : DecoProgram} {b : EvenProg.TDBase Tb Gl} {z : Z}
    {HoutL : (z : Z) → CExpr R₀.signature → List (Fin d) → ℕ → H → ((ALZ) z).Sel → ((ALZ) z).Sel}
    {isIslandC : CExpr R₀.signature → Bool}
    (F : TDLegFrames Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI
      envInP X letterP letter_run code code₀ mvProgram PT DZ A tm Cw ew x y c P₀ b z HoutL isIslandC)
    (hc : ∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X (eraseDecorated P₀) c = some (E, ps))
    (hleaf : ∀ s, IsLeafC s → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X (eraseDecorated P₀) s = some (E, ps) →
      ∀ (y' : List (Fin d)) (off : ℕ) (ρ : H) (τ : ((ALZ) z).Sel), F.C' s y' off ρ τ →
        (((ALZ) z).den (HoutL z s y' off ρ τ)).map Sigma.fst = E.2.1)
    (v₀ : RowVisit R₀.signature H Z (fun z => ((ALZ) z).Sel) d) (hv₀ : v₀.node = c) (hoff₀ : v₀.off = 0)
    (hρ₀ : v₀.ρ = 1) (hy₀ : v₀.y z = y) (hσ₀ : v₀.σ z = ((ALZ) z).lit [])
    {v : RowVisit R₀.signature H Z (fun z => ((ALZ) z).Sel) d} {q : ℕ}
    (hv : RowVisitsAt code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) (ALZ) HoutL carriesC isIslandC v₀ v q) {f g : CExpr R₀.signature}
    (hn : v.node = .comp f g) (hI : isIslandC (.comp f g) = true) :
    (((ALZ) z).den (outOL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
        (eraseDecorated P₀) ((ALZ) z) (HoutL z) v.node (v.y z) v.off v.ρ (v.σ z))).length =
      outLenC (eraseDecorated P₀) v.node := by
  obtain ⟨vb, st, σ, -, ⟨hs, hρ, -, hmv, hys⟩, hfl⟩ := (tdVisitFrameP_frames_fl_alg Tb LB Gl R₀ H d T readers
    hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP X letterP letter_run code code₀ mvProgram A tm
    hlit F.K0 F.K1 Cw ew x y c P₀ b F.henv F.hy F.e F.he z HoutL F.HL isIslandC F.hisl F.C F.C' F.lv F.ops F.so F.hfl
    F.hCw F.hew F.hLW F.hJB F.hKn F.hact1 F.hact' F.hmv₀ F.hone v₀ hv₀ hoff₀ hρ₀ hy₀ hσ₀).1 v q hv
  have hex : ∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X (eraseDecorated P₀) v.node = some (E, ps) :=
    expands_of_subAt (c := v₀.node) (by rw [hv₀]; exact hc) hs
  rw [hn] at hfl hmv hys hex
  simp only [EvenProg.FlowIL] at hfl
  rw [ite_eq_left hI] at hfl
  rw [hmv, hys, hρ] at hfl
  rw [hn]
  exact EvenProg.length_outOL_flowOut code act _ _ X (eraseDecorated P₀) ((ALZ) z) (HoutL z) F.C' hleaf _ hex _ _ _ _
    hfl

end Frames

end SymPlGH.Record.Direct
