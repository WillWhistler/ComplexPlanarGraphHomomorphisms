module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreLabels
public import SymPlGH.Even.Direct.Route.RouteProbeCapL
public import SymPlGH.Even.Direct.TD.TDIslandInputsL
public import SymPlGH.Even.Direct.Route.RouteTextKinds
public import SymPlGH.Even.Direct.LiftSelRelift

/-!
# The root visit of a core and the labels of the directions at the route

Lemma 14.36 (at an island core, the labels of the direction fibres, computed at a complete assignment by
Lemma 14.37), Lemma 14.37, read in the labelled frame of Section 14.

A node visited by the walk at the lifts is a visit of the nested walk of its core: its row, the label and the twist `1`,
and its output selected word at the tuples (`rowCoreVisit`). At an island core `cl ; U` the second arm of that visit
corresponds to the frame of the second arm of the frame of the core at the codes, offset, right lift and output of the
visit (`rowCoreVisit_frameRel`), the root hypothesis of the frames of the nested walk (`probeFramePL_core`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)

/-! ## The root visit of a core -/

section Root

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z : Type}
  (Wk : CoreWalk R S H d mv Z)

/-- **The visit of the nested walk at a visited node**: its row, the label and the twist `1`, and its output selected
word at the tuples. -/
def rowCoreVisit (v : RowVisit S H Z (fun z => (Wk.AL z).Sel) d) : CoreVisit.Of Wk :=
  ⟨v, 1, fun _ => 1, fun z => outOL Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws (Wk.AL z) (Wk.HoutL z) v.node (v.y z) v.off
    v.ρ (v.σ z)⟩

variable {Wk}

/-- **The second arm of the visit of an island core corresponds to the frame of the second arm of the core**
(Lemma 14.36): the frame of the core at its root token, the variable offset `vJ` of its codes, its offset and the
state `(ρ, 1, 1)` at its right lift, with its output selected word. -/
theorem coreFrameRel_root (z : Z) (Y : List (Fin d)) (vC : CoreVisit.Of Wk) {cl U : CExpr S} {qJ vJ tq β : ℕ}
    (hy : vC.row.y z = yseg Y vJ (.comp cl U)) (htq : tq = qJ + cl.tokens.length) :
    CoreFrameRel Wk Prod.fst (fun p : CoreVisit.Of Wk × ℕ × ℕ => p.2.1) z Y (CoreVisit.armCR Wk vC cl U, tq, β)
      (pArmCRG (liftCompR 0 : LiftSt H R.Perms → _)
        (0, rootAt qJ (.comp cl U), vJ, vC.row.off, ((vC.row.ρ, 1, 1) : LiftSt H R.Perms), vC.sv z) cl U) U := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, ?_⟩
  · show rootAt qJ (.comp cl U) - 1 = rootAt tq U
    simp only [rootAt, tokens_length_comp, htq]
    omega
  · show (vC.row.y z).drop (nVars cl) = yseg Y (vJ + nVars cl) U
    rw [hy]
    simp only [yseg, List.drop_take, List.drop_drop, nVars, CExpr.varKinds, List.length_append]
    congr 1
    omega

/-- **The second arm of the visit of a visited island core corresponds to the frame of the second arm of the core**,
at the codes of the visit read at the variable offset `vb` of the core. -/
theorem rowCoreVisit_frameRel (z : Z) (Y : List (Fin d)) (v : RowVisit S H Z (fun z => (Wk.AL z).Sel) d)
    {cl U : CExpr S} {qJ vb tq β : ℕ} (hn : v.node = .comp cl U) (hy : yseg Y vb v.node = v.y z)
    (htq : tq = qJ + cl.tokens.length) :
    CoreFrameRel Wk Prod.fst (fun p : CoreVisit.Of Wk × ℕ × ℕ => p.2.1) z Y
      (CoreVisit.armCR Wk (rowCoreVisit Wk v) cl U, tq, β)
      (pArmCRG (liftCompR 0 : LiftSt H R.Perms → _)
        (0, rootAt qJ (.comp cl U), vb, v.off, ((v.ρ, 1, 1) : LiftSt H R.Perms),
          outOL Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws (Wk.AL z) (Wk.HoutL z) v.node (v.y z) v.off v.ρ (v.σ z)) cl U)
      U :=
  coreFrameRel_root z Y (rowCoreVisit Wk v) (by show v.y z = _; rw [← hy, hn]) htq

end Root

/-! ## The variable offset of a subterm at its place -/

section Vars

variable {n : ℕ} {S : CouponSignature n} {c : CExpr S}

/-- The number of the variables of a list of tokens. -/
abbrev tokVarCount (ts : List SymPlGH.Record.Direct.CToken) : ℕ :=
  (ts.flatMap (SymPlGH.Record.Direct.tokKinds n)).length

theorem tokVarCount_tokens (s : CExpr S) : tokVarCount (n := n) s.tokens = nVars s := by
  rw [tokVarCount, SymPlGH.Record.Direct.flatMap_tokKinds, List.length_map]

/-- **A subterm at its place**: the tokens before it, as many as its first token, with as many variables as its
variable offset. -/
theorem subAt_decomp : ∀ {s : CExpr S} {q v : ℕ}, SubAt c 0 0 s q v →
    ∃ pre post, c.tokens = pre ++ s.tokens ++ post ∧ pre.length = q ∧ tokVarCount (n := n) pre = v := by
  intro s q v hs
  induction hs with
  | refl => exact ⟨[], [], by simp, rfl, rfl⟩
  | @compL f g q' v' _ ih =>
      obtain ⟨pre, post, e, hl, hv⟩ := ih
      exact ⟨pre, g.tokens ++ [SymPlGH.Record.Direct.compTok] ++ post, by rw [e]; simp [CExpr.tokens], hl, hv⟩
  | @compR f g q' v' _ ih =>
      obtain ⟨pre, post, e, hl, hv⟩ := ih
      refine ⟨pre ++ f.tokens, [SymPlGH.Record.Direct.compTok] ++ post, by rw [e]; simp [CExpr.tokens],
        by simp [hl], ?_⟩
      rw [← tokVarCount_tokens f, ← hv]
      simp [tokVarCount]
  | @tens_l f g q' v' _ ih =>
      obtain ⟨pre, post, e, hl, hv⟩ := ih
      exact ⟨pre, g.tokens ++ [SymPlGH.Record.Direct.tensTok] ++ post, by rw [e]; simp [CExpr.tokens], hl, hv⟩
  | @tens_r f g q' v' _ ih =>
      obtain ⟨pre, post, e, hl, hv⟩ := ih
      refine ⟨pre ++ f.tokens, [SymPlGH.Record.Direct.tensTok] ++ post, by rw [e]; simp [CExpr.tokens],
        by simp [hl], ?_⟩
      rw [← tokVarCount_tokens f, ← hv]
      simp [tokVarCount]

/-- **The variable offset of a subterm at its place is determined by its first token.** -/
theorem subAt_vars_eq {s s' : CExpr S} {q v v' : ℕ} (h : SubAt c 0 0 s q v) (h' : SubAt c 0 0 s' q v') : v = v' := by
  obtain ⟨pre, post, e, hl, hv⟩ := subAt_decomp h
  obtain ⟨pre', post', e', hl', hv'⟩ := subAt_decomp h'
  have hp : pre = pre' := by
    have h1 : c.tokens.take q = pre := by rw [e, List.append_assoc, ← hl, List.take_left]
    have h2 : c.tokens.take q = pre' := by rw [e', List.append_assoc, ← hl', List.take_left]
    rw [← h1, h2]
  rw [← hv, ← hv', hp]

end Vars

end SymPlGH.Evaluation.Odd.Record.EvenProg

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (PB NB BB lensOf)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits
  colBits NoDupRef plBits pcolBits svColBits SmallToks ntok pfrBL prsBL pTabW pcBnd pcBnd_mono)

/-! ## The labels of the directions at the frames of the walk of a core -/

section Dirs

variable {L : ExactFieldPresentation} {RT : RecordDatum L} [RT.PrincipalReaders] {laws : RT.Laws}
    {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (P : DecoProgram) (D : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den P D (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den P D (.ref a m b))).map un) (refLift T un P D a b))
  (Pt : ProbeTables M hsize Λ val) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
  (locLP stripLP : Program ℕ Bool NB BB) (K0 : ℕ)

local notation "AL" => liftSelTyped T readers hreaders un hun act P D hunlo hS hcons
local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "ILF" => EL × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))
local notation "IXF" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))
local notation "BLK" locHPL "," leafHPL "," stripVPL => EvenProg.probeBlockPL Tb LB Gl R₀ H d Pt (aToksBits RT H)
  locLP stripLP locHPL leafHPL stripVPL


/-- `n + K + 2 ≤ (K + 3) (n + 1)`. -/
theorem succ_add_le_mul (n K : ℕ) : n + K + 1 + 1 ≤ (K + 3) * (n + 1) := by
  nlinarith

/-- **The program of the data of the labels of the directions at the route** (Lemma 14.36): the column of the probe
evaluator at the lifts at a token, by the probe walk at the lifts from the visit frame there with the block program
of the handles, its terms joined by keeping the first, at the cap `probeFoldCL (K1 + 3)^probeFoldEL` of the probe
fold; the top label of the subterm at the lift of the frame, and its label. -/
def routeDirLP (locHPL : Program ILF Pt.LEntry IXF (plBits Pt LB))
    (leafHPL : Program ILF (Fin M.blocks → Pt.Entry) IXF (pcolBits Pt LB))
    (stripVPL : Program ILF (Fin M.blocks → StripVal Pt) IXF (svColBits Pt LB)) (K1 : ℕ)
    (sitesP : Program (EL × (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))) × List (Tok RT × (H × H))))
      (List (Option (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))))
      (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H))
        (aToksBits RT H)))
      (listBitEncoding (optionBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H))))) :=
  EvenProg.probeDirPL (aToksBits RT H) Pt LB (wenvLBits Tb LB Gl R₀ H d) act (EvenProg.tagELP Tb LB Gl R₀ H d)
    (EvenProg.startELP Tb LB Gl R₀ H d) (EvenProg.nVELP Tb LB Gl R₀ H d) (EvenProg.oLELP Tb LB Gl R₀ H d)
    (EvenProg.islELP Tb LB Gl R₀ H d (EvenProg.blkTokProgram code₀ locLP stripLP))
    (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)) (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d))
    (EvenProg.liftTopProgram (EvenProg.elLRecs Tb LB Gl R₀ H d)) (moveATokSP T readers hreaders un hun act)
    (BLK locHPL, leafHPL, stripVPL) (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT))
    (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)) (projectFirst _ _) (EvenProg.sliceELP Tb LB Gl R₀ H d) sitesP
    default
    (probeFoldCL RT Pt LB H K0 (EvenProg.progOutC (BLK locHPL, leafHPL, stripVPL))
        (EvenProg.progOutE (BLK locHPL, leafHPL, stripVPL)) *
      (K1 + 3) ^ probeFoldEL RT Pt LB H K0 (EvenProg.progOutC (BLK locHPL, leafHPL, stripVPL))
        (EvenProg.progOutE (BLK locHPL, leafHPL, stripVPL)))
    (probeFoldEL RT Pt LB H K0 (EvenProg.progOutC (BLK locHPL, leafHPL, stripVPL))
      (EvenProg.progOutE (BLK locHPL, leafHPL, stripVPL)))

/-- **At the frame of a composite listed by the walk of a core the program of the data of the directions gives the
column of the probe evaluator at the lifts, the top label and the label of the frame**, at a selection algebra `A`
with terms `tm` whose cuts are those of the annotated tokens and grow the terms by at most `Kc` tokens, keeping small
tokens (Lemmas 14.36 and 14.37; `probeDirPL_eq`). -/
theorem routeDirLP_frame_alg (A : LiftSelAlg R₀.letters readers RT.Perms H (T.moveSel readers hreaders))
    (tm : A.Sel → DecoSel RT RT.Perms) (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d) (c : CExpr R₀.signature)
    (P₀ : DecoProgram) (y : List (Fin d)) (b : EvenProg.TDBase Tb Gl) (e : EL)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    (htk : ∀ σ k, (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)).run (e, (encTyped T un e.2.1.2 (tm σ), k)) =
      encTyped T un e.2.1.2 (tm (A.take k σ)))
    (hdr : ∀ σ k, (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)).run (e, (encTyped T un e.2.1.2 (tm σ), k)) =
      encTyped T un e.2.1.2 (tm (A.drop k σ)))
    {Kc : ℕ} (hcut : ∀ k (a : A.Sel), ntok (tm (A.take k a)) + ntok (tm (A.drop k a)) ≤ ntok (tm a) + Kc)
    (hsmt : ∀ {LW JB : ℕ} k (a : A.Sel), SmallToks LW JB (tm a) → SmallToks LW JB (tm (A.take k a)))
    (hsmd : ∀ {LW JB : ℕ} k (a : A.Sel), SmallToks LW JB (tm a) → SmallToks LW JB (tm (A.drop k a)))
    (hact : ∀ g, act 1 g = g)
    (hlen : ∀ w, (portWordAt (eraseDecorated P₀) w).length = b.1.1.1.2.1.getD (typedAddr w.1 (1 : H)) 0)
    (hc : ∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X (eraseDecorated P₀) c = some (E, ps))
    {closeL localL stripL leafL : ℕ → Bool}
    {LH : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → Pt.LEntry}
    {SH : CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → List (Fin d) → ℕ →
      H → RT.Perms → H → A.Sel → Fin M.blocks → (Fin M.blocks → Pt.Entry) → Pt.Entry}
    {PH : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → A.Sel → Fin M.blocks → Pt.Entry}
    (locHPL : Program ILF Pt.LEntry IXF (plBits Pt LB))
    (leafHPL : Program ILF (Fin M.blocks → Pt.Entry) IXF (pcolBits Pt LB))
    (stripVPL : Program ILF (Fin M.blocks → StripVal Pt) IXF (svColBits Pt LB))
    (hlocL : ∀ l, locLP.run l = (closeL l || localL l)) (hstripL : ∀ l, stripLP.run l = stripL l)
    (hdisjF : ∀ l, leafL l = true → (closeL l || localL l) = false ∧ stripL l = false)
    (hloc : ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isLocalC closeL localL f = true →
      ∀ off (st : LiftSt H RT.Perms) (σ : A.Sel), True →
        locHPL.run (e, (0, EvenProg.rootAt q f, v, off, st, encTyped T un e.2.1.2 (tm σ))) =
          LH f (EvenProg.yseg y v f) off st.1 st.2.1 st.2.2)
    (hsv : ∀ f w₁ C w₂ q v,
      EvenProg.SubAt c 0 0 (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v →
      isLocalC closeL localL f = false →
      isStripC stripL (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = true →
      ∀ off (st : LiftSt H RT.Perms) (σ : A.Sel), True → ∀ (x : Fin M.blocks → Pt.Entry) (col : Fin M.blocks),
        applyVal Pt ((stripVPL.run (e, (0, EvenProg.rootAt q f, v, off, st, encTyped T un e.2.1.2 (tm σ)))) col) x =
          SH f (.identity w₁) C (.identity w₂)
            (EvenProg.yseg y v (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂))))) off st.1 st.2.1
            st.2.2 σ col x)
    (hleafv : ∀ s q v, EvenProg.SubAt c 0 0 s q v → isLeafC leafL s = true → (∀ f g, s ≠ .tensor f g) →
      (∀ f g, s = .comp f g → isLocalC closeL localL f = false ∧ isStripC stripL (.comp f g) = false) →
      ∀ off (st : LiftSt H RT.Perms) (σ : A.Sel), True →
        leafHPL.run (e, (0, EvenProg.rootAt q s, v, off, st, encTyped T un e.2.1.2 (tm σ))) =
          fun col => PH s (EvenProg.yseg y v s) off st.1 st.2.1 st.2.2 σ col)
    {K1 : ℕ} (hKn : Kc + 1 ≤ 20 * ((wenvLBits Tb LB Gl R₀ H d).size e + K1) + 6)
    (sitesP : Program (EL × (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))) × List (Tok RT × (H × H))))
      (List (Option (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))))
      (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H))
        (aToksBits RT H)))
      (listBitEncoding (optionBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H)))))
    (xI : WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))) × List (Tok RT × (H × H)))
    {cl U : CExpr R₀.signature} {qJ vJ oJ : ℕ} {ρ₀ : H} {sv : A.Sel} {carries : Fin R₀.signature.coupons → Bool}
    (hsites : sitesP.run (e, xI) = List.replicate qJ none ++
      (EvenProg.probeSitesOfG (EvenProg.liftTenSt code act (EvenProg.inPC T X (eraseDecorated P₀))
        (EvenProg.outPC T X (eraseDecorated P₀)) y) (EvenProg.liftCompR 0) A.take A.drop (eraseDecorated P₀)
        (isLocalC closeL localL) (isStripC stripL) (.comp cl U) qJ vJ oJ ((ρ₀, 1, 1) : LiftSt H RT.Perms) sv).map
          (Option.map (EvenProg.frEnc fun σ : A.Sel => encTyped T un e.2.1.2 (tm σ))))
    (hJ : EvenProg.SubAt c 0 0 (.comp cl U) qJ vJ)
    (hpf : ProbeForm (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) (.comp cl U)) :
    ∀ u fr, (u, fr) ∈ walkVisitList carries (isLeafC leafL) EvenProg.pArmCLG
        (EvenProg.pArmCRG (EvenProg.liftCompR 0 : LiftSt H RT.Perms → _))
        (EvenProg.pArmTLG (EvenProg.liftTenSt code act (EvenProg.inPC T X (eraseDecorated P₀))
          (EvenProg.outPC T X (eraseDecorated P₀)) y) A.take (eraseDecorated P₀))
        (EvenProg.pArmTRG A.drop (eraseDecorated P₀))
        (.comp cl U) (0, EvenProg.rootAt qJ (.comp cl U), vJ, oJ, ((ρ₀, 1, 1) : LiftSt H RT.Perms), sv) →
      (∃ f g, u = .comp f g) →
      (routeDirLP Tb LB Gl R₀ d T readers hreaders un hun act Pt code₀ locLP stripLP K0 locHPL leafHPL stripVPL K1
          sitesP).run ((e, xI), fr.2.1) =
        (fun col => evalPL code act (EvenProg.inPC T X (eraseDecorated P₀))
          (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) A Pt (isLocalC closeL localL)
          (isStripC stripL) LH SH PH u (EvenProg.yseg y fr.2.2.1 u) fr.2.2.2.1 fr.2.2.2.2.1.1 fr.2.2.2.2.1.2.1
          fr.2.2.2.2.1.2.2 fr.2.2.2.2.2 col,
          topCL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀)) u
            (EvenProg.yseg y fr.2.2.1 u) fr.2.2.2.2.1.1, fr.2.2.2.2.1.2.1) := by
  intro u fr hmem hfg
  obtain ⟨f, g, rfl⟩ := hfg
  obtain ⟨k, p, v', off', st', σ'⟩ := fr
  have htoks : e.1.1.1 = c.tokens := by rw [← he, EvenProg.envLP_run]
  have hrecs : e.1.1.2 = EvenProg.recsOf code₀ (eraseDecorated P₀) [] c 0 0 := by rw [← he, EvenProg.envLP_run]
  have lay := EvenProg.probeLayoutL_envL (T := Tb) (LB := LB) (Gl := Gl) (TL := T) (X := X) (letterP := letterP)
    (letter_run := letter_run) (code := code) (act := act) (code₀ := code₀) c P₀ y b hlocL hstripL hlen hc
  rw [he] at lay
  have lv := EvenProg.probeLeavesL_envL (PT := Pt) (eSt := aToksBits RT H)
    (enc := fun σ : A.Sel => encTyped T un e.2.1.2 (tm σ)) (Inv := fun _ => True) htoks hrecs y hlocL hstripL hdisjF
    hloc hsv hleafv
  have hloc' : ∀ f : CExpr R₀.signature, isLocalC closeL localL f = true →
      (∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g' := fun f h => EvenProg.isLocalC_arms f h
  have hstrip' : ∀ f g : CExpr R₀.signature, isStripC stripL (.comp f g) = true →
      ((∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g') ∧
        ∃ w₁ C w₂, g = .tensor (.identity w₁) (.tensor C (.identity w₂)) := fun f g h => EvenProg.isStripC_arms f g h
  obtain ⟨hk0, -, hgood, -, -⟩ := EvenProg.walkVisitList_probeG (Inv := fun _ => True) c hloc' hstrip'
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) (.comp cl U) qJ vJ hJ oJ _ sv (Or.inl hpf) trivial _ k p v' off' st'
    σ' hmem
  have hSf := hgood.form_of_comp
  have hslice : ∀ s q v, EvenProg.SubAt c 0 0 s q v →
      (EvenProg.sliceELP Tb LB Gl R₀ H d).run (e, EvenProg.rootAt q s) = s.tokens := fun s q v hs => by
    rw [← he]
    exact EvenProg.sliceELP_root (T := Tb) (LB := LB) (Gl := Gl) (TL := T) (X := X) (letterP := letterP)
      (letter_run := letter_run) (code := code) (act := act) (code₀ := code₀) c P₀ y b hs
  have htop : ∀ s q v, EvenProg.SubAt c 0 0 s q v → ∀ ρ,
      (EvenProg.liftTopProgram (EvenProg.elLRecs Tb LB Gl R₀ H d)).run (e, (EvenProg.rootAt q s, ρ)) =
        topCL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀)) s
          (EvenProg.yseg y v s) ρ := by
    intro s q v hs ρ
    rw [EvenProg.liftTopProgram_run, EvenProg.elLRecs_run, ← he, EvenProg.envLP_run]
    dsimp only
    rw [EvenProg.liftRecAt_root T X (eraseDecorated P₀) code act y c hs]
    simp only [EvenProg.liftRecOf, EvenProg.yseg]
    exact (EvenProg.topCL_take code act _ _ s _ _ ρ le_rfl).symm
  set enc := fun σ : A.Sel => encTyped T un e.2.1.2 (tm σ) with hencd
  set CL := EvenProg.progOutC (BLK locHPL, leafHPL, stripVPL) with hCL
  set eL := EvenProg.progOutE (BLK locHPL, leafHPL, stripVPL) with heL
  set kmax := 0 + 4 * (CExpr.comp f g : CExpr R₀.signature).tokens.length with hkmax
  set n := (prodBitEncoding (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d)
    (EvenProg.wgStBitsC (liftStBits RT H) (aToksBits RT H) (EvenProg.pcBits Pt LB)))
    (listBitEncoding unitBitEncoding)).size ((e, ([EvenProg.frEnc enc (k, p, v', off', st', σ')], [])),
      List.replicate (4 * (CExpr.comp f g : CExpr R₀.signature).tokens.length) ()) with hnd
  have hmem' := bitEncoding_size_le_listBitEncoding_size_of_mem (wgFrBits (liftStBits RT H) (aToksBits RT H))
    [EvenProg.frEnc enc (k, p, v', off', st', σ')] (EvenProg.frEnc enc (k, p, v', off', st', σ')) List.mem_cons_self
  have hfuel := length_le_listBitEncodingSize unitBitEncoding
    (List.replicate (4 * (CExpr.comp f g : CExpr R₀.signature).tokens.length) ())
  rw [List.length_replicate] at hfuel
  have htoksz := length_le_listBitEncodingSize (aTokBits RT H) (encTyped T un e.2.1.2 (tm σ'))
  have hlen' : (encTyped T un e.2.1.2 (tm σ')).length = ntok (tm σ') := by
    simp [encTyped, ntok]
  have hn : (wenvLBits Tb LB Gl R₀ H d).size e ≤ n ∧ (listBitEncoding (wgFrBits (liftStBits RT H)
      (aToksBits RT H))).size [EvenProg.frEnc enc (k, p, v', off', st', σ')] ≤ n ∧
        4 * (CExpr.comp f g : CExpr R₀.signature).tokens.length ≤ n := by
    simp only [hnd, prodBitEncoding_size, EvenProg.wgStBitsC]
    omega
  have hfs : Nat.size p ≤ n ∧ Nat.size v' ≤ n ∧ Nat.size off' ≤ n ∧ ntok (tm σ') ≤ n := by
    have h2 := hn.2.1
    rw [hlen'] at htoksz
    simp only [EvenProg.frEnc_mk, hencd, wgFrBits, NB, prodBitEncoding_size, natBitEncoding_size_eq_natSize,
      aToksBits] at hmem' h2
    omega
  have hsm : SmallToks n (2 ^ n) (tm σ') := by
    have h0 := smallToks_encTyped T un e.2.1.2 (tm σ')
    have hle : (aToksBits RT H).size (encTyped T un e.2.1.2 (tm σ')) ≤ n := by
      have h2 := hn.2.1
      simp only [EvenProg.frEnc_mk, hencd, wgFrBits, NB, prodBitEncoding_size, natBitEncoding_size_eq_natSize,
        aToksBits] at hmem' h2
      simp only [aToksBits]
      omega
    intro t ht
    obtain ⟨h1, h2⟩ := h0 t ht
    exact ⟨h1.trans hle, h2.trans (Nat.pow_le_pow_right (by norm_num) hle)⟩
  set N := n + K1 + 1 with hNd
  have hE : (wenvLBits Tb LB Gl R₀ H d).size e ≤ N := by omega
  have hLW : n ≤ 3 * N + K0 := by omega
  have hJB : Nat.size (2 ^ n) ≤ N := by rw [Nat.size_pow]; omega
  have hP : Kc ≤ 20 * N + 8 := by omega
  have hk : kmax ≤ 4 * N := by omega
  have hLp : ∀ x, (EvenProg.wgRsBitsC (aToksBits RT H) (EvenProg.pcBits Pt LB)).size
      ((BLK locHPL, leafHPL, stripVPL).run x) ≤ CL * ((IXF).size x + 1) ^ eL :=
    fun x => EvenProg.prog_out_le _ x
  set W := wcTokL RT H K0 N with hW
  set F : ℕ → ℕ := fun m => 2 * (m * (W + 1) + 1) with hFd
  have hF : Monotone F := fun a b h => by
    simp only [hFd]
    gcongr
  have htokW : tokBL RT H n (2 ^ n) ≤ W := tokBL_le_cap (RT := RT) (H := H) (K0 := K0) hLW hJB
  have henc : ∀ τ : A.Sel, True → SmallToks n (2 ^ n) (tm τ) →
      (aToksBits RT H).size (encTyped T un e.2.1.2 (tm τ)) ≤ F (ntok (tm τ)) := fun τ _ hq => by
    refine (aToksBits_size_le T un e.2.1.2 (tm τ) hq).trans ?_
    simp only [hFd]
    gcongr
  have hszt : ∀ k (a : A.Sel), True → ntok (tm (A.take k a)) ≤ ntok (tm a) + (Kc) :=
    fun k a _ => by
      have := hcut k a
      omega
  have hszd : ∀ k (a : A.Sel), True → ntok (tm (A.drop k a)) ≤ ntok (tm a) + (Kc) :=
    fun k a _ => by
      have := hcut k a
      omega
  have cops := EvenProg.capOpsL_envL (enc := enc) (Inv := fun _ => True)
    (Q := fun τ : A.Sel => SmallToks n (2 ^ n) (tm τ)) (sz := fun τ : A.Sel => ntok (tm τ)) (B0 := ntok (tm σ'))
    (Kn := Kc) (kmax := kmax) (CL := CL) (eL := eL)
    (tk := fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)).run (e, (σ, k)))
    (dr := fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)).run (e, (σ, k)))
    e hE hF henc (fun σ k _ => htk σ k) (fun σ k _ => hdr σ k) (fun _ _ _ => trivial)
    (fun _ _ _ => trivial) hszt hszd
    (fun k a _ hq => hsmt k a hq)
    (fun k a _ hq => hsmd k a hq)
    locLP stripLP locHPL leafHPL stripVPL hLp
  have hTB : ∀ k σ, (∃ τ : A.Sel, σ = enc τ ∧ True ∧ SmallToks n (2 ^ n) (tm τ) ∧
      ntok (tm τ) ≤ ntok (tm σ') + (Kc) * k) →
      (aToksBits RT H).size σ ≤ F (ntok (tm σ') + (Kc) * k) := by
    rintro k σ ⟨τ, rfl, -, hq, hsz⟩
    exact (henc τ trivial hq).trans (hF hsz)
  have h0 : EvenProg.FrOKL (fun k σ => ∃ τ : A.Sel, σ = enc τ ∧ True ∧ SmallToks n (2 ^ n) (tm τ) ∧
      ntok (tm τ) ≤ ntok (tm σ') + (Kc) * k) N N N 0 (EvenProg.frEnc enc (k, p, v', off', st', σ')) := by
    refine ⟨by simp [hk0], by simp only [EvenProg.frEnc_mk]; omega, by simp only [EvenProg.frEnc_mk]; omega,
      by simp only [EvenProg.frEnc_mk]; omega, σ', rfl, trivial, hsm, by simp⟩
  have cops' : EvenProg.CapOpsL (PT := Pt) (LB := LB)
      (TQ := fun k σ => ∃ τ : A.Sel, σ = enc τ ∧ True ∧ SmallToks n (2 ^ n) (tm τ) ∧
        ntok (tm τ) ≤ ntok (tm σ') + (Kc) * k) (SP := N) (SY := N) (SO := N) (SC := N)
      (Wb := pTabW Pt LB + CL * (2 * (wenvLBits Tb LB Gl R₀ H d).size e + 1 +
        pfrBL RT H (F (ntok (tm σ') + (Kc) * kmax)) N (N + kmax) (N + kmax) + 1) ^ eL)
      (start := fun p => (EvenProg.startELP Tb LB Gl R₀ H d).run (e, p))
      (nV := fun p => (EvenProg.nVELP Tb LB Gl R₀ H d).run (e, p))
      (leafR := fun p yv off h σ => (BLK locHPL, leafHPL, stripVPL).run (e, (0, p, yv, off, h, σ)))
      (tk := fun σ n => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)).run (e, (σ, n)))
      (dr := fun σ n => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)).run (e, (σ, n)))
      (ct := fun a b => (projectFirst (aToksBits RT H) (aToksBits RT H)).run (a, b)) kmax :=
    { cops with ct_ok := fun k a b ha hb => by simpa only [projectFirst_run] using cops.ct_ok k a b ha hb }
  unfold routeDirLP
  refine EvenProg.probeDirPL_eq (fr := (k, p, v', off', st', σ')) (xI := (e, xI)) (Inv := fun _ => True) hsites
    lay lv (fun _ => rfl) hact (fun σ k _ => htk σ k) (fun σ k _ => hdr σ k)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) hslice htop hloc' hstrip' hJ hpf trivial
    hmem hSf (TB := fun k => F (ntok (tm σ') + (Kc) * k)) (SP := N) (SY := N) (SO := N) (SC := N)
    (Wb := pTabW Pt LB + CL * (2 * (wenvLBits Tb LB Gl R₀ H d).size e + 1 +
      pfrBL RT H (F (ntok (tm σ') + (Kc) * kmax)) N (N + kmax) (N + kmax) + 1) ^ eL) hTB cops' h0 ?_
  intro j _ hj
  change _ ≤ _ * (n + 1) ^ _
  have hKc : (Kc) * j ≤ (20 * N + 8) * (4 * N) := Nat.mul_le_mul hP (by omega)
  have hKm : (Kc) * kmax ≤ (20 * N + 8) * (4 * N) := Nat.mul_le_mul hP hk
  have hT : F (ntok (tm σ') + (Kc) * j) ≤ pcTBL RT H K0 N := by
    simp only [hFd, hW]
    unfold pcTBL pcNtL
    gcongr
    omega
  have hTm : F (ntok (tm σ') + (Kc) * kmax) ≤ pcTBL RT H K0 N := by
    simp only [hFd, hW]
    unfold pcTBL pcNtL
    gcongr
    omega
  have hfr : pfrBL RT H (F (ntok (tm σ') + (Kc) * j)) N (N + j) (N + j) ≤ pcFrL RT H K0 N := by
    unfold pcFrL pfrBL
    omega
  have hfrm : pfrBL RT H (F (ntok (tm σ') + (Kc) * kmax)) N (N + kmax) (N + kmax) ≤
      pcFrL RT H K0 N := by
    unfold pcFrL pfrBL
    omega
  have hWb : pTabW Pt LB + CL * (2 * (wenvLBits Tb LB Gl R₀ H d).size e + 1 +
      pfrBL RT H (F (ntok (tm σ') + (Kc) * kmax)) N (N + kmax) (N + kmax) + 1) ^ eL + 2 * j ≤
      pcWL RT Pt LB H K0 CL eL N + 2 * (4 * N) := by
    unfold pcWL
    have : CL * (2 * (wenvLBits Tb LB Gl R₀ H d).size e + 1 +
        pfrBL RT H (F (ntok (tm σ') + (Kc) * kmax)) N (N + kmax) (N + kmax) + 1) ^ eL ≤
        CL * (2 * N + 1 + pcFrL RT H K0 N + 1) ^ eL := by
      gcongr
    omega
  have hrs : prsBL Pt LB (pTabW Pt LB + CL * (2 * (wenvLBits Tb LB Gl R₀ H d).size e + 1 +
      pfrBL RT H (F (ntok (tm σ') + (Kc) * kmax)) N (N + kmax) (N + kmax) + 1) ^ eL + 2 * j)
      (F (ntok (tm σ') + (Kc) * j)) (N + j) ≤ pcRsL RT Pt LB H K0 CL eL N := by
    unfold pcRsL prsBL
    have := pcBnd_mono (PT := Pt) (LB := LB) hWb
    omega
  have hcapN : EvenProg.stBL RT Pt LB H (fun k => F (ntok (tm σ') + (Kc) * k)) N N N N
      (pTabW Pt LB + CL * (2 * (wenvLBits Tb LB Gl R₀ H d).size e + 1 +
        pfrBL RT H (F (ntok (tm σ') + (Kc) * kmax)) N (N + kmax) (N + kmax) + 1) ^ eL)
      ((wenvLBits Tb LB Gl R₀ H d).size e) j ≤ probeCapL RT Pt LB H K0 CL eL N := by
    unfold EvenProg.stBL probeCapL
    gcongr
    all_goals omega
  have hfold := probeCapL_le_fold RT Pt LB H K0 CL eL N
  have hNn : N + 1 ≤ (K1 + 3) * (n + 1) := by
    clear_value N n
    rw [hNd]
    exact succ_add_le_mul n K1
  have hfin : probeFoldCL RT Pt LB H K0 CL eL * (N + 1) ^ probeFoldEL RT Pt LB H K0 CL eL ≤
      probeFoldCL RT Pt LB H K0 CL eL * (K1 + 3) ^ probeFoldEL RT Pt LB H K0 CL eL *
        (n + 1) ^ probeFoldEL RT Pt LB H K0 CL eL := by
    generalize probeFoldCL RT Pt LB H K0 CL eL = A
    generalize probeFoldEL RT Pt LB H K0 CL eL = E
    rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hNn _)
  exact hcapN.trans (hfold.trans hfin)


end Dirs

/-! ## The labels of the directions at the relifting algebra -/

section DirsR

variable {L : ExactFieldPresentation} {RT : RecordDatum L} [RT.PrincipalReaders] {laws : RT.Laws}
    {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  {A : H → Matrix RT.Reg RT.Reg L.K} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T A act readers hreaders τ) (P₁ : DecoProgram) (D₀ : DecoReading R₀)
  (hcount : ∀ a, R₀.readerCount (un a) = RT.readerCount a) (vz : ℕ → RT.Perms) (κ : ℕ → H)
  (hunlo : ∀ l a, un (T.lo l a) = a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (hS : T.ActsOnSorts readers hreaders act)
  (Pt : ProbeTables M hsize Λ val) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
  (locLP stripLP : Program ℕ Bool NB BB) (K0 : ℕ)

local notation "PT" => typedDecoProgram T lo tl P₁
set_option quotPrecheck false in
local notation "DT" => tdReading D₀ loT un hcount vz P₁ act κ
set_option quotPrecheck false in
local notation "HC" => refCons_typed T un lo tl P₁ (DT) hmate hdual hlo hunlo
set_option quotPrecheck false in
local notation "ART" => liftSelReliftTD lo tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS
local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "ILF" => EL × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))
local notation "IXF" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))
local notation "BLK" locHPL "," leafHPL "," stripVPL => EvenProg.probeBlockPL Tb LB Gl R₀ H d Pt (aToksBits RT H)
  locLP stripLP locHPL leafHPL stripVPL

end DirsR

/-! ## The labels of the directions of a core at the route, closed -/

section Closed

variable {L : ExactFieldPresentation} {RT : RecordDatum L} [RT.PrincipalReaders] {laws : RT.Laws}
    {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (PT : DecoProgram) {N : ℕ} (DZ : (Fin N → Fin d) → DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hconsZ : ∀ z (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT (DZ z) (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT (DZ z) (.ref a m b))).map un) (refLift T un PT (DZ z) a b))
  (Pt : ProbeTables M hsize Λ val) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
  (locLP stripLP : Program ℕ Bool NB BB) (K0 : ℕ)

local notation "ALZ" => fun z => liftSelTyped T readers hreaders un hun act PT (DZ z) hunlo hS (hconsZ z)
local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "ILF" => EL × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))
local notation "IXF" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))

/-- **The walk of the cores at the route**: the codes, the action, the lifts of the input and output words of the
subterms and the word program of the expression, the selected words at the lifts at the readings of the tuples and the
output handle of the walk at the lifts. -/
def routeCoreWalk (X : CompressedExpansion R₀.signature) (code : RT.Perms ↪ Fin d) (P₀ : DecoProgram)
    (HoutL : (z : Fin N → Fin d) → CExpr R₀.signature → List (Fin d) → ℕ → H → (ALZ z).Sel → (ALZ z).Sel) :
    CoreWalk RT R₀.signature H d (T.moveSel readers hreaders) (Fin N → Fin d) where
  code := code
  act := act
  inProgram := EvenProg.inPC T X (eraseDecorated P₀)
  outP := EvenProg.outPC T X (eraseDecorated P₀)
  ws := eraseDecorated P₀
  AL := ALZ
  HoutL := HoutL

/-- **The probe evaluator of the cores at the route**: the probe tables, the tests of the local maps and of the word
subdivisions of the labels, and the handles at the tuples. -/
def routeCoreEval (Wk : CoreWalk RT R₀.signature H d (T.moveSel readers hreaders) (Fin N → Fin d))
    (closeL localL stripL : ℕ → Bool)
    (LHZ : (Fin N → Fin d) → CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → Pt.LEntry)
    (SHZ : (z : Fin N → Fin d) → CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature →
      CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (Wk.AL z).Sel → Fin M.blocks →
        (Fin M.blocks → Pt.Entry) → Pt.Entry)
    (PHZ : (z : Fin N → Fin d) → CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (Wk.AL z).Sel →
      Fin M.blocks → Pt.Entry) :
    CoreEval Wk M hsize Λ val :=
  ⟨Pt, isLocalC closeL localL, isStripC stripL, LHZ, SHZ, PHZ⟩

/-- **A word subdivision is a composite.** -/
theorem comp_of_kind_strip {localL stripL leafL : ℕ → Bool} {u : CExpr R₀.signature}
    (h : coreKind localL stripL leafL u = .strip) : ∃ f g, u = .comp f g := by
  have hs := EvenProg.isStripC_of_kind (localL := localL) (leafL := leafL) (s := u) (by rw [h]; rfl)
  cases u with
  | comp f g => exact ⟨f, g, rfl⟩
  | _ => simp [isStripC] at hs

end Closed

section ClosedA

variable {L : ExactFieldPresentation} {RT : RecordDatum L} [RT.PrincipalReaders] {laws : RT.Laws}
    {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  {N : ℕ} (A : (Fin N → Fin d) → LiftSelAlg R₀.letters readers RT.Perms H (T.moveSel readers hreaders))
  (tm : (z : Fin N → Fin d) → (A z).Sel → DecoSel RT RT.Perms)
  (Pt : ProbeTables M hsize Λ val) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
  (locLP stripLP : Program ℕ Bool NB BB) (K0 : ℕ)

local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "ILF" => EL × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))
local notation "IXF" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))

/-- **The walk of the cores at the route at a selection algebra `A`**: the codes, the action, the lifts of the input
and output words of the subterms and the word program of the expression, the selected words `A` at the tuples and the
output handle of the walk at the lifts. -/
def routeCoreWalkA (X : CompressedExpansion R₀.signature) (code : RT.Perms ↪ Fin d) (P₀ : DecoProgram)
    (HoutL : (z : Fin N → Fin d) → CExpr R₀.signature → List (Fin d) → ℕ → H → (A z).Sel → (A z).Sel) :
    CoreWalk RT R₀.signature H d (T.moveSel readers hreaders) (Fin N → Fin d) where
  code := code
  act := act
  inProgram := EvenProg.inPC T X (eraseDecorated P₀)
  outP := EvenProg.outPC T X (eraseDecorated P₀)
  ws := eraseDecorated P₀
  AL := A
  HoutL := HoutL

/-- **The island inputs of a visited island core at the route** at a selection algebra `A` with terms `tm`
(`routeCore_inputs`). -/
theorem routeCore_inputs_alg (X : CompressedExpansion R₀.signature) (code : RT.Perms ↪ Fin d) (c : CExpr R₀.signature)
    (P₀ : DecoProgram)
    (HoutL : (z : Fin N → Fin d) → CExpr R₀.signature → List (Fin d) → ℕ → H → (A z).Sel → (A z).Sel)
    {closeL localL stripL : ℕ → Bool}
    (sitesP : Program (EL × (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))) × List (Tok RT × (H × H))))
      (List (Option (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))))
      (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H))
        (aToksBits RT H)))
      (listBitEncoding (optionBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H)))))
    {D : (Fin N → Fin d) → Prop} (eIZ : (Fin N → Fin d) → EL)
    (vbZ : (Fin N → Fin d) → ℕ) (stZ : (Fin N → Fin d) → LiftSt H RT.Perms) (σZ : (z : Fin N → Fin d) → (A z).Sel)
    (v₀ vR : RowVisit R₀.signature H (Fin N → Fin d) (fun z => (A z).Sel) d) (hv₀ : v₀.node = c)
    {cl U : CExpr R₀.signature} {q vJ β : ℕ}
    (hn : vR.node = .comp cl U) (hJ : EvenProg.SubAt c 0 0 (.comp cl U) q vJ)
    (hvis : ∀ z, D z → EvenProg.VisitAt (EvenProg.inPC T X (eraseDecorated P₀)) A v₀ z (fun _ => True)
      (List.ofFn z) vR q (vbZ z) (stZ z) (σZ z))
    (hsites : ∀ z, D z → sitesP.run (eIZ z, ((10, EvenProg.rootAt q (.comp cl U), vbZ z, vR.off, stZ z, encTyped T un
        (eIZ z).2.1.2 (tm z (σZ z))), encTyped T un (eIZ z).2.1.2 (tm z (outOL code act (EvenProg.inPC T X
          (eraseDecorated
            P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
            (eraseDecorated P₀) (A z) (HoutL z) vR.node (vR.y z) vR.off vR.ρ (vR.σ z))))) = List.replicate q none ++
        (EvenProg.probeSitesOfG (EvenProg.liftTenSt code act (EvenProg.inPC T X (eraseDecorated P₀))
          (EvenProg.outPC T X (eraseDecorated P₀)) (List.ofFn z)) (EvenProg.liftCompR 0) (A z).take (A z).drop
          (eraseDecorated P₀) (isLocalC closeL localL) (isStripC stripL) (.comp cl U) q (vbZ z) vR.off
          (((stZ z).1, 1, 1) : LiftSt H RT.Perms) (outOL code act (EvenProg.inPC T X (eraseDecorated P₀))
              (EvenProg.outPC T X (eraseDecorated P₀))
            (eraseDecorated P₀) (A z) (HoutL z) vR.node (vR.y z) vR.off vR.ρ (vR.σ z))).map
          (Option.map (EvenProg.frEnc fun σ : (A z).Sel => encTyped T un (eIZ z).2.1.2 (tm z σ)))) :
    EvenProg.rootAt q (.comp cl U) < c.tokens.length ∧
      EvenProg.SubAt c 0 0 U (q + cl.tokens.length) (vJ + nVars cl) ∧
      (∀ z, D z → sitesP.run (eIZ z, ((10, EvenProg.rootAt q (.comp cl U), vbZ z, vR.off, stZ z, encTyped T un (eIZ
          z).2.1.2 (tm z (σZ z))), encTyped T un (eIZ z).2.1.2 (tm z (outOL code act (EvenProg.inPC T X (eraseDecorated
              P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
            (eraseDecorated P₀) (A z) (HoutL z) vR.node (vR.y z) vR.off vR.ρ (vR.σ z))))) = List.replicate q none ++
        (EvenProg.probeSitesOfG (EvenProg.liftTenSt code act (EvenProg.inPC T X (eraseDecorated P₀))
          (EvenProg.outPC T X (eraseDecorated P₀)) (List.ofFn z)) (EvenProg.liftCompR 0) (A z).take (A z).drop
          (eraseDecorated P₀) (isLocalC closeL localL) (isStripC stripL) (.comp cl U) q vJ vR.off
          ((vR.ρ, 1, 1) : LiftSt H RT.Perms) (outOL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X
              (eraseDecorated P₀))
            (eraseDecorated P₀) (A z) (HoutL z) vR.node (vR.y z) vR.off vR.ρ (vR.σ z))).map
          (Option.map (EvenProg.frEnc fun σ : (A z).Sel => encTyped T un (eIZ z).2.1.2 (tm z σ)))) ∧
      ∀ z, D z → EvenProg.CoreFrameRel (routeCoreWalkA R₀ d T readers hreaders act A X code P₀ HoutL) Prod.fst
        EvenProg.visTok z (List.ofFn z)
        (CoreVisit.armCR _ (EvenProg.rowCoreVisit _ vR) cl U, q + cl.tokens.length, β)
        (EvenProg.pArmCRG (EvenProg.liftCompR 0 : LiftSt H RT.Perms → _)
          (0, EvenProg.rootAt q (.comp cl U), vJ, vR.off, ((vR.ρ, 1, 1) : LiftSt H RT.Perms), (outOL code act
              (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
            (eraseDecorated P₀) (A z) (HoutL z) vR.node (vR.y z) vR.off vR.ρ (vR.σ z))) cl U) U := by
  have hvb : ∀ z, D z → vbZ z = vJ := fun z hz => by
    have h := (hvis z hz).1
    rw [hv₀, hn] at h
    exact EvenProg.subAt_vars_eq h hJ
  refine ⟨?_, EvenProg.SubAt.compR hJ, fun z hz => ?_, fun z hz => ?_⟩
  · have hb := EvenProg.SubAt.bounds hJ
    have hp := EvenProg.tokens_length_pos (CExpr.comp cl U : CExpr R₀.signature)
    simp only [EvenProg.rootAt]
    omega
  · rw [hsites z hz, hvb z hz, (hvis z hz).2.1]
  · exact EvenProg.rowCoreVisit_frameRel (Wk := routeCoreWalkA R₀ d T readers hreaders act A X code P₀ HoutL) z
      (List.ofFn z) vR hn
      (by rw [← hvb z hz]; exact (hvis z hz).2.2.2.2) rfl

/-- **The labels of the directions of the reached word subdivisions of an island core at the route** at a selection
algebra `A` with terms `tm` whose cuts are those of the annotated tokens (`routeLabDir_route`). -/
theorem routeLabDir_route_alg (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d) (c : CExpr R₀.signature)
    (P₀ : DecoProgram)
    (HoutL : (z : Fin N → Fin d) → CExpr R₀.signature → List (Fin d) → ℕ → H → (A z).Sel → (A z).Sel)
    {closeL localL stripL localK stripK leafL : ℕ → Bool}
    (LHZ : (Fin N → Fin d) → CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → Pt.LEntry)
    (SHZ : (z : Fin N → Fin d) → CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature →
      CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (A z).Sel → Fin M.blocks →
        (Fin M.blocks → Pt.Entry) → Pt.Entry)
    (PHZ : (z : Fin N → Fin d) → CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (A z).Sel →
      Fin M.blocks → Pt.Entry)
    (locHPL : Program ILF Pt.LEntry IXF (plBits Pt LB))
    (leafHPL : Program ILF (Fin M.blocks → Pt.Entry) IXF (pcolBits Pt LB))
    (stripVPL : Program ILF (Fin M.blocks → StripVal Pt) IXF (svColBits Pt LB)) (K1 : ℕ)
    (sitesP : Program (EL × (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))) × List (Tok RT × (H × H))))
      (List (Option (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))))
      (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H))
        (aToksBits RT H)))
      (listBitEncoding (optionBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H)))))
    {Context : Type} {bits : BitEncoding Context}
    (islLP : Program ((Context × List (Fin d)) × ℕ)
      (EL × (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))) × List (Tok RT × (H × H))))
      (prodBitEncoding (prodBitEncoding bits (listBitEncoding (finBitEncoding d))) NB)
      (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H))
        (aToksBits RT H))))
    (x : Context) {D : (Fin N → Fin d) → Prop} (eIZ : (Fin N → Fin d) → EL) (bZ : (Fin N → Fin d) → EvenProg.TDBase Tb
        Gl)
    (vbZ : (Fin N → Fin d) → ℕ) (stZ : (Fin N → Fin d) → LiftSt H RT.Perms) (σZ : (z : Fin N → Fin d) → (A z).Sel)
    (v₀ vR : RowVisit R₀.signature H (Fin N → Fin d) (fun z => (A z).Sel) d) (hv₀ : v₀.node = c)
    {cl U : CExpr R₀.signature} {q vJ β nC : ℕ} {carries : Fin R₀.signature.coupons → Bool}
    (hn : vR.node = .comp cl U) (hJ : EvenProg.SubAt c 0 0 (.comp cl U) q vJ)
    (hvis : ∀ z, D z → EvenProg.VisitAt (EvenProg.inPC T X (eraseDecorated P₀)) A v₀ z (fun _ => True)
      (List.ofFn z) vR q (vbZ z) (stZ z) (σZ z))
    (hisl : ∀ z, D z → islLP.run ((x, List.ofFn z), EvenProg.rootAt q (.comp cl U)) =
      (eIZ z, ((10, EvenProg.rootAt q (.comp cl U), vbZ z, vR.off, stZ z, encTyped T un (eIZ z).2.1.2 (tm z (σZ z))),
          encTyped T un (eIZ z).2.1.2 (tm z (outOL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X
              (eraseDecorated P₀))
            (eraseDecorated P₀) (A z) (HoutL z) vR.node (vR.y z) vR.off vR.ρ (vR.σ z))))))
    (he : ∀ z, D z → (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), List.ofFn z),
      bZ z) = eIZ z)
    (hsites : ∀ z, D z → sitesP.run (eIZ z, ((10, EvenProg.rootAt q (.comp cl U), vbZ z, vR.off, stZ z, encTyped T un
        (eIZ z).2.1.2 (tm z (σZ z))), encTyped T un (eIZ z).2.1.2 (tm z (outOL code act (EvenProg.inPC T X
          (eraseDecorated
            P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
            (eraseDecorated P₀) (A z) (HoutL z) vR.node (vR.y z) vR.off vR.ρ (vR.σ z))))) = List.replicate q none ++
        (EvenProg.probeSitesOfG (EvenProg.liftTenSt code act (EvenProg.inPC T X (eraseDecorated P₀))
          (EvenProg.outPC T X (eraseDecorated P₀)) (List.ofFn z)) (EvenProg.liftCompR 0) (A z).take (A z).drop
          (eraseDecorated P₀) (isLocalC closeL localL) (isStripC stripL) (.comp cl U) q (vbZ z) vR.off
          (((stZ z).1, 1, 1) : LiftSt H RT.Perms) (outOL code act (EvenProg.inPC T X (eraseDecorated P₀))
              (EvenProg.outPC T X (eraseDecorated P₀))
            (eraseDecorated P₀) (A z) (HoutL z) vR.node (vR.y z) vR.off vR.ρ (vR.σ z))).map
          (Option.map (EvenProg.frEnc fun σ : (A z).Sel => encTyped T un (eIZ z).2.1.2 (tm z σ))))
    (hpf : ProbeForm (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) (.comp cl U))
    (hwalk : (isLeafC leafL (.comp cl U) || occReadNode carries cl U) = false)
    (htkZ : ∀ z, D z → ∀ σ k, (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)).run
      (eIZ z, (encTyped T un (eIZ z).2.1.2 (tm z σ), k)) = encTyped T un (eIZ z).2.1.2 (tm z ((A z).take k σ)))
    (hdrZ : ∀ z, D z → ∀ σ k, (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)).run
      (eIZ z, (encTyped T un (eIZ z).2.1.2 (tm z σ), k)) = encTyped T un (eIZ z).2.1.2 (tm z ((A z).drop k σ)))
    {Kc : ℕ} (hcutZ : ∀ z k (a : (A z).Sel), ntok (tm z ((A z).take k a)) + ntok (tm z ((A z).drop k a)) ≤
      ntok (tm z a) + Kc)
    (hsmtZ : ∀ z {LW JB : ℕ} k (a : (A z).Sel), SmallToks LW JB (tm z a) → SmallToks LW JB (tm z ((A z).take k a)))
    (hsmdZ : ∀ z {LW JB : ℕ} k (a : (A z).Sel), SmallToks LW JB (tm z a) → SmallToks LW JB (tm z ((A z).drop k a)))
    (hact : ∀ g, act 1 g = g)
    (hlen : ∀ z, D z → ∀ w,
      (portWordAt (eraseDecorated P₀) w).length = (bZ z).1.1.1.2.1.getD (typedAddr w.1 (1 : H)) 0)
    (hc : ∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X (eraseDecorated P₀) c = some (E, ps))
    (hlocL : ∀ l, locLP.run l = (closeL l || localL l)) (hstripL : ∀ l, stripLP.run l = stripL l)
    (hdisjF : ∀ l, leafL l = true → (closeL l || localL l) = false ∧ stripL l = false)
    (hloc : ∀ z, D z → ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isLocalC closeL localL f = true →
      ∀ off (st : LiftSt H RT.Perms) (σ : (A z).Sel), True →
        locHPL.run (eIZ z, (0, EvenProg.rootAt q f, v, off, st, encTyped T un (eIZ z).2.1.2 (tm z σ))) =
          LHZ z f (EvenProg.yseg (List.ofFn z) v f) off st.1 st.2.1 st.2.2)
    (hsv : ∀ z, D z → ∀ f w₁ C w₂ q v,
      EvenProg.SubAt c 0 0 (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v →
      isLocalC closeL localL f = false →
      isStripC stripL (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = true →
      ∀ off (st : LiftSt H RT.Perms) (σ : (A z).Sel), True → ∀ (x : Fin M.blocks → Pt.Entry) (col : Fin M.blocks),
        applyVal Pt ((stripVPL.run (eIZ z, (0, EvenProg.rootAt q f, v, off, st, encTyped T un (eIZ z).2.1.2 (tm z σ))))
            col) x =
          SHZ z f (.identity w₁) C (.identity w₂)
            (EvenProg.yseg (List.ofFn z) v (.comp f (.tensor (.identity w₁) (.tensor C (.identity
                w₂))))) off st.1 st.2.1
            st.2.2 σ col x)
    (hleafv : ∀ z, D z → ∀ s q v, EvenProg.SubAt c 0 0 s q v → isLeafC leafL s = true → (∀ f g, s ≠ .tensor f g) →
      (∀ f g, s = .comp f g → isLocalC closeL localL f = false ∧ isStripC stripL (.comp f g) = false) →
      ∀ off (st : LiftSt H RT.Perms) (σ : (A z).Sel), True →
        leafHPL.run (eIZ z, (0, EvenProg.rootAt q s, v, off, st, encTyped T un (eIZ z).2.1.2 (tm z σ))) =
          fun col => PHZ z s (EvenProg.yseg (List.ofFn z) v s) off st.1 st.2.1 st.2.2 σ col)
    (hKn : ∀ z, D z → Kc + 1 ≤ 20 * ((wenvLBits Tb LB Gl R₀ H d).size (eIZ z) + K1) + 6)
    (ok : H → Fin M.blocks → Prop) {r : ℕ} (hdir : coreDirN Pt + 1 ≤ r) :
    ∀ w tv st f g, CoreReachedAt (routeCoreWalkA R₀ d T readers hreaders act A X code P₀ HoutL) (routeCoreEval R₀ d T
      readers hreaders Pt _ closeL
          localL stripL LHZ SHZ PHZ) leafL nC carries
        (CoreVisit.armCR _ (EvenProg.rowCoreVisit _ vR) cl U, q + cl.tokens.length, β) (w, tv, st) →
      w.row.node = .comp f g → coreKind localK stripK leafL (.comp f g) = .strip → ∀ col z,
        CoreVisit.entryNZ _ (routeCoreEval R₀ d T readers hreaders Pt _ closeL
          localL stripL LHZ SHZ PHZ) ok D w col z →
          (coreDirQ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) (aToksBits RT H) bits d
              (EvenProg.routeIslInProgram Tb LB Gl R₀ H d (aToksBits RT H) bits islLP) (EvenProg.upToRootProgram Tb LB Gl R₀ H d)
              Pt LB ((routeDirLP Tb LB Gl R₀ d T readers hreaders un hun act Pt code₀ locLP stripLP K0 locHPL leafHPL
                stripVPL K1 sitesP).comp (EvenProg.dropTcProgram Tb LB Gl R₀ H d (aToksBits RT H))) r
                (Fin.castLE hdir)).run
              ((x, (EvenProg.rootAt q (.comp cl U), EvenProg.rootAt tv (.comp f g), col)), List.ofFn z) =
            Fin.castLE hdir (dirLabel _ (routeCoreEval R₀ d T readers hreaders Pt _ closeL localL stripL LHZ SHZ PHZ) w
              col z) := by
  have hvb : ∀ z, D z → vbZ z = vJ := fun z hz => by
    have h := (hvis z hz).1
    rw [hv₀, hn] at h
    exact EvenProg.subAt_vars_eq h hJ
  have hρ : ∀ z, D z → (stZ z).1 = vR.ρ := fun z hz => (hvis z hz).2.1
  have hsites' : ∀ z, D z → sitesP.run (eIZ z, ((10, EvenProg.rootAt q (.comp cl U), vbZ z, vR.off, stZ z, encTyped T un
      (eIZ z).2.1.2 (tm z (σZ z))), encTyped T un (eIZ z).2.1.2 (tm z (outOL code act (EvenProg.inPC T X (eraseDecorated
          P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
            (eraseDecorated P₀) (A z) (HoutL z) vR.node (vR.y z) vR.off vR.ρ (vR.σ z))))) = List.replicate q none ++
      (EvenProg.probeSitesOfG (EvenProg.liftTenSt code act (EvenProg.inPC T X (eraseDecorated P₀))
          (EvenProg.outPC T X (eraseDecorated P₀)) (List.ofFn z)) (EvenProg.liftCompR 0) (A z).take (A z).drop
          (eraseDecorated P₀) (isLocalC closeL localL) (isStripC stripL) (.comp cl U) q vJ vR.off
          ((vR.ρ, 1, 1) : LiftSt H RT.Perms) (outOL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X
              (eraseDecorated P₀))
            (eraseDecorated P₀) (A z) (HoutL z) vR.node (vR.y z) vR.off vR.ρ (vR.σ z))).map
          (Option.map (EvenProg.frEnc fun σ : (A z).Sel => encTyped T un (eIZ z).2.1.2 (tm z σ))) := fun z hz => by
    rw [hsites z hz, hvb z hz, hρ z hz]
  have h₀ : ∀ z, D z → EvenProg.CoreFrameRel (routeCoreWalkA R₀ d T readers hreaders act A X code P₀ HoutL) Prod.fst
    EvenProg.visTok z (List.ofFn z)
      (CoreVisit.armCR _ (EvenProg.rowCoreVisit _ vR) cl U, q + cl.tokens.length, β)
      (EvenProg.pArmCRG (EvenProg.liftCompR 0 : LiftSt H RT.Perms → _)
        (0, EvenProg.rootAt q (.comp cl U), vJ, vR.off, ((vR.ρ, 1, 1) : LiftSt H RT.Perms), (outOL code act
            (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
            (eraseDecorated P₀) (A z) (HoutL z) vR.node (vR.y z) vR.off vR.ρ (vR.σ z))) cl U) U :=
    fun z hz => EvenProg.rowCoreVisit_frameRel (Wk := routeCoreWalkA R₀ d T readers hreaders act A X code P₀ HoutL)
      z (List.ofFn z) vR hn
      (by rw [← hvb z hz]; exact (hvis z hz).2.2.2.2) rfl
  have hpc : EvenProg.rootAt q (.comp cl U) < c.tokens.length := by
    have hb := EvenProg.SubAt.bounds hJ
    have hp := EvenProg.tokens_length_pos (CExpr.comp cl U : CExpr R₀.signature)
    simp only [EvenProg.rootAt]
    omega
  have hdirAt : ∀ z, D z → ∀ u fr, (u, fr) ∈ walkVisitList carries (isLeafC leafL) EvenProg.pArmCLG
      (EvenProg.pArmCRG (EvenProg.liftCompR 0 : LiftSt H RT.Perms → _))
      (EvenProg.pArmTLG (EvenProg.liftTenSt code act (EvenProg.inPC T X (eraseDecorated P₀))
        (EvenProg.outPC T X (eraseDecorated P₀)) (List.ofFn z)) (A z).take (eraseDecorated P₀))
      (EvenProg.pArmTRG (A z).drop (eraseDecorated P₀))
      (.comp cl U) (0, EvenProg.rootAt q (.comp cl U), vJ, vR.off, ((vR.ρ, 1, 1) : LiftSt H RT.Perms), (outOL code act
          (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
            (eraseDecorated P₀) (A z) (HoutL z) vR.node (vR.y z) vR.off vR.ρ (vR.σ z))) →
      coreKind localK stripK leafL u = .strip →
      (routeDirLP Tb LB Gl R₀ d T readers hreaders un hun act Pt code₀ locLP stripLP K0 locHPL leafHPL stripVPL K1
          sitesP).run ((eIZ z, ((10, EvenProg.rootAt q (.comp cl U), vbZ z, vR.off, stZ z, encTyped T un (eIZ z).2.1.2
              (tm z (σZ z))), encTyped T un (eIZ z).2.1.2 (tm z (outOL code act (EvenProg.inPC T X (eraseDecorated
                  P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
            (eraseDecorated P₀) (A z) (HoutL z) vR.node (vR.y z) vR.off vR.ρ (vR.σ z))))), fr.2.1) =
        (fun col => evalPL code act (EvenProg.inPC T X (eraseDecorated P₀))
          (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (A z) Pt (isLocalC closeL localL)
          (isStripC stripL) (LHZ z) (SHZ z) (PHZ z) u (EvenProg.yseg (List.ofFn z) fr.2.2.1 u) fr.2.2.2.1
          fr.2.2.2.2.1.1 fr.2.2.2.2.1.2.1 fr.2.2.2.2.1.2.2 fr.2.2.2.2.2 col,
          topCL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀)) u
            (EvenProg.yseg (List.ofFn z) fr.2.2.1 u) fr.2.2.2.2.1.1, fr.2.2.2.2.1.2.1) :=
    fun z hz u fr hm hk =>
      routeDirLP_frame_alg Tb LB Gl R₀ d T readers hreaders un hun act Pt code₀ locLP stripLP K0 (A z) (tm z) X
        letterP letter_run code c P₀ (List.ofFn z) (bZ z) (eIZ z) (he z hz) (htkZ z hz) (hdrZ z hz) (hcutZ z) (hsmtZ z)
        (hsmdZ z) hact (hlen z hz) hc locHPL leafHPL stripVPL hlocL hstripL hdisjF
        (hloc z hz) (hsv z hz) (hleafv z hz) (hKn z hz) sitesP _ (hsites' z hz) hJ hpf u fr hm
        (comp_of_kind_strip R₀ hk)
  exact EvenProg.routeLabDir
    (Wk := routeCoreWalkA R₀ d T readers hreaders act A X code P₀ HoutL)
    (Ev := routeCoreEval R₀ d T readers hreaders Pt _ closeL localL stripL LHZ SHZ PHZ)
    (v := EvenProg.rowCoreVisit _ vR) (islLP := islLP) (x := x) (pc := EvenProg.rootAt q (.comp cl U))
    (tq := q + cl.tokens.length) (β := β) (localL := localK) (stripL := stripK) eIZ (fun z => (10, EvenProg.rootAt q
        (.comp cl U), vbZ z, vR.off, stZ z, encTyped T un (eIZ z).2.1.2 (tm z (σZ z)))) (fun z => encTyped T un (eIZ
          z).2.1.2 (tm z (outOL code act (EvenProg.inPC T X (eraseDecorated
                P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
            (eraseDecorated P₀) (A z) (HoutL z) vR.node (vR.y z) vR.off vR.ρ (vR.σ z)))) bZ
    (fun _ => vR.off) (fun _ => vR.ρ) (fun z => (outOL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC
        T X (eraseDecorated P₀))
            (eraseDecorated P₀) (A z) (HoutL z) vR.node (vR.y z) vR.off vR.ρ (vR.σ
                z))) (fun z (σ : (A z).Sel) => encTyped T un (eIZ z).2.1.2 (tm z σ)) hpc hisl he hsites'
    (fun f h => EvenProg.isLocalC_arms f h) (fun f g h => EvenProg.isStripC_arms f g h) hJ hpf hwalk h₀
    (routeDirLP Tb LB Gl R₀ d T readers hreaders un hun act Pt code₀ locLP stripLP K0 locHPL leafHPL stripVPL K1
      sitesP) hdirAt ok hdir

end ClosedA


section ClosedT

variable {L : ExactFieldPresentation} {RT : RecordDatum L} [RT.PrincipalReaders] {laws : RT.Laws}
    {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (PT : DecoProgram) {N : ℕ} (DZ : (Fin N → Fin d) → DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hconsZ : ∀ z (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT (DZ z) (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT (DZ z) (.ref a m b))).map un) (refLift T un PT (DZ z) a b))
  (Pt : ProbeTables M hsize Λ val) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
  (locLP stripLP : Program ℕ Bool NB BB) (K0 : ℕ)

local notation "ALZ" => fun z => liftSelTyped T readers hreaders un hun act PT (DZ z) hunlo hS (hconsZ z)
local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "ILF" => EL × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))
local notation "IXF" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))

end ClosedT

/-! ## The walk of the cores at the route at the relifting algebra -/

section ClosedR

variable {L : ExactFieldPresentation} {RT : RecordDatum L} [RT.PrincipalReaders] (R₀ : RecordDatum L) {H : Type}
    [Group H] [Fintype H]
  (d : ℕ) (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (X : CompressedExpansion R₀.signature) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  {A : H → Matrix RT.Reg RT.Reg L.K} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T A act readers hreaders τ) (P₀ : DecoProgram) {Z : Type} (D₀Z : Z → DecoReading R₀)
  (hcount : ∀ a, R₀.readerCount (un a) = RT.readerCount a) (vZ : Z → ℕ → RT.Perms) (κ : ℕ → H)
  (hunlo : ∀ l a, un (T.lo l a) = a) (hlo : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹) (hS : T.ActsOnSorts readers hreaders act)

set_option quotPrecheck false in
/-- The relifting algebras at the readings of the tuples. -/
local notation "ARZ" => fun z => liftSelReliftTD X.letterOf tl loT hτ P₀ (D₀Z z) un hcount (vZ z) κ hun hunlo hlo hdual
  hmate hS

/-- **The walk of the cores at the route at the relifting algebra** (Section 14): the codes, the action, the
lifts of the input and output words of the subterms and the word program of the expression, the typed terms over the
typed program at the typed readings of the tuples retyped at every move (`liftSelReliftTD`), and the output handle of
the walk at the lifts. -/
def routeCoreWalkR (code : RT.Perms ↪ Fin d)
    (HoutL : (z : Z) → CExpr R₀.signature → List (Fin d) → ℕ → H → (ARZ z).Sel → (ARZ z).Sel) :
    CoreWalk RT R₀.signature H d (T.moveSel readers hreaders) Z where
  code := code
  act := act
  inProgram := EvenProg.inPC T X (eraseDecorated P₀)
  outP := EvenProg.outPC T X (eraseDecorated P₀)
  ws := eraseDecorated P₀
  AL := ARZ
  HoutL := HoutL

end ClosedR

/-! ## The labels of the directions of a core at the route at the relifting algebra -/

section ClosedRT

variable {L : ExactFieldPresentation} {RT : RecordDatum L} [RT.PrincipalReaders] {laws : RT.Laws}
    {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (X : CompressedExpansion R₀.signature) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  {A : H → Matrix RT.Reg RT.Reg L.K} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T A act readers hreaders τ) (P₀ : DecoProgram) {N : ℕ} (D₀Z : (Fin N → Fin d) → DecoReading R₀)
  (hcount : ∀ a, R₀.readerCount (un a) = RT.readerCount a) (vZ : (Fin N → Fin d) → ℕ → RT.Perms) (κ : ℕ → H)
  (hunlo : ∀ l a, un (T.lo l a) = a) (hlo : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹) (hS : T.ActsOnSorts readers hreaders act)
  (Pt : ProbeTables M hsize Λ val) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
  (locLP stripLP : Program ℕ Bool NB BB) (K0 : ℕ)

local notation "PT" => typedDecoProgram T X.letterOf tl P₀
set_option quotPrecheck false in
local notation "DZ" => fun z => tdReading (D₀Z z) loT un hcount (vZ z) P₀ act κ
set_option quotPrecheck false in
local notation "HC" z => refCons_typed T un X.letterOf tl P₀ (DZ z) hmate hdual hlo hunlo
set_option quotPrecheck false in
local notation "ARZ" => fun z => liftSelReliftTD X.letterOf tl loT hτ P₀ (D₀Z z) un hcount (vZ z) κ hun hunlo hlo hdual
  hmate hS
local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "ILF" => EL × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))
local notation "IXF" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))

end ClosedRT


end SymPlGH.Record.Direct
