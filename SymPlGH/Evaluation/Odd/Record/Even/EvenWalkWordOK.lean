module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLeafOK
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkSegsOK
public import SymPlGH.Evaluation.Odd.Record.Even.EvenRestTrEq

/-!
# The blocks of the walk read the evaluator: the word nodes

Lemma 14.37. On an environment
holding, besides its base, the tables of the data of the nodes, of the identities and of the other line keys of the
program, the windows of its short port words and the oracle values of the turn slots and of the inputs
(`EnvTabs`), the blocks of the word nodes return the memoised handle, its output at the moved input and one word node:
an identity (`idBlock_ok`), a read cup and a read cap by the loops over the keys of the segments of their oracle
values (`cupBlock_ok`, `capBlock_ok`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion CToken DecoNode DecoProgram eraseDecorated readsOn readsSlots
  Word Letter OExpr Forced dualLetter portWordAt trW)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section WordNodes

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (X : CompressedExpansion R.signature) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [X.letterOf x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), X.letterOf x])
  (P : DecoProgram) (D : DecoReading R)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] [])
  (hF : ∀ a, Forced R laws (letterCap a)) (T : EvenTables M hsize Λ val)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (letterH : Letter → R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry) (trLabel : ℕ)
  (rr : Fin R.letters) (kc : Letter → Fin R.signature.coupons)
  (tinS : ∀ x M, R.signature.input ((fun z _ => kc z : Letter → ℕ → Fin R.signature.coupons) x M) = [X.letterOf x, rr])
  (toutS : ∀ x M, R.signature.output
      ((fun z _ => kc z : Letter → ℕ → Fin R.signature.coupons) x M) = [rr, X.letterOf x])
  (isStrip : ℕ → Bool) (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt T)
  (gateE : Letter → ℕ → R.Perms → Pt.LEntry)
  (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → Pt.Entry)
  (Or Ir : ℕ → DecoSel R R.Perms) (LB : LedgerOps Λ) (Gl : List ℕ) (K : ℕ)
  (env : WEnv T Gl d)

/-- **The tables of the environment**: the tables of the data of the nodes, of the identities and of the other line
keys of the program, the windows of the port words of length at most `K`, and the oracle values. -/
structure EnvTabs : Prop where
  nodes : ∀ i, i < P.length → ntAt env.2.1.1.2.2.1 i = sumTab Gl (wordSum tr D (P.word i))
  idlen : env.2.1.1.2.2.2.length = P.length
  ids : ∀ i, i < P.length → ∀ g b h, lookCol T env.2.1.1.2.2.2 i g b h = fun col => idRefD P D T leaf i g b h col
  rests : env.2.1.2 = restTabsUpTo X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc
    tinS toutS Gl env.2.1.1.2.2.2 P.length
  wins : env.2.2.1 = SymPlGH.Record.Direct.CompileProg.windowsOf K (eraseDecorated P)
  turns : ∀ off, otAt env.2.2.2.1 off = (Or off).tokens
  inputs : ∀ off, otAt env.2.2.2.2 off = (Ir off).tokens

variable (y : List (Fin d)) (c : CExpr R.signature) (lens : List ℕ) (vals : List R.Perms) (Ks : ℕ)
  (isIslandC : CExpr R.signature → Bool)
  (islandH : CExpr R.signature → List (Fin d) → ℕ → (decoAlg P D).Sel → (decoAlg P D).Sel → Fin M.blocks → T.Entry)

/-- The result of the walk at a subterm for the memoised handles. -/
abbrev resM (s : CExpr R.signature) (v off : ℕ) (h : R.Perms) (σ : DecoSel R R.Perms) :
    (Fin M.blocks → T.Entry) × List (Tok R) × ℕ :=
  resF code hr (eraseDecorated P) (decoAlg P D) couponOut
    (memoHout laws hr couponOut X cl tr P D trLabel rr isStrip Or) T leaf
    (memoHO laws hr couponOut X cl tr P D letterCup letterCap hF T carries leaf letterH trLabel rr kc tinS
      toutS isStrip Pt Rd gateE idE Or Ir) X carries isIslandC islandH DecoSel.tokens y s v off h σ

variable {code hr couponOut X cl tr tp tin tout P D letterCup letterCap hF T carries leaf letterH trLabel rr kc tinS
  toutS isStrip Pt Rd gateE idE Or Ir LB Gl K env y c lens vals Ks}

variable (cupFbP : Program (Word × R.Perms × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits T LB))
  (capFbP : Program (Word × R.Perms × SelWord R × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits T LB))
  (leafP : Program (R.Perms × SelWord R) (Fin M.blocks → T.Entry) (prodBitEncoding permsBits swBits)
    (colBits T LB)) (LK : ℕ)

/-- **The block at an identity reads the memoised handle.** -/
theorem idBlock_ok
    (hE : EnvTabs couponOut X cl tr tp tin tout P D letterCup letterCap hF T carries leaf letterH rr kc tinS toutS Or Ir
      Gl K env)
    {leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry} (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1))
    (hleafCol : ∀ h s, leafCol h s = fun col => leaf (Expr.id (SelWord.letters s)) (1 : R.Perms) h s col)
    (w : ℕ × Bool) (kind p v off : ℕ) (h : R.Perms) (σ : DecoSel R R.Perms) (hσ : NoDupRef σ) :
    (idBlockProgram T LB Gl d leafP LK).run (env, (kind, p, v, off, h, σ.tokens)) =
      resM code hr couponOut X cl tr P D letterCup letterCap hF T carries leaf letterH trLabel rr kc tinS
        toutS isStrip Pt Rd gateE idE Or Ir y isIslandC islandH (CExpr.identity w) v off h σ := by
  rw [idBlockProgram_run T LB Gl d leafP LK hleafP hleafW]
  unfold resM resF
  dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext col
    simp only [evalOI]
    rw [memoHO_id, idFold_tokens T P D leaf leafCol hleafCol env.2.1.1.2.2.2 hE.idlen h σ hσ, hE.idlen]
    dsimp only
    have e := idSelF_congr P D T leaf (n := P.length) (f := idLook T env.2.1.1.2.2.2)
      (f' := evalKey laws X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc tinS
        toutS) (fun x g b h' c' hx => by
          simp only [idLook]
          rw [hE.ids x hx g b h']
          rfl)
    have e2 := congrFun (congrFun (congrFun e h) σ) col
    simp only [idSelF] at e2
    rw [e2, idSelL_evalKey]
  · simp only [outO]
    exact (tokens_move h σ).symm
  · rfl

/-- **The block at a read cup reads the memoised handle.** -/
theorem cupBlock_ok (hB : EnvBase T Gl code y c P D lens vals Ks env)
    (hE : EnvTabs couponOut X cl tr tp tin tout P D letterCup letterCap hF T carries leaf letterH rr kc tinS toutS Or Ir
      Gl K env)
    (hG : ∀ x N, N ∈ Gl.toFinset → tr x N ∈ Gl.toFinset)
    (hlast : ∀ x, x < P.length → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ Gl.toFinset)
    (hfb : ∀ j b g h col, Late P j → cupFbP.run (pw (eraseDecorated P) j b, h, DecoSel.den P D (cupSel (j, b) g), col) =
      readCupL X.letterOf letterCup (decoAlg P D) T couponOut carries leaf letterH (pw (eraseDecorated P) j b) h
        (cupSel (j, b) g) col)
    {leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry} (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1))
    (hleafCol : ∀ h s, leafCol h s = fun col => leaf (Expr.id (SelWord.letters s)) (1 : R.Perms) h s col)
    {w : ℕ × Bool} {q v : ℕ} (kind off : ℕ) (h : R.Perms)
    (σ : DecoSel R R.Perms) :
    (cupBlockProgram T LB Gl d cupFbP leafP LK).run
        (env, (kind, rootAt q (CExpr.cup (S := R.signature) w), v, off, h, σ.tokens)) =
      resM code hr couponOut X cl tr P D letterCup letterCap hF T carries leaf letterH trLabel rr kc tinS
        toutS isStrip Pt Rd gateE idE Or Ir y isIslandC islandH (CExpr.cup w) v off h σ := by
  have hri : SegCtx X P D letterCup letterCap hF T couponOut carries leaf letterH Gl
      (evalKey laws X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc tinS toutS)
      (env.2.1, DecoNode.empty) lens vals := SegCtx.of_restTabsUpTo hB.ctx hB.fits hE.idlen hE.ids hG hlast hE.rests
  rw [cupBlockProgram_run]
  dsimp only
  rw [hE.turns, cupKeysT_tokens, cupsP_run hri leafP LK hleafP hleafW hleafCol cupFbP hfb]
  unfold resM resF
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext col
    simp only [evalOI]
    rw [memoHO_cup, cupsL_evalKey]
  · simp only [outO]
    rfl
  · rfl

/-- **The block at a read cap reads the memoised handle.** -/
theorem capBlock_ok (hB : EnvBase T Gl code y c P D lens vals Ks env)
    (hE : EnvTabs couponOut X cl tr tp tin tout P D letterCup letterCap hF T carries leaf letterH rr kc tinS toutS Or Ir
      Gl K env)
    (hG : ∀ x N, N ∈ Gl.toFinset → tr x N ∈ Gl.toFinset)
    (hlast : ∀ x, x < P.length → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ Gl.toFinset)
    (hfb : ∀ j b g h col, Late P j → capFbP.run (pw (eraseDecorated P) j b, h,
        DecoSel.den P D (capSel (j, b) (h⁻¹ * g)), DecoSel.den P D (capSel (j, b) g), col) =
      capFallback X.letterOf letterCap hF (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) j b) h
        (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col)
    {leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry} (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1))
    (hleafCol : ∀ h s, leafCol h s = fun col => leaf (Expr.id (SelWord.letters s)) (1 : R.Perms) h s col)
    {w : ℕ × Bool} {q v : ℕ} (kind off : ℕ) (h : R.Perms)
    (σ : DecoSel R R.Perms) :
    (capBlockProgram T LB Gl d capFbP leafP LK).run
        (env, (kind, rootAt q (CExpr.cap (S := R.signature) w), v, off, h, σ.tokens)) =
      resM code hr couponOut X cl tr P D letterCup letterCap hF T carries leaf letterH trLabel rr kc tinS
        toutS isStrip Pt Rd gateE idE Or Ir y isIslandC islandH (CExpr.cap w) v off h σ := by
  have hri : SegCtx X P D letterCup letterCap hF T couponOut carries leaf letterH Gl
      (evalKey laws X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc tinS toutS)
      (env.2.1, DecoNode.empty) lens vals := SegCtx.of_restTabsUpTo hB.ctx hB.fits hE.idlen hE.ids hG hlast hE.rests
  rw [capBlockProgram_run]
  dsimp only
  rw [hE.turns, capKeysT_tokens, capsP_run hri leafP LK hleafP hleafW hleafCol capFbP hfb]
  unfold resM resF
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext col
    simp only [evalOI]
    rw [memoHO_cap, capsL_evalKey]
  · simp only [outO]
    rfl
  · rfl

end WordNodes

end SymPlGH.Evaluation.Odd.Record.EvenProg
