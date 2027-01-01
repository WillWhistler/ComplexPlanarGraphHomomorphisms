module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEntrySizes
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkCap

/-!
# The run of the program of an even entry

See Section 12. On a decoded tuple
of the domain the program of an even entry runs the walk fold on the environment read off the instance, from the root
token of the term with the empty word, with four steps per token. When the blocks of the walk read the evaluator and
the traces stay small (the conditions of the walk fold, at that environment), the walk fold ends with the result of
the walk, so the program returns the root entry of the evaluator with islands at the root column
(`evenEntryProgram_run_walk`). The cap of the program is the cap of the walk fold at the bounds of its block
programs, and every size condition of the fold follows from the size of the environment.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits DecoNode decoNodeBits DecoProgram GroupWordNode Letter Word
  eraseDecorated)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-- The constant of the explicit words of the walk beyond the tokens of the term and the oracle values. -/
abbrev entryK0 {d : ℕ} (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
    (X : SymPlGH.Record.Direct.CompressedExpansion R.signature) (KFE : List (ℕ × Word × Word)) (KT K mI : ℕ) : ℕ :=
  coLW couponOut mI + kfLW laws couponOut X (d := d) KFE (KT + 1) K + 1

/-- The constant of the size of the default token of the oracle tables. -/
abbrev entryK1 : ℕ := (tokBits R).size (litTok []) + 1

section Run

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) {d : ℕ} (code : R.Perms ↪ Fin d)
  (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB)
  (leafP : Program (R.Perms × SelWord R) (Fin M.blocks → T.Entry) (prodBitEncoding permsBits swBits)
    (colBits T LB)) (LK : ℕ)
  (cupFbP : Program (Word × R.Perms × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits T LB))
  (capFbP : Program (Word × R.Perms × SelWord R × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits T LB))
  (clP : Program ℕ (Fin R.letters) NB (finBitEncoding R.letters))
  (trFbP : Program (Word × ℕ × R.Perms × SelWord R × Fin M.blocks) T.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks))))) (eBits T LB)) (FbW Ks K : ℕ)
  (slot0 : (a : Fin R.letters) → Fin (R.readerCount a))
  (loProgram : Program Letter (Fin R.letters) letterBits (finBitEncoding R.letters))
  (hr : ∀ a, R.readerCount a ≤ d)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (X : SymPlGH.Record.Direct.CompressedExpansion R.signature) (mI mO : ℕ) (KFE : List (ℕ × Word × Word)) (KT : ℕ)
  (trLabel : ℕ) (isStripP : Program ℕ Bool NB BB)
  (trBlkP stripP : Program (LIn T Gl d) (WRs (R := R) T) (linBits T LB Gl d) (wrsBits (R := R) T LB))
  (islandColP : Program (WEnv T Gl d × (WFr R × List (Tok R))) (Fin M.blocks → T.Entry)
    (prodBitEncoding (wenvBits T LB Gl d) (prodBitEncoding (wfrBits R) (termBits R))) (colBits T LB))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB) (Cw ew : ℕ)

/-- The environment of the walk at an instance and a tuple. -/
abbrev entryEnv (I : EvenEntryInstance R) (y : List (Fin d)) : WEnv T Gl d :=
  (entryEnvProgram T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram).run (I, y)

/-- The segment of a tuple starting at `0` covering all variables is the tuple. -/
theorem yseg_all {α : Type} (y : List α) (c : CExpr R.signature) (hy : y.length ≤ nVars c) : yseg y 0 c = y := by
  unfold yseg
  rw [List.drop_zero, List.take_of_length_le hy]

/-- **The program of an even entry returns the root entry of the walk**: on a decoded tuple of the domain, when the
blocks of the walk at the environment of the instance read the evaluator with the handles `HO`, `HoutO` and the
island cores `islandH` (`lv`), the traces stay small (`so`), the flow conditions hold at the root, the block programs
have the output bounds `CL`, `eL` and `CI`, `eI`, the cap of the program is the cap of the walk fold, and the bounds
of the small tokens are within the size of the environment. -/
theorem evenEntryProgram_run_walk (c₀ : Fin M.blocks) (I : EvenEntryInstance R) (y : List (Fin d))
    (h : I.Decodes code y ∧ I.Zstar code y) (lo : Letter → Fin R.letters) (hlo : ∀ a, loProgram.run a = lo a)
    (hKs : 1 ≤ Ks) (isIslandC : CExpr R.signature → Bool)
    (hisl : ∀ s : CExpr R.signature, islandTokProgram.run s.tokens = isIslandC s)
    {HoutO : CExpr R.signature → ℕ → DecoSel R R.Perms → DecoSel R R.Perms}
    (hout : ∀ c off σ, NoDupRef σ → NoDupRef (HoutO c off σ))
    {HO : CExpr R.signature → ℕ → R.Perms → DecoSel R R.Perms → Fin M.blocks → T.Entry}
    {islandH : CExpr R.signature → List (Fin d) → ℕ → DecoSel R R.Perms → DecoSel R R.Perms → Fin M.blocks →
      T.Entry}
    {C : CExpr R.signature → List (Fin d) → ℕ → R.Perms → DecoSel R R.Perms → Prop}
    {C' : CExpr R.signature → List (Fin d) → ℕ → DecoSel R R.Perms → Prop} {LW JB Kn K0 CL eL CI eI : ℕ}
    (lv : WalkLeaves code hr (eraseDecorated I.prog) (decoAlg I.prog (I.reading code y lo slot0)) couponOut HoutO T
      leaf HO X carries isIslandC islandH DecoSel.tokens NoDupRef y
      (fun p yv off h σ => (wLeafRP (laws := laws) T LB Gl code leafP LK cupFbP capFbP K hr couponOut carries
        leaf X mI mO KFE KT trLabel isStripP trBlkP stripP).run
          (entryEnv T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram I y, (0, p, yv, off, h, σ)))
      (fun p yv off σ => (wLeafOP (laws := laws) T LB Gl code leafP LK cupFbP capFbP K hr couponOut carries
        leaf X mI mO KFE KT trLabel isStripP trBlkP stripP).run
          (entryEnv T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram I y, (5, p, yv, off, 1, σ)))
      (fun p yv off h σ sv => islandColP.run
        (entryEnv T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram I y,
          ((10, p, yv, off, h, σ), sv))) I.expr C C')
    (so : TraceOps code (eraseDecorated I.prog) (decoAlg I.prog (I.reading code y lo slot0)) couponOut HoutO carries
      isIslandC NoDupRef (SmallToks LW JB) y I.expr ntok Kn C C')
    (hL : ∀ x, (wrsBits (R := R) T LB).size ((wLeafRP (laws := laws) T LB Gl code leafP LK cupFbP capFbP K hr
      couponOut carries leaf X mI mO KFE KT trLabel isStripP trBlkP stripP).run x) ≤
        CL * ((prodBitEncoding (wenvBits T LB Gl d) (wfrBits R)).size x + 1) ^ eL)
    (hI : ∀ x, (colBits T LB).size (islandColP.run x) ≤
      CI * ((prodBitEncoding (wenvBits T LB Gl d) (prodBitEncoding (wfrBits R) (termBits R))).size x + 1) ^ eI)
    (hfl : FlowI code (eraseDecorated I.prog) (decoAlg I.prog (I.reading code y lo slot0)) couponOut HoutO carries
      isIslandC C' C I.expr (yseg y 0 I.expr) 0 1 (DecoSel.lit []))
    (K1 : ℕ) (hCw : Cw = walkFoldC R T LB K0 CL eL CI eI * (K1 + 1 + 1) ^ walkFoldE R T LB K0 CL eL CI eI)
    (hew : ew = walkFoldE R T LB K0 CL eL CI eI)
    (hLW : LW ≤ 3 * ((wenvBits T LB Gl d).size
      (entryEnv T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram I y) + K1) + K0)
    (hJB : Nat.size JB ≤ (wenvBits T LB Gl d).size
      (entryEnv T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram I y) + K1)
    (hKn : Kn ≤ 20 * ((wenvBits T LB Gl d).size
      (entryEnv T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram I y) + K1) + 6) :
    (evenEntryProgram T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram hr couponOut carries leaf
      X mI mO KFE KT trLabel isStripP trBlkP stripP islandColP islandTokProgram Cw ew c₀).run (I, y) =
      (T.rootE c₀ (evalOI code hr (eraseDecorated I.prog) (decoAlg I.prog (I.reading code y lo slot0)) couponOut HoutO
        T leaf HO X carries isIslandC islandH I.expr y 0 1 (DecoSel.lit []) c₀)).bind id := by
  have hy : y.length ≤ nVars I.expr := by
    rw [h.1.1]
  have hB := entryEnv_base T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram lo hlo hKs I y
  rw [evenEntryProgram_run_of T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram hr couponOut
    carries leaf X mI mO KFE KT trLabel isStripP trBlkP stripP islandColP islandTokProgram Cw ew c₀ I y h]
  subst hCw hew
  simp only [entryWalkProgram, Program.comp_run, Program.fanout_run]
  rw [entryStartProgram_run]
  have hus : stepsF isIslandC carries I.expr ≤ ((entryFuelProgram (R := R) (d := d)).run (I, y)).length := by
    rw [entryFuelProgram_run]
    exact stepsF_le isIslandC carries I.expr
  simp only [entryEnv] at lv hLW hJB hKn
  generalize (entryFuelProgram (R := R) (d := d)).run (I, y) = us at hus ⊢
  generalize (entryEnvProgram T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram).run (I, y) = env
    at lv hLW hJB hKn hB ⊢
  have hlay := walkLayout_params T LB Gl d (code := code) (ws := eraseDecorated I.prog) (y := y) (c := I.expr)
    carries isIslandC islandTokProgram hisl env hB.toks hB.recs
  have hops := walkOps_env T LB Gl d I.prog (I.reading code y lo slot0) _ _ hB.fits env hB.ctx HoutO hout
  have hEn : (wenvBits T LB Gl d).size env ≤ (prodBitEncoding (prodBitEncoding (wenvBits T LB Gl d)
      (wstBits (R := R) T LB)) (listBitEncoding unitBitEncoding)).size
        ((env, ([(0, rootAt 0 I.expr, 0, 0, 1, (DecoSel.lit [] : DecoSel R R.Perms).tokens)], [])), us) := by
    have e1 := prodBitEncoding_size (prodBitEncoding (wenvBits T LB Gl d) (wstBits (R := R) T LB))
      (listBitEncoding unitBitEncoding)
        ((env, ([(0, rootAt 0 I.expr, 0, 0, 1, (DecoSel.lit [] : DecoSel R R.Perms).tokens)], [])), us)
    have e2 := prodBitEncoding_size (wenvBits T LB Gl d) (wstBits (R := R) T LB)
      (env, ([(0, rootAt 0 I.expr, 0, 0, 1, (DecoSel.lit [] : DecoSel R R.Perms).tokens)], []))
    dsimp only at e1 e2
    omega
  obtain ⟨n, hn⟩ : ∃ n, (prodBitEncoding (prodBitEncoding (wenvBits T LB Gl d) (wstBits (R := R) T LB))
      (listBitEncoding unitBitEncoding)).size
        ((env, ([(0, rootAt 0 I.expr, 0, 0, 1, (DecoSel.lit [] : DecoSel R R.Perms).tokens)], [])), us) = n :=
    ⟨_, rfl⟩
  rw [hn] at hEn
  have hcE : I.expr.tokens.length ≤ (wenvBits T LB Gl d).size env := by
    have := toks_length_le_env T LB Gl env
    rw [hB.toks] at this
    exact this
  have hv : nVars I.expr ≤ I.expr.tokens.length := nVars_le_tokens I.expr
  have hNn : n + K1 + 1 ≤ (K1 + 1) * (n + 1) := by
    have : (K1 + 1) * (n + 1) = K1 * n + K1 + n + 1 := by ring
    omega
  generalize hNdef : (K1 + 1) * (n + 1) = N at hNn
  have hBnd : ntok (DecoSel.lit [] : DecoSel R R.Perms) + Kn * I.expr.tokens.length ≤ wcB N := by
    have h1 : ntok (DecoSel.lit [] : DecoSel R R.Perms) = 1 := rfl
    have h2 : Kn * I.expr.tokens.length ≤ (20 * N + 6) * N := Nat.mul_le_mul (by omega) (by omega)
    unfold wcB
    omega
  have hN : N ≤ (K1 + 1) * ((prodBitEncoding (prodBitEncoding (wenvBits T LB Gl d) (wstBits (R := R) T LB))
      (listBitEncoding unitBitEncoding)).size
        ((env, ([(0, rootAt 0 I.expr, 0, 0, 1, (DecoSel.lit [] : DecoSel R R.Perms).tokens)], [])), us) + 1) := by
    rw [hn, hNdef]
  have hE' : (wenvBits T LB Gl d).size env ≤ N := by omega
  have hc' : I.expr.tokens.length ≤ N := by omega
  have hv' : nVars I.expr ≤ N := by omega
  have hLW' : LW ≤ 3 * N + K0 := by omega
  have hJB' : Nat.size JB ≤ N := by omega
  rw [walkFoldProgram_run_eq (T := T) (LB := LB) (eE := wenvBits T LB Gl d) (A := K1 + 1) (N := N) env hlay lv hops so hL hI
    (DecoSel.lit []) 1 trivial (by simp) hfl us hus ((default : WEnv T Gl d), ([], [])) hN hE' hc' hv' hBnd hLW' hJB',
    entryRootProgram_run]
  unfold resF
  dsimp only
  rw [yseg_all y I.expr hy]

/-- **The program of an even entry returns the root entry of the evaluator with the memoised handles and the island
cores** (Lemma 14.37): on a decoded tuple of the domain, with the tables of the environment, the fixed data
of the blocks, the transports, strips and island cores read by their programs, the flow conditions at the root, and the
cap of the program the cap of the walk fold at the output bounds of the block programs. -/
theorem evenEntryProgram_run (c₀ : Fin M.blocks) (I : EvenEntryInstance R) (y : List (Fin d))
    (h : I.Decodes code y ∧ I.Zstar code y) (lo : Letter → Fin R.letters) (hlo : ∀ a, loProgram.run a = lo a)
    (hKs : 1 ≤ Ks) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ) (tp : Letter → ℕ → Fin R.signature.coupons)
    (tin : ∀ x M, R.signature.input (tp x M) = [X.letterOf x, cl M])
    (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), X.letterOf x])
    (letterCup : ∀ a : Letter, SymPlGH.Record.Direct.OExpr R.signature []
      [X.letterOf a, X.letterOf (SymPlGH.Record.Direct.dualLetter a)])
    (letterCap : ∀ a : Letter, SymPlGH.Record.Direct.OExpr R.signature
      [X.letterOf (SymPlGH.Record.Direct.dualLetter a), X.letterOf a] [])
    (hF : ∀ a, SymPlGH.Record.Direct.Forced R laws (letterCap a))
    (letterH : Letter → R.Perms → (decoAlg I.prog (I.reading code y lo slot0)).Sel → Fin M.blocks → T.Entry)
    (rr : Fin R.letters) (kc : Letter → Fin R.signature.coupons)
    (tinS : ∀ x M, R.signature.input ((fun z _ => kc z : Letter → ℕ → Fin R.signature.coupons) x M) =
      [X.letterOf x, rr])
    (toutS : ∀ x M, R.signature.output ((fun z _ => kc z : Letter → ℕ → Fin R.signature.coupons) x M) =
      [rr, X.letterOf x])
    (isStrip : ℕ → Bool) (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt T)
    (gateE : Letter → ℕ → R.Perms → Pt.LEntry)
    (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → Pt.Entry)
    (isIslandC : CExpr R.signature → Bool)
    (hisl : ∀ s : CExpr R.signature, islandTokProgram.run s.tokens = isIslandC s)
    (islandH : CExpr R.signature → List (Fin d) → ℕ → DecoSel R R.Perms → DecoSel R R.Perms → Fin M.blocks →
      T.Entry)
    (stripC : ℕ → ℕ × Bool → ℕ × Bool → ℕ → DecoSel R R.Perms → Prop)
    (hE : EnvTabs couponOut X cl tr tp tin tout I.prog (I.reading code y lo slot0) letterCup letterCap hF T carries
      leaf letterH rr kc tinS toutS (I.oracle code y) (I.inputOracle code y) Gl K
      (entryEnv T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram I y))
    (hmI : ∀ k, (R.signature.input k).length ≤ mI) (hmO : ∀ k, (R.signature.output k).length ≤ mO)
    {leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry} (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1))
    (hleafCol : ∀ h s, leafCol h s = fun col => leaf (Expr.id (SelWord.letters s)) (1 : R.Perms) h s col)
    (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl)
    (hlast : ∀ x, x < I.prog.length → ∀ b, lastCur (pw (eraseDecorated I.prog) x b) ∈ Gl)
    (hfbC : ∀ j b g h col, Late I.prog j → cupFbP.run (pw (eraseDecorated I.prog) j b, h,
        DecoSel.den I.prog (I.reading code y lo slot0) (cupSel (j, b) g), col) =
      readCupL X.letterOf letterCup (decoAlg I.prog (I.reading code y lo slot0)) T couponOut carries leaf letterH
        (pw (eraseDecorated I.prog) j b) h (cupSel (j, b) g) col)
    (hfbA : ∀ j b g h col, Late I.prog j → capFbP.run (pw (eraseDecorated I.prog) j b, h,
        DecoSel.den I.prog (I.reading code y lo slot0) (capSel (j, b) (h⁻¹ * g)),
        DecoSel.den I.prog (I.reading code y lo slot0) (capSel (j, b) g), col) =
      capFallback X.letterOf letterCap hF (decoAlg I.prog (I.reading code y lo slot0)) T couponOut carries leaf
        (pw (eraseDecorated I.prog) j b) h (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col)
    (hsT : isStrip trLabel = false)
    (hKFE : ∀ l u v e, l ≠ trLabel → isStrip l = false → X.table l u v = some e → (l, u, v) ∈ KFE)
    (hKFEK : ∀ e ∈ KFE, e.2.1.length ≤ K ∧ e.2.2.length ≤ K)
    (hKT : ∀ l u v e, l ≠ trLabel → isStrip l = false → X.table l u v = some e →
      (readSlots e).length ≤ KT)
    (hisS : ∀ l, isStripP.run l = isStrip l) (hOr : ∀ off, NoDupRef (I.oracle code y off))
    (htrB : ∀ {s' t' : ℕ × Bool} {q v : ℕ}, SubAt I.expr 0 0 (CExpr.table (S := R.signature) trLabel s' t') q v →
      ∀ (kind off : ℕ) (h : R.Perms) (σ : DecoSel R R.Perms), NoDupRef σ → DecoSel.len I.prog σ = I.prog.len s'.1 →
      trBlkP.run (entryEnv T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram I y,
          (kind, rootAt q (CExpr.table (S := R.signature) trLabel s' t'), v, off, h, σ.tokens)) =
        (fun col => memoHO laws hr couponOut X cl tr I.prog (I.reading code y lo slot0) letterCup letterCap hF T carries
            leaf letterH trLabel rr kc tinS toutS isStrip Pt Rd gateE idE (I.oracle code y) (I.inputOracle code y)
            (.table trLabel s' t') off h σ col,
          (memoHout laws hr couponOut X cl tr I.prog (I.reading code y lo slot0) trLabel rr isStrip (I.oracle code y)
            (.table trLabel s' t') off (DecoSel.move h σ)).tokens, 1))
    (hstrip : ∀ l s' t' q v off (τ : DecoSel R R.Perms),
      SubAt I.expr 0 0 (CExpr.table (S := R.signature) l s' t') q v → l ≠ trLabel → isStrip l = true →
      NoDupRef τ → stripC l s' t' off τ →
      (stripP.run (entryEnv T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram I y,
        (5, rootAt q (CExpr.table (S := R.signature) l s' t'), v, off, 1, τ.tokens))).2 =
        ((memoHout laws hr couponOut X cl tr I.prog (I.reading code y lo slot0) trLabel rr isStrip (I.oracle code y)
          (.table l s' t') off τ).tokens, 1))
    (hisland : ∀ f g q v, SubAt I.expr 0 0 (.comp f g) q v → isIslandC (.comp f g) = true → ∀ off h σ, NoDupRef σ →
      islandColP.run (entryEnv T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram I y,
        ((10, rootAt q (.comp f g), v, off, h, σ.tokens),
          (outO code (eraseDecorated I.prog) (decoAlg I.prog (I.reading code y lo slot0)) couponOut
            (memoHout laws hr couponOut X cl tr I.prog (I.reading code y lo slot0) trLabel rr isStrip (I.oracle code y))
            (.comp f g) (yseg y v (.comp f g)) off (DecoSel.move h σ)).tokens)) =
        fun col => islandH (.comp f g) (yseg y v (.comp f g)) off σ
          (outO code (eraseDecorated I.prog) (decoAlg I.prog (I.reading code y lo slot0)) couponOut
            (memoHout laws hr couponOut X cl tr I.prog (I.reading code y lo slot0) trLabel rr isStrip (I.oracle code y))
            (.comp f g) (yseg y v (.comp f g)) off (DecoSel.move h σ)) col)
    (hstripQ : ∀ LW JB l s t off τ, isStrip l = true → NoDupRef τ → SmallToks LW JB τ → stripC l s t off τ →
      SmallToks LW JB (memoHout laws hr couponOut X cl tr I.prog (I.reading code y lo slot0) trLabel rr isStrip
        (I.oracle code y) (.table l s t) off τ))
    {CL eL CI eI : ℕ}
    (hL : ∀ x, (wrsBits (R := R) T LB).size ((wLeafRP (laws := laws) T LB Gl code leafP LK cupFbP capFbP K hr
      couponOut carries leaf X mI mO KFE KT trLabel isStripP trBlkP stripP).run x) ≤
        CL * ((prodBitEncoding (wenvBits T LB Gl d) (wfrBits R)).size x + 1) ^ eL)
    (hI : ∀ x, (colBits T LB).size (islandColP.run x) ≤
      CI * ((prodBitEncoding (wenvBits T LB Gl d) (prodBitEncoding (wfrBits R) (termBits R))).size x + 1) ^ eI)
    (hfl : FlowI code (eraseDecorated I.prog) (decoAlg I.prog (I.reading code y lo slot0)) couponOut
      (memoHout laws hr couponOut X cl tr I.prog (I.reading code y lo slot0) trLabel rr isStrip (I.oracle code y))
      carries isIslandC (fun s _ off τ => flowB I.prog isStrip trLabel stripC s off τ)
      (fun s _ off _ σ => flowB I.prog isStrip trLabel (fun _ _ _ _ _ => False) s off σ) I.expr (yseg y 0 I.expr) 0 1
      (DecoSel.lit []))
    (hCw : Cw = walkFoldC R T LB (entryK0 (laws := laws) (d := d) couponOut X KFE KT K mI) CL eL CI eI *
      (entryK1 (R := R) + 1 + 1) ^
        walkFoldE R T LB (entryK0 (laws := laws) (d := d) couponOut X KFE KT K mI) CL eL CI eI)
    (hew : ew = walkFoldE R T LB (entryK0 (laws := laws) (d := d) couponOut X KFE KT K mI) CL eL CI eI) :
    (evenEntryProgram T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram hr couponOut carries leaf
      X mI mO KFE KT trLabel isStripP trBlkP stripP islandColP islandTokProgram Cw ew c₀).run (I, y) =
      (T.rootE c₀ (evalOI code hr (eraseDecorated I.prog) (decoAlg I.prog (I.reading code y lo slot0)) couponOut
        (memoHout laws hr couponOut X cl tr I.prog (I.reading code y lo slot0) trLabel rr isStrip (I.oracle code y)) T
        leaf (memoHO laws hr couponOut X cl tr I.prog (I.reading code y lo slot0) letterCup letterCap hF T carries
          leaf letterH trLabel rr kc tinS toutS isStrip Pt Rd gateE idE (I.oracle code y) (I.inputOracle code y))
        X carries isIslandC islandH I.expr y 0 1 (DecoSel.lit []) c₀)).bind id := by
  have hB := entryEnv_base T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram lo hlo hKs I y
  have lv := walkLeaves_ok T LB Gl code hr couponOut carries leaf X mI mO cupFbP capFbP leafP LK KFE KT K
    trLabel isStripP trBlkP stripP cl tr tp tin tout I.prog (I.reading code y lo slot0) letterCup letterCap hF letterH
    rr kc tinS toutS isStrip Pt Rd gateE idE (I.oracle code y) (I.inputOracle code y)
    (entryEnv T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram I y) y I.expr
    (SymPlGH.Record.Direct.CompileProg.lensOf I.prog) (I.vals code y) Ks isIslandC islandH stripC hB hE hmI hmO
    hleafP hleafW hleafCol hG hlast hfbC hfbA hsT hKFE hKFEK hKT hisS hOr htrB hstrip
    (fun p yv off h σ sv => islandColP.run
      (entryEnv T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram I y,
        ((10, p, yv, off, h, σ), sv))) hisland
  have hout := noDupRef_memoHout (laws := laws) hr couponOut X cl tr I.prog (I.reading code y lo slot0) trLabel rr
    isStrip (I.oracle code y) hOr
  have hops := walkOps_env T LB Gl d I.prog (I.reading code y lo slot0) _ _ hB.fits
    (entryEnv T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram I y) hB.ctx _ hout
  have hos := or_size_le_env T LB Gl
    (entryEnv T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram I y)
  have hcs : I.expr.tokens.length ≤ (wenvBits T LB Gl d).size
      (entryEnv T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram I y) := by
    have := toks_length_le_env T LB Gl
      (entryEnv T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram I y)
    rw [hB.toks] at this
    exact this
  have hps : I.prog.length ≤ (wenvBits T LB Gl d).size
      (entryEnv T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram I y) := by
    have := prog_length_le_env T LB Gl
      (entryEnv T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram I y)
    rw [hB.ctx] at this
    exact this
  generalize hsdef : (wenvBits T LB Gl d).size
    (entryEnv T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram I y) = s at hos hcs hps
  generalize hodef : (otabBits R).size
    (entryEnv T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram I y).2.2.2.1 = os at hos
  have hsm : ∀ off, SmallToks (os + (tokBits R).size (litTok [])) (2 ^ (os + (tokBits R).size (litTok [])) - 1)
      (I.oracle code y off) ∧ ntok (I.oracle code y off) ≤ os + 1 := by
    intro off
    rw [← hodef]
    exact smallToks_otAt _ off _ (hE.turns off).symm
  have hb : TokBounds laws d couponOut X trLabel isStrip (I.oracle code y) I.expr mI KFE KT K
      (2 * I.expr.tokens.length + entryK0 (laws := laws) (d := d) couponOut X KFE KT K mI +
        (os + (tokBits R).size (litTok [])))
      (2 ^ (os + (tokBits R).size (litTok [])) - 1) :=
    { or_ok := fun off => (hsm off).1.mono (by omega) le_rfl
      or_nodup := hOr
      mI_ok := hmI
      co_ok := by unfold entryK0; omega
      one_ok := by unfold entryK0; omega
      kf_ok := by unfold entryK0; omega
      kfe := hKFE
      kfeK := hKFEK
      kT := hKT
      sT := hsT }
  have so := traceOps_deco (code := code) (carries := carries) (isIslandC := isIslandC) (y := y) hops hb
    (hstripQ _ _) (os + 1) fun off => (hsm off).2
  have hJB : Nat.size (2 ^ (os + (tokBits R).size (litTok [])) - 1) ≤ s + entryK1 (R := R) := by
    have : Nat.size (2 ^ (os + (tokBits R).size (litTok [])) - 1) ≤ os + (tokBits R).size (litTok []) :=
      Nat.size_le.mpr (by have := Nat.one_le_two_pow (n := os + (tokBits R).size (litTok [])); omega)
    unfold entryK1
    omega
  refine evenEntryProgram_run_walk T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K slot0 loProgram hr couponOut
    carries leaf X mI mO KFE KT trLabel isStripP trBlkP stripP islandColP islandTokProgram Cw ew c₀ I y h lo hlo hKs
    isIslandC hisl hout lv so hL hI hfl (entryK1 (R := R)) hCw hew ?_ ?_ ?_
  · rw [hsdef]
    unfold entryK1
    omega
  · rw [hsdef]
    exact hJB
  · rw [hsdef]
    unfold entryK1
    omega

end Run

end SymPlGH.Evaluation.Odd.Record.EvenProg
