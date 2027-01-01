module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkTableOK

/-!
# The block program reads the evaluator at every block

Lemma 14.37. The block program
chooses the block by the tag of the root token of the subterm (`leafRP_tag`, `tableBlockProgram_label`); a transport is read
by a program of the transports, specified by `htrB`. At every block of the walk that is not a strip, with its input of
the length of the input of the block, it returns the column of the evaluator with the memoised handles, the output at
the moved input and the number of word nodes (`leafRP_ok`); the output-only block returns the output and the number of
word nodes, at a strip by the program of the strips (`leafOP_ok`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct (CExpr CompressedExpansion CToken DecoProgram eraseDecorated readsOn readsSlots Word
  Letter OExpr Forced dualLetter portWordAt trW)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section Dispatch

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) {d : ℕ}
  (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (X : CompressedExpansion R.signature) (mI mO : ℕ)
  (cupFbP : Program (Word × R.Perms × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits T LB))
  (capFbP : Program (Word × R.Perms × SelWord R × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits T LB))
  (leafP : Program (R.Perms × SelWord R) (Fin M.blocks → T.Entry) (prodBitEncoding permsBits swBits)
    (colBits T LB)) (LK : ℕ) (KFE : List (ℕ × Word × Word)) (KT K trLabel : ℕ)
  (isStripP : Program ℕ Bool NB BB)
  (trBlkP stripP : Program (LIn T Gl d) (WRs (R := R) T) (linBits T LB Gl d) (wrsBits (R := R) T LB))

/-- **The block program chooses the block by the tag of the root token.** -/
theorem leafRP_tag (x : LIn T Gl d) :
    (leafRP (laws := laws) T LB Gl code hr couponOut carries leaf X mI mO cupFbP capFbP leafP LK KFE KT K
      trLabel isStripP trBlkP stripP).run x =
    let t := (tokAt x.1.1.1.1 x.2.2.1).1
    if t = 0 then (occBlockProgram T LB Gl code couponOut leaf mI).run x
    else if t = 1 then (rdBlockProgram T LB Gl leaf).run x
    else if t = 2 then (tableBlockProgram (laws := laws) T LB Gl hr couponOut carries leaf X KFE KT K trLabel
      isStripP trBlkP stripP).run x
    else if t = 3 then (idBlockProgram T LB Gl d leafP LK).run x
    else if t = 4 then (cupBlockProgram T LB Gl d cupFbP leafP LK).run x
    else if t = 5 then (capBlockProgram T LB Gl d capFbP leafP LK).run x
    else if t = 8 then (orBlockProgram T LB Gl code hr couponOut leaf X mI mO).run x
    else (selBlockProgram T LB Gl leaf).run x := by
  simp only [leafRP, ifProgram_run, isNatProgram_run, tTag_run, tokP_run, decide_eq_true_eq]

/-- **A table entry is chosen by its label.** -/
theorem tableBlockProgram_label (x : LIn T Gl d) :
    (tableBlockProgram (laws := laws) T LB Gl hr couponOut carries leaf X KFE KT K trLabel isStripP trBlkP stripP).run x =
    let l := (tokAt x.1.1.1.1 x.2.2.1).2.1
    if l = trLabel then trBlkP.run x
    else if isStripP.run l = true then stripP.run x
    else (kfBlockProgram (laws := laws) T LB Gl hr couponOut carries leaf X KFE KT K).run x := by
  simp only [tableBlockProgram, ifProgram_run, isNatProgram_run, tNum_run, tokP_run, decide_eq_true_eq, Program.comp_run]

variable (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ) (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [X.letterOf x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), X.letterOf x])
  (P : DecoProgram) (D : DecoReading R)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] [])
  (hF : ∀ a, Forced R laws (letterCap a))
  (letterH : Letter → R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry)
  (rr : Fin R.letters) (kc : Letter → Fin R.signature.coupons)
  (tinS : ∀ x M, R.signature.input ((fun z _ => kc z : Letter → ℕ → Fin R.signature.coupons) x M) = [X.letterOf x, rr])
  (toutS : ∀ x M, R.signature.output
      ((fun z _ => kc z : Letter → ℕ → Fin R.signature.coupons) x M) = [rr, X.letterOf x])
  (isStrip : ℕ → Bool) (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt T)
  (gateE : Letter → ℕ → R.Perms → Pt.LEntry)
  (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → Pt.Entry)
  (Or Ir : ℕ → DecoSel R R.Perms) (env : WEnv T Gl d) (y : List (Fin d))
  (c : CExpr R.signature) (lens : List ℕ) (vals : List R.Perms) (Ks : ℕ)
  (isIslandC : CExpr R.signature → Bool)
  (islandH : CExpr R.signature → List (Fin d) → ℕ → (decoAlg P D).Sel → (decoAlg P D).Sel → Fin M.blocks → T.Entry)
  (stripC : ℕ → ℕ × Bool → ℕ × Bool → ℕ → DecoSel R R.Perms → Prop)

/-- **The block program reads the evaluator at every block that is not a strip.** -/
theorem leafRP_ok (hB : EnvBase T Gl code y c P D lens vals Ks env)
    (hE : EnvTabs couponOut X cl tr tp tin tout P D letterCup letterCap hF T carries leaf letterH rr kc tinS toutS Or Ir
      Gl K env)
    (hmI : ∀ k, (R.signature.input k).length ≤ mI) (hmO : ∀ k, (R.signature.output k).length ≤ mO)
    {leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry} (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1))
    (hleafCol : ∀ h s, leafCol h s = fun col => leaf (Expr.id (SelWord.letters s)) (1 : R.Perms) h s col)
    (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl) (hlast : ∀ x, x < P.length → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ Gl)
    (hfbC : ∀ j b g h col, Late P j → cupFbP.run
        (pw (eraseDecorated P) j b, h, DecoSel.den P D (cupSel (j, b) g), col) =
      readCupL X.letterOf letterCup (decoAlg P D) T couponOut carries leaf letterH (pw (eraseDecorated P) j b) h
        (cupSel (j, b) g) col)
    (hfbA : ∀ j b g h col, Late P j → capFbP.run (pw (eraseDecorated P) j b, h,
        DecoSel.den P D (capSel (j, b) (h⁻¹ * g)), DecoSel.den P D (capSel (j, b) g), col) =
      capFallback X.letterOf letterCap hF (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) j b) h
        (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col)
    (hsT : isStrip trLabel = false)
    (hKFE : ∀ l u v e, l ≠ trLabel → isStrip l = false → X.table l u v = some e → (l, u, v) ∈ KFE)
    (hKFEK : ∀ e ∈ KFE, e.2.1.length ≤ K ∧ e.2.2.length ≤ K)
    (hKT : ∀ l u v e, l ≠ trLabel → isStrip l = false → X.table l u v = some e → (readSlots e).length ≤ KT)
    (hisS : ∀ l, isStripP.run l = isStrip l) (hOr : ∀ off, NoDupRef (Or off))
    (htrB : ∀ {s' t' : ℕ × Bool} {q v : ℕ}, SubAt c 0 0 (CExpr.table (S := R.signature) trLabel s' t') q v →
      ∀ (kind off : ℕ) (h : R.Perms) (σ : DecoSel R R.Perms), NoDupRef σ → DecoSel.len P σ = P.len s'.1 →
      trBlkP.run (env, (kind, rootAt q (CExpr.table (S := R.signature) trLabel s' t'), v, off, h, σ.tokens)) =
        (fun col => memoHO laws hr couponOut X cl tr P D letterCup letterCap hF T carries leaf letterH trLabel rr kc
            tinS toutS isStrip Pt Rd gateE idE Or Ir (.table trLabel s' t') off h σ col,
          (memoHout laws hr couponOut X cl tr P D trLabel rr isStrip Or (.table trLabel s' t') off
            (DecoSel.move h σ)).tokens, 1))
    {s : CExpr R.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v) (hb : BlockF carries isIslandC s)
    (hns : ∀ l s' t', s = .table l s' t' → l ≠ trLabel → isStrip l = false)
    (kind off : ℕ) (h : R.Perms) (σ : DecoSel R R.Perms) (hσ : NoDupRef σ)
    (hf : flowB P isStrip trLabel stripC s off σ) :
    (leafRP (laws := laws) T LB Gl code hr couponOut carries leaf X mI mO cupFbP capFbP leafP LK KFE KT K
        trLabel isStripP trBlkP stripP).run (env, (kind, rootAt q s, v, off, h, σ.tokens)) =
      resM code hr couponOut X cl tr P D letterCup letterCap hF T carries leaf letterH trLabel rr kc tinS
        toutS isStrip Pt Rd gateE idE Or Ir y isIslandC islandH s v off h σ := by
  have hGf : ∀ x N, N ∈ Gl.toFinset → tr x N ∈ Gl.toFinset := fun x N hN =>
    List.mem_toFinset.mpr (hG x N (List.mem_toFinset.mp hN))
  have hlastf : ∀ x, x < P.length → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ Gl.toFinset := fun x hx b =>
    List.mem_toFinset.mpr (hlast x hx b)
  have htag : (tokAt env.1.1.1 (rootAt q s)).1 = rootTag s := by rw [hB.toks]; exact tag_root c hs
  rw [leafRP_tag]
  dsimp only
  rw [htag]
  cases s with
  | occ k =>
      simp only [rootTag, ↓reduceIte]
      exact occBlock_ok hr couponOut carries leaf X mI _ _ isIslandC islandH hB hmI hs kind off h σ hσ hf
  | read a =>
      simp only [rootTag, ↓reduceIte]
      exact rdBlock_ok hr couponOut carries leaf X _ _ isIslandC islandH hB hs kind off h σ hσ hf
  | table l s' t' =>
      simp only [rootTag, ↓reduceIte]
      rw [tableBlockProgram_label]
      dsimp only
      have hl2 : (tokAt env.1.1.1 (rootAt q (CExpr.table (S := R.signature) l s' t'))).2.1 = l := by
        rw [hB.toks, tokAt_root_eq hs]; rfl
      rw [hl2]
      by_cases hlt : l = trLabel
      · subst hlt
        simp only [↓reduceIte]
        have hf' : DecoSel.len P σ = P.len s'.1 := by simpa [flowB] using hf
        rw [htrB hs kind off h σ hσ hf']
        rfl
      · have hst := hns l s' t' rfl hlt
        simp only [hlt, ↓reduceIte, hisS, hst, Bool.false_eq_true]
        have hf' : DecoSel.len P σ = P.len s'.1 := by simpa [flowB, hlt, hst] using hf
        exact kfBlock_ok isIslandC islandH hB hE KFE KT hlt hst (fun u v e => hKFE l u v e hlt hst) hKFEK
          (fun u v e => hKT l u v e hlt hst) hs kind off h σ hσ (hOr off) hf'
  | identity w =>
      simp only [rootTag, ↓reduceIte]
      exact idBlock_ok isIslandC islandH leafP LK hE hleafP hleafW hleafCol w kind _ v off h σ hσ
  | cup w =>
      simp only [rootTag, ↓reduceIte]
      exact cupBlock_ok isIslandC islandH cupFbP leafP LK hB hE hGf hlastf hfbC hleafP hleafW hleafCol kind off h σ
  | cap w =>
      simp only [rootTag, ↓reduceIte]
      exact capBlock_ok isIslandC islandH capFbP leafP LK hB hE hGf hlastf hfbA hleafP hleafW hleafCol kind off h σ
  | select ls =>
      have hsel : (selBlockProgram T LB Gl leaf).run (env, (kind, rootAt q (CExpr.select ls), v, off, h, σ.tokens)) =
          resM code hr couponOut X cl tr P D letterCup letterCap hF T carries leaf letterH trLabel rr kc
            tinS toutS isStrip Pt Rd gateE idE Or Ir y isIslandC islandH (.select ls) v off h σ :=
        selBlock_ok hr couponOut carries leaf X _ _ isIslandC islandH hB hs kind off h σ hσ hf
      cases ls with
      | nil => simpa [rootTag] using hsel
      | cons a ls => simpa [rootTag] using hsel
  | comp f g =>
      obtain ⟨hisl, hocc⟩ := hb
      obtain ⟨k, ls, rfl, rfl, hcar⟩ := eq_of_occReadNode hocc
      simp only [rootTag, ↓reduceIte]
      exact orBlock_ok hr couponOut carries leaf X mI mO _ _ isIslandC islandH hB hmI hmO hs hcar hisl kind off h σ
        hσ hf
  | tensor f g => exact hb.elim

/-- **The output-only block program reads the outputs at every block**, at a strip by the program of the strips. -/
theorem leafOP_ok (hB : EnvBase T Gl code y c P D lens vals Ks env)
    (hE : EnvTabs couponOut X cl tr tp tin tout P D letterCup letterCap hF T carries leaf letterH rr kc tinS toutS Or Ir
      Gl K env)
    (hmI : ∀ k, (R.signature.input k).length ≤ mI) (hmO : ∀ k, (R.signature.output k).length ≤ mO)
    {leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry} (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1))
    (hleafCol : ∀ h s, leafCol h s = fun col => leaf (Expr.id (SelWord.letters s)) (1 : R.Perms) h s col)
    (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl) (hlast : ∀ x, x < P.length → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ Gl)
    (hfbC : ∀ j b g h col, Late P j → cupFbP.run
        (pw (eraseDecorated P) j b, h, DecoSel.den P D (cupSel (j, b) g), col) =
      readCupL X.letterOf letterCup (decoAlg P D) T couponOut carries leaf letterH (pw (eraseDecorated P) j b) h
        (cupSel (j, b) g) col)
    (hfbA : ∀ j b g h col, Late P j → capFbP.run (pw (eraseDecorated P) j b, h,
        DecoSel.den P D (capSel (j, b) (h⁻¹ * g)), DecoSel.den P D (capSel (j, b) g), col) =
      capFallback X.letterOf letterCap hF (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) j b) h
        (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col)
    (hsT : isStrip trLabel = false)
    (hKFE : ∀ l u v e, l ≠ trLabel → isStrip l = false → X.table l u v = some e → (l, u, v) ∈ KFE)
    (hKFEK : ∀ e ∈ KFE, e.2.1.length ≤ K ∧ e.2.2.length ≤ K)
    (hKT : ∀ l u v e, l ≠ trLabel → isStrip l = false → X.table l u v = some e → (readSlots e).length ≤ KT)
    (hisS : ∀ l, isStripP.run l = isStrip l) (hOr : ∀ off, NoDupRef (Or off))
    (htrB : ∀ {s' t' : ℕ × Bool} {q v : ℕ}, SubAt c 0 0 (CExpr.table (S := R.signature) trLabel s' t') q v →
      ∀ (kind off : ℕ) (h : R.Perms) (σ : DecoSel R R.Perms), NoDupRef σ → DecoSel.len P σ = P.len s'.1 →
      trBlkP.run (env, (kind, rootAt q (CExpr.table (S := R.signature) trLabel s' t'), v, off, h, σ.tokens)) =
        (fun col => memoHO laws hr couponOut X cl tr P D letterCup letterCap hF T carries leaf letterH trLabel rr kc
            tinS toutS isStrip Pt Rd gateE idE Or Ir (.table trLabel s' t') off h σ col,
          (memoHout laws hr couponOut X cl tr P D trLabel rr isStrip Or (.table trLabel s' t') off
            (DecoSel.move h σ)).tokens, 1))
    (hstrip : ∀ l s' t' q v off (τ : DecoSel R R.Perms), SubAt c 0 0 (CExpr.table (S := R.signature) l s' t') q v →
      l ≠ trLabel → isStrip l = true → NoDupRef τ → stripC l s' t' off τ →
      (stripP.run (env, (5, rootAt q (CExpr.table (S := R.signature) l s' t'), v, off, 1, τ.tokens))).2 =
        ((memoHout laws hr couponOut X cl tr P D trLabel rr isStrip Or (.table l s' t') off τ).tokens, 1))
    {s : CExpr R.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v) (hl : LeafO s) (off : ℕ) (τ : DecoSel R R.Perms)
    (hτ : NoDupRef τ) (hf : flowB P isStrip trLabel stripC s off τ) :
    (leafOP (laws := laws) T LB Gl code hr couponOut carries leaf X mI mO cupFbP capFbP leafP LK KFE KT K
        trLabel isStripP trBlkP stripP).run (env, (5, rootAt q s, v, off, 1, τ.tokens)) =
      resO code (eraseDecorated P) (decoAlg P D) couponOut
        (memoHout laws hr couponOut X cl tr P D trLabel rr isStrip Or) T DecoSel.tokens y s v off τ := by
  simp only [leafOP, Program.fanout_run, constant_run, Program.comp_run, projectSecond_run]
  unfold resO
  refine Prod.ext rfl ?_
  dsimp only
  by_cases hsp : ∃ l s' t', s = .table l s' t' ∧ l ≠ trLabel ∧ isStrip l = true
  · obtain ⟨l, s', t', rfl, hlt, hst⟩ := hsp
    have htag : (tokAt env.1.1.1 (rootAt q (CExpr.table (S := R.signature) l s' t'))).1 = 2 := by
      rw [hB.toks, tag_root c hs]; rfl
    have hl2 : (tokAt env.1.1.1 (rootAt q (CExpr.table (S := R.signature) l s' t'))).2.1 = l := by
      rw [hB.toks, tokAt_root_eq hs]; rfl
    have hf' : stripC l s' t' off τ := by simpa [flowB, hlt, hst] using hf
    rw [leafRP_tag]
    dsimp only
    rw [htag]
    simp only [↓reduceIte]
    rw [tableBlockProgram_label]
    dsimp only
    rw [hl2]
    simp only [hlt, ↓reduceIte, hisS, hst]
    exact hstrip l s' t' q v off τ hs hlt hst hτ hf'
  · have hb : BlockF carries (fun _ => false) s := by
      cases s with
      | comp f g => exact hl.elim
      | tensor f g => exact hl.elim
      | _ => trivial
    have hns : ∀ l s' t', s = .table l s' t' → l ≠ trLabel → isStrip l = false := by
      intro l s' t' he hlt
      cases hst : isStrip l
      · rfl
      · exact absurd ⟨l, s', t', he, hlt, hst⟩ hsp
    rw [leafRP_ok T LB Gl code hr couponOut carries leaf X mI mO cupFbP capFbP leafP LK KFE KT K trLabel
      isStripP trBlkP stripP cl tr tp tin tout P D letterCup letterCap hF letterH rr kc tinS toutS isStrip Pt Rd
      gateE idE Or Ir env y c lens vals Ks (fun _ => false) (fun _ _ _ _ _ _ => none) stripC hB hE hmI hmO hleafP
      hleafW hleafCol hG hlast hfbC hfbA hsT hKFE hKFEK hKT hisS hOr htrB hs hb hns 5 off 1 τ hτ hf]
    unfold resM resF
    dsimp only
    rw [show (decoAlg P D).move 1 τ = τ from DecoSel.move_one τ]

/-- **The blocks of the walk read the evaluator** (the fields `leafF` and `leafO` of `WalkLeaves`), the island cores
by a program of the cores. -/
theorem walkLeaves_ok (hB : EnvBase T Gl code y c P D lens vals Ks env)
    (hE : EnvTabs couponOut X cl tr tp tin tout P D letterCup letterCap hF T carries leaf letterH rr kc tinS toutS Or Ir
      Gl K env)
    (hmI : ∀ k, (R.signature.input k).length ≤ mI) (hmO : ∀ k, (R.signature.output k).length ≤ mO)
    {leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry} (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1))
    (hleafCol : ∀ h s, leafCol h s = fun col => leaf (Expr.id (SelWord.letters s)) (1 : R.Perms) h s col)
    (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl) (hlast : ∀ x, x < P.length → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ Gl)
    (hfbC : ∀ j b g h col, Late P j → cupFbP.run
        (pw (eraseDecorated P) j b, h, DecoSel.den P D (cupSel (j, b) g), col) =
      readCupL X.letterOf letterCup (decoAlg P D) T couponOut carries leaf letterH (pw (eraseDecorated P) j b) h
        (cupSel (j, b) g) col)
    (hfbA : ∀ j b g h col, Late P j → capFbP.run (pw (eraseDecorated P) j b, h,
        DecoSel.den P D (capSel (j, b) (h⁻¹ * g)), DecoSel.den P D (capSel (j, b) g), col) =
      capFallback X.letterOf letterCap hF (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) j b) h
        (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col)
    (hsT : isStrip trLabel = false)
    (hKFE : ∀ l u v e, l ≠ trLabel → isStrip l = false → X.table l u v = some e → (l, u, v) ∈ KFE)
    (hKFEK : ∀ e ∈ KFE, e.2.1.length ≤ K ∧ e.2.2.length ≤ K)
    (hKT : ∀ l u v e, l ≠ trLabel → isStrip l = false → X.table l u v = some e → (readSlots e).length ≤ KT)
    (hisS : ∀ l, isStripP.run l = isStrip l) (hOr : ∀ off, NoDupRef (Or off))
    (htrB : ∀ {s' t' : ℕ × Bool} {q v : ℕ}, SubAt c 0 0 (CExpr.table (S := R.signature) trLabel s' t') q v →
      ∀ (kind off : ℕ) (h : R.Perms) (σ : DecoSel R R.Perms), NoDupRef σ → DecoSel.len P σ = P.len s'.1 →
      trBlkP.run (env, (kind, rootAt q (CExpr.table (S := R.signature) trLabel s' t'), v, off, h, σ.tokens)) =
        (fun col => memoHO laws hr couponOut X cl tr P D letterCup letterCap hF T carries leaf letterH trLabel rr kc
            tinS toutS isStrip Pt Rd gateE idE Or Ir (.table trLabel s' t') off h σ col,
          (memoHout laws hr couponOut X cl tr P D trLabel rr isStrip Or (.table trLabel s' t') off
            (DecoSel.move h σ)).tokens, 1))
    (hstrip : ∀ l s' t' q v off (τ : DecoSel R R.Perms), SubAt c 0 0 (CExpr.table (S := R.signature) l s' t') q v →
      l ≠ trLabel → isStrip l = true → NoDupRef τ → stripC l s' t' off τ →
      (stripP.run (env, (5, rootAt q (CExpr.table (S := R.signature) l s' t'), v, off, 1, τ.tokens))).2 =
        ((memoHout laws hr couponOut X cl tr P D trLabel rr isStrip Or (.table l s' t') off τ).tokens, 1))
    (islandCol : ℕ → ℕ → ℕ → R.Perms → List (Tok R) → List (Tok R) → Fin M.blocks → T.Entry)
    (hisland : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → isIslandC (.comp f g) = true → ∀ off h σ, NoDupRef σ →
      islandCol (rootAt q (.comp f g)) v off h σ.tokens
          (outO code (eraseDecorated P) (decoAlg P D) couponOut
            (memoHout laws hr couponOut X cl tr P D trLabel rr isStrip Or) (.comp f g) (yseg y v (.comp f g)) off
            (DecoSel.move h σ)).tokens =
        fun col => islandH (.comp f g) (yseg y v (.comp f g)) off σ
          (outO code (eraseDecorated P) (decoAlg P D) couponOut
            (memoHout laws hr couponOut X cl tr P D trLabel rr isStrip Or) (.comp f g) (yseg y v (.comp f g)) off
            (DecoSel.move h σ)) col) :
    WalkLeaves code hr (eraseDecorated P) (decoAlg P D) couponOut
      (memoHout laws hr couponOut X cl tr P D trLabel rr isStrip Or) T leaf
      (memoHO laws hr couponOut X cl tr P D letterCup letterCap hF T carries leaf letterH trLabel rr kc tinS
        toutS isStrip Pt Rd gateE idE Or Ir) X carries isIslandC islandH DecoSel.tokens NoDupRef y
      (fun p yv off h σ => (leafRP (laws := laws) T LB Gl code hr couponOut carries leaf X mI mO cupFbP capFbP
        leafP LK KFE KT K trLabel isStripP trBlkP stripP).run (env, (0, p, yv, off, h, σ)))
      (fun p yv off σ => (leafOP (laws := laws) T LB Gl code hr couponOut carries leaf X mI mO cupFbP capFbP
        leafP LK KFE KT K trLabel isStripP trBlkP stripP).run (env, (5, p, yv, off, 1, σ)))
      islandCol c (fun s _ off _ σ => flowB P isStrip trLabel (fun _ _ _ _ _ => False) s off σ)
      (fun s _ off τ => flowB P isStrip trLabel stripC s off τ) where
  leafF s q v hs hb off h σ hσ hf := by
    have hns : ∀ l s' t', s = .table l s' t' → l ≠ trLabel → isStrip l = false := by
      intro l s' t' he hlt
      subst he
      cases hst : isStrip l
      · rfl
      · simp [flowB, hlt, hst] at hf
    have hf' : flowB P isStrip trLabel stripC s off σ := by
      cases s with
      | table l s' t' =>
          by_cases hlt : l = trLabel
          · simpa [flowB, hlt] using hf
          · have hst := hns l s' t' rfl hlt
            simpa [flowB, hlt, hst] using hf
      | comp f g =>
          obtain ⟨_, hocc⟩ := hb
          obtain ⟨k, ls, rfl, rfl, _⟩ := eq_of_occReadNode hocc
          exact hf
      | tensor f g => exact hb.elim
      | _ => exact hf
    exact leafRP_ok T LB Gl code hr couponOut carries leaf X mI mO cupFbP capFbP leafP LK KFE KT K trLabel
      isStripP trBlkP stripP cl tr tp tin tout P D letterCup letterCap hF letterH rr kc tinS toutS isStrip Pt Rd
      gateE idE Or Ir env y c lens vals Ks isIslandC islandH stripC hB hE hmI hmO hleafP hleafW hleafCol hG hlast hfbC
      hfbA hsT hKFE hKFEK hKT hisS hOr htrB hs hb hns 0 off h σ hσ hf'
  leafO s q v hs hl off τ hτ hf :=
    leafOP_ok T LB Gl code hr couponOut carries leaf X mI mO cupFbP capFbP leafP LK KFE KT K trLabel
      isStripP trBlkP stripP cl tr tp tin tout P D letterCup letterCap hF letterH rr kc tinS toutS isStrip Pt Rd
      gateE idE Or Ir env y c lens vals Ks stripC hB hE hmI hmO hleafP hleafW hleafCol hG hlast hfbC hfbA hsT hKFE
      hKFEK hKT hisS hOr htrB hstrip hs hl off τ hτ hf
  island := hisland

end Dispatch

end SymPlGH.Evaluation.Odd.Record.EvenProg
