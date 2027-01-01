module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLeafP
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkRecs
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalIsland
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStrandNodes

/-!
# The blocks of the walk read the evaluator: occurrences, readers and reader layers

See Section 14. On an environment
holding the tokens, the records and the tuple of variables of a compressed expression and the decorated program with
its slot data (`EnvBase`), the block at the root token of an occurrence, a reader, a reader layer or an occurrence
read at its output returns the column of the evaluator, the output at the moved input and the number of word nodes
(`occBlock_ok`, `rdBlock_ok`, `selBlock_ok`, `orBlock_ok`), when the input has the length of the input of the block
(`flowB`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion CToken DecoProgram eraseDecorated readsOn Word)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The environment and the flow condition -/

section Env

variable (T : EvenTables M hsize Λ val) (Gl : List ℕ) {d : ℕ} (code : R.Perms ↪ Fin d) (y : List (Fin d))
  (c : CExpr R.signature) (P : DecoProgram) (D : DecoReading R) (lens : List ℕ) (vals : List R.Perms) (Ks : ℕ)

/-- **The base of the environment**: the tokens, the records and the tuple of variables of the expression, the
decorated program with its lengths and values, and its slot data. -/
structure EnvBase (env : WEnv T Gl d) : Prop where
  toks : env.1.1.1 = c.tokens
  recs : env.1.1.2 = recsOf code (eraseDecorated P) y c 0 0
  vars : env.1.2 = y
  ctx : env.2.1.1.1 = (P, lens, vals)
  fits : DCtx.Fits (P, lens, vals) D
  slots : ∀ j, env.2.1.1.2.1.getD j emptySlots = wordSlots Ks D (P.word j)
  ks : 1 ≤ Ks

variable (isStrip : ℕ → Bool) (trLabel : ℕ) (stripC : ℕ → ℕ × Bool → ℕ × Bool → ℕ → DecoSel R R.Perms → Prop)

/-- **The flow condition at a block**: its input has the length of the input of the block (at an occurrence, a
reader, a reader layer, an occurrence read at its output, a transport and a table entry of kind F), the condition
`stripC` at a strip. -/
def flowB : CExpr R.signature → ℕ → DecoSel R R.Perms → Prop
  | .occ k, _, σ => DecoSel.len P σ = (R.signature.input k).length
  | .read _, _, σ => DecoSel.len P σ = 1
  | .select ls, _, σ => DecoSel.len P σ = ls.length
  | .table l s t, off, σ =>
      if l = trLabel then DecoSel.len P σ = P.len s.1
      else if isStrip l then stripC l s t off σ else DecoSel.len P σ = P.len s.1
  | .comp (.occ k) (.select _), _, σ => DecoSel.len P σ = (R.signature.input k).length
  | _, _, _ => True

end Env

/-! ## Facts used by the blocks -/

section Facts

/-- The token at the root of a subexpression is its last token. -/
theorem tokAt_root_eq {c s : CExpr R.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v) :
    tokAt c.tokens (rootAt q s) = s.tokens.getLast?.getD (10, 0, (0, false), (0, false)) := by
  unfold tokAt
  rw [List.getD_eq_getElem?_getD, tokAt_root c hs]

/-- The prefix of the denotation of a decorated selection at its length is the whole denotation. -/
theorem den_full (P : DecoProgram) (D : DecoReading R) (σ : DecoSel R R.Perms) {n : ℕ} (hn : DecoSel.len P σ = n) :
    (DecoSel.den P D σ).take n = DecoSel.den P D σ :=
  List.take_of_length_le (by rw [← DecoSel.len_eq P D σ, hn])

/-- The first entry of the tuple segment of a node with a variable is the entry of the tuple at the offset. -/
theorem head?_yseg {α : Type} (y : List α) (v : ℕ) (s : CExpr R.signature) (hs : 1 ≤ nVars s) :
    (yseg y v s).head? = y[v]? := by
  unfold yseg
  obtain ⟨m, hm⟩ : ∃ m, nVars s = m + 1 := ⟨nVars s - 1, by omega⟩
  rw [hm, List.head?_take]
  simp [List.head?_drop]

end Facts

/-! ## Occurrences and readers -/

section Blocks

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) {d : ℕ} (code : R.Perms ↪ Fin d)
  (hr : ∀ a, R.readerCount a ≤ d)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (X : CompressedExpansion R.signature) (mI mO : ℕ)
  (y : List (Fin d)) (c : CExpr R.signature) (P : DecoProgram) (D : DecoReading R) (lens : List ℕ)
  (vals : List R.Perms) (Ks : ℕ) (env : WEnv T Gl d)
  (HoutO : CExpr R.signature → ℕ → (decoAlg P D).Sel → (decoAlg P D).Sel)
  (HO : CExpr R.signature → ℕ → R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry)
  (isIslandC : CExpr R.signature → Bool)
  (islandH : CExpr R.signature → List (Fin d) → ℕ → (decoAlg P D).Sel → (decoAlg P D).Sel → Fin M.blocks → T.Entry)

variable {T LB Gl code y c P D lens vals Ks env}

/-- At a base environment, the selected words of the first `n` letters of a selection without duplicated references
are the first `n` letters of its denotation. -/
theorem denPrefix_env (hB : EnvBase T Gl code y c P D lens vals Ks env) (σ : DecoSel R R.Perms) (hσ : NoDupRef σ)
    (n : ℕ) : denPrefix env.2.1.1.1 env.2.1.1.2.1 σ.tokens (List.range n) = (DecoSel.den P D σ).take n := by
  rw [hB.ctx]
  exact denPrefix_tokens P D hB.ks lens vals hB.fits _ hB.slots σ hσ n

/-- **The block at an occurrence reads the evaluator.** -/
theorem occBlock_ok (hB : EnvBase T Gl code y c P D lens vals Ks env) (hmI : ∀ k, (R.signature.input k).length ≤ mI)
    {k : Fin R.signature.coupons} {q v : ℕ} (hs : SubAt c 0 0 (.occ k) q v) (kind off : ℕ) (h : R.Perms)
    (σ : DecoSel R R.Perms) (hσ : NoDupRef σ) (hl : DecoSel.len P σ = (R.signature.input k).length) :
    (occBlockProgram T LB Gl code couponOut leaf mI).run (env, (kind, rootAt q (.occ k), v, off, h, σ.tokens)) =
      resF code hr (eraseDecorated P) (decoAlg P D) couponOut HoutO T leaf HO X carries isIslandC islandH
        DecoSel.tokens y (.occ k) v off h σ := by
  have ht : tokAt env.1.1.1 (rootAt q (.occ k)) = (0, k.val, (0, false), (0, false)) := by
    rw [hB.toks, tokAt_root_eq hs]; rfl
  have hin : inK (R := R) k.val = (R.signature.input k).length := by simp [inK, k.isLt]
  have hsu : denPrefix env.2.1.1.1 env.2.1.1.2.1 σ.tokens (List.range (min (inK (R := R) k.val) mI)) =
      DecoSel.den P D σ := by
    rw [hin, Nat.min_eq_left (hmI k), denPrefix_env hB σ hσ, den_full P D σ hl]
  have hlen : (DecoSel.den P D σ).length ≤ mI := by rw [← DecoSel.len_eq P D σ, hl]; exact hmI k
  have hy : (yseg y v (CExpr.occ (S := R.signature) k)).head? = y[v]? :=
    head?_yseg y v _ (Nat.le_refl 1)
  rw [occBlockProgram_run]
  dsimp only
  rw [ht]
  dsimp only
  rw [hsu, occTabProgram_run code T LB couponOut leaf mI _ _ _ _ hlen, hB.vars]
  unfold resF occVal
  simp only [k.isLt, ↓reduceDIte, Fin.eta]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext col
    simp only [evalOI, hy]
    cases y[v]?.bind (Expr.decodePerm code) <;> rfl
  · simp only [outO, topC, hy]
    rw [show (decoAlg P D).den ((decoAlg P D).move h σ) = SelWord.move h (DecoSel.den P D σ) from
      DecoSel.den_move P D h σ]
    rfl

/-- **The block at a reader reads the evaluator.** -/
theorem rdBlock_ok (hB : EnvBase T Gl code y c P D lens vals Ks env) {a : Fin R.letters} {q v : ℕ}
    (hs : SubAt c 0 0 (CExpr.read (S := R.signature) a) q v) (kind off : ℕ) (h : R.Perms) (σ : DecoSel R R.Perms) (hσ : NoDupRef σ)
    (hl : DecoSel.len P σ = 1) :
    (rdBlockProgram T LB Gl leaf).run (env, (kind, rootAt q (CExpr.read (S := R.signature) a), v, off, h, σ.tokens)) =
      resF code hr (eraseDecorated P) (decoAlg P D) couponOut HoutO T leaf HO X carries isIslandC islandH
        DecoSel.tokens y (CExpr.read (S := R.signature) a) v off h σ := by
  have ht : tokAt env.1.1.1 (rootAt q (CExpr.read (S := R.signature) a)) = (1, a.val, (0, false), (0, false)) := by
    rw [hB.toks, tokAt_root_eq hs]; rfl
  have hsu : denPrefix env.2.1.1.1 env.2.1.1.2.1 σ.tokens [0] = DecoSel.den P D σ := by
    rw [show [0] = List.range 1 from rfl, denPrefix_env hB σ hσ, den_full P D σ hl]
  have hlen : (DecoSel.den P D σ).length ≤ 1 := by rw [← DecoSel.len_eq P D σ, hl]
  have hy : (yseg y v (CExpr.read (S := R.signature) a)).head? = y[v]? :=
    head?_yseg y v _ (Nat.le_refl 1)
  rw [rdBlockProgram_run]
  dsimp only
  rw [ht]
  dsimp only
  rw [hsu, rdTabProgram_run T LB leaf _ _ _ _ hlen, hB.vars]
  unfold resF rdVal
  simp only [a.isLt, ↓reduceDIte, Fin.eta]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext col
    simp only [evalOI, hy]
    cases y[v]? <;> rfl
  · simp only [outO, hy]
    cases y[v]? with
    | none => rfl
    | some t =>
        by_cases ht : t.val < R.readerCount a
        · simp only [ht, ↓reduceDIte]
          rfl
        · simp only [ht, ↓reduceDIte]
          rfl

/-- The root of a reader layer of `ls` at `q` lies `ls.length` tokens after `q`. -/
theorem rootAt_select (q : ℕ) (ls : List (Fin R.letters)) :
    rootAt q (CExpr.select (S := R.signature) ls) = q + ls.length := by
  simp [rootAt, CExpr.tokens]

omit [CommGroup Λ] in
/-- The letters of a reader layer read off its tokens. -/
theorem layer_eq {ls : List (Fin R.letters)} {q v : ℕ} (hs : SubAt c 0 0 (CExpr.select (S := R.signature) ls) q v) :
    ((c.tokens.drop (q + 1)).take ls.length).filterMap (fun t => letterOf? (R := R) t.2.1) = ls := by
  obtain ⟨pre, post, e, hl⟩ := toks_decomp c hs
  have e2 : c.tokens.drop (q + 1) = ls.map SymPlGH.Record.Direct.CExpr.letterTok ++ post := by
    rw [e, ← hl, List.append_assoc, List.drop_append]
    simp [CExpr.tokens]
  rw [e2, List.take_left' (by simp)]
  exact letters_letterToks ls

/-- **The block at a reader layer reads the evaluator.** -/
theorem selBlock_ok (hB : EnvBase T Gl code y c P D lens vals Ks env) {ls : List (Fin R.letters)} {q v : ℕ}
    (hs : SubAt c 0 0 (CExpr.select (S := R.signature) ls) q v) (kind off : ℕ) (h : R.Perms)
    (σ : DecoSel R R.Perms) (hσ : NoDupRef σ) (hl : DecoSel.len P σ = ls.length) :
    (selBlockProgram T LB Gl leaf).run (env, (kind, rootAt q (CExpr.select (S := R.signature) ls), v, off, h, σ.tokens)) =
      resF code hr (eraseDecorated P) (decoAlg P D) couponOut HoutO T leaf HO X carries isIslandC islandH
        DecoSel.tokens y (CExpr.select (S := R.signature) ls) v off h σ := by
  have hls : selLsF T Gl (env, (kind, rootAt q (CExpr.select (S := R.signature) ls), v, off, h, σ.tokens)) = ls := by
    unfold selLsF
    dsimp only
    rw [hB.recs, recAt_root code (eraseDecorated P) y c hs, hB.toks]
    show ((c.tokens.drop (q + 1)).take (rootAt q (CExpr.select (S := R.signature) ls) - q)).filterMap _ = ls
    rw [rootAt_select, Nat.add_sub_cancel_left]
    exact layer_eq hs
  have hden := den_full P D σ hl
  have hsu : (DecoSel.den P D σ).length ≤ ls.length := by rw [← DecoSel.len_eq P D σ, hl]
  have hys : (y.drop v).take ls.length = yseg y v (CExpr.select (S := R.signature) ls) := by
    simp [yseg, nVars, CExpr.varKinds]
  rw [selBlockProgram_run]
  dsimp only
  rw [hls, hB.vars, denPrefix_env hB σ hσ, hden, hys]
  unfold resF
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext col
    have e1 := selCol_eq T couponOut carries leaf h ls (yseg y v (CExpr.select (S := R.signature) ls))
      (DecoSel.den P D σ)
    rw [selCol_trips T leaf h ls _ _ hsu] at e1
    simp only [evalOI]
    revert e1
    rcases readsLabels ls (yseg y v (CExpr.select (S := R.signature) ls)) with _ | ℓ
    · intro e1
      simp only [Option.map_none] at e1
      split_ifs at e1 ⊢
      rfl
    · intro e1
      simp only [Option.map_some] at e1
      split_ifs at e1 ⊢
      exact congrFun (Option.some.inj e1).symm col
  · have hw : (SelWord.move h (DecoSel.den P D σ)).length = ls.length := by
      rw [length_selMove, ← DecoSel.len_eq P D σ, hl]
    simp only [outO]
    rw [show (decoAlg P D).den ((decoAlg P D).move h σ) = SelWord.move h (DecoSel.den P D σ) from
      DecoSel.den_move P D h σ]
    unfold selOutF
    rw [← selLetters_eq couponOut ls]
    rcases readsLabels ls (yseg y v (CExpr.select (S := R.signature) ls)) with _ | ℓ
    · rfl
    · simp only [Option.map_some]
      rw [outSel_readsOn couponOut ls ℓ (SelWord.move h (DecoSel.den P D σ)),
        List.drop_eq_nil_of_le (by omega)]
      rfl

/-- **The block at an occurrence read at its output reads the evaluator.** -/
theorem orBlock_ok (hB : EnvBase T Gl code y c P D lens vals Ks env)
    (hmI : ∀ k, (R.signature.input k).length ≤ mI) (hmO : ∀ k, (R.signature.output k).length ≤ mO)
    {k : Fin R.signature.coupons} {ls : List (Fin R.letters)} {q v : ℕ}
    (hs : SubAt c 0 0 (.comp (.occ k) (.select ls)) q v) (hcar : carries k = false)
    (hisl : isIslandC (.comp (.occ k) (.select ls)) = false) (kind off : ℕ) (h : R.Perms) (σ : DecoSel R R.Perms)
    (hσ : NoDupRef σ) (hl : DecoSel.len P σ = (R.signature.input k).length) :
    (orBlockProgram T LB Gl code hr couponOut leaf X mI mO).run
        (env, (kind, rootAt q (.comp (.occ k) (.select ls)), v, off, h, σ.tokens)) =
      resF code hr (eraseDecorated P) (decoAlg P D) couponOut HoutO T leaf HO X carries isIslandC islandH
        DecoSel.tokens y (.comp (.occ k) (.select ls)) v off h σ := by
  have hsf : SubAt c 0 0 (CExpr.occ k) q v := SubAt.compL hs
  have hsg : SubAt c 0 0 (CExpr.select (S := R.signature) ls) (q + 1) (v + 1) := SubAt.compR hs
  have hp : rootAt q (CExpr.comp (.occ k) (.select ls)) - 1 = rootAt (q + 1) (CExpr.select (S := R.signature) ls) :=
    (rootAt_comp_g q (CExpr.occ k) (CExpr.select ls)).symm
  have hstart : (recAt env.1.1.2 (rootAt (q + 1) (CExpr.select (S := R.signature) ls))).1 = q + 1 := by
    rw [hB.recs, recAt_root code (eraseDecorated P) y c hsg]
    rfl
  have hk : orKF T Gl (env, (kind, rootAt q (.comp (.occ k) (.select ls)), v, off, h, σ.tokens)) = k.val := by
    unfold orKF
    dsimp only
    rw [hp, hstart, Nat.add_sub_cancel, hB.toks]
    have := tokAt_root_eq hsf
    rw [show rootAt q (CExpr.occ k) = q from by simp [rootAt, CExpr.tokens]] at this
    rw [this]
    rfl
  have hls : orLsF T Gl (env, (kind, rootAt q (.comp (.occ k) (.select ls)), v, off, h, σ.tokens)) = ls := by
    unfold orLsF
    dsimp only
    rw [hp, hstart, hB.toks, rootAt_select, Nat.add_sub_cancel_left]
    exact layer_eq hsg
  have hin : inK (R := R) k.val = (R.signature.input k).length := by simp [inK, k.isLt]
  have hsu : denPrefix env.2.1.1.1 env.2.1.1.2.1 σ.tokens (List.range (min (inK (R := R) k.val) mI)) =
      DecoSel.den P D σ := by
    rw [hin, Nat.min_eq_left (hmI k), denPrefix_env hB σ hσ, den_full P D σ hl]
  have hlen : (DecoSel.den P D σ).length ≤ mI := by rw [← DecoSel.len_eq P D σ, hl]; exact hmI k
  have hnv : nVars (CExpr.comp (.occ k) (.select ls)) = ls.length + 1 := by
    simp [nVars, CExpr.varKinds]
  have hys : (y.drop v).take (ls.length + 1) = yseg y v (CExpr.comp (.occ k) (.select ls)) := by
    rw [yseg, hnv]
  have hy : (yseg y v (CExpr.comp (.occ k) (.select ls))).head? = y[v]? :=
    head?_yseg y v _ (by rw [hnv]; omega)
  rw [orBlockProgram_run]
  dsimp only
  rw [hls, hk, hsu, hB.vars, hys, occTabProgram_run code T LB couponOut leaf mI _ _ _ _ hlen]
  unfold resF
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext col
    have hocc : occReadNode carries (CExpr.occ k) (CExpr.select ls) = true := by simp [occReadNode, hcar]
    simp only [evalOI, hisl, hocc, Bool.false_eq_true, ↓reduceIte]
    refine Eq.trans ?_ (leafC_den code hr (eraseDecorated P) T leaf X (decoAlg P D) _ _ h σ col).symm
    split_ifs with hm
    · rw [orcTabProgram_run code hr T LB leaf X mI mO k.isLt hm
        (by rw [← hys, List.length_take]; omega) h hlen]
      simp only [orcVal, k.isLt, ↓reduceDIte, Fin.eta]
      rfl
    · have hne : ls ≠ R.signature.output k := by
        intro he
        have := hmO k
        rw [← he] at this
        omega
      exact (leafC_occSel_none code hr T leaf X (eraseDecorated P) (SelAlg.explicit R) k ls hne _ h _ col).symm
  · have hhead : ((yseg y v (CExpr.comp (.occ k) (.select ls))).take 1).head? = y[v]? := by
      rw [List.head?_take]
      simpa using hy
    simp only [outO, nVars, CExpr.varKinds, List.length_singleton, topC, hhead]
    simp only [occVal, k.isLt, ↓reduceDIte, Fin.eta]
    rw [show (decoAlg P D).den ((decoAlg P D).move h σ) = SelWord.move h (DecoSel.den P D σ) from
      DecoSel.den_move P D h σ]
    unfold selOutF
    rw [← selLetters_eq couponOut ls]
    rcases readsLabels ls ((yseg y v (CExpr.comp (.occ k) (.select ls))).drop 1) with _ | ℓ
    · rfl
    · simp only [Option.map_some]
      rw [(decoAlg P D).den_lit]
      conv_rhs => rw [outSel_readsOn couponOut ls ℓ]
      rfl

end Blocks

end SymPlGH.Evaluation.Odd.Record.EvenProg
