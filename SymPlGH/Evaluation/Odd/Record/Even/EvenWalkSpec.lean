module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkModel
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIdFold

/-!
# The walk computes the evaluator

See Section 12. Given, at the
token of the root of every subterm of a compressed expression `c`, the data of the subterm (`WalkLayout`: its tag,
the first token of its second arm, the number of variables and the input length of its first arm, the top label of its
second arm, the island and occurrence tests), the entries and outputs of the blocks (`WalkLeaves`), and the term
operations on an encoding of the selected words (`WalkOps`), the walk of `wStep` returns, after `stepsO` steps of the
output-only walk, the output selected word and the number of word nodes of every subterm (`walk_out`), and after
`stepsF` steps of the walk the column of entries of `evalOI`, the output selected word at the moved input and the
number of word nodes (`walk_full`).

The first arm of a tensor product is visited moved by the twist times the top label of the second arm and cut to its
input; its output is then read at that moved and cut input, which is the output that `outO` reads at the moved input
cut and moved, since moves commute with cuts (`WalkOps.take_move`, `WalkOps.drop_move`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion CToken readsOn)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section Spec

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  (ws : SymPlGH.Record.Direct.WordProgram) (A : SelAlg R)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (HoutO : CExpr R.signature → ℕ → A.Sel → A.Sel)
  (T : EvenTables M hsize Λ val)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (HO : CExpr R.signature → ℕ → R.Perms → A.Sel → Fin M.blocks → T.Entry)
  (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
  (isIslandC : CExpr R.signature → Bool)
  (islandH : CExpr R.signature → List (Fin d) → ℕ → A.Sel → A.Sel → Fin M.blocks → T.Entry)
  {St : Type} (enc : A.Sel → St) (Inv : A.Sel → Prop) (y : List (Fin d))

/-- The composite of a column with the columns of the second arm. -/
def compCol (x y : Fin M.blocks → T.Entry) : Fin M.blocks → T.Entry := fun col => T.compE (x col) y

/-- **The result of the walk at a subterm**: the column of `evalOI`, the output at the moved input and the number of
word nodes (the offset of the oracle after the subterm). -/
def resF (s : CExpr R.signature) (v off : ℕ) (h : R.Perms) (σ : A.Sel) : (Fin M.blocks → T.Entry) × St × ℕ :=
  (fun col => evalOI code hr ws A couponOut HoutO T leaf HO X carries isIslandC islandH s (yseg y v s) off h σ col,
    enc (outO code ws A couponOut HoutO s (yseg y v s) off (A.move h σ)), nWord s)

/-- **The result of the output-only walk at a subterm**: no entries, the output and the number of word nodes. -/
def resO (s : CExpr R.signature) (v off : ℕ) (τ : A.Sel) : (Fin M.blocks → T.Entry) × St × ℕ :=
  (noneCol T, enc (outO code ws A couponOut HoutO s (yseg y v s) off τ), nWord s)

/-- A node read as one block by the walk: not a composite or tensor product, or an occurrence read at its output
that is not an island core. -/
def BlockF : CExpr R.signature → Prop
  | .comp f g => isIslandC (.comp f g) = false ∧ occReadNode carries f g = true
  | .tensor _ _ => False
  | _ => True

/-- A node read as one block by the output-only walk: not a composite or tensor product. -/
def LeafO : CExpr R.signature → Prop
  | .comp _ _ => False
  | .tensor _ _ => False
  | _ => True

variable (tag : ℕ → ℕ) (start nV iL : ℕ → ℕ) (topR : ℕ → R.Perms) (island occR : ℕ → Bool)
  (leafR : ℕ → ℕ → ℕ → R.Perms → St → (Fin M.blocks → T.Entry) × St × ℕ)
  (leafO : ℕ → ℕ → ℕ → St → (Fin M.blocks → T.Entry) × St × ℕ)
  (islandCol : ℕ → ℕ → ℕ → R.Perms → St → St → Fin M.blocks → T.Entry)
  (tk dr : St → ℕ → St) (mv : R.Perms → St → St) (ct : St → St → St) (c : CExpr R.signature)

/-- **The data of the subterms at the tokens of their roots.** -/
structure WalkLayout : Prop where
  tag_comp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → tag (rootAt q (.comp f g)) = 8
  tag_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → tag (rootAt q (.tensor f g)) = 9
  tag_leaf : ∀ s q v, SubAt c 0 0 s q v → LeafO s → tag (rootAt q s) ≠ 8 ∧ tag (rootAt q s) ≠ 9
  start_comp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → start (rootAt q (.comp f g) - 1) = q + f.tokens.length
  start_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v →
    start (rootAt q (.tensor f g) - 1) = q + f.tokens.length
  nV_comp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → nV (rootAt q f) = nVars f
  nV_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → nV (rootAt q f) = nVars f
  iL_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → iL (rootAt q f) = inLen ws f
  top_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v →
    topR (rootAt q (.tensor f g) - 1) = topC code g (yseg y (v + nVars f) g)
  island_comp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → island (rootAt q (.comp f g)) = isIslandC (.comp f g)
  occ_comp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → occR (rootAt q (.comp f g)) = occReadNode carries f g

variable (C : CExpr R.signature → List (Fin d) → ℕ → R.Perms → A.Sel → Prop)
  (C' : CExpr R.signature → List (Fin d) → ℕ → A.Sel → Prop)

/-- **The blocks read by the leaf functions.** -/
structure WalkLeaves : Prop where
  leafF : ∀ s q v, SubAt c 0 0 s q v → BlockF carries isIslandC s → ∀ off h σ, Inv σ → C s (yseg y v s) off h σ →
    leafR (rootAt q s) v off h (enc σ) =
      resF code hr ws A couponOut HoutO T leaf HO X carries isIslandC islandH enc y s v off h σ
  leafO : ∀ s q v, SubAt c 0 0 s q v → LeafO s → ∀ off τ, Inv τ → C' s (yseg y v s) off τ →
    leafO (rootAt q s) v off (enc τ) = resO code ws A couponOut HoutO T enc y s v off τ
  island : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → isIslandC (.comp f g) = true → ∀ off h σ, Inv σ →
    islandCol (rootAt q (.comp f g)) v off h (enc σ)
        (enc (outO code ws A couponOut HoutO (.comp f g) (yseg y v (.comp f g)) off (A.move h σ))) =
      fun col => islandH (.comp f g) (yseg y v (.comp f g)) off σ
        (outO code ws A couponOut HoutO (.comp f g) (yseg y v (.comp f g)) off (A.move h σ)) col

/-- **The term operations on the encoding.** -/
structure WalkOps : Prop where
  tk_enc : ∀ σ n, Inv σ → tk (enc σ) n = enc (A.take n σ)
  dr_enc : ∀ σ n, Inv σ → dr (enc σ) n = enc (A.drop n σ)
  mv_enc : ∀ h σ, Inv σ → mv h (enc σ) = enc (A.move h σ)
  ct_enc : ∀ a b, Inv a → Inv b → ct (enc a) (enc b) = enc (A.cat a b)
  inv_take : ∀ n σ, Inv σ → Inv (A.take n σ)
  inv_drop : ∀ n σ, Inv σ → Inv (A.drop n σ)
  inv_move : ∀ h σ, Inv σ → Inv (A.move h σ)
  inv_cat : ∀ a b, Inv a → Inv b → Inv (A.cat a b)
  inv_lit : ∀ s, Inv (A.lit s)
  inv_out : ∀ c' off σ, Inv σ → Inv (HoutO c' off σ)
  take_move : ∀ n h σ, A.take n (A.move h σ) = A.move h (A.take n σ)
  drop_move : ∀ n h σ, A.drop n (A.move h σ) = A.move h (A.drop n σ)
  move_move : ∀ a b σ, A.move a (A.move b σ) = A.move (a * b) σ
  move_one : ∀ σ, A.move 1 σ = σ

variable {code ws A couponOut HoutO enc Inv tk dr mv ct}

/-- The outputs keep the invariant of the terms. -/
theorem inv_outO (ops : WalkOps A HoutO enc Inv tk dr mv ct) :
    ∀ (s : CExpr R.signature) (y : List (Fin d)) (off : ℕ) (τ : A.Sel), Inv τ →
      Inv (outO code ws A couponOut HoutO s y off τ)
  | .occ _, _, _, _, _ => ops.inv_lit _
  | .read _, y, _, _, _ => by
      simp only [outO]
      split
      · split_ifs
        · exact ops.inv_lit _
        · exact ops.inv_lit _
      · exact ops.inv_lit _
  | .select _, y, _, _, _ => by
      simp only [outO]
      split
      · exact ops.inv_lit _
      · exact ops.inv_lit _
  | .table _ _ _, _, _, _, h => ops.inv_out _ _ _ h
  | .identity _, _, _, _, h => ops.inv_out _ _ _ h
  | .cup _, _, _, _, h => ops.inv_out _ _ _ h
  | .cap _, _, _, _, h => ops.inv_out _ _ _ h
  | .comp f g, y, off, τ, h => by
      simp only [outO]
      exact inv_outO ops g _ _ _ (inv_outO ops f _ _ _ h)
  | .tensor f g, y, off, τ, h => by
      simp only [outO]
      exact ops.inv_cat _ _ (inv_outO ops f _ _ _ (ops.inv_move _ _ (ops.inv_take _ _ h)))
        (inv_outO ops g _ _ _ (ops.inv_drop _ _ h))

/-! ## The runs of the walk -/

variable {hr T leaf HO X carries isIslandC islandH y tag start nV iL topR island occR leafR leafO islandCol c C C'}

/-- The walk step with all its data. -/
local notation "WS" => wStep tag start nV iL topR island occR leafR leafO islandCol tk dr mv ct (compCol T)
  (tensCol T) (noneCol T)

/-- **The output-only walk of a subterm returns its output selected word and its number of word nodes.** -/
theorem walk_out (lay : WalkLayout code ws carries isIslandC y tag start nV iL topR island occR c)
    (lv : WalkLeaves code hr ws A couponOut HoutO T leaf HO X carries isIslandC islandH enc Inv y leafR leafO
      islandCol c C C')
    (ops : WalkOps A HoutO enc Inv tk dr mv ct) :
    ∀ (s : CExpr R.signature) (q v : ℕ), SubAt c 0 0 s q v → ∀ (off : ℕ) (h₀ : R.Perms) (τ : A.Sel)
      (K : List (WFrame R.Perms St)) (Rs : List (WRes (Fin M.blocks → T.Entry) St)), Inv τ →
      FlowOut code ws A couponOut HoutO C' s (yseg y v s) off τ →
      WS^[stepsO s] ((5, rootAt q s, v, off, h₀, enc τ) :: K, Rs) =
        (K, resO code ws A couponOut HoutO T enc y s v off τ :: Rs) := by
  intro s
  induction s with
  | comp f g ihf ihg =>
      intro q v hs off h₀ τ K Rs hτ hfl
      have hf := SubAt.compL hs
      have hg := SubAt.compR hs
      have hfl' : FlowOut code ws A couponOut HoutO C' f (yseg y v f) off τ ∧
          FlowOut code ws A couponOut HoutO C' g (yseg y (v + nVars f) g) (off + nWord f)
            (outO code ws A couponOut HoutO f (yseg y v f) off τ) := by
        have := hfl
        simp only [FlowOut] at this
        rwa [yseg_comp_left, yseg_comp_right] at this
      have e : stepsO (CExpr.comp f g) = 1 + (stepsO g + (1 + (stepsO f + 1))) := by simp only [stepsO]; omega
      rw [e, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
        Function.iterate_add_apply, Function.iterate_one,
        step_visitO_comp (lay.tag_comp f g q v hs), lay.start_comp f g q v hs,
        show q + f.tokens.length - 1 = rootAt q f from rfl, ihf q v hf off h₀ τ _ Rs hτ hfl'.1, step_compMidO,
        lay.start_comp f g q v hs, show q + f.tokens.length - 1 = rootAt q f from rfl, lay.nV_comp f g q v hs,
        ← rootAt_comp_g]
      simp only [resO]
      rw [ihg (q + f.tokens.length) (v + nVars f) hg _ h₀ _ _ _ (inv_outO ops f _ _ _ hτ) hfl'.2, step_compEndO]
      simp only [resO, outO, nWord, yseg_comp_left, yseg_comp_right]
  | tensor f g ihf ihg =>
      intro q v hs off h₀ τ K Rs hτ hfl
      have hf := SubAt.tens_l hs
      have hg := SubAt.tens_r hs
      have hfl' : FlowOut code ws A couponOut HoutO C' f (yseg y v f) off
            (A.move (topC code g (yseg y (v + nVars f) g)) (A.take (inLen ws f) τ)) ∧
          FlowOut code ws A couponOut HoutO C' g (yseg y (v + nVars f) g) (off + nWord f)
            (A.drop (inLen ws f) τ) := by
        have := hfl
        simp only [FlowOut] at this
        rwa [yseg_tensor_left, yseg_tensor_right] at this
      have e : stepsO (CExpr.tensor f g) = 1 + (stepsO g + (1 + (stepsO f + 1))) := by simp only [stepsO]; omega
      have hτ1 : Inv (A.move (topC code g (yseg y (v + nVars f) g)) (A.take (inLen ws f) τ)) :=
        ops.inv_move _ _ (ops.inv_take _ _ hτ)
      rw [e, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
        Function.iterate_add_apply, Function.iterate_one,
        step_visitO_tensor (lay.tag_tensor f g q v hs), lay.start_tensor f g q v hs,
        show q + f.tokens.length - 1 = rootAt q f from rfl, lay.iL_tensor f g q v hs, lay.top_tensor f g q v hs,
        ops.tk_enc τ _ hτ, ops.mv_enc _ _ (ops.inv_take _ _ hτ), ihf q v hf off h₀ _ _ Rs hτ1 hfl'.1, step_tensMidO,
        lay.start_tensor f g q v hs, show q + f.tokens.length - 1 = rootAt q f from rfl, lay.nV_tensor f g q v hs,
        lay.iL_tensor f g q v hs, ← rootAt_tensor_g, ops.dr_enc τ _ hτ]
      simp only [resO]
      rw [ihg (q + f.tokens.length) (v + nVars f) hg _ h₀ _ _ _ (ops.inv_drop _ _ hτ) hfl'.2, step_tensEndO]
      simp only [resO, outO, nWord, yseg_tensor_left, yseg_tensor_right]
      rw [ops.ct_enc _ _ (inv_outO ops f _ _ _ hτ1) (inv_outO ops g _ _ _ (ops.inv_drop _ _ hτ))]
  | occ k =>
      intro q v hs off h₀ τ K Rs hτ hfl
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs trivial
      rw [show stepsO (CExpr.occ k : CExpr R.signature) = 1 from rfl, Function.iterate_one, step_visitO_leaf h8 h9,
        lv.leafO _ q v hs trivial off τ hτ hfl]
  | read a =>
      intro q v hs off h₀ τ K Rs hτ hfl
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs trivial
      rw [show stepsO (CExpr.read a : CExpr R.signature) = 1 from rfl, Function.iterate_one, step_visitO_leaf h8 h9,
        lv.leafO _ q v hs trivial off τ hτ hfl]
  | table l s t =>
      intro q v hs off h₀ τ K Rs hτ hfl
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs trivial
      rw [show stepsO (CExpr.table l s t : CExpr R.signature) = 1 from rfl, Function.iterate_one,
        step_visitO_leaf h8 h9, lv.leafO _ q v hs trivial off τ hτ hfl]
  | identity w =>
      intro q v hs off h₀ τ K Rs hτ hfl
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs trivial
      rw [show stepsO (CExpr.identity w : CExpr R.signature) = 1 from rfl, Function.iterate_one,
        step_visitO_leaf h8 h9, lv.leafO _ q v hs trivial off τ hτ hfl]
  | cup w =>
      intro q v hs off h₀ τ K Rs hτ hfl
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs trivial
      rw [show stepsO (CExpr.cup w : CExpr R.signature) = 1 from rfl, Function.iterate_one, step_visitO_leaf h8 h9,
        lv.leafO _ q v hs trivial off τ hτ hfl]
  | cap w =>
      intro q v hs off h₀ τ K Rs hτ hfl
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs trivial
      rw [show stepsO (CExpr.cap w : CExpr R.signature) = 1 from rfl, Function.iterate_one, step_visitO_leaf h8 h9,
        lv.leafO _ q v hs trivial off τ hτ hfl]
  | select ls =>
      intro q v hs off h₀ τ K Rs hτ hfl
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs trivial
      rw [show stepsO (CExpr.select ls : CExpr R.signature) = 1 from rfl, Function.iterate_one,
        step_visitO_leaf h8 h9, lv.leafO _ q v hs trivial off τ hτ hfl]

/-- **The walk of a subterm returns its column of entries, its output at the moved input and its number of turn
slots** (Lemma 14.37). -/
theorem walk_full (lay : WalkLayout code ws carries isIslandC y tag start nV iL topR island occR c)
    (lv : WalkLeaves code hr ws A couponOut HoutO T leaf HO X carries isIslandC islandH enc Inv y leafR leafO
      islandCol c C C')
    (ops : WalkOps A HoutO enc Inv tk dr mv ct) :
    ∀ (s : CExpr R.signature) (q v : ℕ), SubAt c 0 0 s q v → ∀ (off : ℕ) (h : R.Perms) (σ : A.Sel)
      (K : List (WFrame R.Perms St)) (Rs : List (WRes (Fin M.blocks → T.Entry) St)), Inv σ →
      FlowI code ws A couponOut HoutO carries isIslandC C' C s (yseg y v s) off h σ →
      WS^[stepsF isIslandC carries s] ((0, rootAt q s, v, off, h, enc σ) :: K, Rs) =
        (K, resF code hr ws A couponOut HoutO T leaf HO X carries isIslandC islandH enc y s v off h σ :: Rs) := by
  intro s
  induction s with
  | comp f g ihf ihg =>
      intro q v hs off h σ K Rs hσ hfl
      have hf := SubAt.compL hs
      have hg := SubAt.compR hs
      have h8 := lay.tag_comp f g q v hs
      by_cases hI : isIslandC (CExpr.comp f g) = true
      · have hflO : FlowOut code ws A couponOut HoutO C' (CExpr.comp f g) (yseg y v (CExpr.comp f g)) off
            (A.move h σ) := by
          have := hfl
          simp only [FlowI, hI, ↓reduceIte] at this
          exact this
        have e : stepsF isIslandC carries (CExpr.comp f g) = 1 + (stepsO (CExpr.comp f g) + 1) := by
          simp only [stepsF, hI, ↓reduceIte]
          omega
        rw [e, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
          step_visit_island h8 (by rw [lay.island_comp f g q v hs]; exact hI), ops.mv_enc h σ hσ,
          walk_out lay lv ops (CExpr.comp f g) q v hs off 1 (A.move h σ) _ Rs (ops.inv_move h σ hσ) hflO,
          step_islandEnd]
        simp only [resO, resF]
        rw [lv.island f g q v hs hI off h σ hσ]
        simp only [evalOI, hI, ↓reduceIte]
      · have hI' : isIslandC (CExpr.comp f g) = false := by simpa using hI
        by_cases hO : occReadNode carries f g = true
        · have hC : C (CExpr.comp f g) (yseg y v (CExpr.comp f g)) off h σ := by
            have := hfl
            simp only [FlowI, hI', hO, Bool.false_eq_true, ↓reduceIte] at this
            exact this
          rw [show stepsF isIslandC carries (CExpr.comp f g) = 1 by simp [stepsF, hI', hO], Function.iterate_one,
            step_visit_block (fun _ => ⟨by rw [lay.island_comp f g q v hs]; exact hI',
              by rw [lay.occ_comp f g q v hs]; exact hO⟩) (by rw [h8]; decide),
            lv.leafF _ q v hs ⟨hI', hO⟩ off h σ hσ hC]
        · have hO' : occReadNode carries f g = false := by simpa using hO
          have hfl' : FlowI code ws A couponOut HoutO carries isIslandC C' C f (yseg y v f) off h σ ∧
              FlowI code ws A couponOut HoutO carries isIslandC C' C g (yseg y (v + nVars f) g)
                (off + nWord f) 1 (outO code ws A couponOut HoutO f (yseg y v f) off (A.move h σ)) := by
            have := hfl
            simp only [FlowI, hI', hO', Bool.false_eq_true, ↓reduceIte] at this
            rwa [yseg_comp_left, yseg_comp_right] at this
          have e : stepsF isIslandC carries (CExpr.comp f g) =
              1 + (stepsF isIslandC carries g + (1 + (stepsF isIslandC carries f + 1))) := by
            simp only [stepsF, hI', hO', Bool.false_eq_true, ↓reduceIte]
            omega
          have hσg := inv_outO (code := code) (ws := ws) (couponOut := couponOut) ops f (yseg y v f) off _
            (ops.inv_move h σ hσ)
          rw [e, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
            Function.iterate_add_apply, Function.iterate_one,
            step_visit_comp h8 (by rw [lay.island_comp f g q v hs]; exact hI')
              (by rw [lay.occ_comp f g q v hs]; exact hO'), lay.start_comp f g q v hs,
            show q + f.tokens.length - 1 = rootAt q f from rfl, ihf q v hf off h σ _ Rs hσ hfl'.1, step_compMid,
            lay.start_comp f g q v hs, show q + f.tokens.length - 1 = rootAt q f from rfl, lay.nV_comp f g q v hs,
            ← rootAt_comp_g]
          simp only [resF]
          rw [ihg (q + f.tokens.length) (v + nVars f) hg _ 1 _ _ _ hσg hfl'.2, step_compEnd]
          simp only [resF, outO, nWord, yseg_comp_left, yseg_comp_right, ops.move_one]
          unfold compCol
          simp only [evalOI, hI', hO', Bool.false_eq_true, ↓reduceIte, yseg_comp_left, yseg_comp_right]
  | tensor f g ihf ihg =>
      intro q v hs off h σ K Rs hσ hfl
      have hf := SubAt.tens_l hs
      have hg := SubAt.tens_r hs
      have hfl' : FlowI code ws A couponOut HoutO carries isIslandC C' C f (yseg y v f) off
            (topC code g (yseg y (v + nVars f) g) * h) (A.take (inLen ws f) σ) ∧
          FlowI code ws A couponOut HoutO carries isIslandC C' C g (yseg y (v + nVars f) g) (off + nWord f) h
            (A.drop (inLen ws f) σ) := by
        have := hfl
        simp only [FlowI] at this
        rwa [yseg_tensor_left, yseg_tensor_right] at this
      have e : stepsF isIslandC carries (CExpr.tensor f g) =
          1 + (stepsF isIslandC carries g + (1 + (stepsF isIslandC carries f + 1))) := by
        simp only [stepsF]
        omega
      have hσ1 := ops.inv_take (inLen ws f) σ hσ
      have hσ2 := ops.inv_drop (inLen ws f) σ hσ
      rw [e, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
        Function.iterate_add_apply, Function.iterate_one,
        step_visit_tensor (lay.tag_tensor f g q v hs), lay.start_tensor f g q v hs,
        show q + f.tokens.length - 1 = rootAt q f from rfl, lay.iL_tensor f g q v hs, lay.top_tensor f g q v hs,
        ops.tk_enc σ _ hσ, ihf q v hf off _ _ _ Rs hσ1 hfl'.1, step_tensMid,
        lay.start_tensor f g q v hs, show q + f.tokens.length - 1 = rootAt q f from rfl, lay.nV_tensor f g q v hs,
        lay.iL_tensor f g q v hs, ← rootAt_tensor_g, ops.dr_enc σ _ hσ]
      simp only [resF]
      rw [ihg (q + f.tokens.length) (v + nVars f) hg _ h _ _ _ hσ2 hfl'.2, step_tensEnd]
      simp only [resF, outO, nWord, yseg_tensor_left, yseg_tensor_right]
      rw [ops.ct_enc _ _ (inv_outO ops f _ _ _ (ops.inv_move _ _ hσ1)) (inv_outO ops g _ _ _ (ops.inv_move _ _ hσ2)),
        ops.take_move, ops.move_move, ops.drop_move]
      unfold tensCol
      simp only [evalOI, yseg_tensor_left, yseg_tensor_right]
  | occ k =>
      intro q v hs off h σ K Rs hσ hfl
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs trivial
      rw [show stepsF isIslandC carries (CExpr.occ k : CExpr R.signature) = 1 from rfl, Function.iterate_one,
        step_visit_block (fun e => absurd e h8) h9, lv.leafF _ q v hs trivial off h σ hσ hfl]
  | read a =>
      intro q v hs off h σ K Rs hσ hfl
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs trivial
      rw [show stepsF isIslandC carries (CExpr.read a : CExpr R.signature) = 1 from rfl, Function.iterate_one,
        step_visit_block (fun e => absurd e h8) h9, lv.leafF _ q v hs trivial off h σ hσ hfl]
  | table l s t =>
      intro q v hs off h σ K Rs hσ hfl
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs trivial
      rw [show stepsF isIslandC carries (CExpr.table l s t : CExpr R.signature) = 1 from rfl, Function.iterate_one,
        step_visit_block (fun e => absurd e h8) h9, lv.leafF _ q v hs trivial off h σ hσ hfl]
  | identity w =>
      intro q v hs off h σ K Rs hσ hfl
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs trivial
      rw [show stepsF isIslandC carries (CExpr.identity w : CExpr R.signature) = 1 from rfl, Function.iterate_one,
        step_visit_block (fun e => absurd e h8) h9, lv.leafF _ q v hs trivial off h σ hσ hfl]
  | cup w =>
      intro q v hs off h σ K Rs hσ hfl
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs trivial
      rw [show stepsF isIslandC carries (CExpr.cup w : CExpr R.signature) = 1 from rfl, Function.iterate_one,
        step_visit_block (fun e => absurd e h8) h9, lv.leafF _ q v hs trivial off h σ hσ hfl]
  | cap w =>
      intro q v hs off h σ K Rs hσ hfl
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs trivial
      rw [show stepsF isIslandC carries (CExpr.cap w : CExpr R.signature) = 1 from rfl, Function.iterate_one,
        step_visit_block (fun e => absurd e h8) h9, lv.leafF _ q v hs trivial off h σ hσ hfl]
  | select ls =>
      intro q v hs off h σ K Rs hσ hfl
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs trivial
      rw [show stepsF isIslandC carries (CExpr.select ls : CExpr R.signature) = 1 from rfl, Function.iterate_one,
        step_visit_block (fun e => absurd e h8) h9, lv.leafF _ q v hs trivial off h σ hσ hfl]

end Spec

end SymPlGH.Evaluation.Odd.Record.EvenProg
