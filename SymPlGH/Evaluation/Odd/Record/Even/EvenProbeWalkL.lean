module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeWalk
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLiftOps

/-!
# The walk of the probe evaluator at the lifts

Lemma 14.37 (the enlarged recursion form of an island core) and
Lemma 14.37, read in the labelled frame of Lemmas 13.25, 14.24 and 14.37.
The probe evaluator at the lifts `evalPL` on a core in the enlarged recursion form (`ProbeForm`) is computed by the walk
at the lifts of the row evaluator (`wStepL`) with the columns of the probe walk (`pStepL`). A frame carries the right
lift `ρ`, the label `h` and the twist `s`:

* the second arm of a composite is read at `(ρ, 1, 1)`;
* the first arm of a tensor product `f ⊗ g` is read at the left lift of the output of `g`, at the label
  `top g · act t h` and the twist `t s`, `t` the twist of `g` (`liftTenL_eq`);
* so the child of a word subdivision is read at the left lift of the output of the outer identity after it, at the label
  and the twist `1` (`liftTenL_ident`), where the evaluator reads it, when the input and output words of an identity
  have the same permutation.

When the blocks of the walk return the columns of the handles at the lifts at the state of their frame
(`ProbeLeavesL`) and the data at the tokens are those of the subterms, with the permutations of the words of the second
arms of the tensor products and their top labels at every right lift (`ProbeLayoutL`), the walk ends with the column of
the probe evaluator at the lifts (`pwalk_fullL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section WalkL

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ}
variable {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (ws : SymPlGH.Record.Direct.WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : LiftSelAlg n readers R.Perms H mv) (P : ProbeTables M hsize Λ val)
  (isLocal isStripP isLeafP : CExpr S → Bool)
  (LH : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → P.LEntry)
  (SH : CExpr S → CExpr S → CExpr S → CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks →
    (Fin M.blocks → P.Entry) → P.Entry)
  (PH : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → P.Entry)
  (V : Type) (appV : V → (Fin M.blocks → P.Entry) → P.Entry)
  {St : Type} (enc : AL.Sel → St) (Inv : AL.Sel → Prop)
  (c : CExpr S) (y : List (Fin d))
  (tag start nV iL : ℕ → ℕ) (inPT outPT : ℕ → H) (topT : ℕ → H → R.Perms) (occR : ℕ → Bool)
  (leafR : ℕ → ℕ → ℕ → LiftSt H R.Perms → St → PCol M.blocks P.Entry P.LEntry V × St × ℕ)
  (tk dr : St → ℕ → St) (mvS : R.Perms → H → St → St) (ct : St → St → St)

/-- **The probe walk at the lifts**: the walk at the lifts of the row evaluator with the columns of the probe walk, no
island cores, and the blocks `leafR`. -/
abbrev pStepL : List (WFrame (LiftSt H R.Perms) St) × List (WRes (PCol M.blocks P.Entry P.LEntry V) St) →
    List (WFrame (LiftSt H R.Perms) St) × List (WRes (PCol M.blocks P.Entry P.LEntry V) St) :=
  wStepL act start inPT outPT topT mvS tag nV iL (fun _ => false) occR leafR
    (fun _ _ _ _ σ => ((PCol.col fun _ => none : PCol M.blocks P.Entry P.LEntry V), σ, 0))
    (fun _ _ _ _ _ _ => (PCol.col fun _ => none : PCol M.blocks P.Entry P.LEntry V)) tk dr ct
    (pComp none P.compE appV) (pTens none P.tensE) (PCol.col fun _ => none)

/-- **The data at the tokens of the probe walk at the lifts** at the subterms of `c`: those of `ProbeLayout`, and at a
tensor product, at the token of the root of its second arm, the permutations of the input and output words of the
second arm and its top label at every right lift. -/
structure ProbeLayoutL : Prop where
  tag_comp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → tag (rootAt q (.comp f g)) = 8
  tag_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → tag (rootAt q (.tensor f g)) = 9
  tag_leaf : ∀ s q v, SubAt c 0 0 s q v → (∀ f g, s ≠ .comp f g) → (∀ f g, s ≠ .tensor f g) →
    tag (rootAt q s) ≠ 8 ∧ tag (rootAt q s) ≠ 9
  start_comp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → start (rootAt q (.comp f g) - 1) = q + f.tokens.length
  start_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v →
    start (rootAt q (.tensor f g) - 1) = q + f.tokens.length
  nV_comp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → nV (rootAt q f) = nVars f
  nV_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → nV (rootAt q f) = nVars f
  oL_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → iL (rootAt q f) = outLenC ws f
  inP_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → inPT (rootAt q (.tensor f g) - 1) = inProgram g
  outProgram_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → outPT (rootAt q (.tensor f g) - 1) = outP g
  top_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → ∀ ρ,
    topT (rootAt q (.tensor f g) - 1) ρ = topCL code act inProgram outP g (yseg y (v + nVars f) g) ρ
  occ_walk : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → (isLocal f = true ∨ isStripP (.comp f g) = true) →
    occR (rootAt q (.comp f g)) = false
  occ_block : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → isLocal f = false → isStripP (.comp f g) = false →
    occR (rootAt q (.comp f g)) = true
  loc_block : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → isLocal f = true → (∀ f' g', f ≠ .comp f' g') ∧
    (∀ f' g', f ≠ .tensor f' g')
  strip_shape : ∀ f g, isStripP (.comp f g) = true → (∀ f' g', f ≠ .comp f' g') ∧ (∀ f' g', f ≠ .tensor f' g') ∧
    ∃ w₁ C w₂, g = .tensor (.identity w₁) (.tensor C (.identity w₂))

/-- **The blocks of the probe walk at the lifts**: as `ProbeLeaves`, the handles at the lifts read at the state
`(ρ, h, s)` of the frame. -/
structure ProbeLeavesL : Prop where
  loc : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → isLocal f = true → ∀ off (st : LiftSt H R.Perms) σ, Inv σ →
    leafR (rootAt q f) v off st (enc σ) = (PCol.loc (LH f (yseg y v f) off st.1 st.2.1 st.2.2), enc σ, nWord f)
  strip : ∀ f w₁ C w₂ q v, SubAt c 0 0 (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v →
    isLocal f = false → isStripP (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = true →
    ∀ off (st : LiftSt H R.Perms) σ, Inv σ → ∃ W : Fin M.blocks → V,
      leafR (rootAt q f) v off st (enc σ) = (PCol.strip W, enc σ, nWord f) ∧
      ∀ (x : Fin M.blocks → P.Entry) (col : Fin M.blocks),
        appV (W col) x = SH f (.identity w₁) C (.identity w₂)
          (yseg y v (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂))))) off st.1 st.2.1 st.2.2 σ col x
  ident : ∀ w q v, SubAt c 0 0 (.identity w) q v → ∀ off (st : LiftSt H R.Perms) (t : St),
    leafR (rootAt q (CExpr.identity (S := S) w)) v off st t = (PCol.pass, t, 1)
  block : ∀ s q v, SubAt c 0 0 s q v → isLeafP s = true → (∀ f g, s ≠ .tensor f g) →
    (∀ f g, s = .comp f g → isLocal f = false ∧ isStripP (.comp f g) = false) →
    ∀ off (st : LiftSt H R.Perms) σ, Inv σ →
      leafR (rootAt q s) v off st (enc σ) =
        (PCol.col fun col => PH s (yseg y v s) off st.1 st.2.1 st.2.2 σ col, enc σ, nWord s)

variable {code act inProgram outP ws AL P isLocal isStripP isLeafP LH SH PH V appV enc Inv c y tag start nV iL inPT outPT
  topT occR leafR tk dr mvS ct}

/-- The probe walk at the lifts with all its data. -/
local notation "PWL" => pStepL act P V appV tag start nV iL inPT outPT topT occR leafR tk dr mvS ct

section PStepsL

variable {p yv off : ℕ} {st : LiftSt H R.Perms} {σ : St} {K : List (WFrame (LiftSt H R.Perms) St)}
  {Rs : List (WRes (PCol M.blocks P.Entry P.LEntry V) St)}

/-- At the lifts, a visit to a token that is neither a composite nor a tensor product pops the frame and pushes the
leaf result. -/
theorem block_stepL (h8 : tag p ≠ 8) (h9 : tag p ≠ 9) :
    PWL ((0, p, yv, off, st, σ) :: K, Rs) = (K, leafR p yv off st σ :: Rs) :=
  stepG_visit_block (fun e => absurd e h8) h9

/-- At the lifts, a visit to a composite walked through its arms pushes the visit of the first arm and the frame
between the arms. -/
theorem pstepL_visit_comp (h8 : tag p = 8) (ho : occR p = false) :
    PWL ((0, p, yv, off, st, σ) :: K, Rs) =
      ((0, start (p - 1) - 1, yv, off, st, σ) :: (1, p, yv, off, st, σ) :: K, Rs) :=
  stepG_visit_comp h8 rfl ho

/-- At the lifts, a visit to a composite read as a block pops the frame and pushes the leaf result. -/
theorem pstepL_visit_comp_block (h8 : tag p = 8) (ho : occR p = true) :
    PWL ((0, p, yv, off, st, σ) :: K, Rs) = (K, leafR p yv off st σ :: Rs) :=
  stepG_visit_block (fun _ => ⟨rfl, ho⟩) (by rw [h8]; decide)

/-- At the lifts, a visit to a tensor product pushes the visit of the left arm at the lifted tensor state and the
first part of the word, and the frame between the arms. -/
theorem pstepL_visit_tensor (h9 : tag p = 9) :
    PWL ((0, p, yv, off, st, σ) :: K, Rs) =
      ((0, start (p - 1) - 1, yv, off, liftTenL act inPT outPT topT p st, tk σ (iL (start (p - 1) - 1))) ::
        (3, p, yv, off, st, σ) :: K, Rs) :=
  stepG_visit_tensor h9

/-- At the lifts, between the arms of a composite, the walk visits the second arm at the reset state and the output
word of the first. -/
theorem pstepL_compMid (r : WRes (PCol M.blocks P.Entry P.LEntry V) St) :
    PWL ((1, p, yv, off, st, σ) :: K, r :: Rs) =
      ((0, p - 1, yv + nV (start (p - 1) - 1), off + r.2.2, (st.1, 1, 1), r.2.1) :: (2, p, yv, off, st, σ) :: K,
        r :: Rs) :=
  stepG_compMid r Rs

/-- At the lifts, after both arms of a composite, the walk pushes the composed column, the output word of the second
arm and the summed length. -/
theorem pstepL_compEnd (rg rf : WRes (PCol M.blocks P.Entry P.LEntry V) St) :
    PWL ((2, p, yv, off, st, σ) :: K, rg :: rf :: Rs) =
      (K, (pComp none P.compE appV rf.1 rg.1, rg.2.1, rf.2.2 + rg.2.2) :: Rs) :=
  stepG_compEnd rg rf Rs

/-- At the lifts, between the arms of a tensor product, the walk visits the right arm at the rest of the selected
word. -/
theorem pstepL_tensMid (r : WRes (PCol M.blocks P.Entry P.LEntry V) St) :
    PWL ((3, p, yv, off, st, σ) :: K, r :: Rs) =
      ((0, p - 1, yv + nV (start (p - 1) - 1), off + r.2.2, st, dr σ (iL (start (p - 1) - 1))) ::
        (4, p, yv, off, st, σ) :: K, r :: Rs) :=
  stepG_tensMid r Rs

/-- At the lifts, after both arms of a tensor product, the walk pushes the tensor column, the joined output words and
the summed length. -/
theorem pstepL_tensEnd (rg rf : WRes (PCol M.blocks P.Entry P.LEntry V) St) :
    PWL ((4, p, yv, off, st, σ) :: K, rg :: rf :: Rs) =
      (K, (pTens none P.tensE rf.1 rg.1, ct rf.2.1 rg.2.1, rf.2.2 + rg.2.2) :: Rs) :=
  stepG_tensEnd rg rf Rs

end PStepsL

/-- **The state of the first arm of a tensor product** in the walk at the lifts is the state at which the evaluator at
the lifts reads it: the left lift of the output of the second arm, the label `top g · act t h` and the twist `t s`. -/
theorem liftTenL_eq (lay : ProbeLayoutL code act inProgram outP ws isLocal isStripP c y tag start nV iL inPT outPT topT occR)
    {f g : CExpr S} {q v : ℕ} (hs : SubAt c 0 0 (.tensor f g) q v) (st : LiftSt H R.Perms) :
    liftTenL act inPT outPT topT (rootAt q (.tensor f g)) st =
      (permLift (outP g) st.1,
        topCL code act inProgram outP g (yseg y (v + nVars f) g) st.1 * act (permTwist (inProgram g) (outP g) st.1) st.2.1,
        permTwist (inProgram g) (outP g) st.1 * st.2.2) := by
  simp only [liftTenL, lay.inP_tensor f g q v hs, lay.outProgram_tensor f g q v hs, lay.top_tensor f g q v hs]

/-- **The child of a word subdivision is read at the label and the twist `1`**: the first arm of a tensor product with
an identity as second arm, from the state `(ρ, 1, 1)`, is read at the left lift of the output of the identity, at the
label and the twist `1`, when the input and output words of an identity have the same permutation and the label action
at the twist `1` is trivial. -/
theorem liftTenL_ident (lay : ProbeLayoutL code act inProgram outP ws isLocal isStripP c y tag start nV iL inPT outPT topT
      occR)
    (hidP : ∀ w, inProgram (.identity w) = outP (.identity w)) (hact : ∀ g, act 1 g = g) {C : CExpr S} {w : ℕ × Bool}
    {q v : ℕ} (hs : SubAt c 0 0 (.tensor C (.identity w)) q v) (ρ : H) :
    liftTenL act inPT outPT topT (rootAt q (.tensor C (.identity w))) (ρ, 1, 1) =
      (permLift (outP (.identity w)) ρ, 1, 1) := by
  rw [liftTenL_eq lay hs]
  have ht : ∀ ys, topCL code act inProgram outP (CExpr.identity (S := S) w) ys ρ = 1 := fun _ => rfl
  simp [ht, hidP, permTwist, hact]

/-- **The probe walk at the lifts computes the probe evaluator at the lifts** on every subterm of `c` in the enlarged
recursion form: from the visit of its root at a state `(ρ, h, s)` it ends, after `stepsP` steps, with the column of
`evalPL` at its part of the tuple, its offset, the state and its output selected word, and its number of word nodes,
when the input and output words of an identity have the same permutation and the label action at the twist `1` is
trivial. -/
theorem pwalk_fullL (lay : ProbeLayoutL code act inProgram outP ws isLocal isStripP c y tag start nV iL inPT outPT topT occR)
    (lv : ProbeLeavesL AL P isLocal isStripP isLeafP LH SH PH V appV enc Inv c y leafR)
    (hidP : ∀ w, inProgram (.identity w) = outP (.identity w)) (hact : ∀ g, act 1 g = g)
    (tk_enc : ∀ σ n, Inv σ → tk (enc σ) n = enc (AL.take n σ))
    (dr_enc : ∀ σ n, Inv σ → dr (enc σ) n = enc (AL.drop n σ))
    (inv_take : ∀ n σ, Inv σ → Inv (AL.take n σ)) (inv_drop : ∀ n σ, Inv σ → Inv (AL.drop n σ)) :
    ∀ (N : ℕ) (s : CExpr S), s.tokens.length ≤ N → ∀ (q v : ℕ), SubAt c 0 0 s q v →
      ProbeForm isLocal isStripP isLeafP s → ∀ (off : ℕ) (st : LiftSt H R.Perms) (σ : AL.Sel)
        (K : List (WFrame (LiftSt H R.Perms) St)) (Rs : List (WRes (PCol M.blocks P.Entry P.LEntry V) St)),
        Inv σ →
      PWL^[stepsP isLocal isStripP s] ((0, rootAt q s, v, off, st, enc σ) :: K, Rs) =
        (K, (PCol.col fun col => evalPL code act inProgram outP ws AL P isLocal isStripP LH SH PH s (yseg y v s) off
            st.1 st.2.1 st.2.2 σ col, pout isLocal isStripP ws tk dr ct s (enc σ), nWord s) :: Rs) := by
  intro N
  induction N with
  | zero =>
      intro s hs
      exact absurd hs (by have := tokens_length_pos s; omega)
  | succ N ih =>
      intro s hn q v hs hpf off st σ K Rs hσ
      by_cases hct : ∃ f g, s = .comp f g
      · obtain ⟨f, g, rfl⟩ := hct
        have hfl := tokens_length_pos f
        have hgl := tokens_length_pos g
        have hlen : f.tokens.length + g.tokens.length + 1 ≤ N + 1 := by
          rw [← tokens_length_comp]
          exact hn
        have hf := SubAt.compL hs
        have hg := SubAt.compR hs
        have h8 := lay.tag_comp f g q v hs
        by_cases hl : isLocal f = true
        · -- a local map followed by the rest of the core
          have hpg : ProbeForm isLocal isStripP isLeafP g := by
            unfold ProbeForm at hpf
            simpa only [hl, ↓reduceIte] using hpf
          obtain ⟨hfc, hft⟩ := lay.loc_block f g q v hs hl
          obtain ⟨hf8, hf9⟩ := lay.tag_leaf f q v hf hfc hft
          have e : stepsP isLocal isStripP (.comp f g) = 1 + (stepsP isLocal isStripP g + (1 + (1 + 1))) := by
            rw [stepsP_local hl]
            omega
          rw [e, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
            Function.iterate_add_apply, Function.iterate_one,
            pstepL_visit_comp h8 (lay.occ_walk f g q v hs (Or.inl hl)), lay.start_comp f g q v hs,
            show q + f.tokens.length - 1 = rootAt q f from rfl, block_stepL hf8 hf9,
            lv.loc f g q v hs hl off st σ hσ, pstepL_compMid]
          dsimp only
          rw [lay.start_comp f g q v hs, show q + f.tokens.length - 1 = rootAt q f from rfl,
            lay.nV_comp f g q v hs, ← rootAt_comp_g, ih g (by omega) _ _ hg hpg _ _ _ _ _ hσ, pstepL_compEnd]
          simp only [pComp, nWord, pout_local ws tk dr ct hl, evalPL_comp_local f g hl, yseg_comp_left,
            yseg_comp_right]
        · have hl' : isLocal f = false := by simpa using hl
          by_cases hst : isStripP (.comp f g) = true
          · -- a word subdivision
            obtain ⟨hfc, hft, w₁, C, w₂, rfl⟩ := lay.strip_shape f g hst
            have hpC : ProbeForm isLocal isStripP isLeafP C := by
              unfold ProbeForm at hpf
              simpa only [hl', hst, Bool.false_eq_true, ↓reduceIte] using hpf
            have hCl : C.tokens.length ≤ N := by
              simp only [tokens_length_tensor] at hlen
              omega
            obtain ⟨hf8, hf9⟩ := lay.tag_leaf f q v hf hfc hft
            have hI₁ := SubAt.tens_l hg
            have hT := SubAt.tens_r hg
            have hC := SubAt.tens_l hT
            have hI₂ := SubAt.tens_r hT
            obtain ⟨hi₁8, hi₁9⟩ := lay.tag_leaf _ _ _ hI₁ (fun _ _ e => by cases e) (fun _ _ e => by cases e)
            obtain ⟨hi₂8, hi₂9⟩ := lay.tag_leaf _ _ _ hI₂ (fun _ _ e => by cases e) (fun _ _ e => by cases e)
            obtain ⟨W, hW, hWv⟩ := lv.strip f w₁ C w₂ q v hs hl' hst off st σ hσ
            have hσ₂ := inv_drop (outLenC ws (CExpr.identity (S := S) w₁)) σ hσ
            have hσC := inv_take (outLenC ws C) _ hσ₂
            have e : stepsP isLocal isStripP (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) =
                1 + (1 + (1 + (1 + (1 + (stepsP isLocal isStripP C + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))))))) := by
              rw [stepsP_strip hl' hst]
              omega
            rw [e]
            iterate 12 rw [Function.iterate_add_apply]
            rw [Function.iterate_one,
              pstepL_visit_comp h8 (lay.occ_walk _ _ q v hs (Or.inr hst)), lay.start_comp _ _ q v hs,
              show q + f.tokens.length - 1 = rootAt q f from rfl, block_stepL hf8 hf9, hW, pstepL_compMid]
            dsimp only
            rw [lay.start_comp _ _ q v hs, show q + f.tokens.length - 1 = rootAt q f from rfl,
              lay.nV_comp _ _ q v hs, ← rootAt_comp_g,
              pstepL_visit_tensor (lay.tag_tensor _ _ _ _ hg), lay.start_tensor _ _ _ _ hg,
              show q + f.tokens.length + (CExpr.identity (S := S) w₁).tokens.length - 1 =
                rootAt (q + f.tokens.length) (CExpr.identity (S := S) w₁) from rfl,
              lay.oL_tensor _ _ _ _ hg, tk_enc σ _ hσ, block_stepL hi₁8 hi₁9, lv.ident w₁ _ _ hI₁, pstepL_tensMid]
            dsimp only
            rw [lay.start_tensor _ _ _ _ hg,
              show q + f.tokens.length + (CExpr.identity (S := S) w₁).tokens.length - 1 =
                rootAt (q + f.tokens.length) (CExpr.identity (S := S) w₁) from rfl,
              lay.nV_tensor _ _ _ _ hg, lay.oL_tensor _ _ _ _ hg, ← rootAt_tensor_g, dr_enc σ _ hσ,
              pstepL_visit_tensor (lay.tag_tensor _ _ _ _ hT), lay.start_tensor _ _ _ _ hT,
              show q + f.tokens.length + (CExpr.identity (S := S) w₁).tokens.length + C.tokens.length - 1 =
                rootAt (q + f.tokens.length + (CExpr.identity (S := S) w₁).tokens.length) C from rfl,
              lay.oL_tensor _ _ _ _ hT, liftTenL_ident lay hidP hact hT, tk_enc _ _ hσ₂,
              ih C hCl _ _ hC hpC _ _ _ _ _ hσC, pstepL_tensMid]
            dsimp only
            rw [lay.start_tensor _ _ _ _ hT,
              show q + f.tokens.length + (CExpr.identity (S := S) w₁).tokens.length + C.tokens.length - 1 =
                rootAt (q + f.tokens.length + (CExpr.identity (S := S) w₁).tokens.length) C from rfl,
              lay.nV_tensor _ _ _ _ hT, lay.oL_tensor _ _ _ _ hT, ← rootAt_tensor_g, block_stepL hi₂8 hi₂9,
              lv.ident w₂ _ _ hI₂, pstepL_tensEnd, pstepL_tensEnd, pstepL_compEnd]
            dsimp only
            simp only [pTens, pComp, hWv, nWord, pout_strip ws tk dr ct hl' hst, evalPL_strip _ _ _ _ hl' hst,
              yseg_comp_right, yseg_tensor_right, yseg_tensor_left, tk_enc σ _ hσ, dr_enc σ _ hσ, tk_enc _ _ hσ₂]
          · -- a composite read as a block
            have hst' : isStripP (.comp f g) = false := by simpa using hst
            have hPL : ProbeLeaf isLocal isStripP (.comp f g) := ⟨hl', fun _ _ _ _ => hst'⟩
            have hleaf := probeForm_leaf hpf hPL
            rw [stepsP_block hl' hst', Function.iterate_one,
              pstepL_visit_comp_block h8 (lay.occ_block f g q v hs hl' hst'),
              lv.block _ q v hs hleaf (fun _ _ e => by cases e) (fun f' g' e => by cases e; exact ⟨hl', hst'⟩)
                off st σ hσ]
            simp only [evalPL_leaf _ hPL, pout_block ws tk dr ct hl' hst']
      · by_cases htn : ∃ f g, s = .tensor f g
        · obtain ⟨f, g, rfl⟩ := htn
          have hfl := tokens_length_pos f
          have hgl := tokens_length_pos g
          have hlen : f.tokens.length + g.tokens.length + 1 ≤ N + 1 := by
            rw [← tokens_length_tensor]
            exact hn
          have hf := SubAt.tens_l hs
          have hg := SubAt.tens_r hs
          obtain ⟨hpf₁, hpf₂⟩ : ProbeForm isLocal isStripP isLeafP f ∧ ProbeForm isLocal isStripP isLeafP g := by
            unfold ProbeForm at hpf
            exact hpf
          have hσ1 := inv_take (outLenC ws f) σ hσ
          have hσ2 := inv_drop (outLenC ws f) σ hσ
          have e : stepsP isLocal isStripP (.tensor f g) =
              1 + (stepsP isLocal isStripP g + (1 + (stepsP isLocal isStripP f + 1))) := by
            rw [stepsP_tensor]
            omega
          rw [e, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
            Function.iterate_add_apply, Function.iterate_one,
            pstepL_visit_tensor (lay.tag_tensor f g q v hs), lay.start_tensor f g q v hs,
            show q + f.tokens.length - 1 = rootAt q f from rfl, lay.oL_tensor f g q v hs, liftTenL_eq lay hs,
            tk_enc σ _ hσ, ih f (by omega) q v hf hpf₁ _ _ _ _ _ hσ1, pstepL_tensMid]
          dsimp only
          rw [lay.start_tensor f g q v hs, show q + f.tokens.length - 1 = rootAt q f from rfl, lay.nV_tensor f g q v hs,
            lay.oL_tensor f g q v hs, ← rootAt_tensor_g, dr_enc σ _ hσ,
            ih g (by omega) _ _ hg hpf₂ _ _ _ _ _ hσ2, pstepL_tensEnd]
          simp only [pTens, nWord, pout_tensor, evalPL_tensor, yseg_tensor_left, yseg_tensor_right, tk_enc σ _ hσ,
            dr_enc σ _ hσ]
        · -- a block
          have hnc : ∀ f g, s ≠ .comp f g := fun f g e => hct ⟨f, g, e⟩
          have hnt : ∀ f g, s ≠ .tensor f g := fun f g e => htn ⟨f, g, e⟩
          obtain ⟨h8, h9⟩ := lay.tag_leaf s q v hs hnc hnt
          have hPL : ProbeLeaf isLocal isStripP s := by
            cases s with
            | comp f g => exact absurd rfl (hnc f g)
            | tensor f g => exact absurd rfl (hnt f g)
            | _ => trivial
          have hleaf := probeForm_leaf hpf hPL
          have hst1 : stepsP isLocal isStripP s = 1 := by
            cases s with
            | comp f g => exact absurd rfl (hnc f g)
            | tensor f g => exact absurd rfl (hnt f g)
            | _ => rfl
          have hpo : pout isLocal isStripP ws tk dr ct s (enc σ) = enc σ := by
            cases s with
            | comp f g => exact absurd rfl (hnc f g)
            | tensor f g => exact absurd rfl (hnt f g)
            | _ => rfl
          rw [hst1, Function.iterate_one, block_stepL h8 h9,
            lv.block s q v hs hleaf hnt (fun f g e => absurd e (hnc f g)) off st σ hσ]
          simp only [evalPL_leaf _ hPL, hpo]

end WalkL

end SymPlGH.Evaluation.Odd.Record.EvenProg
