module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkSpec
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandHook

/-!
# The walk of the probe evaluator

Lemma 14.37 (the enlarged recursion form of an island core, the column `u_c` at an outer column `c` being computed
with one ledger). The probe
evaluator `evalP` on a core in the enlarged recursion form (`ProbeForm`) is computed by the walk of the row evaluator
(`wStep`) with other columns and other data at the tokens:

* a column is a column of probe entries, the entry of a local map, the stored values of a word subdivision at every
  column, or nothing (`PCol`); a composite applies the entry of a local map, or the stored values of a subdivision, to
  the column of its second arm (`pComp`); a tensor product applies the tensor step, and passes the column of one arm
  when the other carries nothing (`pTens`);
* the composites with a local map or a word subdivision as first arm are walked, the other composites are read as
  blocks, and the inputs of the arms of a tensor product are cut at the lengths of their output words.

When the blocks of the walk return these columns (`ProbeLeaves`) and the data at the tokens are those of the subterms
(`ProbeLayout`), the walk ends with the column of the probe evaluator (`pwalk_full`).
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

/-! ## The columns of the probe walk -/

/-- **A column of the probe walk**: a column of probe entries, the entry of a local map, the stored values of a word
subdivision at every column, or nothing. -/
inductive PCol (B : ℕ) (E LE V : Type) where
  | col : (Fin B → E) → PCol B E LE V
  | loc : LE → PCol B E LE V
  | strip : (Fin B → V) → PCol B E LE V
  | pass : PCol B E LE V

section Ops

variable {B : ℕ} {E LE V : Type} (e₀ : E) (compE : LE → E → E) (tensE : (Fin B → E) → E → E)
  (appV : V → (Fin B → E) → E)

/-- **The composite of the probe walk**: the entry of a local map, or the stored values of a word subdivision, applied
to the column of the second arm. -/
def pComp : PCol B E LE V → PCol B E LE V → PCol B E LE V
  | .loc a, .col x => .col fun c => compE a (x c)
  | .strip v, .col x => .col fun c => appV (v c) x
  | _, _ => .col fun _ => e₀

/-- **The tensor product of the probe walk**: the tensor step on two columns, the column of one arm when the other
carries nothing. -/
def pTens : PCol B E LE V → PCol B E LE V → PCol B E LE V
  | .pass, y => y
  | .col x, .pass => .col x
  | .col x, .col y => .col fun c => tensE x (y c)
  | _, _ => .col fun _ => e₀

end Ops

/-! ## The number of steps -/

section Steps

variable {n : ℕ} {S : CouponSignature n} (isLocal isStripP : CExpr S → Bool)

/-- **The number of steps of the probe walk** on a subterm. -/
def stepsP : CExpr S → ℕ
  | .comp f g =>
      if isLocal f then stepsP g + 4
      else match g with
        | .tensor _ (.tensor C _) => if isStripP (.comp f g) then stepsP C + 12 else 1
        | _ => 1
  | .tensor f g => stepsP f + stepsP g + 3
  | _ => 1

/-- The number of steps of the probe walk on a node is at most four times its number of tokens. -/
theorem stepsP_le : ∀ c : CExpr S, stepsP isLocal isStripP c ≤ 4 * c.tokens.length
  | .comp f g => by
      have hf := tokens_length_pos f
      have hg := tokens_length_pos g
      have hfg : (CExpr.comp f g).tokens.length = f.tokens.length + g.tokens.length + 1 := by
        simp [CExpr.tokens]
        omega
      rw [hfg]
      unfold stepsP
      by_cases hl : isLocal f = true
      · simp only [hl, ↓reduceIte]
        have := stepsP_le g
        omega
      · simp only [Bool.not_eq_true] at hl
        simp only [hl, Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i i₁ C i₂
          by_cases hs : isStripP (.comp f (.tensor i₁ (.tensor C i₂))) = true
          · simp only [hs, ↓reduceIte]
            have := stepsP_le C
            have hC := tokens_length_pos C
            simp only [CExpr.tokens, List.length_append, List.length_singleton] at hg ⊢
            omega
          · simp only [Bool.not_eq_true] at hs
            simp only [hs, Bool.false_eq_true, ↓reduceIte]
            omega
        · omega
  | .tensor f g => by
      have := stepsP_le f
      have := stepsP_le g
      simp only [stepsP, CExpr.tokens, List.length_append, List.length_singleton]
      omega
  | .occ _ => by simp [stepsP, CExpr.tokens]
  | .read _ => by simp [stepsP, CExpr.tokens]
  | .table _ _ _ => by simp [stepsP, CExpr.tokens]
  | .identity _ => by simp [stepsP, CExpr.tokens]
  | .cup _ => by simp [stepsP, CExpr.tokens]
  | .cap _ => by simp [stepsP, CExpr.tokens]
  | .select ls => by
      have := tokens_length_pos (CExpr.select (S := S) ls)
      simp only [stepsP]
      omega

variable (ws : SymPlGH.Record.Direct.WordProgram) {St : Type} (tk dr : St → ℕ → St) (ct : St → St → St)

/-- **The output of the probe walk** at a subterm, from its input: the input at a block, the outputs of the arms at a
tensor product, the output of the walked arms at a composite. -/
def pout : CExpr S → St → St
  | .comp f g, st =>
      if isLocal f then pout g st
      else match g with
        | .tensor i₁ (.tensor C _) =>
            if isStripP (.comp f g) then
              ct (tk st (outLenC ws i₁)) (ct (pout C (tk (dr st (outLenC ws i₁)) (outLenC ws C)))
                (dr (dr st (outLenC ws i₁)) (outLenC ws C)))
            else st
        | _ => st
  | .tensor f g, st => ct (pout f (tk st (outLenC ws f))) (pout g (dr st (outLenC ws f)))
  | _, st => st

variable {isLocal isStripP}

/-- The steps of the probe walk on a composite with a local first arm: the steps of the second arm plus four. -/
theorem stepsP_local {f g : CExpr S} (hl : isLocal f = true) :
    stepsP isLocal isStripP (.comp f g) = stepsP isLocal isStripP g + 4 := by
  conv_lhs => unfold stepsP
  simp only [hl, ↓reduceIte]

/-- The steps of the probe walk on a word subdivision composite. -/
theorem stepsP_strip {f C : CExpr S} {w₁ w₂ : ℕ × Bool} (hl : isLocal f = false)
    (hs : isStripP (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = true) :
    stepsP isLocal isStripP (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) =
      stepsP isLocal isStripP C + 12 := by
  conv_lhs => unfold stepsP
  simp only [hl, hs, Bool.false_eq_true, ↓reduceIte]

/-- The probe walk takes one step on a composite read as a block. -/
theorem stepsP_block {f g : CExpr S} (hl : isLocal f = false) (hs : isStripP (.comp f g) = false) :
    stepsP isLocal isStripP (.comp f g) = 1 := by
  conv_lhs => unfold stepsP
  simp only [hl, Bool.false_eq_true, ↓reduceIte]
  split
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
  · rfl

/-- The output selected word of the probe walk on a composite with a local first arm is that of the second arm. -/
theorem pout_local {f g : CExpr S} (hl : isLocal f = true) (st : St) :
    pout isLocal isStripP ws tk dr ct (.comp f g) st = pout isLocal isStripP ws tk dr ct g st := by
  conv_lhs => unfold pout
  simp only [hl, ↓reduceIte]

/-- The output selected word of the probe walk on a word subdivision composite. -/
theorem pout_strip {f C : CExpr S} {w₁ w₂ : ℕ × Bool} (hl : isLocal f = false)
    (hs : isStripP (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = true) (st : St) :
    pout isLocal isStripP ws tk dr ct (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) st =
      ct (tk st (outLenC ws (CExpr.identity (S := S) w₁)))
        (ct (pout isLocal isStripP ws tk dr ct C (tk (dr st (outLenC ws (CExpr.identity (S := S) w₁)))
          (outLenC ws C))) (dr (dr st (outLenC ws (CExpr.identity (S := S) w₁))) (outLenC ws C))) := by
  conv_lhs => unfold pout
  simp only [hl, hs, Bool.false_eq_true, ↓reduceIte]

/-- The probe walk leaves the selected word unchanged on a composite read as a block. -/
theorem pout_block {f g : CExpr S} (hl : isLocal f = false) (hs : isStripP (.comp f g) = false) (st : St) :
    pout isLocal isStripP ws tk dr ct (.comp f g) st = st := by
  conv_lhs => unfold pout
  simp only [hl, Bool.false_eq_true, ↓reduceIte]
  split
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
  · rfl

/-- The steps of the probe walk on a tensor product: those of the two arms plus three. -/
theorem stepsP_tensor (f g : CExpr S) :
    stepsP isLocal isStripP (.tensor f g) = stepsP isLocal isStripP f + stepsP isLocal isStripP g + 3 := by
  rw [stepsP]

/-- The output selected word of the probe walk on a tensor product joins the outputs of the arms on the two parts of
the input word. -/
theorem pout_tensor (f g : CExpr S) (st : St) :
    pout isLocal isStripP ws tk dr ct (.tensor f g) st =
      ct (pout isLocal isStripP ws tk dr ct f (tk st (outLenC ws f)))
        (pout isLocal isStripP ws tk dr ct g (dr st (outLenC ws f))) := by
  rw [pout]

end Steps

/-! ## The walk computes the probe evaluator -/

section Walk

variable {d : ℕ} (code : R.Perms ↪ Fin d) (ws : SymPlGH.Record.Direct.WordProgram) (A : SelAlg R)
  (P : ProbeTables M hsize Λ val) (isLocal isStripP isLeafP : CExpr R.signature → Bool)
  (LH : CExpr R.signature → List (Fin d) → ℕ → R.Perms → P.LEntry)
  (SH : CExpr R.signature → CExpr R.signature → CExpr R.signature → CExpr R.signature → List (Fin d) → ℕ →
    R.Perms → A.Sel → Fin M.blocks → (Fin M.blocks → P.Entry) → P.Entry)
  (PH : CExpr R.signature → List (Fin d) → ℕ → R.Perms → A.Sel → Fin M.blocks → P.Entry)
  (V : Type) (appV : V → (Fin M.blocks → P.Entry) → P.Entry)
  {St : Type} (enc : A.Sel → St) (Inv : A.Sel → Prop)
  (c : CExpr R.signature) (y : List (Fin d))
  (tag start nV iL : ℕ → ℕ) (topR : ℕ → R.Perms) (occR : ℕ → Bool)
  (leafR : ℕ → ℕ → ℕ → R.Perms → St → PCol M.blocks P.Entry P.LEntry V × St × ℕ)
  (tk dr : St → ℕ → St) (mv : R.Perms → St → St) (ct : St → St → St)

/-- **The probe walk**: the walk of the row evaluator with the columns of the probe walk, no island cores, and the
blocks `leafR`. -/
abbrev pStep : List (WFrame R.Perms St) × List (WRes (PCol M.blocks P.Entry P.LEntry V) St) →
    List (WFrame R.Perms St) × List (WRes (PCol M.blocks P.Entry P.LEntry V) St) :=
  wStep tag start nV iL topR (fun _ => false) occR leafR
    (fun _ _ _ σ => ((PCol.col fun _ => none : PCol M.blocks P.Entry P.LEntry V), σ, 0))
    (fun _ _ _ _ _ _ => (PCol.col fun _ => none : PCol M.blocks P.Entry P.LEntry V)) tk dr mv ct
    (pComp none P.compE appV) (pTens none P.tensE) (PCol.col fun _ => none)

/-- **The data at the tokens of the probe walk** at the subterms of `c`: the tags of composites and tensor products, the
first tokens of their second arms, the numbers of variables of their first arms, the lengths of the output words of the
first arms of tensor products, the top labels of their second arms, the composites walked and those read as blocks,
the first arms of local composites read as blocks, and the identities around the child of a word subdivision. -/
structure ProbeLayout : Prop where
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
  top_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v →
    topR (rootAt q (.tensor f g) - 1) = topC code g (yseg y (v + nVars f) g)
  occ_walk : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → (isLocal f = true ∨ isStripP (.comp f g) = true) →
    occR (rootAt q (.comp f g)) = false
  occ_block : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → isLocal f = false → isStripP (.comp f g) = false →
    occR (rootAt q (.comp f g)) = true
  loc_block : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → isLocal f = true → (∀ f' g', f ≠ .comp f' g') ∧
    (∀ f' g', f ≠ .tensor f' g')
  strip_shape : ∀ f g, isStripP (.comp f g) = true → (∀ f' g', f ≠ .comp f' g') ∧ (∀ f' g', f ≠ .tensor f' g') ∧
    ∃ w₁ C w₂, g = .tensor (.identity w₁) (.tensor C (.identity w₂))

/-- **The blocks of the probe walk**: the first arm of a local composite gives the entry of its local map, the first
arm of a word subdivision gives stored values acting as the strip handle, the identities around the child of a word
subdivision give nothing, and every other block gives its column of the leaf handle; each block returns its input and
its number of word nodes. -/
structure ProbeLeaves : Prop where
  loc : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → isLocal f = true → ∀ off h σ, Inv σ →
    leafR (rootAt q f) v off h (enc σ) = (PCol.loc (LH f (yseg y v f) off h), enc σ, nWord f)
  strip : ∀ f w₁ C w₂ q v, SubAt c 0 0 (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v →
    isLocal f = false → isStripP (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = true →
    ∀ off h σ, Inv σ → ∃ W : Fin M.blocks → V,
      leafR (rootAt q f) v off h (enc σ) = (PCol.strip W, enc σ, nWord f) ∧
      ∀ (x : Fin M.blocks → P.Entry) (col : Fin M.blocks),
        appV (W col) x = SH f (.identity w₁) C (.identity w₂)
          (yseg y v (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂))))) off h σ col x
  ident : ∀ w q v, SubAt c 0 0 (.identity w) q v → ∀ off h (st : St),
    leafR (rootAt q (CExpr.identity (S := R.signature) w)) v off h st = (PCol.pass, st, 1)
  block : ∀ s q v, SubAt c 0 0 s q v → isLeafP s = true → (∀ f g, s ≠ .tensor f g) →
    (∀ f g, s = .comp f g → isLocal f = false ∧ isStripP (.comp f g) = false) → ∀ off h σ, Inv σ →
    leafR (rootAt q s) v off h (enc σ) =
      (PCol.col fun col => PH s (yseg y v s) off h σ col, enc σ, nWord s)

variable {code ws A P isLocal isStripP isLeafP LH SH PH V appV enc Inv c y tag start nV iL topR occR leafR tk dr mv ct}

/-- The probe walk with all its data. -/
local notation "PW" => pStep P V appV tag start nV iL topR occR leafR tk dr mv ct

section PSteps

variable {p yv off : ℕ} {h : R.Perms} {σ : St} {K : List (WFrame R.Perms St)}
  {Rs : List (WRes (PCol M.blocks P.Entry P.LEntry V) St)}

end PSteps

end Walk

end SymPlGH.Evaluation.Odd.Record.EvenProg
