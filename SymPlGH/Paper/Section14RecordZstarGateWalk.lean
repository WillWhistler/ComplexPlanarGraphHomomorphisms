module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkModel

/-!
# The walk of the gate of the carried positions (Lemma 14.37)

The gate of the carried positions of an entry runs the walk over the postfix tokens of the expression at a state of
the frames (`wStepG`), its blocks (the nodes that are neither composites nor tensor products, and the composites
recognised by `blk`) read at once by a leaf function. Where the data at the roots of the subterms are those of the
expression (`ZsLayout`) and the leaf function reads every block as `lf` (`ZsLeaves`), the walk returns, after
`zsSteps` steps, the result of the recursion `zsSem` over the expression: a block is read by `lf`; a composite reads
its first arm, and its second at the state `cR` on the output of the first; a tensor product reads its first arm at
the state `tenF` on its part of the input (`tk`) and its second on the rest (`dr`), the outputs concatenated (`ct`)
(`zsWalk`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct (CExpr)
open SymPlGH.Evaluation.Odd.Record (nVars CouponSignature)
open SymPlGH.Evaluation.Odd.Record.EvenProg (SubAt rootAt WFrame WRes wStepG tokens_length_pos tokens_length_comp
  tokens_length_tensor rootAt_comp_g rootAt_tensor_g stepG_visit_comp stepG_visit_tensor stepG_visit_block
  stepG_compMid stepG_compEnd stepG_tensMid stepG_tensEnd)

variable {n : ℕ} {S : CouponSignature n} {G St Col : Type}

section Sem

variable (blk : CExpr S → CExpr S → Bool) (lf : CExpr S → ℕ → ℕ → G → St → Col × St × ℕ)
  (cR : G → G) (tenF : CExpr S → CExpr S → ℕ → G → G) (iLf : CExpr S → ℕ) (tk dr : St → ℕ → St)
  (ct : St → St → St) (compC tensC : Col → Col → Col)

/-- **The recursion of the walk of the gate**: a block read by the leaf function, a composite reading its second arm
at the state `cR` on the output of the first, a tensor product reading its first arm at the state `tenF` on its part
of the input and its second on the rest. -/
def zsSem : CExpr S → ℕ → ℕ → G → St → Col × St × ℕ
  | .comp f g, v, off, h, σ =>
      if blk f g then lf (.comp f g) v off h σ
      else
        let rf := zsSem f v off h σ
        let rg := zsSem g (v + nVars f) (off + rf.2.2) (cR h) rf.2.1
        (compC rf.1 rg.1, rg.2.1, rf.2.2 + rg.2.2)
  | .tensor f g, v, off, h, σ =>
      let rf := zsSem f v off (tenF f g v h) (tk σ (iLf f))
      let rg := zsSem g (v + nVars f) (off + rf.2.2) h (dr σ (iLf f))
      (tensC rf.1 rg.1, ct rf.2.1 rg.2.1, rf.2.2 + rg.2.2)
  | c, v, off, h, σ => lf c v off h σ

/-- The steps of the walk of the gate at a subterm. -/
def zsSteps : CExpr S → ℕ
  | .comp f g => if blk f g then 1 else zsSteps f + zsSteps g + 3
  | .tensor f g => zsSteps f + zsSteps g + 3
  | _ => 1

theorem zsSteps_le : ∀ c : CExpr S, zsSteps blk c ≤ 4 * c.tokens.length
  | .comp f g => by
      have := zsSteps_le f
      have := zsSteps_le g
      have := tokens_length_pos f
      have := tokens_length_pos g
      simp only [zsSteps, tokens_length_comp]
      split_ifs <;> omega
  | .tensor f g => by
      have := zsSteps_le f
      have := zsSteps_le g
      simp only [zsSteps, tokens_length_tensor]
      omega
  | .occ _ => by simp only [zsSteps, CExpr.tokens, List.length_singleton]; omega
  | .read _ => by simp only [zsSteps, CExpr.tokens, List.length_singleton]; omega
  | .table _ _ _ => by simp only [zsSteps, CExpr.tokens, List.length_singleton]; omega
  | .identity _ => by simp only [zsSteps, CExpr.tokens, List.length_singleton]; omega
  | .cup _ => by simp only [zsSteps, CExpr.tokens, List.length_singleton]; omega
  | .cap _ => by simp only [zsSteps, CExpr.tokens, List.length_singleton]; omega
  | .select _ => by simp only [zsSteps, CExpr.tokens, List.length_cons, List.length_map]; omega

end Sem

section Walk

variable (tag : ℕ → ℕ) (start nV iL : ℕ → ℕ) (tenL compR tenO : ℕ → G → G) (mvI mvO : ℕ → G → St → St)
  (island occR : ℕ → Bool)
  (leafR leafO : ℕ → ℕ → ℕ → G → St → Col × St × ℕ) (islandCol : ℕ → ℕ → ℕ → G → St → St → Col)
  (tk dr : St → ℕ → St) (ct : St → St → St) (compC tensC : Col → Col → Col) (noneC : Col)
  (blk : CExpr S → CExpr S → Bool) (lf : CExpr S → ℕ → ℕ → G → St → Col × St × ℕ)
  (cR : G → G) (tenF : CExpr S → CExpr S → ℕ → G → G) (iLf : CExpr S → ℕ) (c : CExpr S)

/-- A block of the walk of the gate: a node that is neither a composite nor a tensor product, or a composite
recognised by `blk`. -/
def ZsBlock : CExpr S → Prop
  | .comp f g => blk f g = true
  | .tensor _ _ => False
  | _ => True

/-- **The data of the walk at the roots of the subterms of `c`**: the tags, the first tokens of the second arms,
the numbers of variables and input lengths of the first arms, no island, the block test at the composites, the state
of the second arm of a composite and of the first arm of a tensor product. -/
structure ZsLayout : Prop where
  tag_comp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → tag (rootAt q (.comp f g)) = 8
  tag_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → tag (rootAt q (.tensor f g)) = 9
  tag_leaf : ∀ s q v, SubAt c 0 0 s q v → (∀ f g, s ≠ .comp f g) → (∀ f g, s ≠ .tensor f g) →
    tag (rootAt q s) ≠ 8 ∧ tag (rootAt q s) ≠ 9
  start_comp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → start (rootAt q (.comp f g) - 1) = q + f.tokens.length
  start_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v →
    start (rootAt q (.tensor f g) - 1) = q + f.tokens.length
  nV_comp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → nV (rootAt q f) = nVars f
  nV_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → nV (rootAt q f) = nVars f
  iL_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → iL (rootAt q f) = iLf f
  island_comp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → island (rootAt q (.comp f g)) = false
  occ_comp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → occR (rootAt q (.comp f g)) = blk f g
  compR_eq : ∀ p h, compR p h = cR h
  tenL_eq : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → ∀ h, tenL (rootAt q (.tensor f g)) h = tenF f g v h

/-- **The blocks read by the leaf function.** -/
def ZsLeaves : Prop :=
  ∀ s q v, SubAt c 0 0 s q v → ZsBlock blk s → ∀ off h σ, leafR (rootAt q s) v off h σ = lf s v off h σ

/-- The walk step of the gate with all its data. -/
local notation "WZ" => wStepG tag start nV iL tenL compR tenO mvI mvO island occR leafR leafO islandCol tk dr ct
  compC tensC noneC

/-- **The walk of the gate returns the recursion of the gate at every subterm.** -/
theorem zsWalk
    (lay : ZsLayout tag start nV iL tenL compR island occR blk cR tenF iLf c)
    (lv : ZsLeaves leafR blk lf c) :
    ∀ (s : CExpr S) (q v : ℕ), SubAt c 0 0 s q v → ∀ (off : ℕ) (h : G) (σ : St)
      (K : List (WFrame G St)) (Rs : List (WRes Col St)),
      WZ^[zsSteps blk s] ((0, rootAt q s, v, off, h, σ) :: K, Rs) =
        (K, zsSem blk lf cR tenF iLf tk dr ct compC tensC s v off h σ :: Rs) := by
  intro s
  induction s with
  | comp f g ihf ihg =>
      intro q v hs off h σ K Rs
      have hf := SubAt.compL hs
      have hg := SubAt.compR hs
      have h8 := lay.tag_comp f g q v hs
      by_cases hO : blk f g = true
      · rw [show zsSteps blk (CExpr.comp f g) = 1 by simp [zsSteps, hO], Function.iterate_one,
          stepG_visit_block (fun _ => ⟨lay.island_comp f g q v hs, by rw [lay.occ_comp f g q v hs]; exact hO⟩)
            (by rw [h8]; decide),
          lv _ q v hs hO off h σ]
        simp only [zsSem, hO, ↓reduceIte]
      · have hO' : blk f g = false := by simpa using hO
        have e : zsSteps blk (CExpr.comp f g) = 1 + (zsSteps blk g + (1 + (zsSteps blk f + 1))) := by
          simp only [zsSteps, hO', Bool.false_eq_true, ↓reduceIte]
          omega
        rw [e, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
          Function.iterate_add_apply, Function.iterate_one,
          stepG_visit_comp h8 (lay.island_comp f g q v hs) (by rw [lay.occ_comp f g q v hs]; exact hO'),
          lay.start_comp f g q v hs, show q + f.tokens.length - 1 = rootAt q f from rfl, ihf q v hf off h σ _ Rs,
          stepG_compMid, lay.start_comp f g q v hs, show q + f.tokens.length - 1 = rootAt q f from rfl,
          lay.nV_comp f g q v hs, ← rootAt_comp_g, lay.compR_eq,
          ihg (q + f.tokens.length) (v + nVars f) hg _ _ _ _ _, stepG_compEnd]
        simp only [zsSem, hO', Bool.false_eq_true, ↓reduceIte]
  | tensor f g ihf ihg =>
      intro q v hs off h σ K Rs
      have hf := SubAt.tens_l hs
      have hg := SubAt.tens_r hs
      have e : zsSteps blk (CExpr.tensor f g) = 1 + (zsSteps blk g + (1 + (zsSteps blk f + 1))) := by
        simp only [zsSteps]
        omega
      rw [e, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
        Function.iterate_add_apply, Function.iterate_one,
        stepG_visit_tensor (lay.tag_tensor f g q v hs), lay.tenL_eq f g q v hs, lay.start_tensor f g q v hs,
        show q + f.tokens.length - 1 = rootAt q f from rfl, lay.iL_tensor f g q v hs, ihf q v hf off _ _ _ Rs,
        stepG_tensMid, lay.start_tensor f g q v hs, show q + f.tokens.length - 1 = rootAt q f from rfl,
        lay.nV_tensor f g q v hs, lay.iL_tensor f g q v hs, ← rootAt_tensor_g,
        ihg (q + f.tokens.length) (v + nVars f) hg _ _ _ _ _, stepG_tensEnd]
      simp only [zsSem]
  | occ k =>
      intro q v hs off h σ K Rs
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs (fun _ _ e => by cases e) (fun _ _ e => by cases e)
      rw [show zsSteps blk (CExpr.occ k : CExpr S) = 1 from rfl, Function.iterate_one,
        stepG_visit_block (fun e => absurd e h8) h9, lv _ q v hs trivial off h σ]
      rfl
  | read a =>
      intro q v hs off h σ K Rs
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs (fun _ _ e => by cases e) (fun _ _ e => by cases e)
      rw [show zsSteps blk (CExpr.read a : CExpr S) = 1 from rfl, Function.iterate_one,
        stepG_visit_block (fun e => absurd e h8) h9, lv _ q v hs trivial off h σ]
      rfl
  | table l s t =>
      intro q v hs off h σ K Rs
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs (fun _ _ e => by cases e) (fun _ _ e => by cases e)
      rw [show zsSteps blk (CExpr.table l s t : CExpr S) = 1 from rfl, Function.iterate_one,
        stepG_visit_block (fun e => absurd e h8) h9, lv _ q v hs trivial off h σ]
      rfl
  | identity w =>
      intro q v hs off h σ K Rs
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs (fun _ _ e => by cases e) (fun _ _ e => by cases e)
      rw [show zsSteps blk (CExpr.identity w : CExpr S) = 1 from rfl, Function.iterate_one,
        stepG_visit_block (fun e => absurd e h8) h9, lv _ q v hs trivial off h σ]
      rfl
  | cup w =>
      intro q v hs off h σ K Rs
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs (fun _ _ e => by cases e) (fun _ _ e => by cases e)
      rw [show zsSteps blk (CExpr.cup w : CExpr S) = 1 from rfl, Function.iterate_one,
        stepG_visit_block (fun e => absurd e h8) h9, lv _ q v hs trivial off h σ]
      rfl
  | cap w =>
      intro q v hs off h σ K Rs
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs (fun _ _ e => by cases e) (fun _ _ e => by cases e)
      rw [show zsSteps blk (CExpr.cap w : CExpr S) = 1 from rfl, Function.iterate_one,
        stepG_visit_block (fun e => absurd e h8) h9, lv _ q v hs trivial off h σ]
      rfl
  | select ls =>
      intro q v hs off h σ K Rs
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs (fun _ _ e => by cases e) (fun _ _ e => by cases e)
      rw [show zsSteps blk (CExpr.select ls : CExpr S) = 1 from rfl, Function.iterate_one,
        stepG_visit_block (fun e => absurd e h8) h9, lv _ q v hs trivial off h σ]
      rfl

end Walk

end SymPlGH.Paper.Section14Record
