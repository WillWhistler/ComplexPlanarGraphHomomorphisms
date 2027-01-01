module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalIsland
public import SymPlGH.Even.Direct.Compile.CompileProgramTokens

/-!
# The evaluator as a walk over the postfix tokens

Lemma 14.37 (the evaluation of
the compressed expression is a polynomial-time program). The evaluator `evalOI` recurses over the compressed
expression, passing every node the part of the tuple of variables, its offset in the oracle (the number of word
nodes before it), a twist and an input selected word, and reading the output selected word of the first arm of a
composite. Over the postfix tokens of the expression it is a walk with an explicit stack of frames (`wStep`):

* a frame `visit` at the token of the root of a subterm evaluates a block (a word node, an occurrence, a reader, a
  reader layer, an occurrence read at its output) at once, and pushes, at a composite or a tensor product, the visit
  of the first arm and a frame that visits the second arm once the first has returned its result;
* the result of a node is its column of entries, its output selected word at the moved input, and its number of word
  nodes; the first arm of a tensor product is visited moved by the top label of the second, cut to its input length;
* at an island core the walk computes the output selected word of the core by an output-only walk (frames `visitO`),
  then reads the column of the core from the hook at the input and output selected words.

The walk needs, at the token of every subterm root, the first token of the subterm, its number of variables, the
length of its input word and its top label (`WalkLayout`), and at every block the entry and output read by the leaf
functions (`WalkLeaves`). Under these, `walk_out` and `walk_full` give the output-only and the full results of every
subterm after `stepsO` and `stepsF` steps.

The frames carry a state: in `wStep` the twist; in the walk at any state of the frames (`wStepG`), of which `wStep` is
the walk at the twists, the state of the first arm of a tensor product, of the second arm of a composite and of the
output-only walk of an island core, and the moves of their inputs, are given functions of the token and the state of
the node (Lemmas 13.25 and 14.24: at the lifts of the letters the state is the lift, the twist and
the twist of the input line).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion CToken readsOn)

/-! ## Subterms at their places -/

section Sub

variable {n : ℕ} {S : CouponSignature n}

/-- Every node has at least one token. -/
theorem tokens_length_pos (c : CExpr S) : 0 < c.tokens.length := by
  cases c <;> simp [CExpr.tokens]

/-- A composite has the tokens of its arms and one more. -/
theorem tokens_length_comp (f g : CExpr S) :
    (CExpr.comp f g).tokens.length = f.tokens.length + g.tokens.length + 1 := by
  simp only [CExpr.tokens, List.length_append, List.length_singleton]

/-- A tensor product has the tokens of its arms and one more. -/
theorem tokens_length_tensor (f g : CExpr S) :
    (CExpr.tensor f g).tokens.length = f.tokens.length + g.tokens.length + 1 := by
  simp only [CExpr.tokens, List.length_append, List.length_singleton]

/-- The variables of a composite are those of its arms. -/
theorem nVars_comp (f g : CExpr S) : nVars (CExpr.comp f g) = nVars f + nVars g := by
  simp [nVars, CExpr.varKinds]

/-- The variables of a tensor product are those of its arms. -/
theorem nVars_tensor (f g : CExpr S) : nVars (CExpr.tensor f g) = nVars f + nVars g := by
  simp [nVars, CExpr.varKinds]

/-- The token of the root of a subterm whose tokens start at `q`. -/
def rootAt (q : ℕ) (s : CExpr S) : ℕ := q + s.tokens.length - 1

/-- **A subterm at its place**: `SubAt c q v s q' v'` says that `s` is a subterm of `c` (whose tokens start at `q`
and whose variables start at `v`), with tokens starting at `q'` and variables starting at `v'`. -/
inductive SubAt (c : CExpr S) (q v : ℕ) : CExpr S → ℕ → ℕ → Prop
  | refl : SubAt c q v c q v
  | compL {f g : CExpr S} {q' v' : ℕ} : SubAt c q v (.comp f g) q' v' → SubAt c q v f q' v'
  | compR {f g : CExpr S} {q' v' : ℕ} : SubAt c q v (.comp f g) q' v' →
      SubAt c q v g (q' + f.tokens.length) (v' + nVars f)
  | tens_l {f g : CExpr S} {q' v' : ℕ} : SubAt c q v (.tensor f g) q' v' → SubAt c q v f q' v'
  | tens_r {f g : CExpr S} {q' v' : ℕ} : SubAt c q v (.tensor f g) q' v' →
      SubAt c q v g (q' + f.tokens.length) (v' + nVars f)

/-- The tag of the root token of a compressed expression. -/
def rootTag : CExpr S → ℕ
  | .occ _ => 0
  | .read _ => 1
  | .table _ _ _ => 2
  | .identity _ => 3
  | .cup _ => 4
  | .cap _ => 5
  | .select [] => 6
  | .select (_ :: _) => 7
  | .comp _ _ => 8
  | .tensor _ _ => 9

/-- The root of the second arm of a composite is the token before the root of the composite. -/
theorem rootAt_comp_g (q : ℕ) (f g : CExpr S) :
    rootAt (q + f.tokens.length) g = rootAt q (CExpr.comp f g) - 1 := by
  have := tokens_length_pos g
  simp only [rootAt, tokens_length_comp]
  omega

/-- The root of the second arm of a tensor product is the token before the root of the product. -/
theorem rootAt_tensor_g (q : ℕ) (f g : CExpr S) :
    rootAt (q + f.tokens.length) g = rootAt q (CExpr.tensor f g) - 1 := by
  have := tokens_length_pos g
  simp only [rootAt, tokens_length_tensor]
  omega

/-- The root of a node starting at `q` is its last token `q + n - 1`. -/
theorem rootAt_f (q : ℕ) (f : CExpr S) : rootAt q f = q + f.tokens.length - 1 := rfl

end Sub

/-! ## The parts of the tuple of variables -/

section Seg

variable {n : ℕ} {S : CouponSignature n} {α : Type}

/-- The part of the tuple of variables of a subterm whose variables start at `v`. -/
def yseg (y : List α) (v : ℕ) (s : CExpr S) : List α := (y.drop v).take (nVars s)

/-- The first part of the tuple segment of a composite is the segment of the first arm. -/
theorem yseg_comp_left (y : List α) (v : ℕ) (f g : CExpr S) :
    (yseg y v (CExpr.comp f g)).take (nVars f) = yseg y v f := by
  rw [yseg, yseg, List.take_take, nVars_comp, Nat.min_eq_left (Nat.le_add_right _ _)]

/-- The rest of the tuple segment of a composite is the segment of the second arm. -/
theorem yseg_comp_right (y : List α) (v : ℕ) (f g : CExpr S) :
    (yseg y v (CExpr.comp f g)).drop (nVars f) = yseg y (v + nVars f) g := by
  rw [yseg, yseg, List.drop_take, nVars_comp, List.drop_drop, Nat.add_sub_cancel_left]

/-- The first part of the tuple segment of a tensor product is the segment of the first arm. -/
theorem yseg_tensor_left (y : List α) (v : ℕ) (f g : CExpr S) :
    (yseg y v (CExpr.tensor f g)).take (nVars f) = yseg y v f := by
  rw [yseg, yseg, List.take_take, nVars_tensor, Nat.min_eq_left (Nat.le_add_right _ _)]

/-- The rest of the tuple segment of a tensor product is the segment of the second arm. -/
theorem yseg_tensor_right (y : List α) (v : ℕ) (f g : CExpr S) :
    (yseg y v (CExpr.tensor f g)).drop (nVars f) = yseg y (v + nVars f) g := by
  rw [yseg, yseg, List.drop_take, nVars_tensor, List.drop_drop, Nat.add_sub_cancel_left]

end Seg

/-! ## The top label reads the first variables only -/

section Top

variable {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ} (code : R.Perms ↪ Fin d)

/-- The top label of a node depends only on the first `m` entries of the tuple when the node has at most `m`
variables. -/
theorem topC_take : ∀ (c : CExpr R.signature) (y : List (Fin d)) (m : ℕ), nVars c ≤ m →
    topC code c (y.take m) = topC code c y
  | .occ k, y, m, hm => by
      have hm' : 1 ≤ m := by simpa [nVars, CExpr.varKinds] using hm
      cases y with
      | nil => simp [topC]
      | cons a y =>
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          simp [topC]
  | .read _, _, _, _ => rfl
  | .table _ _ _, _, _, _ => rfl
  | .identity _, _, _, _ => rfl
  | .cup _, _, _, _ => rfl
  | .cap _, _, _, _ => rfl
  | .select _, _, _, _ => rfl
  | .comp f g, y, m, hm => by
      rw [nVars_comp] at hm
      simp only [topC]
      rw [List.take_take, Nat.min_eq_left (by omega : nVars f ≤ m), topC_take f y (nVars f) le_rfl,
        List.drop_take, topC_take g (y.drop (nVars f)) (m - nVars f) (by omega)]
  | .tensor f g, y, m, hm => by
      rw [nVars_tensor] at hm
      simp only [topC]
      rw [List.take_take, Nat.min_eq_left (by omega : nVars f ≤ m), topC_take f y (nVars f) le_rfl,
        List.drop_take, topC_take g (y.drop (nVars f)) (m - nVars f) (by omega)]

end Top

/-! ## The walk at a state of the frames -/

section WalkG

variable {G St Col : Type}
  (tag : ℕ → ℕ) (start nV iL : ℕ → ℕ) (tenL compR tenO : ℕ → G → G) (mvI mvO : ℕ → G → St → St)
  (island occR : ℕ → Bool)
  (leafR : ℕ → ℕ → ℕ → G → St → Col × St × ℕ) (leafO : ℕ → ℕ → ℕ → G → St → Col × St × ℕ)
  (islandCol : ℕ → ℕ → ℕ → G → St → St → Col)
  (tk dr : St → ℕ → St) (ct : St → St → St)
  (compC tensC : Col → Col → Col) (noneC : Col)

/-- A frame of the walk: its kind, the token of a root, the offsets of the variables and in the oracle, a state (a
twist, or a twist with the lifts) and a term. -/
abbrev WFrame (G St : Type) := ℕ × ℕ × ℕ × ℕ × G × St

/-- A result of the walk: a column of entries, an output term and a number of word nodes. -/
abbrev WRes (Col St : Type) := Col × St × ℕ

/-- **One step of the walk at a state of the frames.** Kinds: `0` visit, `1`/`2` the second arm and the end of a
composite, `3`/`4` those of a tensor product, `5`–`9` the same in the output-only walk, `10` the end of an island core.
The state of the first arm of a tensor product at the token `p` is `tenL p h` (`tenO p h` in the output-only walk,
its input moved by `mvO p h`), that of the second arm of a composite and of the output-only walk of an island core is
`compR p h`, the input of that walk moved by `mvI p h`; the other arms keep the state. -/
def wStepG : List (WFrame G St) × List (WRes Col St) → List (WFrame G St) × List (WRes Col St)
  | ([], Rs) => ([], Rs)
  | ((t, p, yv, off, h, σ) :: K, Rs) =>
      if t = 0 then
        if tag p = 8 ∧ island p = true then
          ((5, p, yv, off, compR p h, mvI p h σ) :: (10, p, yv, off, h, σ) :: K, Rs)
        else if tag p = 8 ∧ occR p = false then
          ((0, start (p - 1) - 1, yv, off, h, σ) :: (1, p, yv, off, h, σ) :: K, Rs)
        else if tag p = 9 then
          ((0, start (p - 1) - 1, yv, off, tenL p h, tk σ (iL (start (p - 1) - 1))) ::
            (3, p, yv, off, h, σ) :: K, Rs)
        else (K, leafR p yv off h σ :: Rs)
      else if t = 1 then
        match Rs with
        | (_, o, tf) :: _ =>
            ((0, p - 1, yv + nV (start (p - 1) - 1), off + tf, compR p h, o) :: (2, p, yv, off, h, σ) :: K, Rs)
        | [] => (K, Rs)
      else if t = 2 then
        match Rs with
        | (cg, og, tg) :: (cf, _, tf) :: Rs' => (K, (compC cf cg, og, tf + tg) :: Rs')
        | _ => (K, Rs)
      else if t = 3 then
        match Rs with
        | (_, _, tf) :: _ =>
            ((0, p - 1, yv + nV (start (p - 1) - 1), off + tf, h, dr σ (iL (start (p - 1) - 1))) ::
              (4, p, yv, off, h, σ) :: K, Rs)
        | [] => (K, Rs)
      else if t = 4 then
        match Rs with
        | (cg, og, tg) :: (cf, of, tf) :: Rs' => (K, (tensC cf cg, ct of og, tf + tg) :: Rs')
        | _ => (K, Rs)
      else if t = 5 then
        if tag p = 8 then ((5, start (p - 1) - 1, yv, off, h, σ) :: (6, p, yv, off, h, σ) :: K, Rs)
        else if tag p = 9 then
          ((5, start (p - 1) - 1, yv, off, tenO p h, mvO p h (tk σ (iL (start (p - 1) - 1)))) ::
            (8, p, yv, off, h, σ) :: K, Rs)
        else (K, leafO p yv off h σ :: Rs)
      else if t = 6 then
        match Rs with
        | (_, o, tf) :: _ => ((5, p - 1, yv + nV (start (p - 1) - 1), off + tf, h, o) :: (7, p, yv, off, h, σ) :: K, Rs)
        | [] => (K, Rs)
      else if t = 7 then
        match Rs with
        | (_, og, tg) :: (_, _, tf) :: Rs' => (K, (noneC, og, tf + tg) :: Rs')
        | _ => (K, Rs)
      else if t = 8 then
        match Rs with
        | (_, _, tf) :: _ =>
            ((5, p - 1, yv + nV (start (p - 1) - 1), off + tf, h, dr σ (iL (start (p - 1) - 1))) ::
              (9, p, yv, off, h, σ) :: K, Rs)
        | [] => (K, Rs)
      else if t = 9 then
        match Rs with
        | (_, og, tg) :: (_, of, tf) :: Rs' => (K, (noneC, ct of og, tf + tg) :: Rs')
        | _ => (K, Rs)
      else
        match Rs with
        | (_, sv, ts) :: Rs' => (K, (islandCol p yv off h σ sv, sv, ts) :: Rs')
        | [] => (K, Rs)

/-- The walk at a state of the frames is idle on an empty stack of frames. -/
theorem wStepG_nil (Rs : List (WRes Col St)) :
    wStepG tag start nV iL tenL compR tenO mvI mvO island occR leafR leafO islandCol tk dr ct compC tensC noneC
      ([], Rs) = ([], Rs) :=
  rfl

/-- The walk with an empty stack does not move. -/
theorem iterate_wStepG_nil (Rs : List (WRes Col St)) :
    ∀ k, (wStepG tag start nV iL tenL compR tenO mvI mvO island occR leafR leafO islandCol tk dr ct compC tensC
      noneC)^[k] ([], Rs) = ([], Rs)
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply, wStepG_nil, iterate_wStepG_nil Rs k]

/-! ### The transitions at a state of the frames -/

variable {tag start nV iL tenL compR tenO mvI mvO island occR leafR leafO islandCol tk dr ct compC tensC noneC}

/-- The walk step at a state of the frames with all its data, for the transition lemmas. -/
local notation "WG" => wStepG tag start nV iL tenL compR tenO mvI mvO island occR leafR leafO islandCol tk dr ct compC
  tensC noneC

/-- At a visit to a composite that is an island core, the walk pushes the output-only visit of the core and the frame
closing the island. -/
theorem stepG_visit_island {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} {Rs : List (WRes Col St)}
    (h8 : tag p = 8) (hi : island p = true) :
    WG ((0, p, yv, off, h, σ) :: K, Rs) =
      ((5, p, yv, off, compR p h, mvI p h σ) :: (10, p, yv, off, h, σ) :: K, Rs) := by
  simp [wStepG, h8, hi]

/-- At a visit to a composite that is neither an island nor a block, the walk pushes the visit of the first arm and
the frame between the arms. -/
theorem stepG_visit_comp {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} {Rs : List (WRes Col St)}
    (h8 : tag p = 8) (hi : island p = false) (ho : occR p = false) :
    WG ((0, p, yv, off, h, σ) :: K, Rs) =
      ((0, start (p - 1) - 1, yv, off, h, σ) :: (1, p, yv, off, h, σ) :: K, Rs) := by
  simp [wStepG, h8, hi, ho]

/-- At a visit to a tensor product, the walk pushes the visit of the left arm at the state `tenL` and the first part
of the word, and the frame between the arms. -/
theorem stepG_visit_tensor {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} {Rs : List (WRes Col St)}
    (h9 : tag p = 9) :
    WG ((0, p, yv, off, h, σ) :: K, Rs) =
      ((0, start (p - 1) - 1, yv, off, tenL p h, tk σ (iL (start (p - 1) - 1))) :: (3, p, yv, off, h, σ) :: K, Rs) := by
  simp [wStepG, h9]

/-- At a visit to a token read as a block, the walk pops the frame and pushes the leaf result. -/
theorem stepG_visit_block {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} {Rs : List (WRes Col St)}
    (h8 : tag p = 8 → island p = false ∧ occR p = true) (h9 : tag p ≠ 9) :
    WG ((0, p, yv, off, h, σ) :: K, Rs) = (K, leafR p yv off h σ :: Rs) := by
  by_cases e : tag p = 8
  · obtain ⟨hi, ho⟩ := h8 e
    simp [wStepG, e, hi, ho]
  · simp [wStepG, e, h9]

/-- Between the arms of a composite, the walk visits the second arm after the variables and the oracle offset of the
first, at the state `compR` and the output word of the first. -/
theorem stepG_compMid {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} (r : WRes Col St)
    (Rs : List (WRes Col St)) :
    WG ((1, p, yv, off, h, σ) :: K, r :: Rs) =
      ((0, p - 1, yv + nV (start (p - 1) - 1), off + r.2.2, compR p h, r.2.1) :: (2, p, yv, off, h, σ) :: K,
        r :: Rs) := by
  obtain ⟨cf, o, tf⟩ := r
  simp [wStepG]

/-- After both arms of a composite, the walk pushes the composed column, the output word of the second arm and the
summed length. -/
theorem stepG_compEnd {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} (rg rf : WRes Col St)
    (Rs : List (WRes Col St)) :
    WG ((2, p, yv, off, h, σ) :: K, rg :: rf :: Rs) = (K, (compC rf.1 rg.1, rg.2.1, rf.2.2 + rg.2.2) :: Rs) := by
  obtain ⟨cg, og, tg⟩ := rg
  obtain ⟨cf, of, tf⟩ := rf
  simp [wStepG]

/-- Between the arms of a tensor product, the walk visits the right arm at the rest of the selected word. -/
theorem stepG_tensMid {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} (r : WRes Col St)
    (Rs : List (WRes Col St)) :
    WG ((3, p, yv, off, h, σ) :: K, r :: Rs) =
      ((0, p - 1, yv + nV (start (p - 1) - 1), off + r.2.2, h, dr σ (iL (start (p - 1) - 1))) ::
        (4, p, yv, off, h, σ) :: K, r :: Rs) := by
  obtain ⟨cf, o, tf⟩ := r
  simp [wStepG]

/-- After both arms of a tensor product, the walk pushes the tensor column, the joined output words and the summed
length. -/
theorem stepG_tensEnd {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} (rg rf : WRes Col St)
    (Rs : List (WRes Col St)) :
    WG ((4, p, yv, off, h, σ) :: K, rg :: rf :: Rs) =
      (K, (tensC rf.1 rg.1, ct rf.2.1 rg.2.1, rf.2.2 + rg.2.2) :: Rs) := by
  obtain ⟨cg, og, tg⟩ := rg
  obtain ⟨cf, of, tf⟩ := rf
  simp [wStepG]

/-- In the output-only walk, a visit to a composite pushes the visit of the first arm and the frame between the arms.
-/
theorem stepG_visitO_comp {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} {Rs : List (WRes Col St)}
    (h8 : tag p = 8) :
    WG ((5, p, yv, off, h, σ) :: K, Rs) =
      ((5, start (p - 1) - 1, yv, off, h, σ) :: (6, p, yv, off, h, σ) :: K, Rs) := by
  simp [wStepG, h8]

/-- In the output-only walk, a visit to a tensor product pushes the visit of the left arm at the state `tenO` and the
moved first part of the word, and the frame between the arms. -/
theorem stepG_visitO_tensor {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} {Rs : List (WRes Col St)}
    (h9 : tag p = 9) :
    WG ((5, p, yv, off, h, σ) :: K, Rs) =
      ((5, start (p - 1) - 1, yv, off, tenO p h, mvO p h (tk σ (iL (start (p - 1) - 1)))) ::
        (8, p, yv, off, h, σ) :: K, Rs) := by
  simp [wStepG, h9]

/-- In the output-only walk, a visit to a leaf pops the frame and pushes the output-only leaf result. -/
theorem stepG_visitO_leaf {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} {Rs : List (WRes Col St)}
    (h8 : tag p ≠ 8) (h9 : tag p ≠ 9) :
    WG ((5, p, yv, off, h, σ) :: K, Rs) = (K, leafO p yv off h σ :: Rs) := by
  simp [wStepG, h8, h9]

/-- In the output-only walk, between the arms of a composite, the walk visits the second arm at the output word of the
first. -/
theorem stepG_compMidO {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} (r : WRes Col St)
    (Rs : List (WRes Col St)) :
    WG ((6, p, yv, off, h, σ) :: K, r :: Rs) =
      ((5, p - 1, yv + nV (start (p - 1) - 1), off + r.2.2, h, r.2.1) :: (7, p, yv, off, h, σ) :: K, r :: Rs) := by
  obtain ⟨cf, o, tf⟩ := r
  simp [wStepG]

/-- In the output-only walk, after both arms of a composite, the walk pushes the empty column, the output word of the
second arm and the summed length. -/
theorem stepG_compEndO {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} (rg rf : WRes Col St)
    (Rs : List (WRes Col St)) :
    WG ((7, p, yv, off, h, σ) :: K, rg :: rf :: Rs) = (K, (noneC, rg.2.1, rf.2.2 + rg.2.2) :: Rs) := by
  obtain ⟨cg, og, tg⟩ := rg
  obtain ⟨cf, of, tf⟩ := rf
  simp [wStepG]

/-- In the output-only walk, between the arms of a tensor product, the walk visits the right arm at the rest of the
word. -/
theorem stepG_tensMidO {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} (r : WRes Col St)
    (Rs : List (WRes Col St)) :
    WG ((8, p, yv, off, h, σ) :: K, r :: Rs) =
      ((5, p - 1, yv + nV (start (p - 1) - 1), off + r.2.2, h, dr σ (iL (start (p - 1) - 1))) ::
        (9, p, yv, off, h, σ) :: K, r :: Rs) := by
  obtain ⟨cf, o, tf⟩ := r
  simp [wStepG]

/-- In the output-only walk, after both arms of a tensor product, the walk pushes the empty column, the joined output
words and the summed length. -/
theorem stepG_tensEndO {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} (rg rf : WRes Col St)
    (Rs : List (WRes Col St)) :
    WG ((9, p, yv, off, h, σ) :: K, rg :: rf :: Rs) = (K, (noneC, ct rf.2.1 rg.2.1, rf.2.2 + rg.2.2) :: Rs) := by
  obtain ⟨cg, og, tg⟩ := rg
  obtain ⟨cf, of, tf⟩ := rf
  simp [wStepG]

/-- At the end of an island, the walk replaces the result of the output-only walk by the island column with the same
output word and length. -/
theorem stepG_islandEnd {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} (r : WRes Col St)
    (Rs : List (WRes Col St)) :
    WG ((10, p, yv, off, h, σ) :: K, r :: Rs) = (K, (islandCol p yv off h σ r.2.1, r.2.1, r.2.2) :: Rs) := by
  obtain ⟨cs, sv, ts⟩ := r
  simp [wStepG]

end WalkG

/-! ## The walk -/

section Walk

variable {G St Col : Type} [Mul G] [One G]
  (tag : ℕ → ℕ) (start nV iL : ℕ → ℕ) (topR : ℕ → G) (island occR : ℕ → Bool)
  (leafR : ℕ → ℕ → ℕ → G → St → Col × St × ℕ) (leafO : ℕ → ℕ → ℕ → St → Col × St × ℕ)
  (islandCol : ℕ → ℕ → ℕ → G → St → St → Col)
  (tk dr : St → ℕ → St) (mv : G → St → St) (ct : St → St → St)
  (compC tensC : Col → Col → Col) (noneC : Col)

/-- **One step of the walk**: the walk at the twists of the frames (`wStepG`), the first arm of a tensor product at the
token `p` at the twist `topR (p - 1) * h` (its input moved by `topR (p - 1)` in the output-only walk), the second arm
of a composite and the output-only walk of an island core at the twist `1`, the input of that walk moved by `h`. -/
def wStep : List (WFrame G St) × List (WRes Col St) → List (WFrame G St) × List (WRes Col St) :=
  wStepG tag start nV iL (fun p h => topR (p - 1) * h) (fun _ _ => 1) (fun _ h => h) (fun _ h σ => mv h σ)
    (fun p _ σ => mv (topR (p - 1)) σ) island occR leafR (fun p yv off _ σ => leafO p yv off σ) islandCol tk dr ct
    compC tensC noneC

/-- The walk is idle on an empty stack of frames. -/
theorem wStep_nil (Rs : List (WRes Col St)) :
    wStep tag start nV iL topR island occR leafR leafO islandCol tk dr mv ct compC tensC noneC ([], Rs) = ([], Rs) :=
  rfl

/-- The walk at the twists with an empty stack does not move. -/
theorem iterate_wStep_nil (Rs : List (WRes Col St)) :
    ∀ k, (wStep tag start nV iL topR island occR leafR leafO islandCol tk dr mv ct compC tensC noneC)^[k] ([], Rs) =
      ([], Rs)
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply, wStep_nil, iterate_wStep_nil Rs k]

/-! ### The transitions -/

variable {tag start nV iL topR island occR leafR leafO islandCol tk dr mv ct compC tensC noneC}

/-- The walk step with all its data, for the transition lemmas. -/
local notation "W" => wStep tag start nV iL topR island occR leafR leafO islandCol tk dr mv ct compC tensC noneC

/-- At the twists, a visit to an island core pushes its output-only visit at the twist `1` and the moved word, and the
frame closing the island. -/
theorem step_visit_island {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} {Rs : List (WRes Col St)}
    (h8 : tag p = 8) (hi : island p = true) :
    W ((0, p, yv, off, h, σ) :: K, Rs) = ((5, p, yv, off, 1, mv h σ) :: (10, p, yv, off, h, σ) :: K, Rs) := by
  simp [wStep, wStepG,h8, hi]

/-- At the twists, a visit to a composite that is neither an island nor a block pushes the visit of the first arm and
the frame between the arms. -/
theorem step_visit_comp {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} {Rs : List (WRes Col St)}
    (h8 : tag p = 8) (hi : island p = false) (ho : occR p = false) :
    W ((0, p, yv, off, h, σ) :: K, Rs) =
      ((0, start (p - 1) - 1, yv, off, h, σ) :: (1, p, yv, off, h, σ) :: K, Rs) := by
  simp [wStep, wStepG,h8, hi, ho]

/-- At the twists, a visit to a tensor product pushes the visit of the left arm at the twist multiplied by the top
label of the right arm, and the frame between the arms. -/
theorem step_visit_tensor {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} {Rs : List (WRes Col St)}
    (h9 : tag p = 9) :
    W ((0, p, yv, off, h, σ) :: K, Rs) =
      ((0, start (p - 1) - 1, yv, off, topR (p - 1) * h, tk σ (iL (start (p - 1) - 1))) ::
        (3, p, yv, off, h, σ) :: K, Rs) := by
  simp [wStep, wStepG,h9]

/-- At the twists, a visit to a token read as a block pops the frame and pushes the leaf result. -/
theorem step_visit_block {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} {Rs : List (WRes Col St)}
    (h8 : tag p = 8 → island p = false ∧ occR p = true) (h9 : tag p ≠ 9) :
    W ((0, p, yv, off, h, σ) :: K, Rs) = (K, leafR p yv off h σ :: Rs) := by
  by_cases e : tag p = 8
  · obtain ⟨hi, ho⟩ := h8 e
    simp [wStep, wStepG,e, hi, ho]
  · simp [wStep, wStepG,e, h9]

/-- At the twists, between the arms of a composite, the walk visits the second arm at the twist `1` and the output
word of the first. -/
theorem step_compMid {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} (r : WRes Col St)
    (Rs : List (WRes Col St)) :
    W ((1, p, yv, off, h, σ) :: K, r :: Rs) =
      ((0, p - 1, yv + nV (start (p - 1) - 1), off + r.2.2, 1, r.2.1) :: (2, p, yv, off, h, σ) :: K, r :: Rs) := by
  obtain ⟨cf, o, tf⟩ := r
  simp [wStep, wStepG]

/-- At the twists, after both arms of a composite, the walk pushes the composed column, the output word of the second
arm and the summed length. -/
theorem step_compEnd {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} (rg rf : WRes Col St)
    (Rs : List (WRes Col St)) :
    W ((2, p, yv, off, h, σ) :: K, rg :: rf :: Rs) = (K, (compC rf.1 rg.1, rg.2.1, rf.2.2 + rg.2.2) :: Rs) := by
  obtain ⟨cg, og, tg⟩ := rg
  obtain ⟨cf, of, tf⟩ := rf
  simp [wStep, wStepG]

/-- At the twists, between the arms of a tensor product, the walk visits the right arm at the rest of the word. -/
theorem step_tensMid {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} (r : WRes Col St)
    (Rs : List (WRes Col St)) :
    W ((3, p, yv, off, h, σ) :: K, r :: Rs) =
      ((0, p - 1, yv + nV (start (p - 1) - 1), off + r.2.2, h, dr σ (iL (start (p - 1) - 1))) ::
        (4, p, yv, off, h, σ) :: K, r :: Rs) := by
  obtain ⟨cf, o, tf⟩ := r
  simp [wStep, wStepG]

/-- At the twists, after both arms of a tensor product, the walk pushes the tensor column, the joined output words and
the summed length. -/
theorem step_tensEnd {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} (rg rf : WRes Col St)
    (Rs : List (WRes Col St)) :
    W ((4, p, yv, off, h, σ) :: K, rg :: rf :: Rs) =
      (K, (tensC rf.1 rg.1, ct rf.2.1 rg.2.1, rf.2.2 + rg.2.2) :: Rs) := by
  obtain ⟨cg, og, tg⟩ := rg
  obtain ⟨cf, of, tf⟩ := rf
  simp [wStep, wStepG]

/-- At the twists, in the output-only walk, a visit to a composite pushes the visit of the first arm and the frame
between the arms. -/
theorem step_visitO_comp {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} {Rs : List (WRes Col St)}
    (h8 : tag p = 8) :
    W ((5, p, yv, off, h, σ) :: K, Rs) = ((5, start (p - 1) - 1, yv, off, h, σ) :: (6, p, yv, off, h, σ) :: K, Rs) := by
  simp [wStep, wStepG,h8]

/-- At the twists, in the output-only walk, a visit to a tensor product pushes the visit of the left arm at the first
part of the word moved by the top label of the right arm. -/
theorem step_visitO_tensor {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} {Rs : List (WRes Col St)}
    (h9 : tag p = 9) :
    W ((5, p, yv, off, h, σ) :: K, Rs) =
      ((5, start (p - 1) - 1, yv, off, h, mv (topR (p - 1)) (tk σ (iL (start (p - 1) - 1)))) ::
        (8, p, yv, off, h, σ) :: K, Rs) := by
  simp [wStep, wStepG,h9]

/-- At the twists, in the output-only walk, a visit to a leaf pushes the output-only leaf result. -/
theorem step_visitO_leaf {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} {Rs : List (WRes Col St)}
    (h8 : tag p ≠ 8) (h9 : tag p ≠ 9) :
    W ((5, p, yv, off, h, σ) :: K, Rs) = (K, leafO p yv off σ :: Rs) := by
  simp [wStep, wStepG,h8, h9]

/-- At the twists, in the output-only walk, between the arms of a composite, the walk visits the second arm at the
output word of the first. -/
theorem step_compMidO {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} (r : WRes Col St)
    (Rs : List (WRes Col St)) :
    W ((6, p, yv, off, h, σ) :: K, r :: Rs) =
      ((5, p - 1, yv + nV (start (p - 1) - 1), off + r.2.2, h, r.2.1) :: (7, p, yv, off, h, σ) :: K, r :: Rs) := by
  obtain ⟨cf, o, tf⟩ := r
  simp [wStep, wStepG]

/-- At the twists, in the output-only walk, after both arms of a composite, the walk pushes the empty column with the
output word of the second arm. -/
theorem step_compEndO {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} (rg rf : WRes Col St)
    (Rs : List (WRes Col St)) :
    W ((7, p, yv, off, h, σ) :: K, rg :: rf :: Rs) = (K, (noneC, rg.2.1, rf.2.2 + rg.2.2) :: Rs) := by
  obtain ⟨cg, og, tg⟩ := rg
  obtain ⟨cf, of, tf⟩ := rf
  simp [wStep, wStepG]

/-- At the twists, in the output-only walk, between the arms of a tensor product, the walk visits the right arm at the
rest of the word. -/
theorem step_tensMidO {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} (r : WRes Col St)
    (Rs : List (WRes Col St)) :
    W ((8, p, yv, off, h, σ) :: K, r :: Rs) =
      ((5, p - 1, yv + nV (start (p - 1) - 1), off + r.2.2, h, dr σ (iL (start (p - 1) - 1))) ::
        (9, p, yv, off, h, σ) :: K, r :: Rs) := by
  obtain ⟨cf, o, tf⟩ := r
  simp [wStep, wStepG]

/-- At the twists, in the output-only walk, after both arms of a tensor product, the walk pushes the empty column with
the joined output words. -/
theorem step_tensEndO {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} (rg rf : WRes Col St)
    (Rs : List (WRes Col St)) :
    W ((9, p, yv, off, h, σ) :: K, rg :: rf :: Rs) = (K, (noneC, ct rf.2.1 rg.2.1, rf.2.2 + rg.2.2) :: Rs) := by
  obtain ⟨cg, og, tg⟩ := rg
  obtain ⟨cf, of, tf⟩ := rf
  simp [wStep, wStepG]

/-- At the twists, at the end of an island, the walk replaces the result of the output-only walk by the island column.
-/
theorem step_islandEnd {p yv off : ℕ} {h : G} {σ : St} {K : List (WFrame G St)} (r : WRes Col St)
    (Rs : List (WRes Col St)) :
    W ((10, p, yv, off, h, σ) :: K, r :: Rs) = (K, (islandCol p yv off h σ r.2.1, r.2.1, r.2.2) :: Rs) := by
  obtain ⟨cs, sv, ts⟩ := r
  simp [wStep, wStepG]

end Walk

/-! ## The number of steps -/

section Steps

variable {n : ℕ} {S : CouponSignature n} (isIslandC : CExpr S → Bool) (carries : Fin S.coupons → Bool)

/-- The steps of the output-only walk of a subterm. -/
def stepsO : CExpr S → ℕ
  | .comp f g => stepsO f + stepsO g + 3
  | .tensor f g => stepsO f + stepsO g + 3
  | _ => 1

/-- The steps of the walk of a subterm. -/
def stepsF : CExpr S → ℕ
  | .comp f g =>
      if isIslandC (.comp f g) then stepsO (.comp f g) + 2
      else if occReadNode carries f g then 1 else stepsF f + stepsF g + 3
  | .tensor f g => stepsF f + stepsF g + 3
  | _ => 1

/-- The output-only walk of a node takes at most three steps per token. -/
theorem stepsO_le : ∀ c : CExpr S, stepsO c ≤ 3 * c.tokens.length
  | .comp f g => by
      have := stepsO_le f
      have := stepsO_le g
      simp only [stepsO, tokens_length_comp]
      omega
  | .tensor f g => by
      have := stepsO_le f
      have := stepsO_le g
      simp only [stepsO, tokens_length_tensor]
      omega
  | .occ _ => by simp only [stepsO, CExpr.tokens, List.length_singleton]; omega
  | .read _ => by simp only [stepsO, CExpr.tokens, List.length_singleton]; omega
  | .table _ _ _ => by simp only [stepsO, CExpr.tokens, List.length_singleton]; omega
  | .identity _ => by simp only [stepsO, CExpr.tokens, List.length_singleton]; omega
  | .cup _ => by simp only [stepsO, CExpr.tokens, List.length_singleton]; omega
  | .cap _ => by simp only [stepsO, CExpr.tokens, List.length_singleton]; omega
  | .select _ => by simp only [stepsO, CExpr.tokens, List.length_cons, List.length_map]; omega

/-- The walk of a node takes at most four steps per token. -/
theorem stepsF_le : ∀ c : CExpr S, stepsF isIslandC carries c ≤ 4 * c.tokens.length
  | .comp f g => by
      have := stepsF_le f
      have := stepsF_le g
      have := stepsO_le (CExpr.comp f g)
      have := tokens_length_pos f
      have := tokens_length_pos g
      simp only [stepsF, tokens_length_comp] at *
      split_ifs <;> omega
  | .tensor f g => by
      have := stepsF_le f
      have := stepsF_le g
      simp only [stepsF, tokens_length_tensor]
      omega
  | .occ _ => by simp only [stepsF, CExpr.tokens, List.length_singleton]; omega
  | .read _ => by simp only [stepsF, CExpr.tokens, List.length_singleton]; omega
  | .table _ _ _ => by simp only [stepsF, CExpr.tokens, List.length_singleton]; omega
  | .identity _ => by simp only [stepsF, CExpr.tokens, List.length_singleton]; omega
  | .cup _ => by simp only [stepsF, CExpr.tokens, List.length_singleton]; omega
  | .cap _ => by simp only [stepsF, CExpr.tokens, List.length_singleton]; omega
  | .select _ => by simp only [stepsF, CExpr.tokens, List.length_cons, List.length_map]; omega

end Steps

end SymPlGH.Evaluation.Odd.Record.EvenProg
