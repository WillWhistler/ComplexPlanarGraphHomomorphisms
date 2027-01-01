module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenTokTests
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegProgram
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkEnvL
public import SymPlGH.Evaluation.Odd.Record.Core.CoreShapes
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeIsland
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeEval
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeKeyed
public import SymPlGH.Evaluation.Odd.Record.Even.EvenLeafShapes
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegAssembly

/-!
# The kinds and the shapes of the readings of the island cores at their tokens

Lemma 14.37 (the enlarged recursion form of an island core: a local coupon followed by a node, a tensor product of
nodes, a strip coupon followed by the identities of the outer words around a node, a leaf coupon, the enlarged leaf
of a decoder) and Lemma 14.36 (the blocks of the nested fold by the kind of the node, and the readings at the
bounded legs), over the postfix tokens of Lemma 14.37.

The kind of a node (`coreKind`) is read on the tokens of its subterm: the tag of its root token, the tags of the roots
of its arms (the second arm ends just before the root, the first just before the first token of the second, read off
the records), and the labels of its coupons. The shapes of the nodes read this way form a small language (`TokPat`):
a composite or a tensor product of two shapes, a node with a tag, a selection, any node; a shape holds on the tokens
at the root of a subterm exactly when it holds of the subterm (`TokPat.onToks_sub`). The enlarged leaf of a decoder is
one such shape (`decPat`), with the label of its leaf coupon read at the root of that coupon. So the kind of a node is the test `kindTest` on its tokens (`kindTest_tokens`), and the
program `kindTokProgram` computes it; on the environment of the walk at the lifts it is `routeKindP` (`routeKindP_kind`).

The number of the labels of a reading is the number of the variables of its node and of its turn slots, read at the root
token of the node on the environment (`labelLenProgram`, `routeLabLenProgram`); the turn slots are at most `KT` at every word node
where the word coordinates are bounded by `KT` (`turnLen_le_of_wordCoordsLe`). The word coordinates
of the leaves are bounded by one `KT` where the leaf entries are finitely many
(`leaf_wordCoordsLe`, `exists_leaf_wordCoordsLe`, Lemma 14.37). The output word of a leaf is that of
the output port of its table entry, read on its tokens (`outLenC_leaf`). The
shape of the reading at a token (`coreShapeP`, `routeShapeProgram`) is a leaf shape at the root of a leaf and, at the root of
a local composite, the local shape of its local coupon, with these lengths below the bounds (`routeShapeP_leaf`,
`routeShapeP_local`). The nodes of the visits reached in the walk of a core are subterms at their first tokens
(`walkVisits_subAt`), so the shapes give the shapes of the readings of the core (`coreReadShapes_route`). The right
outer word of a word subdivision is read at the fourth token from its end (`stripRightWord_tokens`,
`routeStripWordP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits eraseDecorated DecoProgram CompressedExpansion portWordAt
  finTypeBits OExpr Word WordProgram)
open SymPlGH.Record.Direct.CompileProg (NB BB PB ifProgram ifProgram_run lensOf)

/-! ## The shapes of the nodes on the tokens -/

/-- **The shapes of the nodes read on the tokens**: a composite or a tensor product of two shapes, a node with a tag, a
selection, any node. -/
inductive TokPat
  | comp (a b : TokPat)
  | tensor (a b : TokPat)
  | tag (k : ℕ)
  | sel
  | any

namespace TokPat

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A shape at a position of the tokens**, the arms read off the records: the second arm ends just before the root,
the first just before the first token of the second. -/
def onToks (ts : List CToken) (recs : List (ARec R.Perms)) : TokPat → ℕ → Bool
  | .comp a b, p => ((tokAt ts p).1 == 8) && a.onToks ts recs (startAt recs (p - 1) - 1) && b.onToks ts recs (p - 1)
  | .tensor a b, p => ((tokAt ts p).1 == 9) && a.onToks ts recs (startAt recs (p - 1) - 1) &&
      b.onToks ts recs (p - 1)
  | .tag k, p => (tokAt ts p).1 == k
  | .sel, p => ((tokAt ts p).1 == 6) || ((tokAt ts p).1 == 7)
  | .any, _ => true

variable {n : ℕ} {S : CouponSignature n}

/-- **A shape of an expression.** -/
def onExpr : TokPat → CExpr S → Bool
  | .comp a b, .comp f g => a.onExpr f && b.onExpr g
  | .tensor a b, .tensor f g => a.onExpr f && b.onExpr g
  | .tag k, s => rootTag s == k
  | .sel, .select _ => true
  | .any, _ => true
  | _, _ => false

theorem onExpr_comp_iff {a b : TokPat} {s : CExpr S} :
    (TokPat.comp a b).onExpr s = true ↔ ∃ f g, s = .comp f g ∧ a.onExpr f = true ∧ b.onExpr g = true := by
  cases s with
  | comp f g => simp [onExpr]
  | _ => simp [onExpr]

theorem onExpr_tensor_iff {a b : TokPat} {s : CExpr S} :
    (TokPat.tensor a b).onExpr s = true ↔ ∃ f g, s = .tensor f g ∧ a.onExpr f = true ∧ b.onExpr g = true := by
  cases s with
  | tensor f g => simp [onExpr]
  | _ => simp [onExpr]

theorem onExpr_sel_iff {s : CExpr S} : TokPat.sel.onExpr s = true ↔ ∃ ls, s = .select ls := by
  cases s with
  | select ls => simp [onExpr]
  | _ => simp [onExpr]

theorem onExpr_tag_iff {k : ℕ} {s : CExpr S} : (TokPat.tag k).onExpr s = true ↔ rootTag s = k := by
  simp [onExpr]

theorem rootTag_eq_two' {s : CExpr S} (h : rootTag s = 2) : ∃ l a b, s = .table l a b := by
  cases s with
  | table l a b => exact ⟨l, a, b, rfl⟩
  | select ls => cases ls <;> simp [rootTag] at h
  | _ => simp [rootTag] at h

theorem rootTag_eq_three' {s : CExpr S} (h : rootTag s = 3) : ∃ w, s = .identity w := by
  cases s with
  | identity w => exact ⟨w, rfl⟩
  | select ls => cases ls <;> simp [rootTag] at h
  | _ => simp [rootTag] at h

theorem rootTag_eq_zero' {s : CExpr S} (h : rootTag s = 0) : ∃ k, s = .occ k := by
  cases s with
  | occ k => exact ⟨k, rfl⟩
  | select ls => cases ls <;> simp [rootTag] at h
  | _ => simp [rootTag] at h

theorem rootTag_eq_five' {s : CExpr S} (h : rootTag s = 5) : ∃ w, s = .cap w := by
  cases s with
  | cap w => exact ⟨w, rfl⟩
  | select ls => cases ls <;> simp [rootTag] at h
  | _ => simp [rootTag] at h

variable {d : ℕ} (code : R.Perms ↪ Fin d)

local notation "RC" => recsOf code (eraseDecorated []) ([] : List (Fin d))

/-- The root of the first arm of a binary node, read off the records of the tokens of an expression. -/
theorem start_sub_comp {c f g : CExpr R.signature} {q v : ℕ} (hs : SubAt c 0 0 (.comp f g) q v) :
    startAt (RC c 0 0) (rootAt q (.comp f g) - 1) - 1 = rootAt q f := by
  have hg := SubAt.compR hs
  unfold startAt
  rw [← rootAt_comp_g, recAt_root code (eraseDecorated []) [] c hg]
  simp [recOf, rootAt]

theorem start_sub_tensor {c f g : CExpr R.signature} {q v : ℕ} (hs : SubAt c 0 0 (.tensor f g) q v) :
    startAt (RC c 0 0) (rootAt q (.tensor f g) - 1) - 1 = rootAt q f := by
  have hg := SubAt.tens_r hs
  unfold startAt
  rw [← rootAt_tensor_g, recAt_root code (eraseDecorated []) [] c hg]
  simp [recOf, rootAt]

/-- **A shape holds on the tokens at the root of a subterm exactly when it holds of the subterm.** -/
theorem onToks_sub (c : CExpr R.signature) : ∀ (P : TokPat) {s : CExpr R.signature} {q v : ℕ},
    SubAt c 0 0 s q v → P.onToks c.tokens (RC c 0 0) (rootAt q s) = P.onExpr s
  | .comp a b, s, q, v, hs => by
      rw [onToks, tag_sub hs]
      cases s with
      | comp f g =>
          rw [start_sub_comp code hs, ← rootAt_comp_g, onToks_sub c a (SubAt.compL hs),
            onToks_sub c b (SubAt.compR hs)]
          simp [onExpr, rootTag]
      | select ls => cases ls <;> simp [rootTag, onExpr]
      | _ => simp [rootTag, onExpr]
  | .tensor a b, s, q, v, hs => by
      rw [onToks, tag_sub hs]
      cases s with
      | tensor f g =>
          rw [start_sub_tensor code hs, ← rootAt_tensor_g, onToks_sub c a (SubAt.tens_l hs),
            onToks_sub c b (SubAt.tens_r hs)]
          simp [onExpr, rootTag]
      | select ls => cases ls <;> simp [rootTag, onExpr]
      | _ => simp [rootTag, onExpr]
  | .tag k, s, q, v, hs => by
      rw [onToks, tag_sub hs]
      rfl
  | .sel, s, q, v, hs => by
      rw [onToks, tag_sub hs]
      cases s with
      | select ls => cases ls <;> simp [rootTag, onExpr]
      | _ => simp [rootTag, onExpr]
  | .any, s, q, v, hs => rfl

end TokPat

/-! ## The kinds of the nodes on their tokens -/

section Kinds

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The shape of the enlarged leaf of a decoder** (`isLeafC`): the decoder step between the two rails, beside the
identity of its leg, and the cap closing the port beside it, followed by a leaf coupon. -/
def decPat : TokPat :=
  .comp (.tensor (.tag 3) (.tensor (.comp (.tensor (.comp .sel (.comp (.tag 0) (.tensor .sel (.tag 3)))) (.tag 3))
    (.tensor (.tag 3) (.tensor (.tag 5) (.tag 3)))) (.tag 3))) (.tag 2)

/-- The shape of the identities of the outer words around the child of a word subdivision. -/
def stripPat : TokPat := .tensor (.tag 3) (.tensor .any (.tag 3))

/-- **The kind code of a node on its tokens** (`coreNodeKindCode` of `coreKind`), the arms read off the records: a
table entry by its label, an identity, a composite by its first arm (a local coupon, a strip coupon before the
identities of the outer words, or the enlarged leaf of a decoder with the label of its coupon), a tensor product by
its arms. -/
def kindTest (localL stripL leafL : ℕ → Bool) (ts : List CToken) (recs : List (ARec R.Perms)) : ℕ :=
  let p := ts.length - 1
  let tg := fun i => (tokAt ts i).1
  let num := fun i => (tokAt ts i).2.1
  let fst := fun i => startAt recs (i - 1) - 1
  if tg p = 2 then (if leafL (num p) then 0 else 7)
  else if tg p = 3 then 6
  else if tg p = 8 then
    if tg (fst p) = 2 then
      (if localL (num (fst p)) then 1
        else if (stripL (num (fst p)) && stripPat.onToks ts recs (p - 1)) = true then 2 else 7)
    else if (decPat.onToks ts recs p && leafL (num (p - 1))) = true then 0 else 7
  else if tg p = 9 then
    (if ((tg (fst p) == 3) && (tg (p - 1) == 9) && (tg (p - 1 - 1) == 3)) = true then 4
      else if tg (p - 1) = 3 then 5 else 3)
  else 7

variable {d : ℕ} (code : R.Perms ↪ Fin d) (localL stripL leafL : ℕ → Bool)

local notation "RC" => recsOf code (eraseDecorated []) ([] : List (Fin d))

/-- The shape of the identities of the outer words around a node. -/
theorem stripPat_iff {g : CExpr R.signature} :
    stripPat.onExpr g = true ↔ ∃ w x w', g = .tensor (.identity w) (.tensor x (.identity w')) := by
  constructor
  · intro h
    obtain ⟨f₁, g₁, rfl, h₁, h₂⟩ := TokPat.onExpr_tensor_iff.mp h
    obtain ⟨w, rfl⟩ := TokPat.rootTag_eq_three' (TokPat.onExpr_tag_iff.mp h₁)
    obtain ⟨x, g₂, rfl, -, h₃⟩ := TokPat.onExpr_tensor_iff.mp h₂
    obtain ⟨w', rfl⟩ := TokPat.rootTag_eq_three' (TokPat.onExpr_tag_iff.mp h₃)
    exact ⟨w, x, w', rfl⟩
  · rintro ⟨w, x, w', rfl⟩
    simp [stripPat, TokPat.onExpr, rootTag]

/-- The strip test on the identities around the child of a word subdivision. -/
theorem stripPat_isStripC (l : ℕ) (a b : ℕ × Bool) (g : CExpr R.signature) :
    (stripL l && stripPat.onExpr g) = isStripC stripL (.comp (.table l a b) g) := by
  by_cases h : ∃ w x w', g = .tensor (.identity w) (.tensor x (.identity w'))
  · obtain ⟨w, x, w', rfl⟩ := h
    simp [stripPat, TokPat.onExpr, rootTag, isStripC]
  · have hf : stripPat.onExpr g = false := by
      cases h' : stripPat.onExpr g
      · rfl
      · exact absurd (stripPat_iff.mp h') h
    rw [hf, Bool.and_false]
    unfold isStripC
    split
    · rename_i heq
      obtain ⟨-, rfl⟩ := CExpr.comp.inj heq
      exact absurd ⟨_, _, _, rfl⟩ h
    · rfl

/-- A composite whose first arm is not a table entry is a leaf when it is the enlarged leaf of a decoder. -/
theorem coreKind_comp_of_ne_table {f g : CExpr R.signature} (hf : ∀ l a b, f ≠ .table l a b) :
    coreKind localL stripL leafL (.comp f g) =
      if isLeafC leafL (.comp f g) = true then .leaf else .none := by
  cases f with
  | table l a b => exact absurd rfl (hf l a b)
  | _ => simp [coreKind]

/-- The enlarged leaf of a decoder has the shape `decPat`. -/
theorem decPat_of_isLeafC {f g : CExpr R.signature} (h : isLeafC leafL (.comp f g) = true) :
    decPat.onExpr (.comp f g) = true := by
  unfold isLeafC at h
  split at h
  · rename_i heq
    cases heq
  · rename_i heq
    obtain ⟨rfl, rfl⟩ := CExpr.comp.inj heq
    simp [decPat, TokPat.onExpr, rootTag]
  · exact absurd h (by simp)

/-- **The kind test reads the kinds of the nodes** of the enlarged tree on their tokens. -/
theorem kindTest_tokens (s : CExpr R.signature) :
    kindTest localL stripL leafL s.tokens (RC s 0 0) = coreNodeKindCode (coreKind localL stripL leafL s) := by
  have hroot : s.tokens.length - 1 = rootAt 0 s := by simp [rootAt]
  have h0 : SubAt s 0 0 s 0 0 := SubAt.refl
  unfold kindTest
  dsimp only
  beta_reduce
  rw [hroot, tag_sub h0]
  cases s with
  | table l a b =>
      rw [num_sub_table h0]
      by_cases hl : leafL l <;> simp [rootTag, coreKind, coreNodeKindCode, hl]
  | identity w => simp [rootTag, coreKind, coreNodeKindCode]
  | tensor f g =>
      have hf := SubAt.tens_l h0
      have hg := SubAt.tens_r h0
      rw [TokPat.start_sub_tensor code h0, tag_sub hf, ← rootAt_tensor_g, tag_sub hg]
      simp only [rootTag]
      cases g with
      | tensor g₁ g₂ =>
          have hg₂ := SubAt.tens_r hg
          rw [← rootAt_tensor_g, tag_sub hg₂]
          cases f with
          | identity w =>
              cases g₂ with
              | identity w' => simp [rootTag, coreKind, coreNodeKindCode]
              | select ls => cases ls <;> simp [rootTag, coreKind, coreNodeKindCode]
              | _ => simp [rootTag, coreKind, coreNodeKindCode]
          | select ls =>
              cases ls <;> cases g₂ <;> simp [rootTag, coreKind, coreNodeKindCode]
          | _ => cases g₂ <;> simp [rootTag, coreKind, coreNodeKindCode]
      | identity w =>
          cases f with
          | select ls => cases ls <;> simp [coreKind, coreNodeKindCode]
          | _ => simp [coreKind, coreNodeKindCode]
      | select ls =>
          cases ls <;> cases f <;> simp [coreKind, coreNodeKindCode]
      | _ => cases f <;> simp [coreKind, coreNodeKindCode]
  | comp f g =>
      have hf := SubAt.compL h0
      have hg := SubAt.compR h0
      rw [TokPat.start_sub_comp code h0, tag_sub hf]
      have h8 : rootTag (CExpr.comp f g) = 8 := rfl
      simp only [h8, Nat.reduceEqDiff, ↓reduceIte]
      by_cases hft : ∃ l a b, f = .table l a b
      · obtain ⟨l, a, b, rfl⟩ := hft
        rw [num_sub_table hf, ← rootAt_comp_g, TokPat.onToks_sub code _ stripPat hg]
        have hs := stripPat_isStripC stripL l a b g
        by_cases hl : localL l
        · simp [rootTag, coreKind, coreNodeKindCode, hl]
        · by_cases hst : isStripC stripL (.comp (.table l a b) g) = true
          · rw [← hs] at hst
            simp [rootTag, coreKind, coreNodeKindCode, hl, hst, ← hs]
          · have hst' : (stripL l && stripPat.onExpr g) = false := by rw [hs]; simpa using hst
            simp [rootTag, coreKind, coreNodeKindCode, hl, hst', ← hs]
      · have hf' : ∀ l a b, f ≠ .table l a b := fun l a b h => hft ⟨l, a, b, h⟩
        have hr2 : rootTag f ≠ 2 := by
          intro h
          obtain ⟨l, a, b, rfl⟩ := TokPat.rootTag_eq_two' h
          exact hf' l a b rfl
        rw [coreKind_comp_of_ne_table localL stripL leafL hf', ite_eq_right_of_eq_false _ _ (eq_false hr2),
          TokPat.onToks_sub code _ decPat h0]
        by_cases hpat : decPat.onExpr (.comp f g) = true
        · obtain ⟨f', g', he, hT1, hL⟩ := TokPat.onExpr_comp_iff.mp hpat
          obtain ⟨rfl, rfl⟩ := CExpr.comp.inj he
          obtain ⟨l, a, b, rfl⟩ := TokPat.rootTag_eq_two' (TokPat.onExpr_tag_iff.mp hL)
          obtain ⟨I0, T2, rfl, hI0, hT2⟩ := TokPat.onExpr_tensor_iff.mp hT1
          obtain ⟨w0, rfl⟩ := TokPat.rootTag_eq_three' (TokPat.onExpr_tag_iff.mp hI0)
          obtain ⟨C1, I1, rfl, hC1, hI1⟩ := TokPat.onExpr_tensor_iff.mp hT2
          obtain ⟨w1, rfl⟩ := TokPat.rootTag_eq_three' (TokPat.onExpr_tag_iff.mp hI1)
          obtain ⟨A, B, rfl, hA, hB⟩ := TokPat.onExpr_comp_iff.mp hC1
          obtain ⟨C2, Ids, rfl, hC2, hIds⟩ := TokPat.onExpr_tensor_iff.mp hA
          obtain ⟨ds, rfl⟩ := TokPat.rootTag_eq_three' (TokPat.onExpr_tag_iff.mp hIds)
          obtain ⟨S1, C3, rfl, hS1, hC3⟩ := TokPat.onExpr_comp_iff.mp hC2
          obtain ⟨ls1, rfl⟩ := TokPat.onExpr_sel_iff.mp hS1
          obtain ⟨Oc, T6, rfl, hOc, hT6⟩ := TokPat.onExpr_comp_iff.mp hC3
          obtain ⟨k, rfl⟩ := TokPat.rootTag_eq_zero' (TokPat.onExpr_tag_iff.mp hOc)
          obtain ⟨S2, I2, rfl, hS2, hI2⟩ := TokPat.onExpr_tensor_iff.mp hT6
          obtain ⟨ls2, rfl⟩ := TokPat.onExpr_sel_iff.mp hS2
          obtain ⟨w2, rfl⟩ := TokPat.rootTag_eq_three' (TokPat.onExpr_tag_iff.mp hI2)
          obtain ⟨I3, T5, rfl, hI3, hT5⟩ := TokPat.onExpr_tensor_iff.mp hB
          obtain ⟨w3, rfl⟩ := TokPat.rootTag_eq_three' (TokPat.onExpr_tag_iff.mp hI3)
          obtain ⟨Cq, I4, rfl, hCq, hI4⟩ := TokPat.onExpr_tensor_iff.mp hT5
          obtain ⟨ds', rfl⟩ := TokPat.rootTag_eq_five' (TokPat.onExpr_tag_iff.mp hCq)
          obtain ⟨w4, rfl⟩ := TokPat.rootTag_eq_three' (TokPat.onExpr_tag_iff.mp hI4)
          rw [← rootAt_comp_g, num_sub_table hg]
          by_cases hl : leafL l <;>
            simp [hl, isLeafC, coreNodeKindCode, decPat, TokPat.onExpr, rootTag]
        · have hleaf : isLeafC leafL (.comp f g) = false := by
            cases h : isLeafC leafL (.comp f g)
            · rfl
            · exact absurd (decPat_of_isLeafC leafL h) hpat
          simp [hpat, hleaf, coreNodeKindCode]
  | select ls => cases ls <;> simp [rootTag, coreKind, coreNodeKindCode]
  | _ => simp [rootTag, coreKind, coreNodeKindCode]

end Kinds

/-! ## The kind test as a program -/

section KindProgram

variable {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ} (code : R.Perms ↪ Fin d)

local notation "TB" => listBitEncoding ctokenBits

/-- The root of the first arm of the binary node rooted at a position, read off the records of the tokens. -/
def tFstProgram (q : Program (List CToken) ℕ TB NB) : Program (List CToken) ℕ TB NB :=
  subP (tStartAt code (subP q (constant _ NB 1))) (constant _ NB 1)

@[simp] theorem tFstProgram_run (q : Program (List CToken) ℕ TB NB) (ts : List CToken) :
    (tFstProgram code q).run ts = startAt ((tokRecsProgram code).run ts) (q.run ts - 1) - 1 := by
  simp [tFstProgram]

/-- **A shape at a position of the tokens, as a program.** -/
def onToksProgram : TokPat → Program (List CToken) ℕ TB NB → Program (List CToken) Bool TB BB
  | .comp a b, q => andBP (andBP (isNatProgram (tTagOf (tTokAt q)) 8) (onToksProgram a (tFstProgram code q)))
      (onToksProgram b (subP q (constant _ NB 1)))
  | .tensor a b, q => andBP (andBP (isNatProgram (tTagOf (tTokAt q)) 9) (onToksProgram a (tFstProgram code q)))
      (onToksProgram b (subP q (constant _ NB 1)))
  | .tag k, q => isNatProgram (tTagOf (tTokAt q)) k
  | .sel, q => orBP (isNatProgram (tTagOf (tTokAt q)) 6) (isNatProgram (tTagOf (tTokAt q)) 7)
  | .any, _ => constant _ BB true

theorem onToksProgram_run : ∀ (P : TokPat) (q : Program (List CToken) ℕ TB NB) (ts : List CToken),
    (onToksProgram code P q).run ts = P.onToks ts ((tokRecsProgram code).run ts) (q.run ts)
  | .comp a b, q, ts => by
      simp only [onToksProgram, andBP_run, isNatProgram_beq, tTagOf_run, tTokAt_run, onToksProgram_run a, onToksProgram_run b, tFstProgram_run,
        subP_run, constant_run, TokPat.onToks]
  | .tensor a b, q, ts => by
      simp only [onToksProgram, andBP_run, isNatProgram_beq, tTagOf_run, tTokAt_run, onToksProgram_run a, onToksProgram_run b, tFstProgram_run,
        subP_run, constant_run, TokPat.onToks]
  | .tag k, q, ts => by simp only [onToksProgram, isNatProgram_beq, tTagOf_run, tTokAt_run, TokPat.onToks]
  | .sel, q, ts => by simp only [onToksProgram, orBP_run, isNatProgram_beq, tTagOf_run, tTokAt_run, TokPat.onToks]
  | .any, q, ts => rfl

/-- The word of the token at a position (the first port of an identity or a cap). -/
def tWordProgram (q : Program (List CToken) ℕ TB NB) :
    Program (List CToken) (ℕ × Bool) TB (prodBitEncoding NB BB) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (tTokAt q)))

@[simp] theorem tWordProgram_run (q : Program (List CToken) ℕ TB NB) (ts : List CToken) :
    (tWordProgram q).run ts = (tokAt ts (q.run ts)).2.2.1 := by
  simp [tWordProgram]

variable (locLP stripLP leafLP : Program ℕ Bool NB BB)

/-- **The kind test as a program** on the tokens of a subterm, the labels read by `locLP`, `stripLP`, `leafLP`. -/
def kindTokProgram : Program (List CToken) ℕ TB NB :=
  let p := tRootProgram
  let pg := subP p (constant _ NB 1)
  let fr := tFstProgram code p
  let tagAt (q : Program (List CToken) ℕ TB NB) := tTagOf (tTokAt q)
  let numAt (q : Program (List CToken) ℕ TB NB) := tNumOf (tTokAt q)
  let k (n : ℕ) : Program (List CToken) ℕ TB NB := constant _ NB n
  ifProgram (isNatProgram (tagAt p) 2) (ifProgram (leafLP.comp (numAt p)) (k 0) (k 7))
    (ifProgram (isNatProgram (tagAt p) 3) (k 6)
      (ifProgram (isNatProgram (tagAt p) 8)
        (ifProgram (isNatProgram (tagAt fr) 2)
          (ifProgram (locLP.comp (numAt fr)) (k 1)
            (ifProgram (andBP (stripLP.comp (numAt fr)) (onToksProgram code stripPat pg)) (k 2) (k 7)))
          (ifProgram (andBP (onToksProgram code decPat p) (leafLP.comp (numAt pg))) (k 0) (k 7)))
        (ifProgram (isNatProgram (tagAt p) 9)
          (ifProgram (andBP (andBP (isNatProgram (tagAt fr) 3) (isNatProgram (tagAt pg) 9))
              (isNatProgram (tagAt (subP pg (constant _ NB 1))) 3)) (k 4)
            (ifProgram (isNatProgram (tagAt pg) 3) (k 5) (k 3)))
          (k 7))))

theorem kindTokProgram_run {localL stripL leafL : ℕ → Bool} (hlocL : ∀ l, locLP.run l = localL l)
    (hstripL : ∀ l, stripLP.run l = stripL l) (hleafL : ∀ l, leafLP.run l = leafL l) (ts : List CToken) :
    (kindTokProgram code locLP stripLP leafLP).run ts = kindTest localL stripL leafL ts ((tokRecsProgram code).run ts) := by
  simp only [kindTokProgram, kindTest, ifProgram_run, isNatProgram_beq, Program.comp_run, tTagOf_run, tNumOf_run, tTokAt_run,
    tFstProgram_run, subP_run, tRootProgram_run, constant_run, andBP_run, onToksProgram_run, hlocL, hstripL, hleafL, beq_iff_eq]

/-- **The kind program reads the kinds of the nodes** of the enlarged tree on their tokens. -/
theorem kindTokProgram_tokens {localL stripL leafL : ℕ → Bool} (hlocL : ∀ l, locLP.run l = localL l)
    (hstripL : ∀ l, stripLP.run l = stripL l) (hleafL : ∀ l, leafLP.run l = leafL l) (s : CExpr R.signature) :
    (kindTokProgram code locLP stripLP leafLP).run s.tokens = coreNodeKindCode (coreKind localL stripL leafL s) := by
  rw [kindTokProgram_run code locLP stripLP leafLP hlocL hstripL hleafL, tokRecsProgram_tokens]
  exact kindTest_tokens code localL stripL leafL s

/-- **The closure test on the tokens of a subterm**: the root token is a table entry whose label passes the local
test `locLP`. -/
def closeTokProgram : Program (List CToken) Bool TB BB :=
  andBP (isNatProgram (tTagOf (tTokAt tRootProgram)) 2) (locLP.comp (tNumOf (tTokAt tRootProgram)))

/-- The closure test fails at a composite. -/
theorem closeTokProgram_comp (f g : CExpr R.signature) : (closeTokProgram locLP).run (CExpr.comp f g).tokens = false := by
  have h0 : SubAt (CExpr.comp f g) 0 0 (CExpr.comp f g) 0 0 := SubAt.refl
  have hroot : (CExpr.comp f g).tokens.length - 1 = rootAt 0 (CExpr.comp f g) := by simp [rootAt]
  simp only [closeTokProgram, andBP_run, isNatProgram_beq, Program.comp_run, tTagOf_run, tNumOf_run, tTokAt_run, tRootProgram_run]
  rw [hroot, tag_sub h0]
  simp [rootTag]

/-- The closure test at a table entry is the local test of its label. -/
theorem closeTokProgram_table (l : ℕ) (a b : ℕ × Bool) :
    (closeTokProgram locLP).run (CExpr.table (S := R.signature) l a b).tokens = locLP.run l := by
  have h0 : SubAt (CExpr.table (S := R.signature) l a b) 0 0 (CExpr.table l a b) 0 0 := SubAt.refl
  have hroot : (CExpr.table (S := R.signature) l a b).tokens.length - 1 =
      rootAt 0 (CExpr.table (S := R.signature) l a b) := by
    simp [rootAt]
  simp only [closeTokProgram, andBP_run, isNatProgram_beq, Program.comp_run, tTagOf_run, tNumOf_run, tTokAt_run, tRootProgram_run]
  rw [hroot, tag_sub h0, num_sub_table h0]
  simp [rootTag]

end KindProgram

/-! ## The kinds of the nodes on the environment of the walk at the lifts -/

section RouteKind

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Fintype H] [DecidableEq H] (d : ℕ)
  {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀) (locLP stripLP leafLP : Program ℕ Bool NB BB)

/-- **The kind of the node rooted at a token, on the environment of the walk at the lifts**: the kind program on the
tokens of the subterm rooted at the token. -/
def routeKindP : Program (WEnvL Tb Gl R₀ H d × ℕ) ℕ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) NB :=
  (kindTokProgram code₀ locLP stripLP leafLP).comp (sliceELP Tb LB Gl R₀ H d)

theorem routeKindP_run (x : WEnvL Tb Gl R₀ H d × ℕ) :
    (routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP).run x =
      (kindTokProgram code₀ locLP stripLP leafLP).run (sliceAt x.1.1.1.1 x.1.1.1.2 x.2) := by
  simp only [routeKindP, Program.comp_run, sliceELP_run]

variable {Tb LB Gl R₀ H d code₀ locLP stripLP leafLP}

/-- **The kind program reads the kinds of the nodes of every subterm at their root tokens** on the environment of the
walk at the lifts of an expression (Lemma 14.36): the code of the kind of a subterm of a subterm `U`, at its root. -/
theorem routeKindP_kind [Group H] {T : LiftedLetters RT R₀.letters H} {act : H → RT.Perms → RT.Perms}
    {X : CompressedExpansion R₀.signature} {letterP : Program (ℕ × Bool) ℕ PB NB}
    {letter_run : ∀ x, letterP.run x = (X.letterOf x).val} {code : RT.Perms ↪ Fin d} {c : CExpr R₀.signature}
    {P₀ : DecoProgram} {y : List (Fin d)} {b : TDBase Tb Gl} {e : WEnvL Tb Gl R₀ H d}
    (he : (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {localL stripL leafL : ℕ → Bool} (hlocL : ∀ l, locLP.run l = localL l) (hstripL : ∀ l, stripLP.run l = stripL l)
    (hleafL : ∀ l, leafLP.run l = leafL l) {U : CExpr R₀.signature} {a w : ℕ} (hU : SubAt c 0 0 U a w) :
    ∀ s q v, SubAt U a w s q v → (routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP).run (e, rootAt q s) =
      coreNodeKindCode (coreKind localL stripL leafL s) := by
  intro s q v hs
  subst he
  rw [routeKindP_run, envLP_run]
  rw [sliceAt_root code₀ (eraseDecorated P₀) [] c (subAt_trans hU hs)]
  exact kindTokProgram_tokens code₀ locLP stripLP leafLP hlocL hstripL hleafL s

end RouteKind

/-! ## The lengths of the readings on the tokens -/

section Lengths

variable {n : ℕ} {S : CouponSignature n}

/-- **The turn slots of a node with at most `KT` turn slots at every word node** are at most `KT` per word node. -/
theorem turnLen_le_of_wordCoordsLe {L : ExactFieldPresentation} {R : RecordDatum L} {wp : CExpr R.signature → List ℕ}
    {KT : ℕ} : ∀ c : CExpr R.signature, WordCoordsLe wp KT c → turnLen wp c ≤ KT * nWord c
  | .comp f g, h => by
      have h1 := turnLen_le_of_wordCoordsLe f h.1
      have h2 := turnLen_le_of_wordCoordsLe g h.2
      simp only [turnLen, nWord, Nat.mul_add]
      omega
  | .tensor f g, h => by
      have h1 := turnLen_le_of_wordCoordsLe f h.1
      have h2 := turnLen_le_of_wordCoordsLe g h.2
      simp only [turnLen, nWord, Nat.mul_add]
      omega
  | .table _ _ _, h => by simpa [turnLen, nWord, WordCoordsLe] using h
  | .identity _, h => by simpa [turnLen, nWord, WordCoordsLe] using h
  | .cup _, h => by simpa [turnLen, nWord, WordCoordsLe] using h
  | .cap _, h => by simpa [turnLen, nWord, WordCoordsLe] using h
  | .occ _, _ => by simp [turnLen]
  | .read _, _ => by simp [turnLen]
  | .select _, _ => by simp [turnLen]

/-- The word of the output port of the table entry of a leaf, read on its tokens: at the root token of a leaf
coupon, at the token before the root of the enlarged leaf of a decoder. -/
def leafOutWord (ts : List CToken) : ℕ × Bool :=
  if (tokAt ts (ts.length - 1)).1 = 2 then (tokAt ts (ts.length - 1)).2.2.2 else (tokAt ts (ts.length - 1 - 1)).2.2.2

variable (localL stripL leafL : ℕ → Bool)

/-- A leaf is a table entry or a composite ending in a table entry. -/
theorem coreKind_leaf {L : ExactFieldPresentation} {R : RecordDatum L} {s : CExpr R.signature}
    (h : coreKind localL stripL leafL s = .leaf) :
    (∃ l a b, s = .table l a b) ∨ ∃ f l a b, s = .comp f (.table l a b) := by
  cases s with
  | table l a b => exact Or.inl ⟨l, a, b, rfl⟩
  | comp f g =>
      right
      by_cases hft : ∃ l a b, f = .table l a b
      · obtain ⟨l, a, b, rfl⟩ := hft
        simp only [coreKind] at h
        split_ifs at h
      · have hf' : ∀ l a b, f ≠ .table l a b := fun l a b e => hft ⟨l, a, b, e⟩
        rw [coreKind_comp_of_ne_table localL stripL leafL hf'] at h
        split_ifs at h with hl
        obtain ⟨f', g', he, -, hL⟩ := TokPat.onExpr_comp_iff.mp (decPat_of_isLeafC leafL hl)
        obtain ⟨rfl, rfl⟩ := CExpr.comp.inj he
        obtain ⟨l, a, b, rfl⟩ := TokPat.rootTag_eq_two' (TokPat.onExpr_tag_iff.mp hL)
        exact ⟨f, l, a, b, rfl⟩
  | identity w => simp [coreKind] at h
  | tensor f g =>
      cases g with
      | identity w' => cases f <;> simp [coreKind] at h
      | tensor g₁ g₂ => cases f <;> cases g₂ <;> simp [coreKind] at h
      | _ => cases f <;> simp [coreKind] at h
  | occ _ => simp [coreKind] at h
  | read _ => simp [coreKind] at h
  | cup _ => simp [coreKind] at h
  | cap _ => simp [coreKind] at h
  | select _ => simp [coreKind] at h

/-- **The length of the output word of a leaf, on its tokens.** -/
theorem outLenC_leaf {L : ExactFieldPresentation} {R : RecordDatum L} (ws : SymPlGH.Record.Direct.WordProgram)
    {s : CExpr R.signature}
    (h : coreKind localL stripL leafL s = .leaf) :
    outLenC ws s = (portWordAt ws (leafOutWord s.tokens)).length := by
  rcases coreKind_leaf localL stripL leafL h with ⟨l, a, b, rfl⟩ | ⟨f, l, a, b, rfl⟩
  · simp [outLenC, leafOutWord, tokAt, CExpr.tokens]
  · have hl : (CExpr.comp f (.table l a b)).tokens = f.tokens ++ [(2, l, a, b)] ++ [(8, 0, (0, false), (0, false))] :=
      rfl
    have e1 : (f.tokens ++ [(2, l, a, b)] ++ [(8, 0, (0, false), (0, false))]).length - 1 = f.tokens.length + 1 := by
      simp
    have e2 : f.tokens.length + 1 - 1 = f.tokens.length := rfl
    rw [hl, leafOutWord, e1, e2]
    simp [outLenC, tokAt, List.getD_eq_getElem?_getD]

end Lengths

/-! ## The length programs -/

section LengthPrograms

variable {E : Type} (eE : BitEncoding E)

local notation "TB" => listBitEncoding ctokenBits

/-- **The number of the labels of a reading at a token**: the variables of the subterm and its turn slots, read at
the token by `nVarsP` and `turnLP`. -/
def labelLenProgram (nVarsP turnLP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) :
    Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB :=
  addP nVarsP turnLP

theorem labelLenProgram_run {n : ℕ} {S : CouponSignature n} {wp : CExpr S → List ℕ}
    (nVarsP turnLP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) (x : E × ℕ) {s : CExpr S}
    (hv : nVarsP.run x = nVars s) (ht : turnLP.run x = turnLen wp s) :
    (labelLenProgram eE nVarsP turnLP).run x = nVars s + turnLen wp s := by
  simp [labelLenProgram, hv, ht]

variable (sliceP : Program (E × ℕ) (List CToken) (prodBitEncoding eE NB) TB)

/-- The word of the output port of the table entry of a leaf, on its tokens, as a program. -/
def leafOutWordProgram : Program (List CToken) (ℕ × Bool) TB (prodBitEncoding NB BB) :=
  let p := tRootProgram
  let w (q : Program (List CToken) ℕ TB NB) : Program (List CToken) (ℕ × Bool) TB (prodBitEncoding NB BB) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (tTokAt q)))
  ifProgram (isNatProgram (tTagOf (tTokAt p)) 2) (w p) (w (subP p (constant _ NB 1)))

@[simp] theorem leafOutWordProgram_run (ts : List CToken) : leafOutWordProgram.run ts = leafOutWord ts := by
  simp [leafOutWordProgram, leafOutWord]

/-- **The length of the output word of the leaf rooted at a token**: the length of the word of the output port of its
table entry (`wlenP`, the lengths of the words of the program on the environment). -/
def outLenProgram (wlenP : Program (E × (ℕ × Bool)) ℕ (prodBitEncoding eE (prodBitEncoding NB BB)) NB) :
    Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB :=
  wlenP.comp ((projectFirst _ _).fanout (leafOutWordProgram.comp sliceP))

theorem outLenProgram_run {L : ExactFieldPresentation} {R : RecordDatum L} (ws : SymPlGH.Record.Direct.WordProgram)
    (localL stripL leafL : ℕ → Bool)
    (wlenP : Program (E × (ℕ × Bool)) ℕ (prodBitEncoding eE (prodBitEncoding NB BB)) NB) (x : E × ℕ)
    (hwlen : ∀ w, wlenP.run (x.1, w) = (portWordAt ws w).length) {s : CExpr R.signature} (hs : sliceP.run x = s.tokens)
    (hk : coreKind localL stripL leafL s = .leaf) :
    (outLenProgram eE sliceP wlenP).run x = outLenC ws s := by
  simp only [outLenProgram, Program.comp_run, Program.fanout_run, projectFirst_run, leafOutWordProgram_run, hs, hwlen]
  exact (outLenC_leaf localL stripL leafL ws hk).symm

end LengthPrograms

/-! ## The shapes of the readings at their tokens -/

section ShapeProgram

variable {E : Type} (eE : BitEncoding E) {H : Type} [Fintype H] (Kmax Omax : ℕ)

/-- A number below a bound as an element of `Fin (K + 1)`, the bound above it. -/
def clampFin (K x : ℕ) : Fin (K + 1) := (List.finRange (K + 1)).getD x (Fin.last K)

theorem clampFin_val {K x : ℕ} (h : x ≤ K) : (clampFin K x : ℕ) = x := by
  unfold clampFin
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_finRange]
  rfl

/-- The clamp as a program. -/
def clampFinProgram (K : ℕ) : Program ℕ (Fin (K + 1)) NB (finBitEncoding (K + 1)) :=
  getDP (Program.identity NB) (constant _ _ (List.finRange (K + 1))) (Fin.last K)

@[simp] theorem clampFinProgram_run (K x : ℕ) : (clampFinProgram K).run x = clampFin K x := by
  simp [clampFinProgram, clampFin]

local notation "XI" => prodBitEncoding eE (prodBitEncoding NB (SymPlGH.Record.Direct.liftBits H))

variable (kindP labLenP labLocP outLP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (closeP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)

/-- **The shape of the reading at a token** (Lemma 14.36): at the root of a leaf, the number of its labels and the
length of its output word; at a token passing the closure test `closeP` (the closure of a core), the number of its
labels; at the other tokens (the root of a local composite), the number of the labels of its local coupon
(`labLocP`). -/
def coreShapeP : Program (E × (ℕ × H)) (CoreShape Kmax Omax) XI (finTypeBits (CoreShape Kmax Omax)) :=
  let x : Program (E × (ℕ × H)) (E × ℕ) XI (prodBitEncoding eE NB) :=
    (projectFirst _ _).fanout ((projectFirst _ _).comp (projectSecond _ _))
  let leafS : Program (ℕ × ℕ) (CoreShape Kmax Omax) (prodBitEncoding NB NB) (finTypeBits (CoreShape Kmax Omax)) :=
    (ofFiniteDomain (prodBitEncoding (finBitEncoding (Kmax + 1)) (finBitEncoding (Omax + 1)))
      (finTypeBits (CoreShape Kmax Omax)) fun km => CoreShape.leaf km.1 km.2).comp
      (((clampFinProgram Kmax).comp (projectFirst _ _)).fanout ((clampFinProgram Omax).comp (projectSecond _ _)))
  let localS : Program ℕ (CoreShape Kmax Omax) NB (finTypeBits (CoreShape Kmax Omax)) :=
    (ofFiniteDomain (finBitEncoding (Kmax + 1)) (finTypeBits (CoreShape Kmax Omax)) CoreShape.local).comp
      (clampFinProgram Kmax)
  let closeS : Program ℕ (CoreShape Kmax Omax) NB (finTypeBits (CoreShape Kmax Omax)) :=
    (ofFiniteDomain (finBitEncoding (Kmax + 1)) (finTypeBits (CoreShape Kmax Omax)) CoreShape.closure).comp
      (clampFinProgram Kmax)
  ifProgram (isNatProgram (kindP.comp x) (coreNodeKindCode .leaf)) (leafS.comp ((labLenP.comp x).fanout (outLP.comp x)))
    (ifProgram (closeP.comp x) (closeS.comp (labLenP.comp x)) (localS.comp (labLocP.comp x)))

theorem coreShapeProgram_run (e : E) (t : ℕ) (ρ : H) :
    (coreShapeP eE Kmax Omax kindP labLenP labLocP outLP closeP).run (e, (t, ρ)) =
      if kindP.run (e, t) = coreNodeKindCode .leaf then
        CoreShape.leaf (clampFin Kmax (labLenP.run (e, t))) (clampFin Omax (outLP.run (e, t)))
      else if closeP.run (e, t) = true then CoreShape.closure (clampFin Kmax (labLenP.run (e, t)))
      else CoreShape.local (clampFin Kmax (labLocP.run (e, t))) := by
  by_cases h : kindP.run (e, t) = coreNodeKindCode .leaf <;> by_cases h' : closeP.run (e, t) = true <;>
    simp [coreShapeP, h, h']

/-- **The shape at the root of a leaf**: its labels and its output word, below the bounds. -/
theorem coreShapeProgram_leaf (e : E) (t : ℕ) (ρ : H) (hk : kindP.run (e, t) = coreNodeKindCode .leaf) {k m : ℕ}
    (hK : labLenP.run (e, t) = k) (hO : outLP.run (e, t) = m) (hkK : k ≤ Kmax) (hmO : m ≤ Omax) :
    ∃ (k' : Fin (Kmax + 1)) (m' : Fin (Omax + 1)),
      (coreShapeP eE Kmax Omax kindP labLenP labLocP outLP closeP).run (e, (t, ρ)) = .leaf k' m' ∧ (k' : ℕ) = k ∧
        (m' : ℕ) = m :=
  ⟨clampFin Kmax (labLenP.run (e, t)), clampFin Omax (outLP.run (e, t)), by simp [coreShapeProgram_run, hk],
    by rw [hK, clampFin_val hkK], by rw [hO, clampFin_val hmO]⟩

/-- **The shape at the root of a local composite**: the labels of its local coupon, below the bound. -/
theorem coreShapeProgram_local (e : E) (t : ℕ) (ρ : H) (hk : kindP.run (e, t) ≠ coreNodeKindCode .leaf)
    (hc : closeP.run (e, t) = false) {k : ℕ} (hK : labLocP.run (e, t) = k) (hkK : k ≤ Kmax) :
    ∃ k' : Fin (Kmax + 1),
      (coreShapeP eE Kmax Omax kindP labLenP labLocP outLP closeP).run (e, (t, ρ)) = .local k' ∧ (k' : ℕ) = k :=
  ⟨clampFin Kmax (labLocP.run (e, t)), by simp [coreShapeProgram_run, hk, hc], by rw [hK, clampFin_val hkK]⟩

/-- **The shape at the closure of a core**: its labels, below the bound. -/
theorem coreShapeProgram_closure (e : E) (t : ℕ) (ρ : H) (hk : kindP.run (e, t) ≠ coreNodeKindCode .leaf)
    (hc : closeP.run (e, t) = true) {k : ℕ} (hK : labLenP.run (e, t) = k) (hkK : k ≤ Kmax) :
    ∃ k' : Fin (Kmax + 1),
      (coreShapeP eE Kmax Omax kindP labLenP labLocP outLP closeP).run (e, (t, ρ)) = .closure k' ∧ (k' : ℕ) = k :=
  ⟨clampFin Kmax (labLenP.run (e, t)), by simp [coreShapeProgram_run, hk, hc], by rw [hK, clampFin_val hkK]⟩

end ShapeProgram

/-! ## The right outer word of a word subdivision -/

section StripWord

variable {n : ℕ} {S : CouponSignature n}

/-- **The right outer word of a word subdivision**: the word of the identity after the child. -/
def stripRightWord : CExpr S → ℕ × Bool
  | .comp _ (.tensor _ (.tensor _ (.identity w))) => w
  | _ => (0, false)

end StripWord

/-! ## The subterms of the reached visits -/

section Reached

variable {n : ℕ} {S : CouponSignature n} (carries : Fin S.coupons → Bool) (island : CExpr S → Bool) {V : Type}
  (node : V → CExpr S) (tok : V → ℕ) (armCL armCR armTL armTR : V → CExpr S → CExpr S → V)

/-- **The node of a reached visit is a subterm at its first token**, when the node of the root is. -/
theorem walkVisits_subAt (hCL : ∀ v f g, node (armCL v f g) = f ∧ tok (armCL v f g) = tok v)
    (hCR : ∀ v f g, node (armCR v f g) = g ∧ tok (armCR v f g) = tok v + f.tokens.length)
    (hTL : ∀ v f g, node (armTL v f g) = f ∧ tok (armTL v f g) = tok v)
    (hTR : ∀ v f g, node (armTR v f g) = g ∧ tok (armTR v f g) = tok v + f.tokens.length) {c : CExpr S}
    {q₀ w₀ : ℕ} {v₀ v : V} (h₀ : ∃ vv, SubAt c q₀ w₀ (node v₀) (tok v₀) vv)
    (hv : WalkVisits carries island node armCL armCR armTL armTR v₀ v) :
    ∃ vv, SubAt c q₀ w₀ (node v) (tok v) vv := by
  induction hv with
  | root => exact h₀
  | @compL v f g _ hn _ ih =>
      obtain ⟨vv, h⟩ := ih
      rw [hn] at h
      rw [(hCL v f g).1, (hCL v f g).2]
      exact ⟨vv, SubAt.compL h⟩
  | @compR v f g _ hn _ ih =>
      obtain ⟨vv, h⟩ := ih
      rw [hn] at h
      rw [(hCR v f g).1, (hCR v f g).2]
      exact ⟨_, SubAt.compR h⟩
  | @tensorL v f g _ hn ih =>
      obtain ⟨vv, h⟩ := ih
      rw [hn] at h
      rw [(hTL v f g).1, (hTL v f g).2]
      exact ⟨vv, SubAt.tens_l h⟩
  | @tensorR v f g _ hn ih =>
      obtain ⟨vv, h⟩ := ih
      rw [hn] at h
      rw [(hTR v f g).1, (hTR v f g).2]
      exact ⟨_, SubAt.tens_r h⟩

end Reached

/-! ## The lengths and the shapes on the environment of the walk at the lifts -/

section RouteShapes

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Fintype H] [DecidableEq H] (d : ℕ)
  (Kmax Omax : ℕ) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀) (locLP stripLP leafLP : Program ℕ Bool NB BB)
  (turnLP : Program (WEnvL Tb Gl R₀ H d × ℕ) ℕ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) NB)
  (wlenP : Program (WEnvL Tb Gl R₀ H d × (ℕ × Bool)) ℕ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d)
    (prodBitEncoding NB BB)) NB)

/-- **The number of the labels of the reading at a token, on the environment of the walk at the lifts**: the
variables of the subterm rooted at the token, from its record, and its turn slots, read by `turnLP`. -/
def routeLabLenProgram : Program (WEnvL Tb Gl R₀ H d × ℕ) ℕ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) NB :=
  labelLenProgram (wenvLBits Tb LB Gl R₀ H d) (nVELP Tb LB Gl R₀ H d) turnLP

/-- **The shape of the reading at a token, on the environment of the walk at the lifts.** -/
def routeShapeProgram : Program (WEnvL Tb Gl R₀ H d × (ℕ × H)) (CoreShape Kmax Omax)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding NB (SymPlGH.Record.Direct.liftBits H)))
    (finTypeBits (CoreShape Kmax Omax)) :=
  coreShapeP (wenvLBits Tb LB Gl R₀ H d) Kmax Omax (routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP)
    (routeLabLenProgram Tb LB Gl R₀ H d turnLP)
    ((routeLabLenProgram Tb LB Gl R₀ H d turnLP).comp ((projectFirst _ _).fanout (startELP Tb LB Gl R₀ H d)))
    (outLenProgram (wenvLBits Tb LB Gl R₀ H d) (sliceELP Tb LB Gl R₀ H d) wlenP)
    ((closeTokProgram locLP).comp (sliceELP Tb LB Gl R₀ H d))

variable {Tb LB Gl R₀ H d Kmax Omax code₀ locLP stripLP leafLP turnLP wlenP}

section Env

variable [Group H] {T : LiftedLetters RT R₀.letters H} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion R₀.signature} {letterP : Program (ℕ × Bool) ℕ PB NB}
  {letter_run : ∀ x, letterP.run x = (X.letterOf x).val} {code : RT.Perms ↪ Fin d} {c : CExpr R₀.signature}
  {P₀ : DecoProgram} {y : List (Fin d)} {b : TDBase Tb Gl} {e : WEnvL Tb Gl R₀ H d}

/-- The tokens of a subterm at its root, on the environment. -/
theorem routeSliceELP_root (he : (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {s : CExpr R₀.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v) :
    (sliceELP Tb LB Gl R₀ H d).run (e, rootAt q s) = s.tokens := by
  subst he
  rw [sliceELP_run, envLP_run]
  exact sliceAt_root code₀ (eraseDecorated P₀) [] c hs

/-- **The number of the labels at the root of a subterm**: its variables and its turn slots. -/
theorem routeLabLenProgram_run (he : (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {wp : CExpr R₀.signature → List ℕ} {s : CExpr R₀.signature} {q v : ℕ}
    (hturn : turnLP.run (e, rootAt q s) = turnLen wp s) (hs : SubAt c 0 0 s q v) :
    (routeLabLenProgram Tb LB Gl R₀ H d turnLP).run (e, rootAt q s) = nVars s + turnLen wp s := by
  have hv : (nVELP Tb LB Gl R₀ H d).run (e, rootAt q s) = nVars s := by
    subst he
    rw [nVELP_run, envLP_run]
    dsimp only
    rw [recAt_root code₀ (eraseDecorated P₀) [] c hs]
    rfl
  exact labelLenProgram_run _ _ turnLP _ hv hturn

theorem coreNodeKindCode_ne_leaf {k : CoreNodeKind} (h : k ≠ .leaf) :
    coreNodeKindCode k ≠ coreNodeKindCode .leaf := by
  cases k <;> simp_all [coreNodeKindCode]

/-- The local coupon of a local composite is a table entry. -/
theorem coreKind_local {localL stripL leafL : ℕ → Bool} {f g : CExpr R₀.signature}
    (h : coreKind localL stripL leafL (.comp f g) = .local) :
    ∃ l a b, f = .table l a b := by
  by_contra hft
  have hf' : ∀ l a b, f ≠ .table l a b := fun l a b e => hft ⟨l, a, b, e⟩
  rw [coreKind_comp_of_ne_table localL stripL leafL hf'] at h
  split_ifs at h

/-- The local coupon of a local composite is a table entry with a local label. -/
theorem coreKind_local_label {localL stripL leafL : ℕ → Bool} {f g : CExpr R₀.signature}
    (h : coreKind localL stripL leafL (.comp f g) = .local) :
    ∃ l a b, f = .table l a b ∧ localL l = true := by
  obtain ⟨l, a, b, rfl⟩ := coreKind_local h
  refine ⟨l, a, b, rfl, ?_⟩
  by_contra hl
  simp only [coreKind, hl, ↓reduceIte] at h
  split_ifs at h

variable {localL stripL leafL : ℕ → Bool} (hlocL : ∀ l, locLP.run l = localL l)
  (hstripL : ∀ l, stripLP.run l = stripL l) (hleafL : ∀ l, leafLP.run l = leafL l)

include hlocL hstripL hleafL

/-- **The shape at the root of a leaf** (Lemma 14.36): the number of its labels, its variables and its turn slots,
and the length of its output word, below the bounds. -/
theorem routeShapeP_leaf (he : (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {wp : CExpr R₀.signature → List ℕ} (ws : SymPlGH.Record.Direct.WordProgram)
    (hwlen : ∀ w, wlenP.run (e, w) = (portWordAt ws w).length) {s : CExpr R₀.signature} {q v : ℕ}
    (hs : SubAt c 0 0 s q v) (hturn : turnLP.run (e, rootAt q s) = turnLen wp s)
    (hk : coreKind localL stripL leafL s = .leaf) (hK : nVars s + turnLen wp s ≤ Kmax)
    (hO : outLenC ws s ≤ Omax) (ρ : H) :
    ∃ (k : Fin (Kmax + 1)) (m : Fin (Omax + 1)),
      (routeShapeProgram Tb LB Gl R₀ H d Kmax Omax code₀ locLP stripLP leafLP turnLP wlenP).run (e, (rootAt q s, ρ)) =
        .leaf k m ∧ (k : ℕ) = nVars s + turnLen wp s ∧ (m : ℕ) = outLenC ws s := by
  have hkd := routeKindP_kind he hlocL hstripL hleafL SubAt.refl s q v hs
  rw [hk] at hkd
  exact coreShapeProgram_leaf _ _ _ _ _ _ _ _ e _ ρ hkd (routeLabLenProgram_run he hturn hs)
    (outLenProgram_run _ _ ws localL stripL leafL wlenP _ hwlen (routeSliceELP_root he hs) hk) hK hO

/-- **The shape at the root of a local composite** (Lemma 14.36): the number of the labels of its local coupon, its
variables and its turn slots, below the bound. -/
theorem routeShapeP_local (he : (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {wp : CExpr R₀.signature → List ℕ} {f g : CExpr R₀.signature} {q v : ℕ}
    (hs : SubAt c 0 0 (.comp f g) q v) (hturn : turnLP.run (e, rootAt q f) = turnLen wp f)
    (hk : coreKind localL stripL leafL (.comp f g) = .local)
    (hK : nVars f + turnLen wp f ≤ Kmax) (ρ : H) :
    ∃ k : Fin (Kmax + 1),
      (routeShapeProgram Tb LB Gl R₀ H d Kmax Omax code₀ locLP stripLP leafLP turnLP wlenP).run
          (e, (rootAt q (.comp f g), ρ)) = .local k ∧ (k : ℕ) = nVars f + turnLen wp f := by
  have hkd := routeKindP_kind he hlocL hstripL hleafL SubAt.refl _ q v hs
  obtain ⟨l, a, b', rfl⟩ := coreKind_local hk
  have hf := SubAt.compL hs
  have hst : (startELP Tb LB Gl R₀ H d).run (e, rootAt q (.comp (.table l a b') g)) =
      rootAt q (CExpr.table l a b' : CExpr R₀.signature) := by
    subst he
    rw [startELP_run, envLP_run]
    dsimp only
    rw [recAt_root code₀ (eraseDecorated P₀) [] c hs]
    simp [recOf, rootAt, CExpr.tokens]
  have hcp : ((closeTokProgram locLP).comp (sliceELP Tb LB Gl R₀ H d)).run (e, rootAt q (.comp (.table l a b') g)) =
      false := by
    rw [Program.comp_run, routeSliceELP_root he hs, closeTokProgram_comp]
  refine coreShapeProgram_local _ _ _ _ _ _ _ _ e _ ρ (by rw [hkd, hk]; exact coreNodeKindCode_ne_leaf (by simp)) hcp ?_ hK
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, hst]
  exact routeLabLenProgram_run he hturn hf

/-- **The shape at the closure of a core** (Lemma 14.36): at the root of a table entry whose label passes the local
test and is not a leaf label, the number of its labels, its variables and its turn slots, below the bound. -/
theorem routeShapeP_closure (he : (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {wp : CExpr R₀.signature → List ℕ} {l : ℕ} {a b' : ℕ × Bool} {q v : ℕ}
    (hs : SubAt c 0 0 (CExpr.table (S := R₀.signature) l a b') q v)
    (hturn : turnLP.run (e, rootAt q (CExpr.table (S := R₀.signature) l a b')) =
      turnLen wp (CExpr.table (S := R₀.signature) l a b'))
    (hcl : localL l = true) (hnl : leafL l = false)
    (hK : nVars (CExpr.table (S := R₀.signature) l a b') + turnLen wp (CExpr.table l a b') ≤ Kmax) (ρ : H) :
    ∃ k : Fin (Kmax + 1),
      (routeShapeProgram Tb LB Gl R₀ H d Kmax Omax code₀ locLP stripLP leafLP turnLP wlenP).run
          (e, (rootAt q (CExpr.table (S := R₀.signature) l a b'), ρ)) = .closure k ∧
        (k : ℕ) = nVars (CExpr.table (S := R₀.signature) l a b') + turnLen wp (CExpr.table l a b') := by
  have hkd := routeKindP_kind he hlocL hstripL hleafL SubAt.refl _ q v hs
  have hk : coreKind localL stripL leafL (CExpr.table (S := R₀.signature) l a b') = .none := by
    simp [coreKind, hnl]
  have hcp : ((closeTokProgram locLP).comp (sliceELP Tb LB Gl R₀ H d)).run
      (e, rootAt q (CExpr.table (S := R₀.signature) l a b')) =
      true := by
    rw [Program.comp_run, routeSliceELP_root he hs, closeTokProgram_table, hlocL, hcl]
  exact coreShapeProgram_closure _ _ _ _ _ _ _ _ e _ ρ (by rw [hkd, hk]; exact coreNodeKindCode_ne_leaf (by simp)) hcp
    (routeLabLenProgram_run he hturn hs) hK

/-- **The shapes of the readings of a core at their tokens, on the environment of the walk at the lifts**
(Lemma 14.36: the readings at the bounded legs): the shapes `routeShapeProgram` give
`CoreReadShapes` for the core rooted
at `U`, from the lengths of the codes (the variables of the nodes), of the turn tuples (the turn slots) and of the
selected output words (the output words of the leaves), below the bounds, with the token of the block of the first
arm of a local composite at its root (`tokOfBlock_arm`). -/
theorem coreReadShapes_route
    (he : (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {wp : CExpr R₀.signature → List ℕ}
    (hturn : ∀ s q v, SubAt c 0 0 s q v →
      (coreKind localL stripL leafL s = .leaf ∨ ∃ l a b, s = .table l a b ∧ localL l = true) →
        turnLP.run (e, rootAt q s) = turnLen wp s)
    (ws : SymPlGH.Record.Direct.WordProgram) (hwlen : ∀ w, wlenP.run (e, w) = (portWordAt ws w).length)
    {R' : RecordDatum L} {laws' : R'.Laws} {M' : MoritaLines R' laws'} {hsize' : ∀ b, 0 < M'.size b} {Λ' : Type}
    [CommGroup Λ'] {val' : Λ' →* L.Kˣ} {readers : Fin R₀.letters → ℕ}
    {mv : R'.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
    {N q : ℕ} {Wk : CoreWalk R' R₀.signature H d mv (Fin N → Fin q)} {Ev : CoreEval Wk M' hsize' Λ' val'}
    {D : (Fin N → Fin q) → Prop} {nC : ℕ} {carries : Fin R₀.signature.coupons → Bool}
    {turnsL turnsProgram : CExpr R₀.signature → ℕ → H → (Fin N → Fin q) → List (Fin d)} {tokOfBlock : ℕ → ℕ}
    {v : CoreVisit.Of Wk} {cl U : CExpr R₀.signature} {tq β : ℕ} (hU : ∃ vv, SubAt c 0 0 U tq vv)
    (hlenY : ∀ z, D z → (v.row.y z).length = nVars (.comp cl U))
    (hY : ∀ w tv st, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st) →
      ∀ z, D z → (w.row.y z).length = nVars w.row.node)
    (hTP : ∀ w tv st, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st) →
      coreKind localL stripL leafL w.row.node = .leaf → ∀ z, D z →
        (turnsProgram w.row.node w.row.off w.row.ρ z).length = turnLen wp w.row.node)
    (hSV : ∀ w tv st, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st) →
      coreKind localL stripL leafL w.row.node = .leaf → ∀ z, D z →
        ((Wk.AL z).den (w.sv z)).length = outLenC ws w.row.node)
    (hTL : ∀ w tv st f g, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st) →
      w.row.node = .comp f g → coreKind localL stripL leafL (.comp f g) = .local → ∀ z, D z →
        (turnsL f w.row.off w.row.ρ z).length = turnLen wp f)
    (hK : ∀ w tv st, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st) →
      coreKind localL stripL leafL w.row.node = .leaf →
        nVars w.row.node + turnLen wp w.row.node ≤ Kmax ∧ outLenC ws w.row.node ≤ Omax)
    (hKl : ∀ w tv st f g, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st) →
      w.row.node = .comp f g → coreKind localL stripL leafL (.comp f g) = .local → nVars f + turnLen wp f ≤ Kmax)
    (htok : ∀ w tv st f g, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st) →
      w.row.node = .comp f g → coreKind localL stripL leafL (.comp f g) = .local →
        tokOfBlock (coreArmBlock Wk Ev leafL nC carries st f) = rootAt tv (.comp f g)) :
    CoreReadShapes Wk Ev D localL stripL leafL nC carries turnsL turnsProgram
      (fun t => (routeShapeProgram Tb LB Gl R₀ H d Kmax Omax code₀ locLP stripLP leafLP turnLP wlenP).run (e, (t, 1)))
      tokOfBlock v cl U tq β := by
  have hsub : ∀ w tv st, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st) →
      ∃ vv, SubAt c 0 0 w.row.node tv vv := fun w tv st hR =>
    walkVisits_subAt carries (isLeafC leafL) (fun p : CoreVisit.Of Wk × ℕ × ℕ => p.1.row.node)
      (fun p => p.2.1) (CoreVisit.atCL Wk) (CoreVisit.atCR Wk Ev leafL nC carries) (CoreVisit.atTL Wk)
      (CoreVisit.atTR Wk Ev leafL nC carries) (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩)
      (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩) hU hR
  refine ⟨hlenY, ?_, ?_⟩
  · intro w tv st hR hk
    obtain ⟨vv, hs⟩ := hsub w tv st hR
    obtain ⟨k, m, hξ, hk', hm'⟩ := routeShapeP_leaf hlocL hstripL hleafL he ws hwlen hs
      (hturn _ _ _ hs (Or.inl hk)) hk (hK w tv st hR hk).1
      (hK w tv st hR hk).2 1
    refine ⟨k, m, hξ, fun z hz => ⟨?_, ?_⟩⟩
    · rw [List.length_append, hY w tv st hR z hz, hTP w tv st hR hk z hz, hk']
    · rw [hSV w tv st hR hk z hz, hm']
  · intro w tv st f g hR hn hk
    obtain ⟨vv, hs⟩ := hsub w tv st hR
    rw [hn] at hs
    obtain ⟨l, a, b, hf, hl⟩ := coreKind_local_label hk
    obtain ⟨k, hξ, hk'⟩ := routeShapeP_local hlocL hstripL hleafL he hs
      (hturn _ _ _ (SubAt.compL hs) (Or.inr ⟨l, a, b, hf, hl⟩)) hk (hKl w tv st f g hR hn hk) 1
    refine ⟨k, by rw [htok w tv st f g hR hn hk]; exact hξ, fun z hz => ?_⟩
    have hc := nVars_comp f g
    rw [List.length_append, List.length_take, hY w tv st hR z hz, hn, hTL w tv st f g hR hn hk z hz, hk', hc,
      Nat.min_eq_left (Nat.le_add_right _ _)]

end Env

end RouteShapes

end SymPlGH.Evaluation.Odd.Record.EvenProg
