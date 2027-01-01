module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeHook
public import SymPlGH.Evaluation.Odd.Record.Core.CoreWalkList

/-!
# The visit frames of the probe walk on an island core

Lemma 14.37 (the postfix tokens of the compressed expression; the enlarged recursion form of an island core, the
column `u_c` at an outer column `c` being computed with one ledger) and Lemma 14.36 (the readings of the local maps and
of the leaves, and the labels of the directions computed at a complete assignment by the fixed banks).

The probe walk on a core in the enlarged recursion form visits the nodes of the core from its root (`pwalk_full`): a
composite walked through its arms (a local map or a word subdivision first) gives its first arm its own data and its
second arm the next variables and word nodes at the twist `1`; a tensor product gives its right arm its own twist and
the rest of the output selected word, its left arm the twist multiplied by the top label of the right arm and the first
part of the word. The frame of the visit of a node is the kind `0`, its root token, its variable offset, its offset in
the oracle, its twist and its output selected word.

* `walkVisitList_mapT`: the visits of a walk over one tree, mapped visit by visit together with the tree, are the
  visits of a walk over the image tree whose arms the map carries along (`walkVisitList_map` without the tree);
* `pArmCL`, `pArmCR`, `pArmTL`, `pArmTR`: the frames of the arms; the visits of the probe walk are the visits
  `walkVisitList` from the frame of the root of a core with these arms;
* `probeSitesOf`: the visit frames at the tokens of a node, nothing at the tokens inside the nodes read as blocks;
* `walkVisitList_probe`: on a core in the enlarged recursion form, the walk stopping at its leaves, every visit is the
  frame of a subterm at its place and is the entry of `probeSitesOf` at its root token (`probeSitesOf_at`);
* `pSitesStep`: one step of the pass from the last token down, with a stack of frames and a skip mark; over
  the tokens of a node it gives the visit frames of the node (`foldr_pSitesStep`), and over the tokens up to the root
  of a core the visit frames of the core after nothing at the tokens before it (`foldr_pSitesStep_core`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)

/-! ## The visits of two walks related node by node -/

section WalkMap

variable {n n' : ℕ} {S : CouponSignature n} {S' : CouponSignature n'}
  (carries : Fin S.coupons → Bool) (island : CExpr S → Bool) {V : Type}
  (armCL armCR armTL armTR : V → CExpr S → CExpr S → V)

/-- The visits from a node that is neither a composite nor a tensor product: the node alone. -/
theorem walkVisitList_leaf {c : CExpr S} (hc : ∀ f g, c ≠ .comp f g) (ht : ∀ f g, c ≠ .tensor f g) (v : V) :
    walkVisitList carries island armCL armCR armTL armTR c v = [(c, v)] := by
  cases c with
  | comp f g => exact absurd rfl (hc f g)
  | tensor f g => exact absurd rfl (ht f g)
  | _ => rfl

/-- The visits from a composite where the walk stops: the composite alone. -/
theorem walkVisitList_comp_stop {f g : CExpr S} (h : (island (.comp f g) || occReadNode carries f g) = true)
    (v : V) : walkVisitList carries island armCL armCR armTL armTR (.comp f g) v = [(.comp f g, v)] := by
  rw [walkVisitList, ite_eq_left h]

/-- The visits from a composite walked through its arms: those of its two arms, then the composite. -/
theorem walkVisitList_comp_walk {f g : CExpr S} (h : (island (.comp f g) || occReadNode carries f g) = false)
    (v : V) : walkVisitList carries island armCL armCR armTL armTR (.comp f g) v =
      walkVisitList carries island armCL armCR armTL armTR f (armCL v f g) ++
        walkVisitList carries island armCL armCR armTL armTR g (armCR v f g) ++ [(.comp f g, v)] := by
  rw [walkVisitList, ite_eq_right (by rw [h]; exact Bool.false_ne_true)]

/-- The visits from a tensor product: those of its two arms, then the tensor product. -/
theorem walkVisitList_tensor (f g : CExpr S) (v : V) :
    walkVisitList carries island armCL armCR armTL armTR (.tensor f g) v =
      walkVisitList carries island armCL armCR armTL armTR f (armTL v f g) ++
        walkVisitList carries island armCL armCR armTL armTR g (armTR v f g) ++ [(.tensor f g, v)] := by
  rw [walkVisitList]

variable (carries' : Fin S'.coupons → Bool) (island' : CExpr S' → Bool) {V' : Type}
  (armCL' armCR' armTL' armTR' : V' → CExpr S' → CExpr S' → V')

/-- Lists related pairwise stay related when concatenated. -/
theorem walkForall₂_append {α β : Type} {r : α → β → Prop} {l₁ l₂ : List α} {m₁ m₂ : List β}
    (h₁ : List.Forall₂ r l₁ m₁) (h₂ : List.Forall₂ r l₂ m₂) : List.Forall₂ r (l₁ ++ l₂) (m₁ ++ m₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons h _ ih => exact List.Forall₂.cons h ih

/-- **Two walks over one tree related visit by visit** (Lemma 14.36, two readings of the nodes of the enlarged tree): a
relation between the visits of two walks at a node, kept by the four arms, relates the visits listed by the two walks
place by place, with the same nodes. -/
theorem walkVisitList_forall₂ (armCL' armCR' armTL' armTR' : V' → CExpr S → CExpr S → V')
    (rel : V → V' → CExpr S → Prop)
    (hCL : ∀ v v' f g, rel v v' (.comp f g) → rel (armCL v f g) (armCL' v' f g) f)
    (hCR : ∀ v v' f g, rel v v' (.comp f g) → rel (armCR v f g) (armCR' v' f g) g)
    (hTL : ∀ v v' f g, rel v v' (.tensor f g) → rel (armTL v f g) (armTL' v' f g) f)
    (hTR : ∀ v v' f g, rel v v' (.tensor f g) → rel (armTR v f g) (armTR' v' f g) g) :
    ∀ (u : CExpr S) (v : V) (v' : V'), rel v v' u →
      List.Forall₂ (fun a b => a.1 = b.1 ∧ rel a.2 b.2 a.1)
        (walkVisitList carries island armCL armCR armTL armTR u v)
        (walkVisitList carries island armCL' armCR' armTL' armTR' u v')
  | .comp f g, v, v', h => by
      rw [walkVisitList, walkVisitList]
      split_ifs
      · exact List.Forall₂.cons ⟨rfl, h⟩ List.Forall₂.nil
      · exact walkForall₂_append (walkForall₂_append
          (walkVisitList_forall₂ armCL' armCR' armTL' armTR' rel hCL hCR hTL hTR f _ _ (hCL v v' f g h))
          (walkVisitList_forall₂ armCL' armCR' armTL' armTR' rel hCL hCR hTL hTR g _ _ (hCR v v' f g h)))
          (List.Forall₂.cons ⟨rfl, h⟩ List.Forall₂.nil)
  | .tensor f g, v, v', h => by
      rw [walkVisitList, walkVisitList]
      exact walkForall₂_append (walkForall₂_append
        (walkVisitList_forall₂ armCL' armCR' armTL' armTR' rel hCL hCR hTL hTR f _ _ (hTL v v' f g h))
        (walkVisitList_forall₂ armCL' armCR' armTL' armTR' rel hCL hCR hTL hTR g _ _ (hTR v v' f g h)))
        (List.Forall₂.cons ⟨rfl, h⟩ List.Forall₂.nil)
  | .occ _, _, _, h => List.Forall₂.cons ⟨rfl, h⟩ List.Forall₂.nil
  | .read _, _, _, h => List.Forall₂.cons ⟨rfl, h⟩ List.Forall₂.nil
  | .table _ _ _, _, _, h => List.Forall₂.cons ⟨rfl, h⟩ List.Forall₂.nil
  | .identity _, _, _, h => List.Forall₂.cons ⟨rfl, h⟩ List.Forall₂.nil
  | .cup _, _, _, h => List.Forall₂.cons ⟨rfl, h⟩ List.Forall₂.nil
  | .cap _, _, _, h => List.Forall₂.cons ⟨rfl, h⟩ List.Forall₂.nil
  | .select _, _, _, h => List.Forall₂.cons ⟨rfl, h⟩ List.Forall₂.nil

end WalkMap

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- A frame with its selected word encoded. -/
def frEnc {G S T : Type} (enc : S → T) (fr : WFrame G S) : WFrame G T :=
  (fr.1, fr.2.1, fr.2.2.1, fr.2.2.2.1, fr.2.2.2.2.1, enc fr.2.2.2.2.2)

/-- Encoding the selected word of a frame given by its components encodes the last component and keeps the others. -/
@[simp] theorem frEnc_mk {G S T : Type} (enc : S → T) (k p v off : ℕ) (h : G) (σ : S) :
    frEnc enc (k, p, v, off, h, σ) = (k, p, v, off, h, enc σ) := rfl

/-! ## The visit frames of a node, at a state of the frames -/

section SitesG

variable {n : ℕ} {S : CouponSignature n} {G Sel : Type} (tenSt : CExpr S → CExpr S → ℕ → G → G) (crSt : G → G)
  (take drop : ℕ → Sel → Sel) (ws : SymPlGH.Record.Direct.WordProgram) (isLocal isStripP : CExpr S → Bool)

/-- **The visit frames of the probe walk at the tokens of a node, at a state of the frames** (Lemma 14.37, the frames of
the probe walk): the node with its tokens from `q`, at the variable offset `v`, the offset `off` in the oracle, the
state `h` and the output selected word `σ`, gives at its root the frame `(0, root, v, off, h, σ)`; at the tokens of
the arms of a composite walked through its arms (a local map or a word subdivision first), the frames of the first
arm at the data of the composite and of the second arm after the variables and word nodes of the first, at the state
`crSt h`; at the tokens of the arms of a tensor product, the frames of the left arm at the state `tenSt f g v h` and
the first part of the output selected word, of the length of the output word of the left arm, and of the right arm
after the variables and word nodes of the left at the rest of the word; nothing at the other tokens. -/
def probeSitesOfG : CExpr S → ℕ → ℕ → ℕ → G → Sel → List (Option (WFrame G Sel))
  | .comp f g, q, v, off, h, σ =>
      if (isLocal f || isStripP (.comp f g)) = true then
        probeSitesOfG f q v off h σ ++ probeSitesOfG g (q + f.tokens.length) (v + nVars f) (off + nWord f) (crSt h) σ ++
          [some (0, rootAt q (.comp f g), v, off, h, σ)]
      else
        List.replicate (f.tokens.length + g.tokens.length) none ++ [some (0, rootAt q (.comp f g), v, off, h, σ)]
  | .tensor f g, q, v, off, h, σ =>
      probeSitesOfG f q v off (tenSt f g v h) (take (outLenC ws f) σ) ++
        probeSitesOfG g (q + f.tokens.length) (v + nVars f) (off + nWord f) h (drop (outLenC ws f) σ) ++
          [some (0, rootAt q (.tensor f g), v, off, h, σ)]
  | c, q, v, off, h, σ => List.replicate (c.tokens.length - 1) none ++ [some (0, rootAt q c, v, off, h, σ)]

/-- The visit frames of a composite walked through its arms: the frames of the first arm, then those of the second arm
after the tokens, variables and word nodes of the first at the state `crSt h`, then the root frame. -/
theorem probeSitesOfG_comp_walk {f g : CExpr S} (hb : (isLocal f || isStripP (.comp f g)) = true)
    (q v off : ℕ) (h : G) (σ : Sel) :
    probeSitesOfG tenSt crSt take drop ws isLocal isStripP (.comp f g) q v off h σ =
      probeSitesOfG tenSt crSt take drop ws isLocal isStripP f q v off h σ ++
        probeSitesOfG tenSt crSt take drop ws isLocal isStripP g (q + f.tokens.length) (v + nVars f) (off + nWord f)
          (crSt h) σ ++ [some (0, rootAt q (.comp f g), v, off, h, σ)] := by
  rw [probeSitesOfG.eq_1, ite_eq_left hb]

/-- The visit frames of a composite read as a block: no frame at the tokens of the arms and the root frame at the end.
-/
theorem probeSitesOfG_comp_blk {f g : CExpr S} (hb : (isLocal f || isStripP (.comp f g)) = false)
    (q v off : ℕ) (h : G) (σ : Sel) :
    probeSitesOfG tenSt crSt take drop ws isLocal isStripP (.comp f g) q v off h σ =
      List.replicate (f.tokens.length + g.tokens.length) none ++ [some (0, rootAt q (.comp f g), v, off, h, σ)] := by
  rw [probeSitesOfG.eq_1, ite_eq_right (by rw [hb]; exact Bool.false_ne_true)]

/-- The visit frames of a tensor product: the frames of the left arm at the state `tenSt f g v h` and the first part
of the output selected word, those of the right arm at the rest of the word, then the root frame. -/
theorem probeSitesOfG_tensor (f g : CExpr S) (q v off : ℕ) (h : G) (σ : Sel) :
    probeSitesOfG tenSt crSt take drop ws isLocal isStripP (.tensor f g) q v off h σ =
      probeSitesOfG tenSt crSt take drop ws isLocal isStripP f q v off (tenSt f g v h) (take (outLenC ws f) σ) ++
        probeSitesOfG tenSt crSt take drop ws isLocal isStripP g (q + f.tokens.length) (v + nVars f) (off + nWord f) h
          (drop (outLenC ws f) σ) ++ [some (0, rootAt q (.tensor f g), v, off, h, σ)] := by
  rw [probeSitesOfG.eq_2]

/-- The visit frames of a node that is neither a composite nor a tensor product: no frame at its tokens except the
root frame at the last one. -/
theorem probeSitesOfG_leaf {s : CExpr S} (hc : ∀ f g, s ≠ .comp f g) (ht : ∀ f g, s ≠ .tensor f g)
    (q v off : ℕ) (h : G) (σ : Sel) :
    probeSitesOfG tenSt crSt take drop ws isLocal isStripP s q v off h σ =
      List.replicate (s.tokens.length - 1) none ++ [some (0, rootAt q s, v, off, h, σ)] := by
  cases s with
  | comp f g => exact absurd rfl (hc f g)
  | tensor f g => exact absurd rfl (ht f g)
  | _ => rfl

/-- **One visit frame per token.** -/
theorem length_probeSitesOfG (s : CExpr S) : ∀ (q v off : ℕ) (h : G) (σ : Sel),
    (probeSitesOfG tenSt crSt take drop ws isLocal isStripP s q v off h σ).length = s.tokens.length := by
  induction s with
  | comp f g ihf ihg =>
      intro q v off h σ
      by_cases hb : (isLocal f || isStripP (.comp f g)) = true
      · rw [probeSitesOfG_comp_walk tenSt crSt take drop ws isLocal isStripP hb]
        simp only [List.length_append, List.length_singleton, ihf, ihg, tokens_length_comp]
      · rw [probeSitesOfG_comp_blk tenSt crSt take drop ws isLocal isStripP (by simpa using hb)]
        simp [tokens_length_comp]
  | tensor f g ihf ihg =>
      intro q v off h σ
      rw [probeSitesOfG_tensor]
      simp only [List.length_append, List.length_singleton, ihf, ihg, tokens_length_tensor]
  | _ =>
      intro q v off h σ
      rw [probeSitesOfG_leaf tenSt crSt take drop ws isLocal isStripP (fun _ _ e => by cases e)
        (fun _ _ e => by cases e)]
      simp only [List.length_append, List.length_replicate, List.length_singleton]
      exact Nat.sub_add_cancel (tokens_length_pos _)

/-- The visit frames of a node end with the frame of its root. -/
theorem probeSitesOfG_eq_append (s : CExpr S) (q v off : ℕ) (h : G) (σ : Sel) :
    ∃ X, probeSitesOfG tenSt crSt take drop ws isLocal isStripP s q v off h σ =
      X ++ [some (0, rootAt q s, v, off, h, σ)] ∧ X.length + 1 = s.tokens.length := by
  obtain ⟨X, hX⟩ : ∃ X, probeSitesOfG tenSt crSt take drop ws isLocal isStripP s q v off h σ =
      X ++ [some (0, rootAt q s, v, off, h, σ)] := by
    cases s with
    | comp f g =>
        by_cases hb : (isLocal f || isStripP (.comp f g)) = true
        · exact ⟨_, probeSitesOfG_comp_walk tenSt crSt take drop ws isLocal isStripP hb q v off h σ⟩
        · exact ⟨_, probeSitesOfG_comp_blk tenSt crSt take drop ws isLocal isStripP (by simpa using hb) q v off h σ⟩
    | tensor f g => exact ⟨_, probeSitesOfG_tensor tenSt crSt take drop ws isLocal isStripP f g q v off h σ⟩
    | _ => exact ⟨_, probeSitesOfG_leaf tenSt crSt take drop ws isLocal isStripP (fun _ _ e => by cases e)
        (fun _ _ e => by cases e) q v off h σ⟩
  refine ⟨X, hX, ?_⟩
  have hl := length_probeSitesOfG tenSt crSt take drop ws isLocal isStripP s q v off h σ
  rw [hX, List.length_append, List.length_singleton] at hl
  exact hl

/-- The entry of the visit frames of a node at its root token is its frame. -/
theorem probeSitesOfG_root (s : CExpr S) (q v off : ℕ) (h : G) (σ : Sel) :
    (probeSitesOfG tenSt crSt take drop ws isLocal isStripP s q v off h σ)[rootAt q s - q]? =
      some (some (0, rootAt q s, v, off, h, σ)) := by
  obtain ⟨X, hX, hl⟩ := probeSitesOfG_eq_append tenSt crSt take drop ws isLocal isStripP s q v off h σ
  rw [hX, show rootAt q s - q = X.length by simp only [rootAt]; omega, List.getElem?_append_right le_rfl,
    Nat.sub_self]
  rfl

end SitesG

/-! ## The frames of the arms, at a state of the frames -/

section ArmsG

variable {n : ℕ} {S : CouponSignature n} {G Sel : Type} (tenSt : CExpr S → CExpr S → ℕ → G → G) (crSt : G → G)
  (take drop : ℕ → Sel → Sel) (ws : SymPlGH.Record.Direct.WordProgram)

/-- **The frame of the first arm of a composite**: at the root token of the first arm, with the variable offset, the
offset, the state and the output selected word of the composite. -/
def pArmCLG (fr : WFrame G Sel) (_f g : CExpr S) : WFrame G Sel :=
  (0, fr.2.1 - g.tokens.length - 1, fr.2.2.1, fr.2.2.2.1, fr.2.2.2.2.1, fr.2.2.2.2.2)

/-- **The frame of the second arm of a composite**: at the token before the root, after the variables and word nodes
of the first arm, at the state `crSt h` and the output selected word of the composite. -/
def pArmCRG (fr : WFrame G Sel) (f _g : CExpr S) : WFrame G Sel :=
  (0, fr.2.1 - 1, fr.2.2.1 + nVars f, fr.2.2.2.1 + nWord f, crSt fr.2.2.2.2.1, fr.2.2.2.2.2)

/-- **The frame of the left arm of a tensor product**: at the root token of the left arm, at the state
`tenSt f g v h` and the first part of the output selected word, of the length of the output word of the left arm. -/
def pArmTLG (fr : WFrame G Sel) (f g : CExpr S) : WFrame G Sel :=
  (0, fr.2.1 - g.tokens.length - 1, fr.2.2.1, fr.2.2.2.1, tenSt f g fr.2.2.1 fr.2.2.2.2.1,
    take (outLenC ws f) fr.2.2.2.2.2)

/-- **The frame of the right arm of a tensor product**: at the token before the root, after the variables and word
nodes of the left arm, at the state of the tensor product and the rest of the output selected word. -/
def pArmTRG (fr : WFrame G Sel) (f _g : CExpr S) : WFrame G Sel :=
  (0, fr.2.1 - 1, fr.2.2.1 + nVars f, fr.2.2.2.1 + nWord f, fr.2.2.2.2.1, drop (outLenC ws f) fr.2.2.2.2.2)

/-- The frame of the first arm of a composite at the root frame is the root frame of the first arm with the same data.
-/
theorem pArmCLG_root {f g : CExpr S} (q v off : ℕ) (h : G) (σ : Sel) :
    pArmCLG (0, rootAt q (.comp f g), v, off, h, σ) f g = (0, rootAt q f, v, off, h, σ) := by
  have h₁ := tokens_length_pos f
  have h₂ := tokens_length_pos g
  simp only [pArmCLG, rootAt, tokens_length_comp, Prod.mk.injEq, true_and, and_true]
  omega

/-- The frame of the second arm of a composite at the root frame: the root of the second arm after the tokens,
variables and word nodes of the first arm, at the state `crSt h`. -/
theorem pArmCRG_root {f g : CExpr S} (q v off : ℕ) (h : G) (σ : Sel) :
    pArmCRG crSt (0, rootAt q (.comp f g), v, off, h, σ) f g =
      (0, rootAt (q + f.tokens.length) g, v + nVars f, off + nWord f, crSt h, σ) := by
  have h₂ := tokens_length_pos g
  simp only [pArmCRG, rootAt, tokens_length_comp, Prod.mk.injEq, true_and, and_true]
  omega

/-- The frame of the left arm of a tensor product at the root frame: the root of the left arm at the state `tenSt f g
v h` and the first part of the output selected word, of the length of the output word of the left arm. -/
theorem pArmTLG_root {f g : CExpr S} (q v off : ℕ) (h : G) (σ : Sel) :
    pArmTLG tenSt take ws (0, rootAt q (.tensor f g), v, off, h, σ) f g =
      (0, rootAt q f, v, off, tenSt f g v h, take (outLenC ws f) σ) := by
  have h₁ := tokens_length_pos f
  have h₂ := tokens_length_pos g
  simp only [pArmTLG, rootAt, tokens_length_tensor, Prod.mk.injEq, true_and, and_true]
  omega

/-- The frame of the right arm of a tensor product at the root frame: the root of the right arm after the tokens,
variables and word nodes of the left arm, at the rest of the output selected word. -/
theorem pArmTRG_root {f g : CExpr S} (q v off : ℕ) (h : G) (σ : Sel) :
    pArmTRG drop ws (0, rootAt q (.tensor f g), v, off, h, σ) f g =
      (0, rootAt (q + f.tokens.length) g, v + nVars f, off + nWord f, h, drop (outLenC ws f) σ) := by
  have h₂ := tokens_length_pos g
  simp only [pArmTRG, rootAt, tokens_length_tensor, Prod.mk.injEq, true_and, and_true]
  omega

end ArmsG

/-! ## The visits of the probe walk on a core in the enlarged recursion form -/

section Visits

variable {n : ℕ} {S : CouponSignature n} (isLocal isStripP : CExpr S → Bool)

/-- **The nodes visited by the probe walk on a core in the enlarged recursion form**: nodes in the form, nodes that
are neither composites nor tensor products, and the two tensor products inside a word subdivision around a child in
the form. -/
def PGood (isLeafP : CExpr S → Bool) (u : CExpr S) : Prop :=
  ProbeForm isLocal isStripP isLeafP u ∨ ((∀ f g, u ≠ .comp f g) ∧ ∀ f g, u ≠ .tensor f g) ∨
    (∃ w₁ C w₂, u = .tensor (.identity w₁) (.tensor C (.identity w₂)) ∧ ProbeForm isLocal isStripP isLeafP C) ∨
    ∃ C w₂, u = .tensor C (.identity w₂) ∧ ProbeForm isLocal isStripP isLeafP C

variable {isLocal isStripP} {isLeafP : CExpr S → Bool}

/-- A good composite has one of the probe forms. -/
theorem PGood.form_of_comp {f g : CExpr S} (h : PGood isLocal isStripP isLeafP (.comp f g)) :
    ProbeForm isLocal isStripP isLeafP (.comp f g) := by
  rcases h with h | ⟨hc, -⟩ | ⟨w₁, C, w₂, e, -⟩ | ⟨C, w₂, e, -⟩
  · exact h
  · exact absurd rfl (hc f g)
  · cases e
  · cases e

/-- The arms of a tensor product visited are visited. -/
theorem PGood.tensor_arms {f g : CExpr S} (h : PGood isLocal isStripP isLeafP (.tensor f g)) :
    PGood isLocal isStripP isLeafP f ∧ PGood isLocal isStripP isLeafP g := by
  rcases h with h | ⟨-, ht⟩ | ⟨w₁, C, w₂, e, hC⟩ | ⟨C, w₂, e, hC⟩
  · unfold ProbeForm at h
    exact ⟨Or.inl h.1, Or.inl h.2⟩
  · exact absurd rfl (ht f g)
  · cases e
    exact ⟨Or.inr (Or.inl ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e)⟩),
      Or.inr (Or.inr (Or.inr ⟨C, w₂, rfl, hC⟩))⟩
  · cases e
    exact ⟨Or.inl hC, Or.inr (Or.inl ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e)⟩)⟩

/-- The arms of a composite visited and walked through its arms are visited, when the local maps are neither
composites nor tensor products and every word subdivision is a coupon of that kind followed by the identities of the
outer words around a child. -/
theorem PGood.comp_arms
    (hloc : ∀ f, isLocal f = true → (∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g')
    (hstrip : ∀ f g, isStripP (.comp f g) = true → ((∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g') ∧
      ∃ w₁ C w₂, g = .tensor (.identity w₁) (.tensor C (.identity w₂)))
    {f g : CExpr S} (h : PGood isLocal isStripP isLeafP (.comp f g))
    (hw : isLocal f = true ∨ isStripP (.comp f g) = true) :
    PGood isLocal isStripP isLeafP f ∧ PGood isLocal isStripP isLeafP g := by
  have hpf := h.form_of_comp
  refine ⟨?_, ?_⟩
  · rcases hw with hl | hs
    · exact Or.inr (Or.inl (hloc f hl))
    · exact Or.inr (Or.inl (hstrip f g hs).1)
  · by_cases hl : isLocal f = true
    · refine Or.inl ?_
      unfold ProbeForm at hpf
      simpa only [hl, ↓reduceIte] using hpf
    · have hl' : isLocal f = false := by simpa using hl
      have hs : isStripP (.comp f g) = true := hw.resolve_left hl
      obtain ⟨-, w₁, C, w₂, rfl⟩ := hstrip f g hs
      refine Or.inr (Or.inr (Or.inl ⟨w₁, C, w₂, rfl, ?_⟩))
      unfold ProbeForm at hpf
      simpa only [hl', hs, Bool.false_eq_true, ↓reduceIte] using hpf

/-- A composite of the enlarged recursion form that is neither a local map nor a word subdivision is a leaf. -/
theorem probeForm_comp_leaf {f g : CExpr S} (h : ProbeForm isLocal isStripP isLeafP (.comp f g))
    (hl : isLocal f = false) (hs : isStripP (.comp f g) = false) : isLeafP (.comp f g) = true :=
  probeForm_leaf h ⟨hl, fun _ _ _ _ => hs⟩

/-- The local maps of the tests of the labels are neither composites nor tensor products. -/
theorem isLocalC_arms {closeL localL : ℕ → Bool} (f : CExpr S) (hl : isLocalC closeL localL f = true) :
    (∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g' := by
  cases f with
  | comp f' g' => simp [isLocalC] at hl
  | tensor f' g' => simp [isLocalC] at hl
  | _ => exact ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e)⟩

/-- The word subdivisions of the tests of the labels: a coupon followed by the identities of the outer words around a
child. -/
theorem isStripC_arms {stripL : ℕ → Bool} (f g : CExpr S) (hs : isStripC stripL (.comp f g) = true) :
    ((∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g') ∧
      ∃ w₁ C w₂, g = .tensor (.identity w₁) (.tensor C (.identity w₂)) := by
  unfold isStripC at hs
  split at hs
  · rename_i l s t w₁ C w₂ he
    cases he
    exact ⟨⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e)⟩, w₁, C, w₂, rfl⟩
  · exact absurd hs (by simp)

variable {G Sel : Type} {tenSt : CExpr S → CExpr S → ℕ → G → G} {crSt : G → G} {take drop : ℕ → Sel → Sel}
  {ws : SymPlGH.Record.Direct.WordProgram} {carries : Fin S.coupons → Bool} {island : CExpr S → Bool}
  (c : CExpr S) {Inv : Sel → Prop}

/-- **The visits of the probe walk on a node are its visit frames, at a state of the frames** (Lemma 14.37): on a node
visited by the probe walk on a core in the enlarged recursion form whose leaf test is `island`, every visit listed from
the frame of the root is the frame of a subterm at its place, at or after the first token of the node and at or before
its root, is visited, keeps an invariant of the cuts of the output selected word, and is the entry of the visit frames
of the node at its root token. The walk descends a composite of the form only when it is a local map or a word
subdivision, since the others are leaves. -/
theorem walkVisitList_probeG
    (hloc : ∀ f, isLocal f = true → (∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g')
    (hstrip : ∀ f g, isStripP (.comp f g) = true → ((∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g') ∧
      ∃ w₁ C w₂, g = .tensor (.identity w₁) (.tensor C (.identity w₂)))
    (inv_take : ∀ n σ, Inv σ → Inv (take n σ)) (inv_drop : ∀ n σ, Inv σ → Inv (drop n σ)) :
    ∀ (s : CExpr S) (q v : ℕ), SubAt c 0 0 s q v → ∀ (off : ℕ) (h : G) (σ : Sel),
      PGood isLocal isStripP island s → Inv σ →
      ∀ (u : CExpr S) (k p v' off' : ℕ) (h' : G) (σ' : Sel),
        (u, (k, p, v', off', h', σ')) ∈ walkVisitList carries island pArmCLG (pArmCRG crSt) (pArmTLG tenSt take ws)
          (pArmTRG drop ws) s (0, rootAt q s, v, off, h, σ) →
        k = 0 ∧ (∃ q', SubAt c 0 0 u q' v' ∧ q ≤ q' ∧ p = rootAt q' u ∧ p ≤ rootAt q s) ∧
          PGood isLocal isStripP island u ∧ Inv σ' ∧
          (probeSitesOfG tenSt crSt take drop ws isLocal isStripP s q v off h σ)[p - q]? =
            some (some (k, p, v', off', h', σ')) := by
  have rootCase : ∀ (s : CExpr S) (q v : ℕ), SubAt c 0 0 s q v → ∀ (off : ℕ) (h : G) (σ : Sel),
      PGood isLocal isStripP island s → Inv σ →
      ∀ (u : CExpr S) (k p v' off' : ℕ) (h' : G) (σ' : Sel),
        (u, (k, p, v', off', h', σ')) = (s, (0, rootAt q s, v, off, h, σ)) →
        k = 0 ∧ (∃ q', SubAt c 0 0 u q' v' ∧ q ≤ q' ∧ p = rootAt q' u ∧ p ≤ rootAt q s) ∧
          PGood isLocal isStripP island u ∧ Inv σ' ∧
          (probeSitesOfG tenSt crSt take drop ws isLocal isStripP s q v off h σ)[p - q]? =
            some (some (k, p, v', off', h', σ')) := by
    intro s q v hs off h σ hg hσ u k p v' off' h' σ' e
    simp only [Prod.mk.injEq] at e
    obtain ⟨hS, hk, hp, hv, hoff, hh, hσ'⟩ := e
    rw [hS, hk, hp, hv, hoff, hh, hσ']
    exact ⟨rfl, ⟨q, hs, le_rfl, rfl, le_rfl⟩, hg, hσ,
      probeSitesOfG_root tenSt crSt take drop ws isLocal isStripP s q v off h σ⟩
  intro s
  induction s with
  | comp f g ihf ihg =>
      intro q v hs off h σ hg hσ u k p v' off' h' σ' hmem
      have hpf := hg.form_of_comp
      by_cases hst : (island (.comp f g) || occReadNode carries f g) = true
      · rw [walkVisitList_comp_stop carries island _ _ _ _ hst, List.mem_singleton] at hmem
        exact rootCase _ q v hs off h σ hg hσ u k p v' off' h' σ' hmem
      · have hst' : (island (.comp f g) || occReadNode carries f g) = false := by simpa using hst
        have hw : isLocal f = true ∨ isStripP (.comp f g) = true := by
          by_contra hn
          simp only [not_or, Bool.not_eq_true] at hn
          have hi := probeForm_comp_leaf hpf hn.1 hn.2
          rw [hi, Bool.true_or] at hst'
          exact absurd hst' (by decide)
        have hbk : (isLocal f || isStripP (.comp f g)) = true := by
          rcases hw with hw | hw <;> simp [hw]
        obtain ⟨hgf, hgg⟩ := hg.comp_arms hloc hstrip hw
        have hfl := tokens_length_pos f
        have hgl := tokens_length_pos g
        rw [walkVisitList_comp_walk carries island _ _ _ _ hst', pArmCLG_root, pArmCRG_root, List.mem_append,
          List.mem_append, List.mem_singleton] at hmem
        rw [probeSitesOfG_comp_walk tenSt crSt take drop ws isLocal isStripP hbk]
        rcases hmem with (hmem | hmem) | hmem
        · obtain ⟨hk, ⟨q', hS, hq', hp, hpr⟩, hgS, hinv, hentry⟩ :=
            ihf q v (SubAt.compL hs) off h σ hgf hσ u k p v' off' h' σ' hmem
          have hlt : p - q < (probeSitesOfG tenSt crSt take drop ws isLocal isStripP f q v off h σ).length := by
            rw [length_probeSitesOfG]
            simp only [rootAt] at hpr
            omega
          refine ⟨hk, ⟨q', hS, hq', hp, ?_⟩, hgS, hinv, ?_⟩
          · simp only [rootAt, tokens_length_comp] at hpr ⊢
            omega
          · rw [List.append_assoc, List.getElem?_append_left hlt]
            exact hentry
        · obtain ⟨hk, ⟨q', hS, hq', hp, hpr⟩, hgS, hinv, hentry⟩ :=
            ihg (q + f.tokens.length) (v + nVars f) (SubAt.compR hs) (off + nWord f) (crSt h) σ hgg hσ u k p v'
              off' h' σ' hmem
          have hpq : q + f.tokens.length ≤ p := by
            rw [hp]
            have := tokens_length_pos u
            simp only [rootAt]
            omega
          have hlt : p - (q + f.tokens.length) < (probeSitesOfG tenSt crSt take drop ws isLocal isStripP g
              (q + f.tokens.length) (v + nVars f) (off + nWord f) (crSt h) σ).length := by
            rw [length_probeSitesOfG]
            simp only [rootAt] at hpr
            omega
          refine ⟨hk, ⟨q', hS, by omega, hp, ?_⟩, hgS, hinv, ?_⟩
          · simp only [rootAt, tokens_length_comp] at hpr ⊢
            omega
          · rw [List.append_assoc, List.getElem?_append_right (by rw [length_probeSitesOfG]; omega),
              length_probeSitesOfG, show p - q - f.tokens.length = p - (q + f.tokens.length) by omega,
              List.getElem?_append_left hlt]
            exact hentry
        · obtain ⟨hk, hpos, -, hinv, -⟩ := rootCase _ q v hs off h σ hg hσ u k p v' off' h' σ' hmem
          refine ⟨hk, hpos, ?_, hinv, ?_⟩
          · simp only [Prod.mk.injEq] at hmem
            rw [hmem.1]
            exact hg
          · simp only [Prod.mk.injEq] at hmem
            obtain ⟨-, hk', hp', hv', hoff', hh', hσ''⟩ := hmem
            rw [hk', hp', hv', hoff', hh', hσ'']
            have := probeSitesOfG_root tenSt crSt take drop ws isLocal isStripP (.comp f g) q v off h σ
            rw [probeSitesOfG_comp_walk tenSt crSt take drop ws isLocal isStripP hbk] at this
            exact this
  | tensor f g ihf ihg =>
      intro q v hs off h σ hg hσ u k p v' off' h' σ' hmem
      obtain ⟨hgf, hgg⟩ := hg.tensor_arms
      have hfl := tokens_length_pos f
      have hgl := tokens_length_pos g
      rw [walkVisitList_tensor, pArmTLG_root, pArmTRG_root, List.mem_append, List.mem_append,
        List.mem_singleton] at hmem
      rw [probeSitesOfG_tensor]
      rcases hmem with (hmem | hmem) | hmem
      · obtain ⟨hk, ⟨q', hS, hq', hp, hpr⟩, hgS, hinv, hentry⟩ :=
          ihf q v (SubAt.tens_l hs) off _ _ hgf (inv_take _ _ hσ) u k p v' off' h' σ' hmem
        have hlt : p - q < (probeSitesOfG tenSt crSt take drop ws isLocal isStripP f q v off (tenSt f g v h)
            (take (outLenC ws f) σ)).length := by
          rw [length_probeSitesOfG]
          simp only [rootAt] at hpr
          omega
        refine ⟨hk, ⟨q', hS, hq', hp, ?_⟩, hgS, hinv, ?_⟩
        · simp only [rootAt, tokens_length_tensor] at hpr ⊢
          omega
        · rw [List.append_assoc, List.getElem?_append_left hlt]
          exact hentry
      · obtain ⟨hk, ⟨q', hS, hq', hp, hpr⟩, hgS, hinv, hentry⟩ :=
          ihg (q + f.tokens.length) (v + nVars f) (SubAt.tens_r hs) (off + nWord f) h _ hgg (inv_drop _ _ hσ) u k p
            v' off' h' σ' hmem
        have hpq : q + f.tokens.length ≤ p := by
          rw [hp]
          have := tokens_length_pos u
          simp only [rootAt]
          omega
        have hlt : p - (q + f.tokens.length) < (probeSitesOfG tenSt crSt take drop ws isLocal isStripP g
            (q + f.tokens.length) (v + nVars f) (off + nWord f) h (drop (outLenC ws f) σ)).length := by
          rw [length_probeSitesOfG]
          simp only [rootAt] at hpr
          omega
        refine ⟨hk, ⟨q', hS, by omega, hp, ?_⟩, hgS, hinv, ?_⟩
        · simp only [rootAt, tokens_length_tensor] at hpr ⊢
          omega
        · rw [List.append_assoc, List.getElem?_append_right (by rw [length_probeSitesOfG]; omega),
            length_probeSitesOfG, show p - q - f.tokens.length = p - (q + f.tokens.length) by omega,
            List.getElem?_append_left hlt]
          exact hentry
      · obtain ⟨hk, hpos, -, hinv, -⟩ := rootCase _ q v hs off h σ hg hσ u k p v' off' h' σ' hmem
        refine ⟨hk, hpos, ?_, hinv, ?_⟩
        · simp only [Prod.mk.injEq] at hmem
          rw [hmem.1]
          exact hg
        · simp only [Prod.mk.injEq] at hmem
          obtain ⟨-, hk', hp', hv', hoff', hh', hσ''⟩ := hmem
          rw [hk', hp', hv', hoff', hh', hσ'']
          have := probeSitesOfG_root tenSt crSt take drop ws isLocal isStripP (.tensor f g) q v off h σ
          rw [probeSitesOfG_tensor] at this
          exact this
  | _ =>
      intro q v hs off h σ hg hσ u k p v' off' h' σ' hmem
      rw [walkVisitList_leaf carries island _ _ _ _ (fun _ _ e => by cases e) (fun _ _ e => by cases e),
        List.mem_singleton] at hmem
      exact rootCase _ q v hs off h σ hg hσ u k p v' off' h' σ' hmem

end Visits

/-! ## The pass of the visit frames, at a state of the frames -/

section PassG

/-- **The state of the pass of the visit frames**: the stacked frames, the skip mark and the frames given. -/
abbrev PSiteSt (G St : Type) := List (WFrame G St) × ℕ × List (Option (WFrame G St))

variable {G : Type} (tag start nV nW iL : ℕ → ℕ) (tenT crT : ℕ → G → G) (blk : ℕ → Bool) {St : Type}
  (tk dr : St → ℕ → St)

/-- **One step of the pass of the visit frames at a state of the frames**, at the token `t`, from the last token down.
A token at or above the skip mark lies inside a node read as a block and has no frame. Otherwise the frame on top of
the stack is that of the node rooted at `t`, which gets the frame `(0, t, v, off, h, σ)`: at a composite walked
through its arms the frames of its second and first arms are pushed, the second after the variables and word nodes of
the first, at the state `crT t h`; at a tensor product those of its right and left arms, cut at the length of the
output word of the left arm, the left at the state `tenT t h`; at any other root the mark is set to the first token
of its subterm. -/
def pSitesStepG (t : ℕ) (st : PSiteSt G St) : PSiteSt G St :=
  if st.2.1 ≤ t then (st.1, st.2.1, none :: st.2.2)
  else
    match st.1 with
    | (_, _, v, off, h, σ) :: K =>
        if tag t = 8 ∧ blk t = false then
          ((0, t - 1, v + nV (start (t - 1) - 1), off + nW (start (t - 1) - 1), crT t h, σ) ::
            (0, start (t - 1) - 1, v, off, h, σ) :: K, st.2.1, some (0, t, v, off, h, σ) :: st.2.2)
        else if tag t = 9 then
          ((0, t - 1, v + nV (start (t - 1) - 1), off + nW (start (t - 1) - 1), h,
              dr σ (iL (start (t - 1) - 1))) ::
            (0, start (t - 1) - 1, v, off, tenT t h, tk σ (iL (start (t - 1) - 1))) :: K, st.2.1,
            some (0, t, v, off, h, σ) :: st.2.2)
        else (K, min (start t) t, some (0, t, v, off, h, σ) :: st.2.2)
    | [] => ([], st.2.1, none :: st.2.2)

/-- Tokens at or above the skip mark have no frame. -/
theorem foldr_pSitesStepG_skip : ∀ (q m : ℕ) (K : List (WFrame G St)) (b : ℕ)
    (out : List (Option (WFrame G St))), b ≤ q →
    (List.range' q m).foldr (pSitesStepG tag start nV nW iL tenT crT blk tk dr) (K, b, out) =
      (K, b, List.replicate m none ++ out)
  | _, 0, _, _, _, _ => rfl
  | q, m + 1, K, b, out, hb => by
      rw [List.range'_succ, List.foldr_cons, foldr_pSitesStepG_skip (q + 1) m K b out (by omega)]
      have hb' : b ≤ q := hb
      simp only [pSitesStepG, hb', ↓reduceIte, List.replicate_succ, List.cons_append]

/-- With an empty stack the tokens have no frame. -/
theorem foldr_pSitesStepG_nil : ∀ (q m b : ℕ) (out : List (Option (WFrame G St))),
    (List.range' q m).foldr (pSitesStepG tag start nV nW iL tenT crT blk tk dr) ([], b, out) =
      ([], b, List.replicate m none ++ out)
  | _, 0, _, _ => rfl
  | q, m + 1, b, out => by
      rw [List.range'_succ, List.foldr_cons, foldr_pSitesStepG_nil (q + 1) m b out]
      by_cases hb : b ≤ q
      · simp only [pSitesStepG, hb, ↓reduceIte, List.replicate_succ, List.cons_append]
      · simp only [pSitesStepG, hb, ↓reduceIte, List.replicate_succ, List.cons_append]

variable {n : ℕ} {S : CouponSignature n} {Sel : Type} (tenSt : CExpr S → CExpr S → ℕ → G → G) (crSt : G → G)
  (take drop : ℕ → Sel → Sel) (ws : SymPlGH.Record.Direct.WordProgram) (isLocal isStripP : CExpr S → Bool)
  (c : CExpr S)

/-- **The data at the tokens of the pass of the visit frames** at the subterms of `c`: the tags of the composites and
the tensor products, the first tokens and the numbers of variables and word nodes of the arms, the lengths of the
output words of the first arms of the tensor products, the states of the arms (`tenT` at a tensor product is the state
of its left arm, `crT` at a composite that of its second arm), and the block test at the composites (false exactly at
the local maps and the word subdivisions). -/
structure SitesLayout : Prop where
  tag_comp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → tag (rootAt q (.comp f g)) = 8
  tag_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → tag (rootAt q (.tensor f g)) = 9
  tag_leaf : ∀ s q v, SubAt c 0 0 s q v → (∀ f g, s ≠ .comp f g) → (∀ f g, s ≠ .tensor f g) →
    tag (rootAt q s) ≠ 8 ∧ tag (rootAt q s) ≠ 9
  start_comp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → start (rootAt q (.comp f g) - 1) = q + f.tokens.length
  start_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v →
    start (rootAt q (.tensor f g) - 1) = q + f.tokens.length
  start_root : ∀ s q v, SubAt c 0 0 s q v → start (rootAt q s) = q
  nV_comp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → nV (rootAt q f) = nVars f
  nV_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → nV (rootAt q f) = nVars f
  nW_root : ∀ s q v, SubAt c 0 0 s q v → nW (rootAt q s) = nWord s
  oL_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → iL (rootAt q f) = outLenC ws f
  ten_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → ∀ h, tenT (rootAt q (.tensor f g)) h = tenSt f g v h
  cr_comp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → ∀ h, crT (rootAt q (.comp f g)) h = crSt h
  occ_walk : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → (isLocal f = true ∨ isStripP (.comp f g) = true) →
    blk (rootAt q (.comp f g)) = false
  occ_block : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → isLocal f = false → isStripP (.comp f g) = false →
    blk (rootAt q (.comp f g)) = true

variable {enc : Sel → St} {Inv : Sel → Prop}

/-- **The pass of the visit frames over the tokens of a subterm, at a state of the frames**
(Lemma 14.37): from the frame
of its root on top of the stack, the selected word encoded, and a skip mark above its tokens, it pops that frame, gives
its tokens their visit frames and leaves the mark at or above its first token. -/
theorem foldr_pSitesStepG
    (lay : SitesLayout tag start nV nW iL tenT crT blk tenSt crSt ws isLocal isStripP c)
    (tk_enc : ∀ σ n, Inv σ → tk (enc σ) n = enc (take n σ))
    (dr_enc : ∀ σ n, Inv σ → dr (enc σ) n = enc (drop n σ))
    (inv_take : ∀ n σ, Inv σ → Inv (take n σ)) (inv_drop : ∀ n σ, Inv σ → Inv (drop n σ)) :
    ∀ (s : CExpr S) (q v : ℕ), SubAt c 0 0 s q v → ∀ (k₀ p₀ off : ℕ) (h : G) (σ : Sel)
      (K : List (WFrame G St)) (b : ℕ) (out : List (Option (WFrame G St))), Inv σ →
      q + s.tokens.length ≤ b →
      ∃ b', q ≤ b' ∧ (List.range' q s.tokens.length).foldr (pSitesStepG tag start nV nW iL tenT crT blk tk dr)
          ((k₀, p₀, v, off, h, enc σ) :: K, b, out) =
        (K, b', (probeSitesOfG tenSt crSt take drop ws isLocal isStripP s q v off h σ).map
          (Option.map (frEnc enc)) ++ out) := by
  have leafCase : ∀ (s : CExpr S) (q v : ℕ), SubAt c 0 0 s q v →
      (tag (rootAt q s) ≠ 8 ∨ blk (rootAt q s) ≠ false) → tag (rootAt q s) ≠ 9 →
      ∀ (k₀ p₀ off : ℕ) (h : G) (σ : St) (K : List (WFrame G St)) (b : ℕ)
        (out : List (Option (WFrame G St))), q + s.tokens.length ≤ b →
      (List.range' q s.tokens.length).foldr (pSitesStepG tag start nV nW iL tenT crT blk tk dr)
          ((k₀, p₀, v, off, h, σ) :: K, b, out) =
        (K, q, List.replicate (s.tokens.length - 1) none ++ some (0, rootAt q s, v, off, h, σ) :: out) := by
    intro s q v hs h8 h9 k₀ p₀ off h σ K b out hb
    have hpos := tokens_length_pos s
    obtain ⟨m, hm⟩ : ∃ m, s.tokens.length = m + 1 := ⟨s.tokens.length - 1, by omega⟩
    rw [hm, List.range'_concat, List.foldr_append, List.foldr_cons, List.foldr_nil]
    have hroot : q + 1 * m = rootAt q s := by
      simp only [rootAt]
      omega
    have hb' : ¬ b ≤ rootAt q s := by
      simp only [rootAt]
      omega
    have h8' : ¬ (tag (rootAt q s) = 8 ∧ blk (rootAt q s) = false) := by
      rintro ⟨e8, eb⟩
      rcases h8 with h | h
      · exact h e8
      · exact h eb
    have hst : pSitesStepG tag start nV nW iL tenT crT blk tk dr (q + 1 * m) ((k₀, p₀, v, off, h, σ) :: K, b, out) =
        (K, q, some (0, rootAt q s, v, off, h, σ) :: out) := by
      rw [hroot]
      unfold pSitesStepG
      rw [ite_eq_right hb']
      dsimp only
      rw [ite_eq_right h8', ite_eq_right h9, lay.start_root s q v hs, Nat.min_eq_left (by simp only [rootAt]; omega)]
    rw [hst, foldr_pSitesStepG_skip tag start nV nW iL tenT crT blk tk dr q m K q _ le_rfl, Nat.add_sub_cancel]
  intro s
  induction s with
  | comp f g ihf ihg =>
      intro q v hs k₀ p₀ off h σ K b out hσ hb
      by_cases hbk : (isLocal f || isStripP (.comp f g)) = true
      · -- a composite walked through its arms
        have hw : isLocal f = true ∨ isStripP (.comp f g) = true := by simpa using hbk
        rw [tokens_length_comp] at hb ⊢
        rw [List.range'_concat, List.foldr_append, List.foldr_cons, List.foldr_nil]
        have hroot : q + 1 * (f.tokens.length + g.tokens.length) = rootAt q (.comp f g) := by
          simp only [rootAt, tokens_length_comp]
          omega
        have hpf : start (rootAt q (.comp f g) - 1) - 1 = rootAt q f := by
          rw [lay.start_comp f g q v hs]
          rfl
        have hb' : ¬ b ≤ rootAt q (.comp f g) := by
          simp only [rootAt, tokens_length_comp]
          omega
        have hst : pSitesStepG tag start nV nW iL tenT crT blk tk dr (q + 1 * (f.tokens.length + g.tokens.length))
            ((k₀, p₀, v, off, h, enc σ) :: K, b, out) =
            ((0, rootAt q (.comp f g) - 1, v + nVars f, off + nWord f, crSt h, enc σ) ::
              (0, rootAt q f, v, off, h, enc σ) :: K, b, some (0, rootAt q (.comp f g), v, off, h, enc σ) :: out) := by
          rw [hroot]
          unfold pSitesStepG
          rw [ite_eq_right hb']
          dsimp only
          rw [ite_eq_left (And.intro (lay.tag_comp f g q v hs) (lay.occ_walk f g q v hs hw)), hpf,
            lay.nV_comp f g q v hs, lay.nW_root f q v (SubAt.compL hs), lay.cr_comp f g q v hs]
        rw [hst, ← List.range'_append_1, List.foldr_append]
        obtain ⟨bg, hbg, hg⟩ := ihg (q + f.tokens.length) (v + nVars f) (SubAt.compR hs) 0
          (rootAt q (.comp f g) - 1) (off + nWord f) (crSt h) σ ((0, rootAt q f, v, off, h, enc σ) :: K) b
          (some (0, rootAt q (.comp f g), v, off, h, enc σ) :: out) hσ (by omega)
        rw [hg]
        obtain ⟨bf, hbf, hf⟩ := ihf q v (SubAt.compL hs) 0 (rootAt q f) off h σ K bg _ hσ hbg
        refine ⟨bf, hbf, ?_⟩
        rw [hf, probeSitesOfG_comp_walk tenSt crSt take drop ws isLocal isStripP hbk]
        simp
      · -- a composite read as a block
        have hbk' : (isLocal f || isStripP (.comp f g)) = false := by simpa using hbk
        have hl : isLocal f = false ∧ isStripP (.comp f g) = false := by simpa using hbk'
        refine ⟨q, le_rfl, ?_⟩
        rw [leafCase _ q v hs (Or.inr (by rw [lay.occ_block f g q v hs hl.1 hl.2]; decide))
          (by rw [lay.tag_comp f g q v hs]; decide) k₀ p₀ off h (enc σ) K b out hb,
          probeSitesOfG_comp_blk tenSt crSt take drop ws isLocal isStripP hbk', tokens_length_comp,
          Nat.add_sub_cancel]
        simp
  | tensor f g ihf ihg =>
      intro q v hs k₀ p₀ off h σ K b out hσ hb
      rw [tokens_length_tensor] at hb ⊢
      rw [List.range'_concat, List.foldr_append, List.foldr_cons, List.foldr_nil]
      have hroot : q + 1 * (f.tokens.length + g.tokens.length) = rootAt q (.tensor f g) := by
        simp only [rootAt, tokens_length_tensor]
        omega
      have hpf : start (rootAt q (.tensor f g) - 1) - 1 = rootAt q f := by
        rw [lay.start_tensor f g q v hs]
        rfl
      have hb' : ¬ b ≤ rootAt q (.tensor f g) := by
        simp only [rootAt, tokens_length_tensor]
        omega
      have h8 : ¬ (tag (rootAt q (.tensor f g)) = 8 ∧ blk (rootAt q (.tensor f g)) = false) := by
        rintro ⟨e8, -⟩
        rw [lay.tag_tensor f g q v hs] at e8
        exact absurd e8 (by decide)
      have hst : pSitesStepG tag start nV nW iL tenT crT blk tk dr (q + 1 * (f.tokens.length + g.tokens.length))
          ((k₀, p₀, v, off, h, enc σ) :: K, b, out) =
          ((0, rootAt q (.tensor f g) - 1, v + nVars f, off + nWord f, h, enc (drop (outLenC ws f) σ)) ::
            (0, rootAt q f, v, off, tenSt f g v h, enc (take (outLenC ws f) σ)) :: K,
            b, some (0, rootAt q (.tensor f g), v, off, h, enc σ) :: out) := by
        rw [hroot]
        unfold pSitesStepG
        rw [ite_eq_right hb']
        dsimp only
        rw [ite_eq_right h8, ite_eq_left (lay.tag_tensor f g q v hs), hpf, lay.nV_tensor f g q v hs,
          lay.nW_root f q v (SubAt.tens_l hs), lay.oL_tensor f g q v hs, lay.ten_tensor f g q v hs, tk_enc σ _ hσ,
          dr_enc σ _ hσ]
      rw [hst, ← List.range'_append_1, List.foldr_append]
      obtain ⟨bg, hbg, hg⟩ := ihg (q + f.tokens.length) (v + nVars f) (SubAt.tens_r hs) 0
        (rootAt q (.tensor f g) - 1) (off + nWord f) h (drop (outLenC ws f) σ)
        ((0, rootAt q f, v, off, tenSt f g v h, enc (take (outLenC ws f) σ)) :: K) b
        (some (0, rootAt q (.tensor f g), v, off, h, enc σ) :: out) (inv_drop _ _ hσ) (by omega)
      rw [hg]
      obtain ⟨bf, hbf, hf⟩ := ihf q v (SubAt.tens_l hs) 0 (rootAt q f) off (tenSt f g v h) (take (outLenC ws f) σ) K
        bg _ (inv_take _ _ hσ) hbg
      refine ⟨bf, hbf, ?_⟩
      rw [hf, probeSitesOfG_tensor]
      simp
  | _ =>
      intro q v hs k₀ p₀ off h σ K b out hσ hb
      refine ⟨q, le_rfl, ?_⟩
      have hl := lay.tag_leaf _ q v hs (fun _ _ e => by cases e) (fun _ _ e => by cases e)
      rw [leafCase _ q v hs (Or.inl hl.1) hl.2 k₀ p₀ off h (enc σ) K b out hb,
        probeSitesOfG_leaf tenSt crSt take drop ws isLocal isStripP (fun _ _ e => by cases e)
          (fun _ _ e => by cases e)]
      simp

/-- **The pass over the tokens up to the root of a core gives its visit frames, at a state of the frames**: nothing at
the tokens before the core, then the visit frames of the core read at its frame. -/
theorem foldr_pSitesStepG_core
    (lay : SitesLayout tag start nV nW iL tenT crT blk tenSt crSt ws isLocal isStripP c)
    (tk_enc : ∀ σ n, Inv σ → tk (enc σ) n = enc (take n σ))
    (dr_enc : ∀ σ n, Inv σ → dr (enc σ) n = enc (drop n σ))
    (inv_take : ∀ n σ, Inv σ → Inv (take n σ)) (inv_drop : ∀ n σ, Inv σ → Inv (drop n σ))
    {J : CExpr S} {qJ vJ : ℕ} (hJ : SubAt c 0 0 J qJ vJ) (k₀ p₀ oJ : ℕ) (tJ : G) (sJ : Sel) (hs : Inv sJ) :
    ∃ b', (List.range' 0 (rootAt qJ J + 1)).foldr (pSitesStepG tag start nV nW iL tenT crT blk tk dr)
        ([(k₀, p₀, vJ, oJ, tJ, enc sJ)], rootAt qJ J + 1, []) =
      ([], b', List.replicate qJ none ++
        (probeSitesOfG tenSt crSt take drop ws isLocal isStripP J qJ vJ oJ tJ sJ).map (Option.map (frEnc enc))) := by
  have hpos := tokens_length_pos J
  have e : rootAt qJ J + 1 = qJ + J.tokens.length := by
    simp only [rootAt]
    omega
  obtain ⟨b', -, hb'⟩ := foldr_pSitesStepG tag start nV nW iL tenT crT blk tk dr tenSt crSt take drop ws isLocal
    isStripP c lay tk_enc dr_enc inv_take inv_drop J qJ vJ hJ k₀ p₀ oJ tJ sJ [] (qJ + J.tokens.length) [] hs le_rfl
  refine ⟨b', ?_⟩
  rw [e, ← List.range'_append_1, Nat.zero_add, List.foldr_append, hb', List.append_nil,
    foldr_pSitesStepG_nil tag start nV nW iL tenT crT blk tk dr 0 qJ b']

end PassG

/-! ## The probe walk at the twists -/

section Typed

variable {d : ℕ} (code : R.Perms ↪ Fin d) (ws : SymPlGH.Record.Direct.WordProgram) (A : SelAlg R)
  (isLocal isStripP : CExpr R.signature → Bool) (y : List (Fin d))

/-- **The twist of the left arm of a tensor product in the probe walk at the twists**: the twist multiplied by the top
label of the right arm. -/
def topTenSt (f g : CExpr R.signature) (v : ℕ) (h : R.Perms) : R.Perms := topC code g (yseg y (v + nVars f) g) * h

variable {code y ws A isLocal isStripP} {carries : Fin R.signature.coupons → Bool}
  {island : CExpr R.signature → Bool} (c : CExpr R.signature) {Inv : A.Sel → Prop}

end Typed

section PassTyped

variable {d : ℕ} (code : R.Perms ↪ Fin d) (ws : SymPlGH.Record.Direct.WordProgram) (A : SelAlg R)
  (isLocal isStripP : CExpr R.signature → Bool) (y : List (Fin d))
  (tag start nV nW iL : ℕ → ℕ) (topR : ℕ → R.Perms) (blk : ℕ → Bool) {St : Type} (tk dr : St → ℕ → St)

variable (c : CExpr R.signature)

/-- **The data of the probe walk give the data of the pass of the visit frames** at the twists. -/
theorem ProbeLayout.sites (lay : ProbeLayout code ws isLocal isStripP c y tag start nV iL topR blk)
    (hstart : ∀ s q v, SubAt c 0 0 s q v → start (rootAt q s) = q)
    (hnW : ∀ s q v, SubAt c 0 0 s q v → nW (rootAt q s) = nWord s) :
    SitesLayout tag start nV nW iL (fun t h => topR (t - 1) * h) (fun _ _ => 1) blk (topTenSt code y) (fun _ => 1) ws
      isLocal isStripP c where
  tag_comp := lay.tag_comp
  tag_tensor := lay.tag_tensor
  tag_leaf := lay.tag_leaf
  start_comp := lay.start_comp
  start_tensor := lay.start_tensor
  start_root := hstart
  nV_comp := lay.nV_comp
  nV_tensor := lay.nV_tensor
  nW_root := hnW
  oL_tensor := lay.oL_tensor
  ten_tensor f g q v hs h := by
    show topR (rootAt q (.tensor f g) - 1) * h = topC code g (yseg y (v + nVars f) g) * h
    rw [lay.top_tensor f g q v hs]
  cr_comp _ _ _ _ _ _ := rfl
  occ_walk := lay.occ_walk
  occ_block := lay.occ_block

variable {enc : A.Sel → St} {Inv : A.Sel → Prop}

end PassTyped

end SymPlGH.Evaluation.Odd.Record.EvenProg
