module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLifted
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkModel
public import SymPlGH.Evaluation.Summation.FrameFold

/-!
# The definitions of a fold over the postfix tokens of a compressed expression

Lemma 14.36 (the witness of the support is computed in
polynomial time), with the postfix tokens of the compressed expression of Lemma 14.34 (Section 12).

A fold with one block of definitions of a fixed width for every node read at a site (its subterm with the offset of its
word nodes, its right lift and its twist) is computed from the postfix tokens:

* a pass from the last token down (`sitesStep`), with a stack of sites and a skip mark, gives every token the
  right lift and the twist at which the subterm rooted there is read, or nothing at a token inside a leaf, an island
  core or an occurrence read at its output (`tokenSitesOf`, `foldr_sitesStep`);
* every token is then given its block (`tokenBlock`): nothing without a site, at the root of a leaf the leaf block, at a
  composite or a tensor product the block reading the blocks of its arms, the block of a subterm starting after the
  blocks of the tokens with a site before its root (`siteCount`); the blocks of the tokens in their order are the
  definitions of the nodes in postorder (`siteDefs`, `flatMap_tokenBlock`, `siteDefsT_eq`).

The data at the tokens (tags, first tokens, island tests, permutations of the input and output words, the blocks) are
functions of the token, given on the roots of the subterms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)
open SymPlGH.Evaluation.Summation (FramePiece FoldDefs)
open EvenProg (SubAt rootAt tokens_length_comp tokens_length_tensor tokens_length_pos rootAt_comp_g
  rootAt_tensor_g)

/-! ## The number of tokens with a site -/

section Counts

variable {H : Type}

/-- **The number of tokens with a site before the token `j`.** -/
def siteCount (sites : List (Option (H × H))) (j : ℕ) : ℕ := (sites.take j).countP Option.isSome

/-- The site count of zero positions is zero. -/
theorem siteCount_zero (sites : List (Option (H × H))) : siteCount sites 0 = 0 := by
  simp [siteCount]

/-- The site count of `j + 1` positions adds one for a filled site at `j`. -/
theorem siteCount_succ (sites : List (Option (H × H))) (j : ℕ) :
    siteCount sites (j + 1) = siteCount sites j + if (sites.getD j none).isSome then 1 else 0 := by
  unfold siteCount
  rw [List.take_add_one, List.countP_append, List.getD_eq_getElem?_getD]
  cases sites[j]? with
  | none => simp
  | some x => cases x <;> simp

/-- **The count over a stretch of tokens** whose sites are those of a list. -/
theorem siteCount_add (sites l : List (Option (H × H))) (q : ℕ) :
    ∀ i, (∀ k < i, sites.getD (q + k) none = l.getD k none) →
      siteCount sites (q + i) = siteCount sites q + siteCount l i
  | 0, _ => by rw [Nat.add_zero, siteCount_zero, Nat.add_zero]
  | i + 1, h => by
      rw [← Nat.add_assoc, siteCount_succ, siteCount_succ, siteCount_add sites l q i (fun k hk => h k (by omega)),
        h i (by omega), Nat.add_assoc]

end Counts

/-! ## The sites of the tokens -/

section Sites

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (inProgram outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)

/-- **The sites of the tokens of a node** read at a right lift `ρ` and a twist `s`, in the order of its tokens: at the
root of the node the pair `(ρ, s)`; at the tokens of the arms of a composite (off the island cores and the occurrences
read at their outputs) and of a tensor product, the sites at which the evaluator reads the arms; nothing at the other
tokens. -/
def tokenSitesOf : CExpr S → H → H → List (Option (H × H))
  | .comp f g, ρ, s =>
      if (island (.comp f g) || occReadNode carries f g) = true then
        List.replicate (f.tokens.length + g.tokens.length) none ++ [some (ρ, s)]
      else tokenSitesOf f ρ s ++ tokenSitesOf g ρ 1 ++ [some (ρ, s)]
  | .tensor f g, ρ, s =>
      tokenSitesOf f (permLift (outP g) ρ) (permTwist (inProgram g) (outP g) ρ * s) ++ tokenSitesOf g ρ s ++ [some (ρ, s)]
  | c, ρ, s => List.replicate (c.tokens.length - 1) none ++ [some (ρ, s)]

/-- The token sites of a leaf are empty except for the last. -/
theorem tokenSitesOf_of_isLeafC {c : CExpr S} (hc : IsLeafC c) (ρ s : H) :
    tokenSitesOf inProgram outP carries island c ρ s = List.replicate (c.tokens.length - 1) none ++ [some (ρ, s)] := by
  cases c with
  | comp f g => exact hc.elim
  | tensor f g => exact hc.elim
  | _ => rfl

/-- The token sites have one entry per token. -/
theorem length_tokenSitesOf : ∀ (c : CExpr S) (ρ s : H),
    (tokenSitesOf inProgram outP carries island c ρ s).length = c.tokens.length
  | .comp f g, ρ, s => by
      unfold tokenSitesOf
      split_ifs
      · simp [tokens_length_comp]
      · simp only [List.length_append, List.length_singleton, length_tokenSitesOf f, length_tokenSitesOf g,
          tokens_length_comp]
  | .tensor f g, ρ, s => by
      simp only [tokenSitesOf, List.length_append, List.length_singleton, length_tokenSitesOf f,
        length_tokenSitesOf g, tokens_length_tensor]
  | .occ _, ρ, s => by simp [tokenSitesOf, CExpr.tokens]
  | .read _, ρ, s => by simp [tokenSitesOf, CExpr.tokens]
  | .table _ _ _, ρ, s => by simp [tokenSitesOf, CExpr.tokens]
  | .identity _, ρ, s => by simp [tokenSitesOf, CExpr.tokens]
  | .cup _, ρ, s => by simp [tokenSitesOf, CExpr.tokens]
  | .cap _, ρ, s => by simp [tokenSitesOf, CExpr.tokens]
  | .select ls, ρ, s => by simp [tokenSitesOf, CExpr.tokens]

/-- The sites of the tokens of a node end with the site of its root. -/
theorem tokenSitesOf_eq_append (c : CExpr S) (ρ s : H) :
    ∃ l, tokenSitesOf inProgram outP carries island c ρ s = l ++ [some (ρ, s)] := by
  cases c with
  | comp f g =>
      rw [tokenSitesOf.eq_1]
      split_ifs
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  | tensor f g => exact ⟨_, tokenSitesOf.eq_2 _ _ _ _ _ _ _ _⟩
  | _ => exact ⟨_, tokenSitesOf_of_isLeafC inProgram outP carries island (by trivial) ρ s⟩

/-- **The number of visits of the evaluator in a node**: one at a leaf of the evaluator; at a composite (off the island
cores and the occurrences read at their outputs) and at a tensor product, the visits of its arms and one more. -/
def evalVisits : CExpr S → ℕ
  | .comp f g => if (island (.comp f g) || occReadNode carries f g) = true then 1 else evalVisits f + evalVisits g + 1
  | .tensor f g => evalVisits f + evalVisits g + 1
  | _ => 1

/-- Every expression has at least one evaluation visit. -/
theorem one_le_evalVisits (c : CExpr S) : 1 ≤ evalVisits carries island c := by
  cases c with
  | comp f g =>
      rw [evalVisits.eq_1]
      split_ifs <;> omega
  | tensor f g =>
      rw [evalVisits.eq_2]
      omega
  | _ => exact le_refl _

/-- **The tokens with a site in a node are its visits.** -/
theorem countProgram_tokenSitesOf (c : CExpr S) : ∀ (ρ s : H),
    (tokenSitesOf inProgram outP carries island c ρ s).countP Option.isSome = evalVisits carries island c := by
  induction c with
  | comp f g ihf ihg =>
      intro ρ s
      rw [tokenSitesOf.eq_1, evalVisits.eq_1]
      split_ifs
      · simp [List.countP_replicate]
      · rw [List.countP_append, List.countP_append, ihf, ihg]
        simp
  | tensor f g ihf ihg =>
      intro ρ s
      rw [tokenSitesOf.eq_2, evalVisits.eq_2, List.countP_append, List.countP_append, ihf, ihg]
      simp
  | _ =>
      intro ρ s
      rw [tokenSitesOf_of_isLeafC inProgram outP carries island (by trivial)]
      simp [List.countP_replicate]
      rfl

/-- The number of filled token sites is the number of evaluation visits. -/
theorem siteCount_tokenSitesOf (c : CExpr S) (ρ s : H) :
    siteCount (tokenSitesOf inProgram outP carries island c ρ s) c.tokens.length = evalVisits carries island c := by
  unfold siteCount
  rw [← length_tokenSitesOf inProgram outP carries island c ρ s, List.take_length, countProgram_tokenSitesOf]

/-- The tokens with a site in a node before its root: the visits but that of the root. -/
theorem siteCount_tokenSitesOf_pred (c : CExpr S) (ρ s : H) :
    siteCount (tokenSitesOf inProgram outP carries island c ρ s) (c.tokens.length - 1) =
      evalVisits carries island c - 1 := by
  obtain ⟨l, hl⟩ := tokenSitesOf_eq_append inProgram outP carries island c ρ s
  have hlen : l.length = c.tokens.length - 1 := by
    have h := length_tokenSitesOf inProgram outP carries island c ρ s
    rw [hl, List.length_append, List.length_singleton] at h
    omega
  have hc := countProgram_tokenSitesOf inProgram outP carries island c ρ s
  rw [hl, List.countP_append] at hc
  unfold siteCount
  rw [hl, List.take_left' hlen]
  simp only [List.countP_singleton, Option.isSome_some, ite_true] at hc
  omega

variable (tag start : ℕ → ℕ) (isl : ℕ → Bool) (inPt outPt : ℕ → H)

/-- **One step of the pass of the sites**, at the token `p`, from the last token down, on a stack of sites, a
skip mark and the sites given so far. A token at or above the mark lies inside a subterm read as a whole and has no
site. Otherwise the site on top of the stack is that of the subterm rooted at `p`: at a composite read through
its arms the sites of its first and second arms are pushed, at a tensor product those of its left and right arms; at
any other root the mark is set to the first token of its subterm. -/
def sitesStep (p : ℕ) (st : List (H × H) × ℕ × List (Option (H × H))) :
    List (H × H) × ℕ × List (Option (H × H)) :=
  if st.2.1 ≤ p then (st.1, st.2.1, none :: st.2.2)
  else
    match st.1 with
    | (ρ, s) :: K =>
        if tag p = 8 ∧ isl p = false then ((ρ, 1) :: (ρ, s) :: K, st.2.1, some (ρ, s) :: st.2.2)
        else if tag p = 9 then
          ((ρ, s) :: (permLift (outPt (p - 1)) ρ, permTwist (inPt (p - 1)) (outPt (p - 1)) ρ * s) :: K, st.2.1,
            some (ρ, s) :: st.2.2)
        else (K, min (start p) p, some (ρ, s) :: st.2.2)
    | [] => ([], st.2.1, none :: st.2.2)

/-- Tokens at or above the skip mark have no site. -/
theorem foldr_sitesStep_skip : ∀ (q m : ℕ) (K : List (H × H)) (b : ℕ) (out : List (Option (H × H))), b ≤ q →
    (List.range' q m).foldr (sitesStep tag start isl inPt outPt) (K, b, out) = (K, b, List.replicate m none ++ out)
  | _, 0, _, _, _, _ => rfl
  | q, m + 1, K, b, out, hb => by
      rw [List.range'_succ, List.foldr_cons, foldr_sitesStep_skip (q + 1) m K b out (by omega)]
      unfold sitesStep
      rw [ite_eq_left hb]
      simp [List.replicate_succ]

variable (c : CExpr S)
  (htagC : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → tag (rootAt q (.comp f g)) = 8)
  (htagT : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → tag (rootAt q (.tensor f g)) = 9)
  (htagL : ∀ s q v, SubAt c 0 0 s q v → IsLeafC s → tag (rootAt q s) ≠ 8 ∧ tag (rootAt q s) ≠ 9)
  (hisl : ∀ f g q v, SubAt c 0 0 (.comp f g) q v →
    isl (rootAt q (.comp f g)) = (island (.comp f g) || occReadNode carries f g))
  (hstart : ∀ s q v, SubAt c 0 0 s q v → start (rootAt q s) = q)
  (hin : ∀ s q v, SubAt c 0 0 s q v → inPt (rootAt q s) = inProgram s)
  (hout : ∀ s q v, SubAt c 0 0 s q v → outPt (rootAt q s) = outP s)

include htagC htagT htagL hisl hstart hin hout in
/-- **The pass of the sites over the tokens of a subterm** (Lemma 14.34, the frames of the walk): from the site of its
root on top of the stack, and a skip mark above its tokens, it pops that site, gives its tokens their sites and leaves
the mark at or above its first token. -/
theorem foldr_sitesStep : ∀ (s : CExpr S) (q v : ℕ), SubAt c 0 0 s q v → ∀ (ρ σ : H) (K : List (H × H)) (b : ℕ)
    (out : List (Option (H × H))), q + s.tokens.length ≤ b →
    ∃ b', q ≤ b' ∧ (List.range' q s.tokens.length).foldr (sitesStep tag start isl inPt outPt) ((ρ, σ) :: K, b, out) =
      (K, b', tokenSitesOf inProgram outP carries island s ρ σ ++ out) := by
  have leafCase : ∀ (s : CExpr S) (q v : ℕ), SubAt c 0 0 s q v → tag (rootAt q s) ≠ 8 ∨ isl (rootAt q s) ≠ false →
      tag (rootAt q s) ≠ 9 → ∀ (ρ σ : H) (K : List (H × H)) (b : ℕ) (out : List (Option (H × H))),
      q + s.tokens.length ≤ b →
      (List.range' q s.tokens.length).foldr (sitesStep tag start isl inPt outPt) ((ρ, σ) :: K, b, out) =
        (K, q, List.replicate (s.tokens.length - 1) none ++ some (ρ, σ) :: out) := by
    intro s q v hs h8 h9 ρ σ K b out hb
    have hpos := tokens_length_pos s
    obtain ⟨m, hm⟩ : ∃ m, s.tokens.length = m + 1 := ⟨s.tokens.length - 1, by omega⟩
    rw [hm, List.range'_concat, List.foldr_append, List.foldr_cons, List.foldr_nil]
    have hroot : q + 1 * m = rootAt q s := by simp only [rootAt]; omega
    have hst : sitesStep tag start isl inPt outPt (q + 1 * m) ((ρ, σ) :: K, b, out) = (K, q, some (ρ, σ) :: out) := by
      rw [hroot]
      unfold sitesStep
      rw [ite_eq_right (by simp only [rootAt]; omega)]
      dsimp only
      rw [ite_eq_right (by rintro ⟨h8', h8''⟩; rcases h8 with h | h <;> simp_all), ite_eq_right h9,
        hstart s q v hs, Nat.min_eq_left (by simp only [rootAt]; omega)]
    rw [hst, foldr_sitesStep_skip tag start isl inPt outPt q m K q _ le_rfl, Nat.add_sub_cancel]
  have leafCase' : ∀ (s : CExpr S), IsLeafC s → ∀ (q v : ℕ), SubAt c 0 0 s q v → ∀ (ρ σ : H) (K : List (H × H))
      (b : ℕ) (out : List (Option (H × H))), q + s.tokens.length ≤ b →
      ∃ b', q ≤ b' ∧ (List.range' q s.tokens.length).foldr (sitesStep tag start isl inPt outPt)
        ((ρ, σ) :: K, b, out) = (K, b', tokenSitesOf inProgram outP carries island s ρ σ ++ out) := by
    intro s hleaf q v hs ρ σ K b out hb
    refine ⟨q, le_rfl, ?_⟩
    rw [leafCase s q v hs (Or.inl (htagL s q v hs hleaf).1) (htagL s q v hs hleaf).2 ρ σ K b out hb,
      tokenSitesOf_of_isLeafC inProgram outP carries island hleaf]
    simp
  intro s
  induction s with
  | comp f g ihf ihg =>
      intro q v hs ρ σ K b out hb
      by_cases hisl' : (island (.comp f g) || occReadNode carries f g) = true
      · refine ⟨q, le_rfl, ?_⟩
        rw [leafCase _ q v hs (Or.inr (by rw [hisl f g q v hs, hisl']; decide))
          (by rw [htagC f g q v hs]; decide) ρ σ K b out hb]
        rw [tokenSitesOf.eq_1, ite_eq_left hisl', tokens_length_comp, Nat.add_sub_cancel, List.append_assoc,
          List.singleton_append]
      · have hni : (island (.comp f g) || occReadNode carries f g) = false := by simpa using hisl'
        rw [tokens_length_comp] at hb ⊢
        rw [List.range'_concat, List.foldr_append, List.foldr_cons, List.foldr_nil]
        have hroot : q + 1 * (f.tokens.length + g.tokens.length) = rootAt q (.comp f g) := by
          simp only [rootAt, tokens_length_comp]
          omega
        have hst : sitesStep tag start isl inPt outPt (q + 1 * (f.tokens.length + g.tokens.length))
            ((ρ, σ) :: K, b, out) = ((ρ, 1) :: (ρ, σ) :: K, b, some (ρ, σ) :: out) := by
          rw [hroot]
          unfold sitesStep
          rw [ite_eq_right (by simp only [rootAt, tokens_length_comp]; omega)]
          dsimp only
          rw [ite_eq_left ⟨htagC f g q v hs, by rw [hisl f g q v hs, hni]⟩]
        rw [hst, ← List.range'_append_1, List.foldr_append]
        obtain ⟨bg, hbg, hg⟩ := ihg (q + f.tokens.length) (v + nVars f) (SubAt.compR hs) ρ 1 ((ρ, σ) :: K) b
          (some (ρ, σ) :: out) (by omega)
        rw [hg]
        obtain ⟨bf, hbf, hf⟩ := ihf q v (SubAt.compL hs) ρ σ K bg _ hbg
        refine ⟨bf, hbf, ?_⟩
        rw [hf, tokenSitesOf.eq_1, ite_eq_right (by rw [hni]; exact Bool.false_ne_true)]
        simp only [List.append_assoc, List.singleton_append]
  | tensor f g ihf ihg =>
      intro q v hs ρ σ K b out hb
      rw [tokens_length_tensor] at hb ⊢
      rw [List.range'_concat, List.foldr_append, List.foldr_cons, List.foldr_nil]
      have hroot : q + 1 * (f.tokens.length + g.tokens.length) = rootAt q (.tensor f g) := by
        simp only [rootAt, tokens_length_tensor]
        omega
      have hg : rootAt q (.tensor f g) - 1 = rootAt (q + f.tokens.length) g := (rootAt_tensor_g q f g).symm
      have hst : sitesStep tag start isl inPt outPt (q + 1 * (f.tokens.length + g.tokens.length))
          ((ρ, σ) :: K, b, out) = ((ρ, σ) :: (permLift (outP g) ρ, permTwist (inProgram g) (outP g) ρ * σ) :: K, b,
            some (ρ, σ) :: out) := by
        rw [hroot]
        unfold sitesStep
        rw [ite_eq_right (by simp only [rootAt, tokens_length_tensor]; omega)]
        dsimp only
        rw [ite_eq_right (by rintro ⟨h, -⟩; rw [htagT f g q v hs] at h; exact absurd h (by decide)),
          ite_eq_left (htagT f g q v hs), hg, hin g _ _ (SubAt.tens_r hs), hout g _ _ (SubAt.tens_r hs)]
      rw [hst, ← List.range'_append_1, List.foldr_append]
      obtain ⟨bg, hbg, hgf⟩ := ihg (q + f.tokens.length) (v + nVars f) (SubAt.tens_r hs) ρ σ _ b
        (some (ρ, σ) :: out) (by omega)
      rw [hgf]
      obtain ⟨bf, hbf, hff⟩ := ihf q v (SubAt.tens_l hs) _ _ K bg _ hbg
      refine ⟨bf, hbf, ?_⟩
      rw [hff, tokenSitesOf.eq_2]
      simp only [List.append_assoc, List.singleton_append]
  | _ =>
      intro q v hs ρ σ K b out hb
      exact leafCase' _ (by trivial) q v hs ρ σ K b out hb

end Sites

/-! ## The blocks of the tokens -/

section Blocks

variable {H : Type} {r₀ : ℕ} (W base : ℕ) (tag start : ℕ → ℕ) (isl : ℕ → Bool) (offFn : ℕ → ℕ)
  (sites : List (Option (H × H)))
  (blockC blockT : ℕ × ℕ × H × H → ℕ → ℕ → FoldDefs r₀) (blockL : ℕ × ℕ × H × H → FoldDefs r₀)

/-- **The block of the token `p`**, every block of width `W` from the index `base`: nothing at a token without a site;
at a composite read through its arms and at a tensor product the block of its pieces, the blocks of its arms starting
after the blocks of the tokens with a site before their roots (the token before `p`, and the token before the first
token of the subterm rooted there); at any other root the block of its leaf pieces. -/
def tokenBlock (p : ℕ) : FoldDefs r₀ :=
  match sites.getD p none with
  | none => []
  | some (ρ, s) =>
      if tag p = 8 ∧ isl p = false then
        blockC (p, offFn (start p), ρ, s) (base + W * siteCount sites (start (p - 1) - 1))
          (base + W * siteCount sites (p - 1))
      else if tag p = 9 then
        blockT (p, offFn (start p), ρ, s) (base + W * siteCount sites (start (p - 1) - 1))
          (base + W * siteCount sites (p - 1))
      else blockL (p, offFn (start p), ρ, s)

/-- Tokens without a site have no block. -/
theorem flatMap_tokenBlock_none (q m : ℕ) (h : ∀ i < m, sites.getD (q + i) none = none) :
    (List.range' q m).flatMap (tokenBlock W base tag start isl offFn sites blockC blockT blockL) = [] := by
  rw [List.flatMap_eq_nil_iff]
  intro p hp
  rw [List.mem_range'_1] at hp
  unfold tokenBlock
  rw [show p = q + (p - q) by omega, h (p - q) (by omega)]

end Blocks

section Defs

variable {n : ℕ} {S : CouponSignature n} {H : Type} {r₀ : ℕ} (W : ℕ)

/-- **The definitions of a node with two arms** starting at `start`: the definitions of the first arm, then of the
second, then the block of the node, reading the blocks of the arms. -/
def armsDefsG (blk : ℕ → ℕ → FoldDefs r₀) (start : ℕ) (Df : FoldDefs r₀) (Dg : ℕ → FoldDefs r₀) : FoldDefs r₀ :=
  Df ++ Dg (start + Df.length) ++ blk (start + Df.length - W) (start + Df.length + (Dg (start + Df.length)).length - W)

/-- The length of the arm definitions is the sum of the lengths of its parts. -/
theorem length_armsDefsG (blk : ℕ → ℕ → FoldDefs r₀) (hblk : ∀ bf bg, (blk bf bg).length = W) (start : ℕ)
    (Df : FoldDefs r₀) (Dg : ℕ → FoldDefs r₀) :
    (armsDefsG W blk start Df Dg).length = Df.length + (Dg (start + Df.length)).length + W := by
  simp only [armsDefsG, List.length_append, hblk]

variable [Group H] (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)
  (blkC blkT : CExpr S → ℕ → H → H → ℕ → ℕ → FoldDefs r₀) (blkL : CExpr S → ℕ → ℕ → H → H → FoldDefs r₀)

/-- **The definitions of the nodes of a subterm** whose tokens start at `q`, read at a site, starting at the index
`start` (Lemma 14.36): in postorder, the block of every node after the blocks of its arms; a leaf by
its leaf block at its
root token, a composite (off the island cores and the occurrences read at their outputs) and a tensor product by blocks
reading the blocks of their arms. -/
def siteDefs : CExpr S → ℕ → ℕ → H → H → ℕ → FoldDefs r₀
  | .comp f g, q, off, ρ, s, start =>
      if (island (.comp f g) || occReadNode carries f g) = true then blkL (.comp f g) (rootAt q (.comp f g)) off ρ s
      else armsDefsG W (blkC (.comp f g) off ρ s) start (siteDefs f q off ρ s start)
        (siteDefs g (q + f.tokens.length) (off + nWord f) ρ 1)
  | .tensor f g, q, off, ρ, s, start =>
      armsDefsG W (blkT (.tensor f g) off ρ s) start
        (siteDefs f q off (permLift (outP g) ρ) (permTwist (inProgram g) (outP g) ρ * s) start)
        (siteDefs g (q + f.tokens.length) (off + nWord f) ρ s)
  | c, q, off, ρ, s, _ => blkL c (rootAt q c) off ρ s

/-- The site definitions of an island composite are its leaf block. -/
theorem siteDefs_comp_of_island {f g : CExpr S} (hi : (island (.comp f g) || occReadNode carries f g) = true)
    (q off : ℕ) (ρ s : H) (start : ℕ) :
    siteDefs W inProgram outP carries island blkC blkT blkL (.comp f g) q off ρ s start =
      blkL (.comp f g) (rootAt q (.comp f g)) off ρ s := by
  rw [siteDefs, ite_eq_left hi]

/-- The site definitions of a composite are those of its factors. -/
theorem siteDefs_comp {f g : CExpr S} (hni : (island (.comp f g) || occReadNode carries f g) = false)
    (q off : ℕ) (ρ s : H) (start : ℕ) :
    siteDefs W inProgram outP carries island blkC blkT blkL (.comp f g) q off ρ s start =
      armsDefsG W (blkC (.comp f g) off ρ s) start
        (siteDefs W inProgram outP carries island blkC blkT blkL f q off ρ s start)
        (siteDefs W inProgram outP carries island blkC blkT blkL g (q + f.tokens.length) (off + nWord f) ρ 1) := by
  rw [siteDefs, ite_eq_right (by rw [hni]; exact Bool.false_ne_true)]

/-- The site definitions of a tensor product are those of its factors. -/
theorem siteDefs_tensor (f g : CExpr S) (q off : ℕ) (ρ s : H) (start : ℕ) :
    siteDefs W inProgram outP carries island blkC blkT blkL (.tensor f g) q off ρ s start =
      armsDefsG W (blkT (.tensor f g) off ρ s) start
        (siteDefs W inProgram outP carries island blkC blkT blkL f q off (permLift (outP g) ρ)
          (permTwist (inProgram g) (outP g) ρ * s) start)
        (siteDefs W inProgram outP carries island blkC blkT blkL g (q + f.tokens.length) (off + nWord f) ρ s) := by
  rw [siteDefs]

/-- The site definitions of an evaluation leaf are its leaf block. -/
theorem siteDefs_of_isEvalLeaf {c : CExpr S} (hc : IsEvalLeaf carries island c) (q off : ℕ) (ρ s : H)
    (start : ℕ) :
    siteDefs W inProgram outP carries island blkC blkT blkL c q off ρ s start = blkL c (rootAt q c) off ρ s := by
  cases c with
  | comp f g => exact siteDefs_comp_of_island W inProgram outP carries island blkC blkT blkL hc q off ρ s start
  | tensor f g => exact hc.elim
  | _ => rfl

variable (hlenC : ∀ c off ρ s bf bg, (blkC c off ρ s bf bg).length = W)
  (hlenT : ∀ c off ρ s bf bg, (blkT c off ρ s bf bg).length = W)
  (hlenL : ∀ c t off ρ s, (blkL c t off ρ s).length = W)

include hlenC hlenT hlenL in
/-- **The definitions of a subterm have a block per node.** -/
theorem length_siteDefs (c : CExpr S) : ∀ (q off : ℕ) (ρ s : H) (start : ℕ),
    (siteDefs W inProgram outP carries island blkC blkT blkL c q off ρ s start).length = W * evalVisits carries island c := by
  induction c with
  | comp f g ihf ihg =>
      intro q off ρ s start
      by_cases hi : (island (.comp f g) || occReadNode carries f g) = true
      · rw [siteDefs_comp_of_island W inProgram outP carries island blkC blkT blkL hi, hlenL, evalVisits.eq_1,
          ite_eq_left hi, Nat.mul_one]
      · have hni : (island (.comp f g) || occReadNode carries f g) = false := by simpa using hi
        rw [siteDefs_comp W inProgram outP carries island blkC blkT blkL hni, length_armsDefsG W _ (hlenC _ _ _ _), ihf,
          ihg, evalVisits.eq_1, ite_eq_right (by rw [hni]; exact Bool.false_ne_true)]
        ring
  | tensor f g ihf ihg =>
      intro q off ρ s start
      rw [siteDefs_tensor, length_armsDefsG W _ (hlenT _ _ _ _), ihf, ihg, evalVisits.eq_2]
      ring
  | _ =>
      intro q off ρ s start
      rw [siteDefs_of_isEvalLeaf W inProgram outP carries island blkC blkT blkL (by trivial), hlenL]
      exact (Nat.mul_one _).symm

variable (base : ℕ) (tag start : ℕ → ℕ) (isl : ℕ → Bool) (offFn : ℕ → ℕ) (sites : List (Option (H × H)))
  (blockC blockT : ℕ × ℕ × H × H → ℕ → ℕ → FoldDefs r₀) (blockL : ℕ × ℕ × H × H → FoldDefs r₀)

omit [Group H] in
/-- The starts of the blocks of the arms of a node, from the counts of their nodes. -/
theorem armStarts_eq (base W sc ef eg : ℕ) (hf : 1 ≤ ef) (hg : 1 ≤ eg) :
    base + W * (sc + (ef - 1)) = base + W * sc + W * ef - W ∧
      base + W * (sc + ef + (eg - 1)) = base + W * sc + W * ef + W * eg - W := by
  obtain ⟨e, rfl⟩ : ∃ e, ef = e + 1 := ⟨ef - 1, by omega⟩
  obtain ⟨e', rfl⟩ : ∃ e', eg = e' + 1 := ⟨eg - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]
  omega

variable (c : CExpr S)
  (htagC : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → tag (rootAt q (.comp f g)) = 8)
  (htagT : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → tag (rootAt q (.tensor f g)) = 9)
  (htagL : ∀ s q v, SubAt c 0 0 s q v → IsLeafC s → tag (rootAt q s) ≠ 8 ∧ tag (rootAt q s) ≠ 9)
  (hisl : ∀ f g q v, SubAt c 0 0 (.comp f g) q v →
    isl (rootAt q (.comp f g)) = (island (.comp f g) || occReadNode carries f g))
  (hstart : ∀ s q v, SubAt c 0 0 s q v → start (rootAt q s) = q)
  (hoffC : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → offFn (q + f.tokens.length) = offFn q + nWord f)
  (hoffT : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → offFn (q + f.tokens.length) = offFn q + nWord f)
  (hblockC : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → ∀ (ρ σ : H) (bf bg : ℕ),
    blockC (rootAt q (.comp f g), offFn q, ρ, σ) bf bg =
      blkC (.comp f g) (offFn q) ρ σ bf bg)
  (hblockT : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → ∀ (ρ σ : H) (bf bg : ℕ),
    blockT (rootAt q (.tensor f g), offFn q, ρ, σ) bf bg =
      blkT (.tensor f g) (offFn q) ρ σ bf bg)
  (hblockL : ∀ s q v, SubAt c 0 0 s q v → IsEvalLeaf carries island s → ∀ (ρ σ : H),
    blockL (rootAt q s, offFn q, ρ, σ) = blkL s (rootAt q s) (offFn q) ρ σ)

include hlenC hlenT hlenL htagC htagT htagL hisl hstart hoffC hoffT hblockC hblockT hblockL in
/-- **The blocks of the tokens of a subterm** (Lemma 14.36): with the sites of its tokens those of the subterm
at its site, they are the definitions of the nodes of the subterm, starting after the blocks of the tokens with a
site before its first token. -/
theorem flatMap_tokenBlock : ∀ (s : CExpr S) (q v : ℕ), SubAt c 0 0 s q v → ∀ (ρ σ : H),
    (∀ i < s.tokens.length, sites.getD (q + i) none =
      (tokenSitesOf inProgram outP carries island s ρ σ).getD i none) →
    (List.range' q s.tokens.length).flatMap
        (tokenBlock W base tag start isl offFn sites blockC blockT blockL) =
      siteDefs W inProgram outP carries island blkC blkT blkL s q (offFn q) ρ σ
        (base + W * siteCount sites q) := by
  have leafCase : ∀ (s : CExpr S) (q v : ℕ), SubAt c 0 0 s q v → IsEvalLeaf carries island s →
      (tag (rootAt q s) ≠ 8 ∨ isl (rootAt q s) ≠ false) → tag (rootAt q s) ≠ 9 → ∀ (ρ σ : H),
      (∀ i < s.tokens.length, sites.getD (q + i) none =
        (List.replicate (s.tokens.length - 1) none ++ [some (ρ, σ)]).getD i none) →
      (List.range' q s.tokens.length).flatMap
          (tokenBlock W base tag start isl offFn sites blockC blockT blockL) =
        siteDefs W inProgram outP carries island blkC blkT blkL s q (offFn q) ρ σ
          (base + W * siteCount sites q) := by
    intro s q v hs hleaf h8 h9 ρ σ hsl
    have hpos := tokens_length_pos s
    obtain ⟨m, hm⟩ : ∃ m, s.tokens.length = m + 1 := ⟨s.tokens.length - 1, by omega⟩
    rw [siteDefs_of_isEvalLeaf W inProgram outP carries island blkC blkT blkL hleaf]
    have hnone : ∀ i < m, sites.getD (q + i) none = none := by
      intro i hi
      rw [hsl i (by omega), hm, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [List.length_replicate]; exact hi), List.getElem?_replicate]
      simp [hi]
    rw [hm, List.range'_concat, List.flatMap_append, flatMap_tokenBlock_none _ _ _ _ _ _ _ _ _ _ q m hnone,
      List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hroot : q + 1 * m = rootAt q s := by simp only [rootAt]; omega
    have hsite : sites.getD (q + 1 * m) none = some (ρ, σ) := by
      rw [show q + 1 * m = q + m by omega, hsl m (by omega), hm]
      simp [List.getD_eq_getElem?_getD]
    unfold tokenBlock
    rw [hsite]
    dsimp only
    rw [hroot, ite_eq_right (by rintro ⟨h8', h8''⟩; rcases h8 with h | h <;> simp_all), ite_eq_right h9,
      hstart s q v hs, hblockL s q v hs hleaf ρ σ]
  intro s
  induction s with
  | comp f g ihf ihg =>
      intro q v hs ρ σ hsl
      by_cases hisl' : (island (.comp f g) || occReadNode carries f g) = true
      · refine leafCase _ q v hs hisl' (Or.inr (by rw [hisl f g q v hs, hisl']; decide))
          (by rw [htagC f g q v hs]; decide) ρ σ (fun i hi => ?_)
        rw [hsl i hi, tokenSitesOf.eq_1, ite_eq_left hisl', tokens_length_comp, Nat.add_sub_cancel]
      · have hni : (island (.comp f g) || occReadNode carries f g) = false := by simpa using hisl'
        have hsites : tokenSitesOf inProgram outP carries island (.comp f g) ρ σ =
            tokenSitesOf inProgram outP carries island f ρ σ ++ tokenSitesOf inProgram outP carries island g ρ 1 ++
              [some (ρ, σ)] := by
          rw [tokenSitesOf.eq_1, ite_eq_right (by rw [hni]; exact Bool.false_ne_true)]
        have hlf := length_tokenSitesOf inProgram outP carries island f ρ σ
        have hlg := length_tokenSitesOf inProgram outP carries island g ρ 1
        have hslf : ∀ i < f.tokens.length, sites.getD (q + i) none =
            (tokenSitesOf inProgram outP carries island f ρ σ).getD i none := fun i hi => by
          rw [hsl i (by rw [tokens_length_comp]; omega), hsites, List.append_assoc,
            List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
        have hslg : ∀ i < g.tokens.length, sites.getD (q + f.tokens.length + i) none =
            (tokenSitesOf inProgram outP carries island g ρ 1).getD i none := fun i hi => by
          rw [Nat.add_assoc, hsl (f.tokens.length + i) (by rw [tokens_length_comp]; omega), hsites,
            List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by
              rw [List.length_append]; omega), List.getElem?_append_right (by omega), hlf, Nat.add_sub_cancel_left]
        have hcf : siteCount sites (q + f.tokens.length) = siteCount sites q + evalVisits carries island f := by
          rw [siteCount_add sites _ q _ hslf, siteCount_tokenSitesOf]
        have hcf' : siteCount sites (q + (f.tokens.length - 1)) =
            siteCount sites q + (evalVisits carries island f - 1) := by
          rw [siteCount_add sites _ q (f.tokens.length - 1) (fun k hk => hslf k (by omega)),
            siteCount_tokenSitesOf_pred]
        have hcg' : siteCount sites (q + f.tokens.length + (g.tokens.length - 1)) =
            siteCount sites q + evalVisits carries island f + (evalVisits carries island g - 1) := by
          rw [siteCount_add sites _ (q + f.tokens.length) (g.tokens.length - 1) (fun k hk => hslg k (by omega)),
            siteCount_tokenSitesOf_pred, hcf]
        have hB : base + W * siteCount sites (q + f.tokens.length) =
            base + W * siteCount sites q +
              (siteDefs W inProgram outP carries island blkC blkT blkL f q (offFn q) ρ σ
                (base + W * siteCount sites q) : FoldDefs r₀).length := by
          rw [hcf, length_siteDefs W inProgram outP carries island blkC blkT blkL hlenC hlenT hlenL]
          ring
        rw [siteDefs_comp W inProgram outP carries island blkC blkT blkL hni, armsDefsG]
        rw [tokens_length_comp, List.range'_concat, ← List.range'_append_1, List.flatMap_append, List.flatMap_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [ihf q v (SubAt.compL hs) ρ σ hslf, ihg (q + f.tokens.length) (v + nVars f) (SubAt.compR hs) ρ 1 hslg,
          hoffC f g q v hs, hB]
        have hsite : sites.getD (q + 1 * (f.tokens.length + g.tokens.length)) none = some (ρ, σ) := by
          rw [show q + 1 * (f.tokens.length + g.tokens.length) = q + (f.tokens.length + g.tokens.length) by omega,
            hsl _ (by rw [tokens_length_comp]; omega), hsites, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by rw [List.length_append]; omega)]
          simp [hlf, hlg]
        have hroot : q + 1 * (f.tokens.length + g.tokens.length) = rootAt q (.comp f g) := by
          simp only [rootAt, tokens_length_comp]
          omega
        have hgr : rootAt q (.comp f g) - 1 = q + f.tokens.length + (g.tokens.length - 1) := by
          have := tokens_length_pos g
          simp only [rootAt, tokens_length_comp]
          omega
        have hfr : start (rootAt q (.comp f g) - 1) - 1 = q + (f.tokens.length - 1) := by
          have := tokens_length_pos f
          rw [← rootAt_comp_g, hstart g _ _ (SubAt.compR hs)]
          omega
        unfold tokenBlock
        rw [hsite]
        dsimp only
        rw [hroot, ite_eq_left ⟨htagC f g q v hs, by rw [hisl f g q v hs, hni]⟩, hstart _ q v hs, hfr, hgr, hcf',
          hcg', hblockC f g q v hs ρ σ, length_siteDefs W inProgram outP carries island blkC blkT blkL hlenC hlenT hlenL,
          length_siteDefs W inProgram outP carries island blkC blkT blkL hlenC hlenT hlenL]
        obtain ⟨e1, e2⟩ := armStarts_eq base W (siteCount sites q) _ _
          (one_le_evalVisits carries island f) (one_le_evalVisits carries island g)
        rw [e1, e2]
  | tensor f g ihf ihg =>
      intro q v hs ρ σ hsl
      have hsites : tokenSitesOf inProgram outP carries island (.tensor f g) ρ σ =
          tokenSitesOf inProgram outP carries island f (permLift (outP g) ρ) (permTwist (inProgram g) (outP g) ρ * σ) ++
            tokenSitesOf inProgram outP carries island g ρ σ ++ [some (ρ, σ)] := by
        rw [tokenSitesOf.eq_2]
      have hlf := length_tokenSitesOf inProgram outP carries island f (permLift (outP g) ρ)
        (permTwist (inProgram g) (outP g) ρ * σ)
      have hlg := length_tokenSitesOf inProgram outP carries island g ρ σ
      have hslf : ∀ i < f.tokens.length, sites.getD (q + i) none = (tokenSitesOf inProgram outP carries island f
          (permLift (outP g) ρ) (permTwist (inProgram g) (outP g) ρ * σ)).getD i none := fun i hi => by
        rw [hsl i (by rw [tokens_length_tensor]; omega), hsites, List.append_assoc,
          List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      have hslg : ∀ i < g.tokens.length, sites.getD (q + f.tokens.length + i) none =
          (tokenSitesOf inProgram outP carries island g ρ σ).getD i none := fun i hi => by
        rw [Nat.add_assoc, hsl (f.tokens.length + i) (by rw [tokens_length_tensor]; omega), hsites,
          List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by
            rw [List.length_append]; omega), List.getElem?_append_right (by omega), hlf, Nat.add_sub_cancel_left]
      have hcf : siteCount sites (q + f.tokens.length) = siteCount sites q + evalVisits carries island f := by
        rw [siteCount_add sites _ q _ hslf, siteCount_tokenSitesOf]
      have hcf' : siteCount sites (q + (f.tokens.length - 1)) =
          siteCount sites q + (evalVisits carries island f - 1) := by
        rw [siteCount_add sites _ q (f.tokens.length - 1) (fun k hk => hslf k (by omega)),
          siteCount_tokenSitesOf_pred]
      have hcg' : siteCount sites (q + f.tokens.length + (g.tokens.length - 1)) =
          siteCount sites q + evalVisits carries island f + (evalVisits carries island g - 1) := by
        rw [siteCount_add sites _ (q + f.tokens.length) (g.tokens.length - 1) (fun k hk => hslg k (by omega)),
          siteCount_tokenSitesOf_pred, hcf]
      have hB : base + W * siteCount sites (q + f.tokens.length) =
          base + W * siteCount sites q +
            (siteDefs W inProgram outP carries island blkC blkT blkL f q (offFn q) (permLift (outP g) ρ)
              (permTwist (inProgram g) (outP g) ρ * σ) (base + W * siteCount sites q) :
                FoldDefs r₀).length := by
        rw [hcf, length_siteDefs W inProgram outP carries island blkC blkT blkL hlenC hlenT hlenL]
        ring
      rw [siteDefs_tensor, armsDefsG]
      rw [tokens_length_tensor, List.range'_concat, ← List.range'_append_1, List.flatMap_append, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [ihf q v (SubAt.tens_l hs) _ _ hslf, ihg (q + f.tokens.length) (v + nVars f) (SubAt.tens_r hs) ρ σ hslg,
        hoffT f g q v hs, hB]
      have hsite : sites.getD (q + 1 * (f.tokens.length + g.tokens.length)) none = some (ρ, σ) := by
        rw [show q + 1 * (f.tokens.length + g.tokens.length) = q + (f.tokens.length + g.tokens.length) by omega,
          hsl _ (by rw [tokens_length_tensor]; omega), hsites, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [List.length_append]; omega)]
        simp [hlf, hlg]
      have hroot : q + 1 * (f.tokens.length + g.tokens.length) = rootAt q (.tensor f g) := by
        simp only [rootAt, tokens_length_tensor]
        omega
      have hgr : rootAt q (.tensor f g) - 1 = q + f.tokens.length + (g.tokens.length - 1) := by
        have := tokens_length_pos g
        simp only [rootAt, tokens_length_tensor]
        omega
      have hfr : start (rootAt q (.tensor f g) - 1) - 1 = q + (f.tokens.length - 1) := by
        have := tokens_length_pos f
        rw [← rootAt_tensor_g, hstart g _ _ (SubAt.tens_r hs)]
        omega
      unfold tokenBlock
      rw [hsite]
      dsimp only
      rw [hroot, ite_eq_right (by rintro ⟨h, -⟩; rw [htagT f g q v hs] at h; exact absurd h (by decide)),
        ite_eq_left (htagT f g q v hs), hstart _ q v hs, hfr, hgr, hcf', hcg', hblockT f g q v hs ρ σ,
        length_siteDefs W inProgram outP carries island blkC blkT blkL hlenC hlenT hlenL,
        length_siteDefs W inProgram outP carries island blkC blkT blkL hlenC hlenT hlenL]
      obtain ⟨e1, e2⟩ := armStarts_eq base W (siteCount sites q) _ _
        (one_le_evalVisits carries island f) (one_le_evalVisits carries island g)
      rw [e1, e2]
  | _ =>
      intro q v hs ρ σ hsl
      refine leafCase _ q v hs (by trivial) (Or.inl (htagL _ q v hs (by trivial)).1) (htagL _ q v hs (by trivial)).2
        ρ σ (fun i hi => ?_)
      rw [hsl i hi, tokenSitesOf_of_isLeafC inProgram outP carries island (by trivial)]

end Defs

/-! ## The two passes over the tokens of an expression -/

section Passes

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {r₀ : ℕ} (W : ℕ) (inProgram outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)
  (blkC blkT : CExpr S → ℕ → H → H → ℕ → ℕ → FoldDefs r₀) (blkL : CExpr S → ℕ → ℕ → H → H → FoldDefs r₀)
  (tag start : ℕ → ℕ) (isl : ℕ → Bool) (inPt outPt : ℕ → H) (offFn : ℕ → ℕ)
  (blockC blockT : ℕ × ℕ × H × H → ℕ → ℕ → FoldDefs r₀) (blockL : ℕ × ℕ × H × H → FoldDefs r₀)

/-- **The sites of the tokens**: the pass from the last of `N` tokens down, the stack holding the site `(ρ₀, σ₀)` of
the root, the skip mark above the tokens. -/
def tokenSites (N : ℕ) (ρ₀ σ₀ : H) : List (Option (H × H)) :=
  ((List.range' 0 N).foldr (sitesStep tag start isl inPt outPt) ([(ρ₀, σ₀)], N, [])).2.2

/-- **The definitions over the tokens**: the blocks of the `N` tokens at the sites `sites`, every block of width `W`,
the definitions starting at the index `base`. -/
def siteDefsT (base N : ℕ) (sites : List (Option (H × H))) : FoldDefs r₀ :=
  (List.range' 0 N).flatMap (tokenBlock W base tag start isl offFn sites blockC blockT blockL)

variable (c : CExpr S)
  (htagC : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → tag (rootAt q (.comp f g)) = 8)
  (htagT : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → tag (rootAt q (.tensor f g)) = 9)
  (htagL : ∀ s q v, SubAt c 0 0 s q v → IsLeafC s → tag (rootAt q s) ≠ 8 ∧ tag (rootAt q s) ≠ 9)
  (hisl : ∀ f g q v, SubAt c 0 0 (.comp f g) q v →
    isl (rootAt q (.comp f g)) = (island (.comp f g) || occReadNode carries f g))
  (hstart : ∀ s q v, SubAt c 0 0 s q v → start (rootAt q s) = q)
  (hin : ∀ s q v, SubAt c 0 0 s q v → inPt (rootAt q s) = inProgram s)
  (hout : ∀ s q v, SubAt c 0 0 s q v → outPt (rootAt q s) = outP s)

include htagC htagT htagL hisl hstart hin hout in
/-- **The pass of the sites gives every token the site of the expression read at `(ρ₀, σ₀)`.** -/
theorem tokenSites_eq (ρ₀ σ₀ : H) :
    tokenSites tag start isl inPt outPt c.tokens.length ρ₀ σ₀ =
      tokenSitesOf inProgram outP carries island c ρ₀ σ₀ := by
  unfold tokenSites
  obtain ⟨b', -, h⟩ := foldr_sitesStep inProgram outP carries island tag start isl inPt outPt c htagC htagT htagL hisl
    hstart hin hout c 0 0 SubAt.refl ρ₀ σ₀ [] c.tokens.length [] (by omega)
  rw [h, List.append_nil]

variable (hoffC : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → offFn (q + f.tokens.length) = offFn q + nWord f)
  (hoffT : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → offFn (q + f.tokens.length) = offFn q + nWord f)
  (hblockC : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → ∀ (ρ σ : H) (bf bg : ℕ),
    blockC (rootAt q (.comp f g), offFn q, ρ, σ) bf bg =
      blkC (.comp f g) (offFn q) ρ σ bf bg)
  (hblockT : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → ∀ (ρ σ : H) (bf bg : ℕ),
    blockT (rootAt q (.tensor f g), offFn q, ρ, σ) bf bg =
      blkT (.tensor f g) (offFn q) ρ σ bf bg)
  (hblockL : ∀ s q v, SubAt c 0 0 s q v → IsEvalLeaf carries island s → ∀ (ρ σ : H),
    blockL (rootAt q s, offFn q, ρ, σ) = blkL s (rootAt q s) (offFn q) ρ σ)

variable (hlenC : ∀ c off ρ s bf bg, (blkC c off ρ s bf bg).length = W)
  (hlenT : ∀ c off ρ s bf bg, (blkT c off ρ s bf bg).length = W)
  (hlenL : ∀ c t off ρ s, (blkL c t off ρ s).length = W)

include hlenC hlenT hlenL htagC htagT htagL hisl hstart hin hout hoffC hoffT hblockC hblockT hblockL in
/-- **The definitions over the tokens are the definitions of the nodes of the expression** (Lemma 14.36):
the two passes at the site `(ρ₀, σ₀)`, from the index `base`. -/
theorem siteDefsT_eq (base : ℕ) (ρ₀ σ₀ : H) :
    siteDefsT W tag start isl offFn blockC blockT blockL base c.tokens.length
        (tokenSites tag start isl inPt outPt c.tokens.length ρ₀ σ₀) =
      siteDefs W inProgram outP carries island blkC blkT blkL c 0 (offFn 0) ρ₀ σ₀ base := by
  rw [tokenSites_eq inProgram outP carries island tag start isl inPt outPt c htagC htagT htagL hisl hstart hin hout]
  unfold siteDefsT
  rw [flatMap_tokenBlock W inProgram outP carries island blkC blkT blkL hlenC hlenT hlenL base tag start isl offFn
    (tokenSitesOf inProgram outP carries island c ρ₀ σ₀) blockC blockT blockL c htagC htagT htagL hisl hstart hoffC hoffT
    hblockC hblockT hblockL c 0 0 SubAt.refl ρ₀ σ₀ (fun i _ => by rw [Nat.zero_add]), siteCount_zero, Nat.mul_zero,
    Nat.add_zero]

end Passes

end SymPlGH.Evaluation.Odd.Record
