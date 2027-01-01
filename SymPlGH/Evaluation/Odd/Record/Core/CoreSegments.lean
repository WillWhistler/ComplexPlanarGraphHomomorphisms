module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegProgram

/-!
# The segments of the island cores

Lemma 14.36 (the support of the enlarged root row `u_c` of Lemma 14.37; the supports from the
leaves to the root, with polynomially many stored
witnesses), over the postfix tokens of Section 14.

The walk of the fold of the supports reads every island core as a leaf; the nested fold of a core has one segment of
definitions, and the segments of all the cores visited by the walk lie one after the other, in the order of the root
tokens of the cores:

* `nodesAt`: the subterms of an expression with their first tokens, one per token in the order of the root tokens
  (`nodesAt_split`, `getElem?_nodesAt`, `nodesAt_entry`);
* `visitedCores`: the island cores visited by the walk, at their root tokens, with their enlarged roots, the first
  tokens of these and the right lifts of their sites (`mem_visitedCores`, `pairwise_visitedCores`);
* `placeAll`: blocks placed one after the other (`length_placeAll`, `placeAll_eq_flatMap`, `placeAll_drop_take`);
* `coreSegs`: the segments of the cores placed one after the other from an index (`length_coreSegs`,
  `coreSegs_drop_take`: the segment of the core `i` at the index after the earlier ones, `placeBase`);
* `coreDataProgram`, `coreDataProgram_run`: **the visited cores as a program**, read off the pass of the sites and the data at the
  tokens; `coreSegsP`, `coreSegsP_run`: **the segments of the cores as a program**, every core by the program of its
  segment (`coreSegP`) from the index after the earlier ones; `coreSegsLenP`, `coreLensProgram`: their lengths;
  `coreBaseProgram`, `coreBaseP_run`: the index of the segment of the core rooted at a token.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr liftBits liftPairBits)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Summation (FoldDefs foldDefsBits)
open EvenProg (SubAt rootAt tokens_length_pos tokens_length_comp tokens_length_tensor)

/-! ## The subterms at the tokens -/

section Nodes

variable {n : ℕ} {S : CouponSignature n}

/-- **The subterms of an expression with their first tokens, at their root tokens**: one entry per token, those of the
arms of a composite or a tensor product, then the node; at the tokens of a leaf before its root nothing. -/
def nodesAt : CExpr S → ℕ → List (Option (CExpr S × ℕ))
  | .comp f g, q => nodesAt f q ++ nodesAt g (q + f.tokens.length) ++ [some (.comp f g, q)]
  | .tensor f g, q => nodesAt f q ++ nodesAt g (q + f.tokens.length) ++ [some (.tensor f g, q)]
  | c, q => List.replicate (c.tokens.length - 1) none ++ [some (c, q)]

/-- The nodes of a leaf are `none` at all of its tokens but the last, and the leaf itself at the
    last. -/
theorem nodesAt_leaf {c : CExpr S} (hc : IsLeafC c) (q : ℕ) :
    nodesAt c q = List.replicate (c.tokens.length - 1) none ++ [some (c, q)] := by
  cases c with
  | comp f g => exact hc.elim
  | tensor f g => exact hc.elim
  | _ => rfl

/-- **One entry per token.** -/
theorem length_nodesAt (c : CExpr S) : ∀ q : ℕ, (nodesAt c q).length = c.tokens.length := by
  induction c with
  | comp f g ihf ihg =>
      intro q
      rw [nodesAt, List.length_append, List.length_append, ihf, ihg, List.length_singleton, tokens_length_comp]
  | tensor f g ihf ihg =>
      intro q
      rw [nodesAt, List.length_append, List.length_append, ihf, ihg, List.length_singleton, tokens_length_tensor]
  | _ =>
      intro q
      rw [nodesAt_leaf (by trivial), List.length_append, List.length_replicate, List.length_singleton]
      exact Nat.sub_add_cancel (tokens_length_pos _)

/-- The entries of an expression end with the expression at its first token. -/
theorem nodesAt_eq_append (c : CExpr S) (q : ℕ) :
    ∃ X : List (Option (CExpr S × ℕ)), nodesAt c q = X ++ [some (c, q)] ∧ X.length + 1 = c.tokens.length := by
  have hl := length_nodesAt c q
  cases c with
  | comp f g => exact ⟨_, rfl, by rw [nodesAt, List.length_append, List.length_singleton] at hl; exact hl⟩
  | tensor f g => exact ⟨_, rfl, by rw [nodesAt, List.length_append, List.length_singleton] at hl; exact hl⟩
  | _ =>
      refine ⟨_, nodesAt_leaf (by trivial) q, ?_⟩
      rw [nodesAt_leaf (by trivial), List.length_append, List.length_singleton] at hl
      exact hl

/-- **The entries of a subterm lie among those of the term**, from its first token on. -/
theorem nodesAt_split {c s : CExpr S} {q₀ v₀ q v : ℕ} (h : SubAt c q₀ v₀ s q v) :
    q₀ ≤ q ∧ ∃ L₁ L₂ : List (Option (CExpr S × ℕ)), nodesAt c q₀ = L₁ ++ nodesAt s q ++ L₂ ∧ L₁.length = q - q₀ := by
  induction h with
  | refl => exact ⟨le_rfl, [], [], by simp, by simp⟩
  | @compL f g q' v' _ ih =>
      obtain ⟨hq, L₁, L₂, e, hl⟩ := ih
      refine ⟨hq, L₁, nodesAt g (q' + f.tokens.length) ++ [some (.comp f g, q')] ++ L₂, ?_, hl⟩
      rw [e, nodesAt]
      simp only [List.append_assoc]
  | @compR f g q' v' _ ih =>
      obtain ⟨hq, L₁, L₂, e, hl⟩ := ih
      refine ⟨by omega, L₁ ++ nodesAt f q', [some (.comp f g, q')] ++ L₂, ?_, ?_⟩
      · rw [e, nodesAt]
        simp only [List.append_assoc]
      · rw [List.length_append, hl, length_nodesAt]
        omega
  | @tens_l f g q' v' _ ih =>
      obtain ⟨hq, L₁, L₂, e, hl⟩ := ih
      refine ⟨hq, L₁, nodesAt g (q' + f.tokens.length) ++ [some (.tensor f g, q')] ++ L₂, ?_, hl⟩
      rw [e, nodesAt]
      simp only [List.append_assoc]
  | @tens_r f g q' v' _ ih =>
      obtain ⟨hq, L₁, L₂, e, hl⟩ := ih
      refine ⟨by omega, L₁ ++ nodesAt f q', [some (.tensor f g, q')] ++ L₂, ?_, ?_⟩
      · rw [e, nodesAt]
        simp only [List.append_assoc]
      · rw [List.length_append, hl, length_nodesAt]
        omega

/-- **The entry at the root token of a subterm** is the subterm at its first token. -/
theorem nodesAt_entry {c s : CExpr S} {q v : ℕ} (h : SubAt c 0 0 s q v) :
    (nodesAt c 0)[rootAt q s]? = some (some (s, q)) := by
  obtain ⟨-, L₁, L₂, e, hl⟩ := nodesAt_split h
  obtain ⟨X, eX, hX⟩ := nodesAt_eq_append s q
  have hr : rootAt q s = L₁.length + X.length := by
    simp only [rootAt]
    omega
  rw [e, eX, hr, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

/-- The entries of a leaf: nothing before its root token, the leaf at its first token at its root token. -/
theorem getElem?_nodesAt_leaf {c : CExpr S} (hc : IsLeafC c) (q₀ v₀ p : ℕ) (s : CExpr S) (q : ℕ)
    (h : (nodesAt c q₀)[p]? = some (some (s, q))) : (∃ v, SubAt c q₀ v₀ s q v) ∧ q₀ + p = rootAt q s := by
  rw [nodesAt_leaf hc] at h
  by_cases h₁ : p < c.tokens.length - 1
  · rw [List.getElem?_append_left (by rw [List.length_replicate]; exact h₁), List.getElem?_replicate] at h
    simp [h₁] at h
  · rw [List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate] at h
    by_cases h₂ : p - (c.tokens.length - 1) = 0
    · rw [h₂] at h
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨⟨v₀, .refl⟩, ?_⟩
      have := tokens_length_pos c
      simp only [rootAt]
      omega
    · rw [List.getElem?_eq_none (by simp; omega)] at h
      exact absurd h (by simp)

/-- **Every entry is a subterm at its place, at the token of its root.** -/
theorem getElem?_nodesAt (c : CExpr S) : ∀ (q₀ v₀ p : ℕ) (s : CExpr S) (q : ℕ),
    (nodesAt c q₀)[p]? = some (some (s, q)) → (∃ v, SubAt c q₀ v₀ s q v) ∧ q₀ + p = rootAt q s := by
  induction c with
  | comp f g ihf ihg =>
      intro q₀ v₀ p s q h
      have hf := length_nodesAt f q₀
      have hg := length_nodesAt g (q₀ + f.tokens.length)
      simp only [nodesAt] at h
      by_cases h₁ : p < f.tokens.length
      · rw [List.getElem?_append_left (by rw [List.length_append]; omega),
          List.getElem?_append_left (by omega)] at h
        obtain ⟨⟨v, hv⟩, hr⟩ := ihf q₀ v₀ p s q h
        exact ⟨⟨v, subAt_trans (SubAt.compL .refl) hv⟩, hr⟩
      · by_cases h₂ : p < f.tokens.length + g.tokens.length
        · rw [List.getElem?_append_left (by rw [List.length_append]; omega),
            List.getElem?_append_right (by omega), hf] at h
          obtain ⟨⟨v, hv⟩, hr⟩ := ihg (q₀ + f.tokens.length) (v₀ + nVars f) _ s q h
          refine ⟨⟨v, subAt_trans (SubAt.compR .refl) hv⟩, ?_⟩
          rw [← hr]
          omega
        · rw [List.getElem?_append_right (by rw [List.length_append]; omega), List.length_append, hf, hg] at h
          by_cases h₃ : p - (f.tokens.length + g.tokens.length) = 0
          · rw [h₃] at h
            simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨⟨v₀, .refl⟩, ?_⟩
            simp only [rootAt, tokens_length_comp]
            omega
          · rw [List.getElem?_eq_none (by simp; omega)] at h
            exact absurd h (by simp)
  | tensor f g ihf ihg =>
      intro q₀ v₀ p s q h
      have hf := length_nodesAt f q₀
      have hg := length_nodesAt g (q₀ + f.tokens.length)
      simp only [nodesAt] at h
      by_cases h₁ : p < f.tokens.length
      · rw [List.getElem?_append_left (by rw [List.length_append]; omega),
          List.getElem?_append_left (by omega)] at h
        obtain ⟨⟨v, hv⟩, hr⟩ := ihf q₀ v₀ p s q h
        exact ⟨⟨v, subAt_trans (SubAt.tens_l .refl) hv⟩, hr⟩
      · by_cases h₂ : p < f.tokens.length + g.tokens.length
        · rw [List.getElem?_append_left (by rw [List.length_append]; omega),
            List.getElem?_append_right (by omega), hf] at h
          obtain ⟨⟨v, hv⟩, hr⟩ := ihg (q₀ + f.tokens.length) (v₀ + nVars f) _ s q h
          refine ⟨⟨v, subAt_trans (SubAt.tens_r .refl) hv⟩, ?_⟩
          rw [← hr]
          omega
        · rw [List.getElem?_append_right (by rw [List.length_append]; omega), List.length_append, hf, hg] at h
          by_cases h₃ : p - (f.tokens.length + g.tokens.length) = 0
          · rw [h₃] at h
            simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨⟨v₀, .refl⟩, ?_⟩
            simp only [rootAt, tokens_length_tensor]
            omega
          · rw [List.getElem?_eq_none (by simp; omega)] at h
            exact absurd h (by simp)
  | _ =>
      intro q₀ v₀ p s q h
      exact getElem?_nodesAt_leaf (by trivial) q₀ v₀ p s q h

end Nodes

/-! ## The island cores visited by the walk -/

section Cores

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (inProgram outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)

/-- A token of a leaf with a site is its root token. -/
theorem nodesAt_some_of_site_leaf {c : CExpr S} (hc : IsLeafC c) (ρ σ : H) (q p : ℕ) (st : H × H)
    (h : (tokenSitesOf inProgram outP carries island c ρ σ)[p]? = some (some st)) :
    ∃ sq, (nodesAt c q)[p]? = some (some sq) := by
  rw [tokenSitesOf_of_isLeafC inProgram outP carries island hc] at h
  rw [nodesAt_leaf hc]
  by_cases h₁ : p < c.tokens.length - 1
  · rw [List.getElem?_append_left (by rw [List.length_replicate]; exact h₁), List.getElem?_replicate] at h
    simp [h₁] at h
  · rw [List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate] at h ⊢
    by_cases h₂ : p - (c.tokens.length - 1) = 0
    · rw [h₂]
      exact ⟨_, rfl⟩
    · rw [List.getElem?_eq_none (by simp; omega)] at h
      exact absurd h (by simp)

/-- **A token with a site is the root token of a subterm.** -/
theorem nodesAt_some_of_site (c : CExpr S) : ∀ (ρ σ : H) (q p : ℕ) (st : H × H),
    (tokenSitesOf inProgram outP carries island c ρ σ)[p]? = some (some st) → ∃ sq, (nodesAt c q)[p]? = some (some sq) := by
  induction c with
  | comp f g ihf ihg =>
      intro ρ σ q p st h
      have hf := length_nodesAt f q
      have hg := length_nodesAt g (q + f.tokens.length)
      have hsf := length_tokenSitesOf inProgram outP carries island f ρ σ
      have hsg := length_tokenSitesOf inProgram outP carries island g ρ 1
      rw [tokenSitesOf.eq_1] at h
      simp only [nodesAt]
      split_ifs at h with hi
      · by_cases h₁ : p < f.tokens.length + g.tokens.length
        · rw [List.getElem?_append_left (by rw [List.length_replicate]; exact h₁), List.getElem?_replicate] at h
          simp [h₁] at h
        · rw [List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate] at h
          by_cases h₂ : p - (f.tokens.length + g.tokens.length) = 0
          · refine ⟨(.comp f g, q), ?_⟩
            rw [List.getElem?_append_right (by rw [List.length_append]; omega), List.length_append, hf, hg, h₂]
            rfl
          · rw [List.getElem?_eq_none (by simp; omega)] at h
            exact absurd h (by simp)
      · by_cases h₁ : p < f.tokens.length
        · rw [List.getElem?_append_left (by rw [List.length_append]; omega),
            List.getElem?_append_left (by omega)] at h
          obtain ⟨sq, hsq⟩ := ihf ρ σ q p st h
          exact ⟨sq, by rw [List.getElem?_append_left (by rw [List.length_append]; omega),
            List.getElem?_append_left (by omega), hsq]⟩
        · by_cases h₂ : p < f.tokens.length + g.tokens.length
          · rw [List.getElem?_append_left (by rw [List.length_append]; omega),
              List.getElem?_append_right (by omega), hsf] at h
            obtain ⟨sq, hsq⟩ := ihg ρ 1 (q + f.tokens.length) _ st h
            exact ⟨sq, by rw [List.getElem?_append_left (by rw [List.length_append]; omega),
              List.getElem?_append_right (by omega), hf, hsq]⟩
          · refine ⟨(.comp f g, q), ?_⟩
            rw [List.getElem?_append_right (by rw [List.length_append]; omega), List.length_append, hsf, hsg] at h
            by_cases h₃ : p - (f.tokens.length + g.tokens.length) = 0
            · rw [List.getElem?_append_right (by rw [List.length_append]; omega), List.length_append, hf, hg, h₃]
              rfl
            · rw [List.getElem?_eq_none (by simp; omega)] at h
              exact absurd h (by simp)
  | tensor f g ihf ihg =>
      intro ρ σ q p st h
      have hf := length_nodesAt f q
      have hg := length_nodesAt g (q + f.tokens.length)
      have hsf := length_tokenSitesOf inProgram outP carries island f (permLift (outP g) ρ)
        (permTwist (inProgram g) (outP g) ρ * σ)
      have hsg := length_tokenSitesOf inProgram outP carries island g ρ σ
      rw [tokenSitesOf.eq_2] at h
      simp only [nodesAt]
      by_cases h₁ : p < f.tokens.length
      · rw [List.getElem?_append_left (by rw [List.length_append]; omega),
          List.getElem?_append_left (by omega)] at h
        obtain ⟨sq, hsq⟩ := ihf _ _ q p st h
        exact ⟨sq, by rw [List.getElem?_append_left (by rw [List.length_append]; omega),
          List.getElem?_append_left (by omega), hsq]⟩
      · by_cases h₂ : p < f.tokens.length + g.tokens.length
        · rw [List.getElem?_append_left (by rw [List.length_append]; omega),
            List.getElem?_append_right (by omega), hsf] at h
          obtain ⟨sq, hsq⟩ := ihg ρ σ (q + f.tokens.length) _ st h
          exact ⟨sq, by rw [List.getElem?_append_left (by rw [List.length_append]; omega),
            List.getElem?_append_right (by omega), hf, hsq]⟩
        · refine ⟨(.tensor f g, q), ?_⟩
          rw [List.getElem?_append_right (by rw [List.length_append]; omega), List.length_append, hsf, hsg] at h
          by_cases h₃ : p - (f.tokens.length + g.tokens.length) = 0
          · rw [List.getElem?_append_right (by rw [List.length_append]; omega), List.length_append, hf, hg, h₃]
            rfl
          · rw [List.getElem?_eq_none (by simp; omega)] at h
            exact absurd h (by simp)
  | _ =>
      intro ρ σ q p st h
      exact nodesAt_some_of_site_leaf inProgram outP carries island (by trivial) ρ σ q p st h

/-- **The core at a token**: when the subterm rooted at the token `p` is a composite whose island test holds and the
token has a site, the token, the second arm of the composite (the enlarged root of the core), the first token of the
second arm and the right lift of the site. -/
def visitedCoreAt (p : ℕ) : Option (CExpr S × ℕ) → Option (H × H) → Option (ℕ × CExpr S × ℕ × H)
  | some (.comp cl U, q), some (ρ, _) =>
      if island (.comp cl U) = true then some (p, U, q + cl.tokens.length, ρ) else none
  | _, _ => none

omit [Group H] in
/-- A visited core at position `p` has first component `p`. -/
theorem visitedCoreAt_fst {p : ℕ} {x : Option (CExpr S × ℕ)} {st : Option (H × H)} {y : ℕ × CExpr S × ℕ × H}
    (h : visitedCoreAt island p x st = some y) : y.1 = p := by
  rcases x with _ | ⟨s, q⟩
  · simp [visitedCoreAt] at h
  · rcases st with _ | ⟨ρ, σ⟩
    · cases s <;> simp [visitedCoreAt] at h
    · cases s with
      | comp cl U =>
          simp only [visitedCoreAt] at h
          split_ifs at h
          cases h
          rfl
      | _ => simp [visitedCoreAt] at h

/-- **The island cores visited by the walk** read at the site `(ρ₀, σ₀)` of the root, in the order of their root
tokens: at every token, the core rooted there (`visitedCoreAt`) at the site of the token (`tokenSitesOf`). -/
def visitedCores (c : CExpr S) (ρ₀ σ₀ : H) : List (ℕ × CExpr S × ℕ × H) :=
  (List.range c.tokens.length).filterMap fun p =>
    visitedCoreAt island p ((nodesAt c 0).getD p none) ((tokenSitesOf inProgram outP carries island c ρ₀ σ₀).getD p none)

/-- **A visited island core**: a composite `cl ; U` at its place whose island test holds, its root token, the first
token of its second arm, and the site of its root token. -/
theorem mem_visitedCores {c : CExpr S} {ρ₀ σ₀ : H} {x : ℕ × CExpr S × ℕ × H}
    (hx : x ∈ visitedCores inProgram outP carries island c ρ₀ σ₀) :
    ∃ cl q v σ, SubAt c 0 0 (.comp cl x.2.1) q v ∧ island (.comp cl x.2.1) = true ∧
      x.1 = rootAt q (.comp cl x.2.1) ∧ x.2.2.1 = q + cl.tokens.length ∧
      (tokenSitesOf inProgram outP carries island c ρ₀ σ₀).getD x.1 none = some (x.2.2.2, σ) := by
  obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp hx
  rw [List.mem_range] at hp
  generalize hst : (tokenSitesOf inProgram outP carries island c ρ₀ σ₀).getD p none = st at he
  generalize hs : (nodesAt c 0).getD p none = sq at he
  rcases sq with _ | ⟨s, q⟩
  · simp [visitedCoreAt] at he
  · have hs' : (nodesAt c 0)[p]? = some (some (s, q)) := by
      rw [List.getD_eq_getElem?_getD] at hs
      rw [List.getElem?_eq_getElem (by rw [length_nodesAt]; exact hp)] at hs ⊢
      simp only [Option.getD_some] at hs
      rw [hs]
    obtain ⟨⟨v, hv⟩, hr⟩ := getElem?_nodesAt c 0 0 p s q hs'
    cases s with
    | comp cl U =>
        rcases st with _ | ⟨ρ, σ⟩
        · simp [visitedCoreAt] at he
        · simp only [visitedCoreAt] at he
          split_ifs at he with hi
          cases he
          exact ⟨cl, q, v, σ, hv, hi, by simpa using hr, rfl, hst⟩
    | _ => rcases st with _ | ⟨ρ, σ⟩ <;> simp [visitedCoreAt] at he

/-- **The cores are listed in the order of their root tokens.** -/
theorem pairwise_visitedCores (c : CExpr S) (ρ₀ σ₀ : H) :
    (visitedCores inProgram outP carries island c ρ₀ σ₀).Pairwise fun x y => x.1 < y.1 := by
  unfold visitedCores
  rw [List.pairwise_filterMap]
  refine List.Pairwise.imp ?_ (List.pairwise_lt_range (n := c.tokens.length))
  intro p p' hpp' y hy y' hy'
  rw [visitedCoreAt_fst island hy, visitedCoreAt_fst island hy']
  exact hpp'

/-- **The place of a visited core**: a composite `cl ; U` at its place whose island test holds, `U` its enlarged root
at its own place. -/
theorem visitedCores_place {c : CExpr S} {ρ₀ σ₀ : H} {x : ℕ × CExpr S × ℕ × H}
    (hx : x ∈ visitedCores inProgram outP carries island c ρ₀ σ₀) :
    ∃ cl q v, SubAt c 0 0 (.comp cl x.2.1) q v ∧ island (.comp cl x.2.1) = true ∧ x.2.2.1 = q + cl.tokens.length ∧
      SubAt c 0 0 x.2.1 x.2.2.1 (v + nVars cl) := by
  obtain ⟨cl, q, v, -, h1, h2, -, h4, -⟩ := mem_visitedCores inProgram outP carries island hx
  exact ⟨cl, q, v, h1, h2, h4, h4 ▸ SubAt.compR h1⟩

end Cores

/-! ## Blocks placed one after the other -/

section Place

variable {α β : Type} (seg : α → ℕ → List β) (len : α → ℕ)

/-- **Blocks placed one after the other**: the block of every entry at the index after the blocks of the earlier
entries. -/
def placeAll : List α → ℕ → List β
  | [], _ => []
  | x :: l, b => seg x b ++ placeAll l (b + len x)

/-- The index of the block of the entry `i`. -/
def placeBase (l : List α) (b i : ℕ) : ℕ := b + ((l.take i).map len).sum

variable {seg len}

/-- Placing all segments gives a list whose length is the sum of the segment lengths. -/
theorem length_placeAll (hlen : ∀ x b, (seg x b).length = len x) :
    ∀ (l : List α) (b : ℕ), (placeAll seg len l b).length = (l.map len).sum
  | [], _ => rfl
  | x :: l, b => by
      rw [placeAll, List.length_append, hlen, length_placeAll hlen l, List.map_cons, List.sum_cons]

/-- **The blocks placed one after the other are the blocks of the entries at their indices, concatenated.** -/
theorem placeAll_eq_flatten : ∀ (l : List α) (b : ℕ),
    placeAll seg len l b = (l.mapIdx fun i x => seg x (placeBase len l b i)).flatten
  | [], _ => rfl
  | x :: l, b => by
      rw [placeAll, placeAll_eq_flatten l, List.mapIdx_cons, List.flatten_cons]
      have e0 : placeBase len (x :: l) b 0 = b := by simp [placeBase]
      have e1 : ∀ i, placeBase len (x :: l) b (i + 1) = placeBase len l (b + len x) i := by
        intro i
        simp only [placeBase, List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc]
      simp only [e0, e1]

/-- The blocks placed one after the other, as a map over the entries with their positions. -/
theorem placeAll_eq_flatMap (l : List α) (b : ℕ) :
    placeAll seg len l b = (l.mapIdx fun i x => (i, x)).flatMap fun ix => seg ix.2 (placeBase len l b ix.1) := by
  rw [placeAll_eq_flatten, List.flatMap_def]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.getElem_mapIdx, List.getElem_map]

/-- **The block of the entry `i`** lies at the sum of the lengths of the earlier blocks. -/
theorem placeAll_drop_take (hlen : ∀ x b, (seg x b).length = len x) :
    ∀ (l : List α) (b i : ℕ) (hi : i < l.length),
      ((placeAll seg len l b).drop ((l.take i).map len).sum).take (len l[i]) = seg l[i] (placeBase len l b i)
  | [], _, _, hi => absurd hi (by simp)
  | x :: l, b, 0, _ => by
      simp only [List.take_zero, List.map_nil, List.sum_nil, List.drop_zero, List.getElem_cons_zero, placeAll,
        placeBase, Nat.add_zero]
      rw [List.take_left' (hlen x b)]
  | x :: l, b, i + 1, hi => by
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ, placeAll]
      have e : len x + ((l.take i).map len).sum = (seg x b).length + ((l.take i).map len).sum := by rw [hlen]
      rw [e, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left,
        placeAll_drop_take hlen l (b + len x) i (by simpa using hi)]
      simp only [placeBase, List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc]

end Place

/-- **In a list sorted by a key, the entries with a key below that of the entry `i` are the first `i` entries.** -/
theorem filter_key_lt_eq_take {α : Type} (key : α → ℕ) : ∀ (l : List α), l.Pairwise (fun x y => key x < key y) →
    ∀ (i : ℕ) (hi : i < l.length), l.filter (fun x => decide (key x < key l[i])) = l.take i
  | [], _, _, hi => absurd hi (by simp)
  | x :: l, hl, 0, _ => by
      rw [List.pairwise_cons] at hl
      simp only [List.getElem_cons_zero, List.take_zero, List.filter_cons, lt_irrefl, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.filter_eq_nil_iff, decide_eq_true_eq, not_lt]
      exact fun y hy => (hl.1 y hy).le
  | x :: l, hl, i + 1, hi => by
      rw [List.pairwise_cons] at hl
      have hi' : i < l.length := by simpa using hi
      have hx : key x < key l[i] := hl.1 _ (List.getElem_mem hi')
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.filter_cons, hx, decide_true, ↓reduceIte]
      rw [filter_key_lt_eq_take key l hl.2 i (by simpa using hi)]

/-- **A map of a list with a test, keeping one value at the entries that pass**, is the list of the values of an
optional map read off the entries. -/
theorem flatMap_ite_eq_map_filterMap {α β γ : Type} (T : α → Bool) (D : α → β) (G : α → Option γ) (h : γ → β) :
    ∀ (l : List α), (∀ a ∈ l, (T a = true → ∃ y, G a = some y ∧ h y = D a) ∧ (T a = false → G a = none)) →
      (l.flatMap fun a => if T a then [D a] else []) = (l.filterMap G).map h
  | [], _ => rfl
  | a :: l, hl => by
      have ih := flatMap_ite_eq_map_filterMap T D G h l fun b hb => hl b (List.mem_cons_of_mem _ hb)
      obtain ⟨h₁, h₂⟩ := hl a List.mem_cons_self
      rw [List.flatMap_cons, List.filterMap_cons, ih]
      cases hT : T a
      · rw [h₂ hT]
        simp
      · obtain ⟨y, hy, hyD⟩ := h₁ hT
        rw [hy]
        simp [hyD]

/-! ## The segments of the cores -/

section CoreSegs

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (inProgram outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) {r₀ : ℕ} (W : ℕ) (islC : CExpr S → Bool)
  (blkC blkT : CExpr S → ℕ → H → H → ℕ → ℕ → FoldDefs r₀) (blkL : CExpr S → ℕ → ℕ → H → H → FoldDefs r₀)
  (offFn : ℕ → ℕ)

/-- **The segment of a core** `(p, U, a, ρ)`: the definitions of its enlarged root `U` read by the walk of the core
(the block test `islC`) from its first token `a`, at the offset of the word nodes there and at the site `(ρ, 1)`, from
the index `b`. -/
def coreSeg (x : ℕ × CExpr S × ℕ × H) (b : ℕ) : FoldDefs r₀ :=
  siteDefs W inProgram outP carries islC blkC blkT blkL x.2.1 x.2.2.1 (offFn x.2.2.1) x.2.2.2 1 b

omit [Group H] in
/-- The number of the definitions of the segment of a core: one block per visit of the walk of the core. -/
def coreSegLen (x : ℕ × CExpr S × ℕ × H) : ℕ := W * evalVisits carries islC x.2.1

/-- **The segments of the cores, one after the other** from the index `β`. -/
def coreSegs (l : List (ℕ × CExpr S × ℕ × H)) (β : ℕ) : FoldDefs r₀ :=
  placeAll (coreSeg inProgram outP carries W islC blkC blkT blkL offFn) (coreSegLen carries W islC) l β

variable (hlenC : ∀ c off ρ s bf bg, (blkC c off ρ s bf bg).length = W)
  (hlenT : ∀ c off ρ s bf bg, (blkT c off ρ s bf bg).length = W)
  (hlenL : ∀ c t off ρ s, (blkL c t off ρ s).length = W)

include hlenC hlenT hlenL in
/-- A core segment has length `coreSegLen`. -/
theorem length_coreSeg (x : ℕ × CExpr S × ℕ × H) (b : ℕ) :
    (coreSeg inProgram outP carries W islC blkC blkT blkL offFn x b).length = coreSegLen carries W islC x :=
  length_siteDefs W inProgram outP carries islC blkC blkT blkL hlenC hlenT hlenL _ _ _ _ _ _

include hlenC hlenT hlenL in
/-- **The number of the definitions of the segments of the cores.** -/
theorem length_coreSegs (l : List (ℕ × CExpr S × ℕ × H)) (β : ℕ) :
    (coreSegs inProgram outP carries W islC blkC blkT blkL offFn l β).length = (l.map (coreSegLen carries W islC)).sum :=
  length_placeAll (length_coreSeg inProgram outP carries W islC blkC blkT blkL offFn hlenC hlenT hlenL) l β

include hlenC hlenT hlenL in
/-- **The segment of the core `i` among the segments of the cores**: after the segments of the earlier cores, at the
index after them. -/
theorem coreSegs_drop_take (l : List (ℕ × CExpr S × ℕ × H)) (β i : ℕ) (hi : i < l.length) :
    ((coreSegs inProgram outP carries W islC blkC blkT blkL offFn l β).drop
        (placeBase (coreSegLen carries W islC) l β i - β)).take (coreSegLen carries W islC l[i]) =
      coreSeg inProgram outP carries W islC blkC blkT blkL offFn l[i] (placeBase (coreSegLen carries W islC) l β i) := by
  have e : placeBase (coreSegLen carries W islC) l β i - β = ((l.take i).map (coreSegLen carries W islC)).sum := by
    simp only [placeBase, Nat.add_sub_cancel_left]
  rw [e]
  exact placeAll_drop_take (length_coreSeg inProgram outP carries W islC blkC blkT blkL offFn hlenC hlenT hlenL) l β i hi

end CoreSegs

/-! ## The segments of the cores as programs -/

/-- **A map of a list with a test, keeping one value at the entries that pass**, is the map of the filtered list. -/
theorem flatMap_cond_eq_map_filter {α β : Type} (P : α → Prop) [DecidablePred P] (D : α → β) :
    ∀ l : List α, (l.flatMap fun a => if P a then [D a] else []) = (l.filter fun a => decide (P a)).map D
  | [] => rfl
  | a :: l => by
      rw [List.flatMap_cons, flatMap_cond_eq_map_filter P D l, List.filter_cons]
      by_cases h : P a <;> simp [h]

/-- A sub-expression has at most as many tokens. -/
theorem subAt_tokens_le {n : ℕ} {S : CouponSignature n} {c s : CExpr S} {q v : ℕ} (h : SubAt c 0 0 s q v) :
    q + s.tokens.length ≤ c.tokens.length := by
  obtain ⟨-, L₁, L₂, e, hl⟩ := nodesAt_split h
  have := congrArg List.length e
  rw [List.length_append, List.length_append, length_nodesAt, length_nodesAt, hl] at this
  omega

/-- The bits of the data of a core: its root token, the first token and the number of the tokens of its enlarged root,
and the right lift of its site. -/
abbrev coreDataBits (H : Type) [Fintype H] : BitEncoding (ℕ × ℕ × ℕ × H) :=
  prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB (liftBits H)))

section CorePrograms

variable {H : Type} [Group H] [Fintype H] {E A : Type} (eE : BitEncoding E) (eA : BitEncoding A)
  (toksP : Program E (List A) eE (listBitEncoding eA))
  (tagP startP offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (islP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (inPtP outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (coreP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB) (ρ₀ σ₀ : H)

/-- **The core at a token, as a program**: at a token with a site (the pass of the sites from `(ρ₀, σ₀)`) that is the
root of a composite (the tag `8`) whose island test holds (`coreP`), the token, the first token of the subterm rooted at
the token before (the enlarged root), the number of the tokens of that subterm and the right lift of the site;
nothing otherwise. -/
def coreAtProgram : Program (ℕ × E) (List (ℕ × ℕ × ℕ × H)) (prodBitEncoding NB eE) (listBitEncoding (coreDataBits H)) :=
  let I := prodBitEncoding NB eE
  let pP : Program (ℕ × E) ℕ I NB := projectFirst _ _
  let eP : Program (ℕ × E) E I eE := projectSecond _ _
  let stP : Program (ℕ × E) (Option (H × H)) I (optionBitEncoding (liftPairBits H)) :=
    EvenProg.getDP pP ((EvenProg.sitesP eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀).comp eP) none
  let aP : Program (ℕ × E) ℕ I NB := startP.comp (eP.fanout (EvenProg.subP pP (constant _ NB 1)))
  let testP : Program (ℕ × E) Bool I BB := EvenProg.andBP ((optionIsSome (liftPairBits H)).comp stP)
    (EvenProg.andBP (EvenProg.isNatProgram (tagP.comp (eP.fanout pP)) 8) (coreP.comp (eP.fanout pP)))
  let ρP : Program (ℕ × E) H I (liftBits H) :=
    (projectFirst _ _).comp ((optionGetD (liftPairBits H) (1, 1)).comp stP)
  ifProgram testP (EvenProg.singleProgram (pP.fanout (aP.fanout ((EvenProg.subP pP aP).fanout ρP)))) (constant _ _ [])

/-- The core program at a position computes the core. -/
theorem coreAtProgram_run (p : ℕ) (e : E) :
    (coreAtProgram eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀).run (p, e) =
      if ((((EvenProg.sitesP eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀).run e).getD p none).isSome &&
          (decide (tagP.run (e, p) = 8) && coreP.run (e, p))) = true then
        [(p, startP.run (e, p - 1), p - startP.run (e, p - 1),
          ((((EvenProg.sitesP eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀).run e).getD p none).getD (1, 1)).1)]
      else [] := by
  simp only [coreAtProgram, ifProgram_run, EvenProg.andBP_run, EvenProg.isNatProgram_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, optionIsSome_run, optionGetD_run, EvenProg.getDP_run, EvenProg.subP_run,
    constant_run, EvenProg.singleProgram_run]
  rfl

/-- **The island cores visited by the walk, as a program**: the cores at the tokens of the environment, in their
order. -/
def coreDataProgram : Program E (List (ℕ × ℕ × ℕ × H)) eE (listBitEncoding (coreDataBits H)) :=
  SymPlGH.Record.Direct.CoreProg.flatMapWithProgram ((EvenProg.rangeOfProgram eA).comp toksP)
    (coreAtProgram eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀)

/-- **The program of the cores gives the cores visited by the walk** (`visitedCores`): their root tokens, the first
tokens and the numbers of the tokens of their enlarged roots, and the right lifts of their sites, when the data at the
tokens are those of the subterms (`SegTokens` at the whole expression) and `coreP` is the island test at the root token
of every composite. -/
theorem coreDataProgram_run {n : ℕ} {S : CouponSignature n} (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool)
    (island : CExpr S → Bool) (e : E) (c : CExpr S) (hlen : (toksP.run e).length = c.tokens.length)
    (Ht : SegTokens tagP startP offP islP inPtP outPtP inProgram outP carries island e c 0 0)
    (hcore : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → coreP.run (e, rootAt q (.comp f g)) = island (.comp f g)) :
    (coreDataProgram eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀).run e =
      (visitedCores inProgram outP carries island c ρ₀ σ₀).map fun x => (x.1, x.2.2.1, x.2.1.tokens.length, x.2.2.2) := by
  have hsites : (EvenProg.sitesP eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀).run e =
      tokenSitesOf inProgram outP carries island c ρ₀ σ₀ := by
    rw [EvenProg.sitesP_run, hlen]
    exact tokenSites_eq inProgram outP carries island _ _ _ _ _ c Ht.tagC Ht.tagT Ht.tagL Ht.isl Ht.start Ht.inPt Ht.outPt
      ρ₀ σ₀
  simp only [coreDataProgram, SymPlGH.Record.Direct.CoreProg.flatMapWithProgram_run, Program.comp_run, EvenProg.rangeOfProgram_run,
    hlen, coreAtProgram_run, hsites]
  unfold visitedCores
  refine flatMap_ite_eq_map_filterMap _ _ _ _ (List.range c.tokens.length) fun p hp => ?_
  rw [List.mem_range] at hp
  generalize hst : (tokenSitesOf inProgram outP carries island c ρ₀ σ₀).getD p none = st
  generalize hnd : (nodesAt c 0).getD p none = nd
  rcases nd with _ | ⟨s, q⟩
  · -- a token of a leaf before its root: no site
    have hst' : st = none := by
      rcases st with _ | st
      · rfl
      · exfalso
        have h1 : (tokenSitesOf inProgram outP carries island c ρ₀ σ₀)[p]? = some (some st) := by
          rw [List.getD_eq_getElem?_getD] at hst
          rw [List.getElem?_eq_getElem (by rw [length_tokenSitesOf]; exact hp)] at hst ⊢
          simp only [Option.getD_some] at hst
          rw [hst]
        obtain ⟨sq, hsq⟩ := nodesAt_some_of_site inProgram outP carries island c ρ₀ σ₀ 0 p st h1
        rw [List.getD_eq_getElem?_getD, hsq] at hnd
        simp at hnd
    subst hst'
    refine ⟨fun h => by simp at h, fun _ => by simp [visitedCoreAt]⟩
  · have hnd' : (nodesAt c 0)[p]? = some (some (s, q)) := by
      rw [List.getD_eq_getElem?_getD] at hnd
      rw [List.getElem?_eq_getElem (by rw [length_nodesAt]; exact hp)] at hnd ⊢
      simp only [Option.getD_some] at hnd
      rw [hnd]
    obtain ⟨⟨v, hv⟩, hr⟩ := getElem?_nodesAt c 0 0 p s q hnd'
    rw [Nat.zero_add] at hr
    subst hr
    cases s with
    | comp cl U =>
        have htag : tagP.run (e, rootAt q (.comp cl U)) = 8 := Ht.tagC cl U q v hv
        rw [htag, hcore cl U q v hv]
        have hU := SubAt.compR hv
        have hstart : startP.run (e, rootAt q (.comp cl U) - 1) = q + cl.tokens.length := by
          rw [← EvenProg.rootAt_comp_g]
          exact Ht.start U _ _ hU
        have hlenU : rootAt q (.comp cl U) - (q + cl.tokens.length) = U.tokens.length := by
          have := tokens_length_pos U
          simp only [rootAt, tokens_length_comp]
          omega
        rcases st with _ | ⟨ρ, σ⟩
        · refine ⟨fun h => by simp at h, fun _ => by simp [visitedCoreAt]⟩
        · cases hi : island (.comp cl U)
          · refine ⟨fun h => by simp at h, fun _ => by simp [visitedCoreAt, hi]⟩
          · refine ⟨fun _ => ⟨(rootAt q (.comp cl U), U, q + cl.tokens.length, ρ), by simp [visitedCoreAt, hi], ?_⟩,
              fun h => by simp at h⟩
            simp only [hstart, hlenU, Option.getD_some]
    | tensor f g =>
        have htag : tagP.run (e, rootAt q (.tensor f g)) = 9 := Ht.tagT f g q v hv
        refine ⟨fun h => by simp [htag] at h, fun _ => by rcases st with _ | ⟨ρ, σ⟩ <;> simp [visitedCoreAt]⟩
    | _ =>
        have htag := Ht.tagL _ q v hv trivial
        refine ⟨fun h => by simp [htag.1] at h, fun _ => by rcases st with _ | ⟨ρ, σ⟩ <;> simp [visitedCoreAt]⟩

variable (islCP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB) (nb nP nC : ℕ) {r₀ : ℕ}
  (Cp : CoreBlockProgs E eE H nb nP nC) (repB : Fin nC → Fin nb) (dcode : Fin nP → Fin r₀)
  (outLeftB : Fin nP → Fin nb) (repO : Fin nC → Fin nb)

/-- The length of the segment of a core read off its data (`coreSegLenProgram` at its enlarged root), as a program. -/
def coreLenAtProgram : Program ((ℕ × ℕ × ℕ × H) × (E × ℕ)) ℕ (prodBitEncoding (coreDataBits H) (prodBitEncoding eE NB)) NB :=
  (coreSegLenProgram eE eA toksP tagP startP islCP inPtP outPtP nb nP nC).comp
    (((projectFirst _ _).comp (projectSecond _ _)).fanout
      (((projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _))).fanout
        ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst _ _))))))

/-- **The lengths of the segments of the cores, as a program.** -/
def coreLensProgram : Program (E × ℕ) (List ℕ) (prodBitEncoding eE NB) (listBitEncoding NB) :=
  SymPlGH.Record.Direct.CoreProg.mapWithProgram ((coreDataProgram eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀).comp
    (projectFirst _ _)) (coreLenAtProgram eE eA toksP tagP startP inPtP outPtP islCP nb nP nC)

/-- **The segment of the core `i`, as a program**: the program of the segment of a core (`coreSegP`) at its data, at
the right lift of its site and the twist `1`, from the index after the segments of the earlier cores. -/
def coreSegAtProgram : Program ((ℕ × (ℕ × ℕ × ℕ × H)) × (E × ℕ)) (FoldDefs r₀)
    (prodBitEncoding (prodBitEncoding NB (coreDataBits H)) (prodBitEncoding eE NB)) (foldDefsBits r₀) :=
  let I := prodBitEncoding (prodBitEncoding NB (coreDataBits H)) (prodBitEncoding eE NB)
  let iP : Program ((ℕ × (ℕ × ℕ × ℕ × H)) × (E × ℕ)) ℕ I NB := (projectFirst _ _).comp (projectFirst _ _)
  let xP : Program ((ℕ × (ℕ × ℕ × ℕ × H)) × (E × ℕ)) (ℕ × ℕ × ℕ × H) I (coreDataBits H) :=
    (projectSecond _ _).comp (projectFirst _ _)
  let ebP : Program ((ℕ × (ℕ × ℕ × ℕ × H)) × (E × ℕ)) (E × ℕ) I (prodBitEncoding eE NB) := projectSecond _ _
  let eP : Program ((ℕ × (ℕ × ℕ × ℕ × H)) × (E × ℕ)) E I eE := (projectFirst _ _).comp ebP
  let aP : Program ((ℕ × (ℕ × ℕ × ℕ × H)) × (E × ℕ)) ℕ I NB := (projectFirst _ _).comp ((projectSecond _ _).comp xP)
  let mP : Program ((ℕ × (ℕ × ℕ × ℕ × H)) × (E × ℕ)) ℕ I NB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp xP))
  let ρP : Program ((ℕ × (ℕ × ℕ × ℕ × H)) × (E × ℕ)) H I (liftBits H) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp xP))
  let BaseP : Program ((ℕ × (ℕ × ℕ × ℕ × H)) × (E × ℕ)) ℕ I NB :=
    EvenProg.addP ((projectSecond _ _).comp ebP) (naturalListSum.comp (SymPlGH.Record.Direct.CoreProg.takeP iP
      ((coreLensProgram eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀ islCP nb nP nC).comp ebP)))
  (coreSegP eE eA toksP tagP startP offP islCP inPtP outPtP nb nP nC Cp repB dcode outLeftB repO).comp
    ((eP.fanout (aP.fanout mP)).fanout ((ρP.fanout (constant _ (liftBits H) 1)).fanout BaseP))

/-- **The segments of the island cores visited by the walk, as a program** (Lemma 14.36): the
segments of the cores in the order of their root tokens, every one from the index after the earlier ones, from the
index read off the input. -/
def coreSegsP : Program (E × ℕ) (FoldDefs r₀) (prodBitEncoding eE NB) (foldDefsBits r₀) :=
  SymPlGH.Record.Direct.CoreProg.flatMapWithProgram (SymPlGH.Record.Direct.CoreProg.enumProgram
    ((coreDataProgram eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀).comp (projectFirst _ _)))
    (coreSegAtProgram eE eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ islCP nb nP nC Cp repB dcode outLeftB
      repO)

/-- The length of the segment of a core rooted before a token, as a program: the length when the root token of the
core is below the token, nothing otherwise. -/
def coreBelowProgram : Program ((ℕ × ℕ × ℕ × H) × ((E × ℕ) × ℕ)) (List ℕ)
    (prodBitEncoding (coreDataBits H) (prodBitEncoding (prodBitEncoding eE NB) NB)) (listBitEncoding NB) :=
  ifProgram (EvenProg.ltP ((projectFirst _ _).comp (projectFirst _ _)) ((projectSecond _ _).comp (projectSecond _ _)))
    (EvenProg.singleProgram ((coreLenAtProgram eE eA toksP tagP startP inPtP outPtP islCP nb nP nC).comp
      ((projectFirst _ _).fanout ((projectFirst _ _).comp (projectSecond _ _)))))
    (constant _ _ [])

/-- The core-below program computes the core below. -/
theorem coreBelowProgram_run (x : ℕ × ℕ × ℕ × H) (e : E) (β p : ℕ) :
    (coreBelowProgram eE eA toksP tagP startP inPtP outPtP islCP nb nP nC).run (x, ((e, β), p)) =
      if x.1 < p then [(coreLenAtProgram eE eA toksP tagP startP inPtP outPtP islCP nb nP nC).run (x, (e, β))] else [] := by
  simp only [coreBelowProgram, ifProgram_run, EvenProg.ltP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, EvenProg.singleProgram_run, constant_run]
  by_cases h : x.1 < p <;> simp [h]

/-- **The index of the segment of the core rooted at a token, as a program**: the index read off the input plus the
lengths of the segments of the cores rooted before the token. -/
def coreBaseProgram : Program ((E × ℕ) × ℕ) ℕ (prodBitEncoding (prodBitEncoding eE NB) NB) NB :=
  EvenProg.addP ((projectSecond _ _).comp (projectFirst _ _)) (naturalListSum.comp
    (SymPlGH.Record.Direct.CoreProg.flatMapWithProgram ((coreDataProgram eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀
      σ₀).comp ((projectFirst _ _).comp (projectFirst _ _)))
      (coreBelowProgram eE eA toksP tagP startP inPtP outPtP islCP nb nP nC)))

/-- **The program of the lengths gives the lengths of the segments of the visited cores**, when the data at the tokens
of the enlarged root of every island core are those of its subterms for the walk of the core. -/
theorem coreLensProgram_run {n : ℕ} {S : CouponSignature n} (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool)
    (island : CExpr S → Bool) (leafL : ℕ → Bool) (e : E) (β : ℕ) (c : CExpr S)
    (hlen : (toksP.run e).length = c.tokens.length)
    (Ht : SegTokens tagP startP offP islP inPtP outPtP inProgram outP carries island e c 0 0)
    (hcore : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → coreP.run (e, rootAt q (.comp f g)) = island (.comp f g))
    (htok : ∀ cl U q v, SubAt c 0 0 (.comp cl U) q v → island (.comp cl U) = true →
      SegTokens tagP startP offP islCP inPtP outPtP inProgram outP carries (isLeafC leafL) e U (q + cl.tokens.length)
        (v + nVars cl)) :
    (coreLensProgram eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀ islCP nb nP nC).run (e, β) =
      (visitedCores inProgram outP carries island c ρ₀ σ₀).map (coreSegLen carries (coreWidth nb nP nC) (isLeafC leafL)) := by
  simp only [coreLensProgram, SymPlGH.Record.Direct.CoreProg.mapWithProgram_run, Program.comp_run, projectFirst_run]
  rw [coreDataProgram_run eE eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ inProgram outP carries island e c hlen Ht
    hcore, List.map_map]
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨cl, q, v, hsub, hisl, ha, hU⟩ := visitedCores_place inProgram outP carries island hx
  have hT := htok cl x.2.1 q v hsub hisl
  rw [← ha] at hT
  simp only [Function.comp_apply, coreLenAtProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run]
  exact coreSegLenProgram_run eE eA toksP tagP startP offP islCP inPtP outPtP nb nP nC inProgram outP carries leafL e _ _ _ _ rfl
    (by rw [hlen]; exact subAt_tokens_le hU) hT

/-- **The program of the segments of the cores gives the segments of the visited cores** (Lemma 14.36): the cores of the
walk from `(ρ₀, σ₀)` in the order of their root tokens (`visitedCores`), the segment of
every core (`siteDefs` of its enlarged root with the blocks of the nested fold, from its first token, at the site of
its root and the twist `1`) from the index after the earlier ones, from `β` (`coreSegs`). -/
theorem coreSegsP_run {n : ℕ} {S : CouponSignature n} (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool)
    (island : CExpr S → Bool) (localL stripL leafL : ℕ → Bool)
    (lSup : CExpr S → ℕ → ℕ → H → H → Fin nb → List (List ℕ))
    (lDir : CExpr S → ℕ → ℕ → H → H → Fin nb → Fin nP → List (List ℕ))
    (lOut : CExpr S → ℕ → ℕ → H → H → Fin nb → Fin nC → List (List ℕ))
    (idIdx : CExpr S → ℕ → H → H → Fin nb → Fin nC → ℕ) (locSup : CExpr S → ℕ → H → H → ℕ → Fin nb → List (ℕ × Fin nP))
    (locDir : CExpr S → ℕ → H → H → ℕ → Fin nb → Fin nP → List (ℕ × Fin nP))
    (wtIdx : CExpr S → ℕ → H → H → Fin nb → Fin nC → ℕ) (sLab : CExpr S → ℕ → H → H → ℕ → Fin nb → ℕ)
    (tensPairs : CExpr S → ℕ → H → H → List (Fin nP × Fin nP))
    (tensDir : CExpr S → ℕ → H → H → Fin nP → List (Fin nP × Fin nP))
    (e : E) (β : ℕ) (c : CExpr S) (hlen : (toksP.run e).length = c.tokens.length)
    (Ht : SegTokens tagP startP offP islP inPtP outPtP inProgram outP carries island e c 0 0)
    (hcore : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → coreP.run (e, rootAt q (.comp f g)) = island (.comp f g))
    (hseg : ∀ cl U q v, SubAt c 0 0 (.comp cl U) q v → island (.comp cl U) = true →
      SegTokens tagP startP offP islCP inPtP outPtP inProgram outP carries (isLeafC leafL) e U (q + cl.tokens.length)
          (v + nVars cl) ∧
        Cp.Spec offP localL stripL leafL lSup lDir lOut idIdx locSup locDir wtIdx sLab tensPairs tensDir e U
          (q + cl.tokens.length) (v + nVars cl)) :
    (coreSegsP eE eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ islCP nb nP nC Cp repB dcode outLeftB
        repO).run (e, β) =
      coreSegs inProgram outP carries (coreWidth nb nP nC) (isLeafC leafL)
        (coreBlkC localL stripL leafL nb nP nC locSup locDir wtIdx repB sLab dcode)
        (coreBlkT localL stripL leafL nb nP nC tensPairs tensDir outLeftB repO)
        (coreBlkL localL stripL leafL nb nP nC lSup lDir lOut idIdx) (fun a => offP.run (e, a))
        (visitedCores inProgram outP carries island c ρ₀ σ₀) β := by
  have hlens := coreLensProgram_run eE eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ islCP nb nP nC inProgram outP
    carries island leafL e β c hlen Ht hcore fun cl U q v h1 h2 => (hseg cl U q v h1 h2).1
  rw [coreSegs, placeAll_eq_flatMap]
  simp only [coreSegsP, SymPlGH.Record.Direct.CoreProg.flatMapWithProgram_run, SymPlGH.Record.Direct.CoreProg.enumProgram_run,
    Program.comp_run, projectFirst_run]
  rw [coreDataProgram_run eE eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ inProgram outP carries island e c hlen Ht
    hcore, List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  have hi : i < (visitedCores inProgram outP carries island c ρ₀ σ₀).length := by simpa using h₁
  simp only [List.getElem_map, List.getElem_mapIdx]
  obtain ⟨cl, q, v, hsub, hisl, ha, hU⟩ := visitedCores_place inProgram outP carries island
    (List.getElem_mem hi)
  obtain ⟨hT, hD⟩ := hseg cl _ q v hsub hisl
  rw [← ha] at hT hD
  simp only [coreSegAtProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    EvenProg.addP_run, naturalListSum_run, SymPlGH.Record.Direct.CoreProg.takeP_run, hlens]
  rw [coreSegP_run eE eA toksP tagP startP offP islCP inPtP outPtP nb nP nC Cp repB dcode outLeftB repO inProgram outP
    carries localL stripL leafL lSup lDir lOut idIdx locSup locDir wtIdx sLab tensPairs tensDir e _ _ _ _ _ _ _ rfl
    (by rw [hlen]; exact subAt_tokens_le hU) hT hD]
  simp only [coreSeg, placeBase, List.map_take]

end CorePrograms

end SymPlGH.Evaluation.Odd.Record
