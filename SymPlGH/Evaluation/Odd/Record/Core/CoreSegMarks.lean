module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegCalls

/-!
# The blocks of the first arms read over the tokens

Lemma 14.36 (the supports at an island coefficient: the nested fold of an island core) and
Section 12 (the postfix tokens).

The pass of the blocks over the tokens (`tokenBlock`) reads at the root token of every composite read through its arms
the block of its first arm. Marking the block of a composite by that block and by its root token (`markC`), the marks
over the tokens of a subterm are the blocks of the first arms of its composites with their root tokens
(`flatMap_tokenBlock_marks`, `armPairsStd`), in order; the pairs at a later first token are the pairs at the first
token `0` with the tokens shifted (`armPairsStd_shift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)
open SymPlGH.Evaluation.Summation (FramePiece FoldDef FoldDefs)
open EvenProg (SubAt rootAt rootAt_comp_g rootAt_tensor_g tokens_length_comp tokens_length_tensor tokens_length_pos)

section Shift

variable {n : ℕ} {S : CouponSignature n} (carries : Fin S.coupons → Bool) (island : CExpr S → Bool) (W : ℕ)

/-- **The pairs of a node read at a leaf of the evaluator are none.** -/
theorem armPairsStd_evalLeaf {c : CExpr S} (hc : IsEvalLeaf carries island c) (v : ℕ × ℕ) :
    armPairsStd carries island W c v = [] := by
  cases c with
  | comp f g =>
      unfold armPairsStd
      simp only [armPairs]
      exact ite_eq_left hc
  | tensor f g => exact hc.elim
  | _ => rfl

/-- **The pairs at a later first token are the pairs at the first token `0`, the tokens shifted.** -/
theorem armPairsStd_shift (a : ℕ) :
    ∀ (c : CExpr S) (q st : ℕ), armPairsStd carries island W c (a + q, st) =
      (armPairsStd carries island W c (q, st)).map fun x => (x.1, a + x.2)
  | .comp f g, q, st => by
      unfold armPairsStd
      simp only [armPairs]
      by_cases hi : (island (.comp f g) || occReadNode carries f g) = true
      · simp only [hi, ite_true, List.map_nil]
      · simp only [hi, Bool.false_eq_true, ite_false]
        have hf := armPairsStd_shift a f q st
        have hg := armPairsStd_shift a g (q + f.tokens.length) (st + W * evalVisits carries island f)
        unfold armPairsStd at hf hg
        rw [List.map_append, List.map_append, ← hf, Nat.add_assoc, hg, List.map_singleton, add_rootAt]
  | .tensor f g, q, st => by
      unfold armPairsStd
      simp only [armPairs]
      have hf := armPairsStd_shift a f q st
      have hg := armPairsStd_shift a g (q + f.tokens.length) (st + W * evalVisits carries island f)
      unfold armPairsStd at hf hg
      rw [List.map_append, ← hf, Nat.add_assoc, hg]
  | .occ _, _, _ => rfl
  | .read _, _, _ => rfl
  | .table _ _ _, _, _ => rfl
  | .identity _, _, _ => rfl
  | .cup _, _, _ => rfl
  | .cap _, _, _ => rfl
  | .select _, _, _ => rfl

end Shift

/-! ## The marks over the tokens -/

section Marks

variable {H : Type}

/-- **The mark of a composite**: one definition carrying the block of its first arm and its root token moved by `κ`. -/
def markC (κ : ℕ → ℕ) (y : ℕ × ℕ × H × H) (bf _bg : ℕ) : FoldDefs 1 := [([], some (bf, κ y.1, 0))]

/-- The definition carrying a pair. -/
def markOfPair (κ : ℕ → ℕ) (x : ℕ × ℕ) : FoldDef 1 := ([], some (x.1, κ x.2, 0))

variable {n : ℕ} {S : CouponSignature n} [Group H] (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool)
  (island : CExpr S → Bool) (W base : ℕ) (tag start : ℕ → ℕ) (isl : ℕ → Bool) (offFn : ℕ → ℕ)
  (sites : List (Option (H × H))) (κ : ℕ → ℕ) (c : CExpr S)
  (htagC : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → tag (rootAt q (.comp f g)) = 8)
  (htagT : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → tag (rootAt q (.tensor f g)) = 9)
  (htagL : ∀ s q v, SubAt c 0 0 s q v → IsLeafC s → tag (rootAt q s) ≠ 8 ∧ tag (rootAt q s) ≠ 9)
  (hisl : ∀ f g q v, SubAt c 0 0 (.comp f g) q v →
    isl (rootAt q (.comp f g)) = (island (.comp f g) || occReadNode carries f g))
  (hstart : ∀ s q v, SubAt c 0 0 s q v → start (rootAt q s) = q)

include htagC htagT htagL hisl hstart in
/-- **The marks over the tokens of a subterm are the blocks of the first arms of its composites with their root
tokens** (Lemma 14.36): with the sites of its tokens those of the subterm at its site, the marks of the composites
over its tokens are the pairs `armPairsStd` from its first token and the start after the blocks of the tokens with a
site before it. -/
theorem flatMap_tokenBlock_marks : ∀ (s : CExpr S) (q v : ℕ), SubAt c 0 0 s q v → ∀ (ρ σ : H),
    (∀ i < s.tokens.length, sites.getD (q + i) none =
      (tokenSitesOf inProgram outP carries island s ρ σ).getD i none) →
    (List.range' q s.tokens.length).flatMap
        (tokenBlock W base tag start isl offFn sites (markC κ) (fun _ _ _ => []) (fun _ => [])) =
      (armPairsStd carries island W s (q, base + W * siteCount sites q)).map (markOfPair κ) := by
  have leafCase : ∀ (s : CExpr S) (q v : ℕ), SubAt c 0 0 s q v → IsEvalLeaf carries island s →
      (tag (rootAt q s) ≠ 8 ∨ isl (rootAt q s) ≠ false) → tag (rootAt q s) ≠ 9 → ∀ (ρ σ : H),
      (∀ i < s.tokens.length, sites.getD (q + i) none =
        (List.replicate (s.tokens.length - 1) none ++ [some (ρ, σ)]).getD i none) →
      (List.range' q s.tokens.length).flatMap
          (tokenBlock W base tag start isl offFn sites (markC κ) (fun _ _ _ => []) (fun _ => [])) =
        (armPairsStd carries island W s (q, base + W * siteCount sites q)).map (markOfPair κ) := by
    intro s q v hs hleaf h8 h9 ρ σ hsl
    have hpos := tokens_length_pos s
    obtain ⟨m, hm⟩ : ∃ m, s.tokens.length = m + 1 := ⟨s.tokens.length - 1, by omega⟩
    rw [armPairsStd_evalLeaf carries island W hleaf, List.map_nil]
    have hnone : ∀ i < m, sites.getD (q + i) none = none := by
      intro i hi
      rw [hsl i (by omega), hm, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [List.length_replicate]; exact hi), List.getElem?_replicate]
      simp [hi]
    rw [hm, List.range'_concat, List.flatMap_append,
      flatMap_tokenBlock_none W base tag start isl offFn sites (markC κ) (fun _ _ _ => []) (fun _ => []) q m hnone,
      List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hroot : q + 1 * m = rootAt q s := by simp only [rootAt]; omega
    have hsite : sites.getD (q + 1 * m) none = some (ρ, σ) := by
      rw [show q + 1 * m = q + m by omega, hsl m (by omega), hm]
      simp [List.getD_eq_getElem?_getD]
    unfold tokenBlock
    rw [hsite]
    dsimp only
    rw [hroot, ite_eq_right (by rintro ⟨h8', h8''⟩; rcases h8 with h | h <;> simp_all), ite_eq_right h9]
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
        have hB : base + W * siteCount sites (q + f.tokens.length) =
            base + W * siteCount sites q + W * evalVisits carries island f := by
          rw [hcf]
          ring
        rw [tokens_length_comp, List.range'_concat, ← List.range'_append_1, List.flatMap_append, List.flatMap_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [ihf q v (SubAt.compL hs) ρ σ hslf, ihg (q + f.tokens.length) (v + nVars f) (SubAt.compR hs) ρ 1 hslg, hB]
        have hsite : sites.getD (q + 1 * (f.tokens.length + g.tokens.length)) none = some (ρ, σ) := by
          rw [show q + 1 * (f.tokens.length + g.tokens.length) = q + (f.tokens.length + g.tokens.length) by omega,
            hsl _ (by rw [tokens_length_comp]; omega), hsites, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by rw [List.length_append]; omega)]
          simp [hlf, hlg]
        have hroot : q + 1 * (f.tokens.length + g.tokens.length) = rootAt q (.comp f g) := by
          simp only [rootAt, tokens_length_comp]
          omega
        have hfr : start (rootAt q (.comp f g) - 1) - 1 = q + (f.tokens.length - 1) := by
          have := tokens_length_pos f
          rw [← rootAt_comp_g, hstart g _ _ (SubAt.compR hs)]
          omega
        unfold tokenBlock
        rw [hsite]
        dsimp only
        rw [hroot, ite_eq_left ⟨htagC f g q v hs, by rw [hisl f g q v hs, hni]⟩, hfr, hcf']
        obtain ⟨e1, -⟩ := armStarts_eq base W (siteCount sites q) _ _
          (one_le_evalVisits carries island f) (one_le_evalVisits carries island g)
        rw [e1]
        unfold armPairsStd
        simp only [armPairs, hni, Bool.false_eq_true, ite_false, List.map_append, List.map_cons, List.map_nil]
        rfl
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
      have hB : base + W * siteCount sites (q + f.tokens.length) =
          base + W * siteCount sites q + W * evalVisits carries island f := by
        rw [hcf]
        ring
      rw [tokens_length_tensor, List.range'_concat, ← List.range'_append_1, List.flatMap_append, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [ihf q v (SubAt.tens_l hs) _ _ hslf, ihg (q + f.tokens.length) (v + nVars f) (SubAt.tens_r hs) ρ σ hslg, hB]
      have hsite : sites.getD (q + 1 * (f.tokens.length + g.tokens.length)) none = some (ρ, σ) := by
        rw [show q + 1 * (f.tokens.length + g.tokens.length) = q + (f.tokens.length + g.tokens.length) by omega,
          hsl _ (by rw [tokens_length_tensor]; omega), hsites, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [List.length_append]; omega)]
        simp [hlf, hlg]
      have hroot : q + 1 * (f.tokens.length + g.tokens.length) = rootAt q (.tensor f g) := by
        simp only [rootAt, tokens_length_tensor]
        omega
      unfold tokenBlock
      rw [hsite]
      dsimp only
      rw [hroot, ite_eq_right (by rintro ⟨h, -⟩; rw [htagT f g q v hs] at h; exact absurd h (by decide)),
        ite_eq_left (htagT f g q v hs)]
      unfold armPairsStd
      simp only [armPairs, List.map_append, List.append_nil]
  | _ =>
      intro q v hs ρ σ hsl
      refine leafCase _ q v hs (by trivial) (Or.inl (htagL _ q v hs (by trivial)).1) (htagL _ q v hs (by trivial)).2
        ρ σ (fun i hi => ?_)
      rw [hsl i hi, tokenSitesOf_of_isLeafC inProgram outP carries island (by trivial)]

end Marks

end SymPlGH.Evaluation.Odd.Record
