module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesPaths

/-!
# The lifts of the letters of the leaves of an expression (Section 14.10, Lemma 14.47; Lemma 14.37)

Every letter of a port of a leaf of a compressed expression read at a right lift has a lift: the lift after the
letters before it in the word of its side of the leaf, read at the left lift of that side (`leafSrcLifts`,
`leafTgtLifts`, in the order of `runSrc` and `runTgt`). Leaving an arm does not change the lift of a letter, so the
lift of a letter of the target of an expression is read off the target of the whole expression
(`getElem?_leafTgtLifts`); entering the first arm of a tensor product changes it, and the lift of a letter of the
source is the end of the lifts of its moves (`getElem?_leafSrcLifts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The lifts of the letters of the sources of the leaves** of an expression at a right lift, in the order of
`runSrc`. -/
def leafSrcLifts : H → CExpr R₀.signature → List H
  | ρ, .comp f _ => leafSrcLifts ρ f
  | ρ, .tensor f g => leafSrcLifts (permLift (outP g) ρ) f ++ leafSrcLifts ρ g
  | ρ, c => (List.range (inLettersC X ws c).length).map fun j =>
      wordPerm T.σ ((inLettersC X ws c).take j) * permLift (inProgram c) ρ

/-- **The lifts of the letters of the targets of the leaves** of an expression at a right lift, in the order of
`runTgt`. -/
def leafTgtLifts : H → CExpr R₀.signature → List H
  | ρ, .comp _ g => leafTgtLifts ρ g
  | ρ, .tensor f g => leafTgtLifts (permLift (outP g) ρ) f ++ leafTgtLifts ρ g
  | ρ, c => (List.range (outLettersC X ws c).length).map fun j =>
      wordPerm T.σ ((outLettersC X ws c).take j) * permLift (outP c) ρ

theorem length_leafTgtLifts : ∀ (ρ : H) (c : CExpr R₀.signature),
    (leafTgtLifts T outP X ws ρ c).length = (outLettersC X ws c).length
  | ρ, .comp _ g => length_leafTgtLifts ρ g
  | ρ, .tensor f g => by
      simp only [leafTgtLifts, List.length_append, length_leafTgtLifts _ f, length_leafTgtLifts ρ g]
      simp [outLettersC]
  | _, .occ _ => by simp [leafTgtLifts]
  | _, .read _ => by simp [leafTgtLifts]
  | _, .select _ => by simp [leafTgtLifts]
  | _, .identity _ => by simp [leafTgtLifts]
  | _, .cup _ => by simp [leafTgtLifts]
  | _, .cap _ => by simp [leafTgtLifts]
  | _, .table _ _ _ => by simp [leafTgtLifts]

theorem length_leafSrcLifts : ∀ (ρ : H) (c : CExpr R₀.signature),
    (leafSrcLifts T inProgram outP X ws ρ c).length = (inLettersC X ws c).length
  | ρ, .comp f _ => length_leafSrcLifts ρ f
  | ρ, .tensor f g => by
      simp only [leafSrcLifts, List.length_append, length_leafSrcLifts _ f, length_leafSrcLifts ρ g]
      simp [inLettersC]
  | _, .occ _ => by simp [leafSrcLifts]
  | _, .read _ => by simp [leafSrcLifts]
  | _, .select _ => by simp [leafSrcLifts]
  | _, .identity _ => by simp [leafSrcLifts]
  | _, .cup _ => by simp [leafSrcLifts]
  | _, .cap _ => by simp [leafSrcLifts]
  | _, .table _ _ _ => by simp [leafSrcLifts]

variable {T inProgram outP X ws}

/-- **The lift of a letter of the target of a leaf** is its lift in the target of the whole expression, when the
permutation of the output of every subterm is that of its letters. -/
theorem getElem?_leafTgtLifts (hout : ∀ s, outP s = wordPerm T.σ (outLettersC X ws s)) :
    ∀ (ρ : H) (c : CExpr R₀.signature) (k : ℕ), k < (outLettersC X ws c).length →
      (leafTgtLifts T outP X ws ρ c)[k]? = some (wordPerm T.σ ((outLettersC X ws c).take k) * permLift (outP c) ρ)
  | ρ, .comp f g, k, hk => by
      rw [show leafTgtLifts T outP X ws ρ (.comp f g) = leafTgtLifts T outP X ws ρ g from rfl,
        getElem?_leafTgtLifts hout ρ g k hk, hout (.comp f g), hout g]
      rfl
  | ρ, .tensor f g, k, hk => by
      have hl : (outLettersC X ws (.tensor f g)) = outLettersC X ws f ++ outLettersC X ws g := rfl
      have hlf := length_leafTgtLifts T outP X ws (permLift (outP g) ρ) f
      have hk' : k < (outLettersC X ws f).length + (outLettersC X ws g).length := by
        rw [hl, List.length_append] at hk; exact hk
      rw [show leafTgtLifts T outP X ws ρ (.tensor f g) =
        leafTgtLifts T outP X ws (permLift (outP g) ρ) f ++ leafTgtLifts T outP X ws ρ g from rfl,
        hout (.tensor f g), hl]
      by_cases h1 : k < (outLettersC X ws f).length
      · rw [List.getElem?_append_left (by rw [hlf]; omega), getElem?_leafTgtLifts hout _ f k h1,
          List.take_append_of_le_length (by omega)]
        simp only [permLift, hout f, hout g, wordPerm_append, mul_inv_rev, mul_assoc]
      · rw [List.getElem?_append_right (by rw [hlf]; omega), hlf,
          getElem?_leafTgtLifts hout ρ g (k - (outLettersC X ws f).length) (by omega), List.take_append,
          List.take_of_length_le (l := outLettersC X ws f) (by omega)]
        simp only [permLift, hout g, wordPerm_append, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  | _, .occ _, k, hk => by
      simp only [leafTgtLifts, List.getElem?_map, List.getElem?_range hk, Option.map_some]
  | _, .read _, k, hk => by
      simp only [leafTgtLifts, List.getElem?_map, List.getElem?_range hk, Option.map_some]
  | _, .select _, k, hk => by
      simp only [leafTgtLifts, List.getElem?_map, List.getElem?_range hk, Option.map_some]
  | _, .identity _, k, hk => by
      simp only [leafTgtLifts, List.getElem?_map, List.getElem?_range hk, Option.map_some]
  | _, .cup _, k, hk => by
      simp only [leafTgtLifts, List.getElem?_map, List.getElem?_range hk, Option.map_some]
  | _, .cap _, k, hk => by
      simp only [leafTgtLifts, List.getElem?_map, List.getElem?_range hk, Option.map_some]
  | _, .table _ _ _, k, hk => by
      simp only [leafTgtLifts, List.getElem?_map, List.getElem?_range hk, Option.map_some]

/-- **The lift of a letter of the source of a leaf** is the end of the lifts of its moves, from its lift in the source
of the whole expression, when the permutation of the input of every subterm is that of its letters. -/
theorem getElem?_leafSrcLifts (hin : ∀ s, inProgram s = wordPerm T.σ (inLettersC X ws s)) :
    ∀ (ρ : H) (c : CExpr R₀.signature) (vb : ℕ) (y : List (Fin d)) (k : ℕ), k < (inLettersC X ws c).length →
      (leafSrcLifts T inProgram outP X ws ρ c)[k]? = some (movesEnd (wordPerm T.σ ((inLettersC X ws c).take k) *
        permLift (inProgram c) ρ) (srcMovesL T code act inProgram outP X ws ρ c vb y k))
  | ρ, .comp f g, vb, y, k, hk => by
      rw [show leafSrcLifts T inProgram outP X ws ρ (.comp f g) = leafSrcLifts T inProgram outP X ws ρ f from rfl,
        getElem?_leafSrcLifts hin ρ f vb y k hk, hin (.comp f g), hin f]
      rfl
  | ρ, .tensor f g, vb, y, k, hk => by
      have hl : (inLettersC X ws (.tensor f g)) = inLettersC X ws f ++ inLettersC X ws g := rfl
      have hlf := length_leafSrcLifts T inProgram outP X ws (permLift (outP g) ρ) f
      have hfl : (inLettersC X ws f).length = inLen ws f := length_inLettersC X ws f
      rw [show leafSrcLifts T inProgram outP X ws ρ (.tensor f g) =
        leafSrcLifts T inProgram outP X ws (permLift (outP g) ρ) f ++ leafSrcLifts T inProgram outP X ws ρ g from rfl]
      rw [hl] at hk
      by_cases h1 : k < inLen ws f
      · rw [List.getElem?_append_left (by omega), getElem?_leafSrcLifts hin _ f vb y k (by omega)]
        simp only [srcMovesL, h1, ite_true, movesEnd]
      · have hk' : k < (inLettersC X ws f).length + (inLettersC X ws g).length := by
          rw [List.length_append] at hk; exact hk
        rw [List.getElem?_append_right (by rw [hlf]; omega), hlf, hfl,
          getElem?_leafSrcLifts hin ρ g (vb + nVars f) y (k - inLen ws f) (by omega)]
        simp only [srcMovesL, h1, ite_false]
        congr 2
        rw [hl, List.take_append, List.take_of_length_le (l := inLettersC X ws f) (by omega), wordPerm_append, hfl]
        simp only [permLift, hin (.tensor f g), hin g, hl, wordPerm_append, mul_inv_rev, mul_assoc,
          mul_inv_cancel_left]
  | _, .occ _, _, _, k, hk => by
      simp only [leafSrcLifts, List.getElem?_map, List.getElem?_range hk, Option.map_some, srcMovesL, movesEnd]
  | _, .read _, _, _, k, hk => by
      simp only [leafSrcLifts, List.getElem?_map, List.getElem?_range hk, Option.map_some, srcMovesL, movesEnd]
  | _, .select _, _, _, k, hk => by
      simp only [leafSrcLifts, List.getElem?_map, List.getElem?_range hk, Option.map_some, srcMovesL, movesEnd]
  | _, .identity _, _, _, k, hk => by
      simp only [leafSrcLifts, List.getElem?_map, List.getElem?_range hk, Option.map_some, srcMovesL, movesEnd]
  | _, .cup _, _, _, k, hk => by
      simp only [leafSrcLifts, List.getElem?_map, List.getElem?_range hk, Option.map_some, srcMovesL, movesEnd]
  | _, .cap _, _, _, k, hk => by
      simp only [leafSrcLifts, List.getElem?_map, List.getElem?_range hk, Option.map_some, srcMovesL, movesEnd]
  | _, .table _ _ _, _, _, k, hk => by
      simp only [leafSrcLifts, List.getElem?_map, List.getElem?_range hk, Option.map_some, srcMovesL, movesEnd]

/-! ## The composites of an expression -/

/-- **The composites of an expression** at a right lift, in the order of `compPairs`: for each, its right lift, its
two arms, the first variable and the first leaf. -/
def compInfo : H → CExpr R₀.signature → ℕ → ℕ → List (H × CExpr R₀.signature × CExpr R₀.signature × ℕ × ℕ)
  | ρ, .comp f g, vb, o => (ρ, f, g, vb, o) :: (compInfo ρ f vb o ++ compInfo ρ g (vb + nVars f) (o + leafCount f))
  | ρ, .tensor f g, vb, o => compInfo (permLift (outP g) ρ) f vb o ++ compInfo ρ g (vb + nVars f) (o + leafCount f)
  | _, _, _, _ => []

/-- **The letters of the composites** are those of their arms. -/
theorem compPairs_eq_compInfo : ∀ (ρ : H) (c : CExpr R₀.signature) (vb o : ℕ),
    compPairs ws c o = (compInfo (outP := outP) ρ c vb o).map fun e =>
      ((runTgt ws e.2.1 e.2.2.2.2).map Prod.fst, (runSrc ws e.2.2.1 (e.2.2.2.2 + leafCount e.2.1)).map Prod.fst)
  | ρ, .comp f g, vb, o => by
      simp only [compPairs, compInfo, List.map_cons, List.map_append,
        ← compPairs_eq_compInfo ρ f vb o, ← compPairs_eq_compInfo ρ g (vb + nVars f) (o + leafCount f)]
  | ρ, .tensor f g, vb, o => by
      simp only [compPairs, compInfo, List.map_append,
        ← compPairs_eq_compInfo _ f vb o, ← compPairs_eq_compInfo ρ g (vb + nVars f) (o + leafCount f)]
  | _, .occ _, _, _ => rfl
  | _, .read _, _, _ => rfl
  | _, .select _, _, _ => rfl
  | _, .identity _, _, _ => rfl
  | _, .cup _, _, _ => rfl
  | _, .cap _, _, _ => rfl
  | _, .table _ _ _, _, _ => rfl

/-- **The moves of the composites** are the moves of the sources of their second arms. -/
theorem compMoves_eq_compInfo : ∀ (ρ : H) (c : CExpr R₀.signature) (vb : ℕ) (y : List (Fin d)) (o : ℕ),
    compMoves T code act inProgram outP X ws ρ c vb y = (compInfo (outP := outP) ρ c vb o).map fun e k =>
      srcMoves T code act inProgram outP X ws e.1 e.2.2.1 (e.2.2.2.1 + nVars e.2.1) y k
  | ρ, .comp f g, vb, y, o => by
      simp only [compMoves, compInfo, List.map_cons, List.map_append,
        ← compMoves_eq_compInfo ρ f vb y o, ← compMoves_eq_compInfo ρ g (vb + nVars f) y (o + leafCount f)]
  | ρ, .tensor f g, vb, y, o => by
      simp only [compMoves, compInfo, List.map_append,
        ← compMoves_eq_compInfo _ f vb y o, ← compMoves_eq_compInfo ρ g (vb + nVars f) y (o + leafCount f)]
  | _, .occ _, _, _, _ => rfl
  | _, .read _, _, _, _ => rfl
  | _, .select _, _, _, _ => rfl
  | _, .identity _, _, _, _ => rfl
  | _, .cup _, _, _, _ => rfl
  | _, .cap _, _, _, _ => rfl
  | _, .table _ _ _, _, _, _ => rfl

/-- **The leaves of an expression with their right lifts**, in the order of `leavesFrom`. -/
def leafInfo : H → CExpr R₀.signature → ℕ → List (ℕ × CExpr R₀.signature × H)
  | ρ, .comp f g, o => leafInfo ρ f o ++ leafInfo ρ g (o + leafCount f)
  | ρ, .tensor f g, o => leafInfo (permLift (outP g) ρ) f o ++ leafInfo ρ g (o + leafCount f)
  | ρ, c, o => [(o, c, ρ)]

theorem leavesFrom_eq_leafInfo : ∀ (ρ : H) (c : CExpr R₀.signature) (o : ℕ),
    leavesFrom c o = (leafInfo (outP := outP) ρ c o).map fun e => (e.1, e.2.1)
  | ρ, .comp f g, o => by
      simp only [leavesFrom, leafInfo, List.map_append, ← leavesFrom_eq_leafInfo ρ f o,
        ← leavesFrom_eq_leafInfo ρ g (o + leafCount f)]
  | ρ, .tensor f g, o => by
      simp only [leavesFrom, leafInfo, List.map_append, ← leavesFrom_eq_leafInfo _ f o,
        ← leavesFrom_eq_leafInfo ρ g (o + leafCount f)]
  | _, .occ _, _ => rfl
  | _, .read _, _ => rfl
  | _, .select _, _ => rfl
  | _, .identity _, _ => rfl
  | _, .cup _, _ => rfl
  | _, .cap _, _ => rfl
  | _, .table _ _ _, _ => rfl

/-! ## The typed letters of the letters of the leaves -/

theorem length_runTgt_outL : ∀ (c : CExpr R₀.signature) (o : ℕ), (runTgt ws c o).length = (outLettersC X ws c).length
  | .occ _, _ => by simp [runTgt, outLettersC]
  | .read _, _ => rfl
  | .select _, _ => by simp [runTgt, outLettersC]
  | .table _ _ _, _ => by simp [runTgt, outLettersC]
  | .identity _, _ => by simp [runTgt, outLettersC, lettersAt]
  | .cup _, _ => by simp [runTgt, outLettersC, lettersAt, SymPlGH.Record.Direct.length_dualWord]
  | .cap _, _ => rfl
  | .comp _ g, o => length_runTgt_outL g _
  | .tensor f g, o => by simp [runTgt, outLettersC, length_runTgt_outL f, length_runTgt_outL g]

theorem length_runSrc_inL (c : CExpr R₀.signature) (o : ℕ) : (runSrc ws c o).length = (inLettersC X ws c).length := by
  rw [length_runSrc, length_inLettersC]

variable (T inProgram outP X ws) in
/-- **A typed letter of a letter of a leaf**: the letter `x` stands at the place `k` of the source or of the target of
a leaf, whose typed word at its lift has `a` at `k`. -/
def LeafEntry (ρ : H) (c : CExpr R₀.signature) (o : ℕ) (x : ℕ × ℕ) (a : Fin RT.letters) : Prop :=
  ∃ e ∈ (leafInfo (outP := outP) ρ c o : List (ℕ × CExpr R₀.signature × H)), ∃ k : ℕ,
    (((runSrc ws e.2.1 e.1)[k]?).map Prod.fst = some x ∧
      (T.word (inLettersC X ws e.2.1) (permLift (inProgram e.2.1) e.2.2))[k]? = some a) ∨
    (((runTgt ws e.2.1 e.1)[k]?).map Prod.fst = some x ∧
      (T.word (outLettersC X ws e.2.1) (permLift (outP e.2.1) e.2.2))[k]? = some a)

theorem LeafEntry.mono {ρ ρ' : H} {c c' : CExpr R₀.signature} {o o' : ℕ}
    (hsub : ∀ e ∈ leafInfo (outP := outP) ρ c o, e ∈ leafInfo (outP := outP) ρ' c' o') {x : ℕ × ℕ}
    {a : Fin RT.letters} (h : LeafEntry T inProgram outP X ws ρ c o x a) :
    LeafEntry T inProgram outP X ws ρ' c' o' x a := by
  obtain ⟨e, he, k, hk⟩ := h
  exact ⟨e, hsub e he, k, hk⟩

/-- **The typed letters of the target of an expression are typed letters of its leaves**, when the permutation of
the output of every subterm is that of its letters. -/
theorem leafEntry_tgt (hout : ∀ s, outP s = wordPerm T.σ (outLettersC X ws s)) :
    ∀ (ρ : H) (c : CExpr R₀.signature) (o k : ℕ) {x : ℕ × ℕ} {a : Fin RT.letters},
      ((runTgt ws c o)[k]?).map Prod.fst = some x →
      (T.word (outLettersC X ws c) (permLift (outP c) ρ))[k]? = some a →
      LeafEntry T inProgram outP X ws ρ c o x a
  | ρ, .comp f g, o, k, x, a, hx, ha => by
      have ha' : (T.word (outLettersC X ws g) (permLift (outP g) ρ))[k]? = some a := by
        rw [hout g]
        rw [show outLettersC X ws (.comp f g) = outLettersC X ws g from rfl, hout (.comp f g),
          show outLettersC X ws (.comp f g) = outLettersC X ws g from rfl] at ha
        exact ha
      have h := leafEntry_tgt hout ρ g (o + leafCount f) k hx ha'
      exact LeafEntry.mono (fun e he => by simp only [leafInfo, List.mem_append]; exact Or.inr he) h
  | ρ, .tensor f g, o, k, x, a, hx, ha => by
      have hl : outLettersC X ws (.tensor f g) = outLettersC X ws f ++ outLettersC X ws g := rfl
      have hrl := length_runTgt_outL (X := X) (ws := ws) f o
      have hwl := LiftedLetters.length_word T (outLettersC X ws f)
      rw [hout (.tensor f g), hl, wordPerm_append, T.word_append] at ha
      change ((runTgt ws f o ++ runTgt ws g (o + leafCount f))[k]?).map Prod.fst = some x at hx
      by_cases h1 : k < (outLettersC X ws f).length
      · rw [List.getElem?_append_left (by omega)] at hx
        rw [List.getElem?_append_left (by rw [hwl]; omega)] at ha
        have ha' : (T.word (outLettersC X ws f) (permLift (outP f) (permLift (outP g) ρ)))[k]? = some a := by
          rw [hout f, hout g]
          simpa only [permLift, mul_inv_rev, mul_assoc] using ha
        exact LeafEntry.mono (fun e he => by simp only [leafInfo, List.mem_append]; exact Or.inl he)
          (leafEntry_tgt hout _ f o k hx ha')
      · rw [List.getElem?_append_right (by omega), hrl] at hx
        rw [List.getElem?_append_right (by rw [hwl]; omega), hwl] at ha
        have ha' : (T.word (outLettersC X ws g) (permLift (outP g) ρ))[k - (outLettersC X ws f).length]? = some a := by
          rw [hout g]
          simpa only [permLift, mul_inv_rev, mul_assoc, mul_inv_cancel_left] using ha
        exact LeafEntry.mono (fun e he => by simp only [leafInfo, List.mem_append]; exact Or.inr he)
          (leafEntry_tgt hout ρ g _ _ hx ha')
  | _, .occ _, o, k, x, a, hx, ha => ⟨_, List.mem_singleton_self _, k, Or.inr ⟨hx, ha⟩⟩
  | _, .read _, o, k, x, a, hx, ha => ⟨_, List.mem_singleton_self _, k, Or.inr ⟨hx, ha⟩⟩
  | _, .select _, o, k, x, a, hx, ha => ⟨_, List.mem_singleton_self _, k, Or.inr ⟨hx, ha⟩⟩
  | _, .identity _, o, k, x, a, hx, ha => ⟨_, List.mem_singleton_self _, k, Or.inr ⟨hx, ha⟩⟩
  | _, .cup _, o, k, x, a, hx, ha => ⟨_, List.mem_singleton_self _, k, Or.inr ⟨hx, ha⟩⟩
  | _, .cap _, o, k, x, a, hx, ha => ⟨_, List.mem_singleton_self _, k, Or.inr ⟨hx, ha⟩⟩
  | _, .table _ _ _, o, k, x, a, hx, ha => ⟨_, List.mem_singleton_self _, k, Or.inr ⟨hx, ha⟩⟩

/-- **The typed letter at the end of the moves of a letter of the source of an expression is a typed letter of the
leaf that reads it**, when the permutation of the input of every subterm is that of its letters. -/
theorem leafEntry_src (hin : ∀ s, inProgram s = wordPerm T.σ (inLettersC X ws s)) :
    ∀ (ρ : H) (c : CExpr R₀.signature) (o vb : ℕ) (y : List (Fin d)) (k : ℕ) {x : ℕ × ℕ} {a : Fin R₀.letters},
      ((runSrc ws c o)[k]?).map Prod.fst = some x → (inLettersC X ws c)[k]? = some a →
      LeafEntry T inProgram outP X ws ρ c o x (T.lo (movesEnd (wordPerm T.σ ((inLettersC X ws c).take k) *
        permLift (inProgram c) ρ) (srcMovesL T code act inProgram outP X ws ρ c vb y k)) a)
  | ρ, .comp f g, o, vb, y, k, x, a, hx, ha => by
      have h := leafEntry_src hin ρ f o vb y k hx ha
      rw [show srcMovesL T code act inProgram outP X ws ρ (.comp f g) vb y k = srcMovesL T code act inProgram outP X ws ρ f vb y k
        from rfl, show inLettersC X ws (.comp f g) = inLettersC X ws f from rfl, hin (.comp f g),
        show inLettersC X ws (.comp f g) = inLettersC X ws f from rfl, ← hin f]
      exact LeafEntry.mono (fun e he => by simp only [leafInfo, List.mem_append]; exact Or.inl he) h
  | ρ, .tensor f g, o, vb, y, k, x, a, hx, ha => by
      have hl : inLettersC X ws (.tensor f g) = inLettersC X ws f ++ inLettersC X ws g := rfl
      have hrl := length_runSrc_inL (X := X) (ws := ws) f o
      have hfl : (inLettersC X ws f).length = inLen ws f := length_inLettersC X ws f
      change ((runSrc ws f o ++ runSrc ws g (o + leafCount f))[k]?).map Prod.fst = some x at hx
      rw [hl] at ha
      by_cases h1 : k < inLen ws f
      · rw [List.getElem?_append_left (by omega)] at hx ha
        have h := leafEntry_src hin (permLift (outP g) ρ) f o vb y k hx ha
        simp only [srcMovesL, h1, ite_true, movesEnd]
        exact LeafEntry.mono (fun e he => by simp only [leafInfo, List.mem_append]; exact Or.inl he) h
      · rw [List.getElem?_append_right (by omega), hrl, hfl] at hx
        rw [List.getElem?_append_right (by omega), hfl] at ha
        have h := leafEntry_src hin ρ g (o + leafCount f) (vb + nVars f) y (k - inLen ws f) hx ha
        simp only [srcMovesL, h1, ite_false]
        have e : wordPerm T.σ ((inLettersC X ws (.tensor f g)).take k) * permLift (inProgram (.tensor f g)) ρ =
            wordPerm T.σ ((inLettersC X ws g).take (k - inLen ws f)) * permLift (inProgram g) ρ := by
          rw [hl, List.take_append, List.take_of_length_le (l := inLettersC X ws f) (by omega), wordPerm_append, hfl]
          simp only [permLift, hin (.tensor f g), hin g, hl, wordPerm_append, mul_inv_rev, mul_assoc,
            mul_inv_cancel_left]
        rw [e]
        exact LeafEntry.mono (fun e he => by simp only [leafInfo, List.mem_append]; exact Or.inr he) h
  | ρ, .occ _, o, _, _, k, x, a, hx, ha => ⟨_, List.mem_singleton_self _, k, Or.inl ⟨hx, by
      rw [getElem?_word, ha]; rfl⟩⟩
  | ρ, .read _, o, _, _, k, x, a, hx, ha => ⟨_, List.mem_singleton_self _, k, Or.inl ⟨hx, by
      rw [getElem?_word, ha]; rfl⟩⟩
  | ρ, .select _, o, _, _, k, x, a, hx, ha => ⟨_, List.mem_singleton_self _, k, Or.inl ⟨hx, by
      rw [getElem?_word, ha]; rfl⟩⟩
  | ρ, .identity _, o, _, _, k, x, a, hx, ha => ⟨_, List.mem_singleton_self _, k, Or.inl ⟨hx, by
      rw [getElem?_word, ha]; rfl⟩⟩
  | ρ, .cup _, o, _, _, k, x, a, hx, ha => ⟨_, List.mem_singleton_self _, k, Or.inl ⟨hx, by
      rw [getElem?_word, ha]; rfl⟩⟩
  | ρ, .cap _, o, _, _, k, x, a, hx, ha => ⟨_, List.mem_singleton_self _, k, Or.inl ⟨hx, by
      rw [getElem?_word, ha]; rfl⟩⟩
  | ρ, .table _ _ _, o, _, _, k, x, a, hx, ha => ⟨_, List.mem_singleton_self _, k, Or.inl ⟨hx, by
      rw [getElem?_word, ha]; rfl⟩⟩

/-- **The leaves of the arms of a composite are leaves of the expression.** -/
theorem leafInfo_arms_sub : ∀ (ρ : H) (c : CExpr R₀.signature) (vb o : ℕ),
    ∀ e ∈ compInfo (outP := outP) ρ c vb o,
      (∀ l ∈ leafInfo (outP := outP) e.1 e.2.1 e.2.2.2.2, l ∈ leafInfo (outP := outP) ρ c o) ∧
      (∀ l ∈ leafInfo (outP := outP) e.1 e.2.2.1 (e.2.2.2.2 + leafCount e.2.1), l ∈ leafInfo (outP := outP) ρ c o)
  | ρ, .comp f g, vb, o, e, he => by
      simp only [compInfo, List.mem_cons, List.mem_append] at he
      rcases he with rfl | he | he
      · exact ⟨fun l hl => by simp only [leafInfo, List.mem_append]; exact Or.inl hl,
          fun l hl => by simp only [leafInfo, List.mem_append]; exact Or.inr hl⟩
      · obtain ⟨h1, h2⟩ := leafInfo_arms_sub ρ f vb o e he
        exact ⟨fun l hl => by simp only [leafInfo, List.mem_append]; exact Or.inl (h1 l hl),
          fun l hl => by simp only [leafInfo, List.mem_append]; exact Or.inl (h2 l hl)⟩
      · obtain ⟨h1, h2⟩ := leafInfo_arms_sub ρ g _ _ e he
        exact ⟨fun l hl => by simp only [leafInfo, List.mem_append]; exact Or.inr (h1 l hl),
          fun l hl => by simp only [leafInfo, List.mem_append]; exact Or.inr (h2 l hl)⟩
  | ρ, .tensor f g, vb, o, e, he => by
      simp only [compInfo, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨h1, h2⟩ := leafInfo_arms_sub _ f vb o e he
        exact ⟨fun l hl => by simp only [leafInfo, List.mem_append]; exact Or.inl (h1 l hl),
          fun l hl => by simp only [leafInfo, List.mem_append]; exact Or.inl (h2 l hl)⟩
      · obtain ⟨h1, h2⟩ := leafInfo_arms_sub ρ g _ _ e he
        exact ⟨fun l hl => by simp only [leafInfo, List.mem_append]; exact Or.inr (h1 l hl),
          fun l hl => by simp only [leafInfo, List.mem_append]; exact Or.inr (h2 l hl)⟩
  | _, .occ _, _, _, e, he => by simp [compInfo] at he
  | _, .read _, _, _, e, he => by simp [compInfo] at he
  | _, .select _, _, _, e, he => by simp [compInfo] at he
  | _, .identity _, _, _, e, he => by simp [compInfo] at he
  | _, .cup _, _, _, e, he => by simp [compInfo] at he
  | _, .cap _, _, _, e, he => by simp [compInfo] at he
  | _, .table _ _ _, _, _, e, he => by simp [compInfo] at he

/-! ## One leaf at each index -/

theorem leafInfo_range : ∀ (ρ : H) (c : CExpr R₀.signature) (o : ℕ), ∀ e ∈ leafInfo (outP := outP) ρ c o,
    o ≤ e.1 ∧ e.1 < o + leafCount c ∧ leafCount e.2.1 = 1 ∧ (∀ f g, e.2.1 ≠ .comp f g) ∧ (∀ f g, e.2.1 ≠ .tensor f g)
  | ρ, .comp f g, o, e, he => by
      simp only [leafInfo, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨h1, h2, h3⟩ := leafInfo_range ρ f o e he
        exact ⟨h1, by simp only [leafCount]; omega, h3⟩
      · obtain ⟨h1, h2, h3⟩ := leafInfo_range ρ g _ e he
        exact ⟨by omega, by simp only [leafCount]; omega, h3⟩
  | ρ, .tensor f g, o, e, he => by
      simp only [leafInfo, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨h1, h2, h3⟩ := leafInfo_range _ f o e he
        exact ⟨h1, by simp only [leafCount]; omega, h3⟩
      · obtain ⟨h1, h2, h3⟩ := leafInfo_range ρ g _ e he
        exact ⟨by omega, by simp only [leafCount]; omega, h3⟩
  | _, .occ _, o, e, he => by
      simp only [leafInfo, List.mem_singleton] at he; subst he; simp [leafCount]
  | _, .read _, o, e, he => by
      simp only [leafInfo, List.mem_singleton] at he; subst he; simp [leafCount]
  | _, .select _, o, e, he => by
      simp only [leafInfo, List.mem_singleton] at he; subst he; simp [leafCount]
  | _, .identity _, o, e, he => by
      simp only [leafInfo, List.mem_singleton] at he; subst he; simp [leafCount]
  | _, .cup _, o, e, he => by
      simp only [leafInfo, List.mem_singleton] at he; subst he; simp [leafCount]
  | _, .cap _, o, e, he => by
      simp only [leafInfo, List.mem_singleton] at he; subst he; simp [leafCount]
  | _, .table _ _ _, o, e, he => by
      simp only [leafInfo, List.mem_singleton] at he; subst he; simp [leafCount]

/-- **One leaf at each index.** -/
theorem leafInfo_unique : ∀ (ρ : H) (c : CExpr R₀.signature) (o : ℕ) (e e' : ℕ × CExpr R₀.signature × H),
    e ∈ leafInfo (outP := outP) ρ c o → e' ∈ leafInfo (outP := outP) ρ c o → e.1 = e'.1 → e = e'
  | ρ, .comp f g, o, e, e', he, he', h => by
      simp only [leafInfo, List.mem_append] at he he'
      rcases he with he | he <;> rcases he' with he' | he'
      · exact leafInfo_unique ρ f o e e' he he' h
      · have := (leafInfo_range ρ f o e he).2.1; have := (leafInfo_range ρ g _ e' he').1; omega
      · have := (leafInfo_range ρ g _ e he).1; have := (leafInfo_range ρ f o e' he').2.1; omega
      · exact leafInfo_unique ρ g _ e e' he he' h
  | ρ, .tensor f g, o, e, e', he, he', h => by
      simp only [leafInfo, List.mem_append] at he he'
      rcases he with he | he <;> rcases he' with he' | he'
      · exact leafInfo_unique _ f o e e' he he' h
      · have := (leafInfo_range _ f o e he).2.1; have := (leafInfo_range ρ g _ e' he').1; omega
      · have := (leafInfo_range ρ g _ e he).1; have := (leafInfo_range _ f o e' he').2.1; omega
      · exact leafInfo_unique ρ g _ e e' he he' h
  | _, .occ _, _, e, e', he, he', _ => by
      simp only [leafInfo, List.mem_singleton] at he he'; rw [he, he']
  | _, .read _, _, e, e', he, he', _ => by
      simp only [leafInfo, List.mem_singleton] at he he'; rw [he, he']
  | _, .select _, _, e, e', he, he', _ => by
      simp only [leafInfo, List.mem_singleton] at he he'; rw [he, he']
  | _, .identity _, _, e, e', he, he', _ => by
      simp only [leafInfo, List.mem_singleton] at he he'; rw [he, he']
  | _, .cup _, _, e, e', he, he', _ => by
      simp only [leafInfo, List.mem_singleton] at he he'; rw [he, he']
  | _, .cap _, _, e, e', he, he', _ => by
      simp only [leafInfo, List.mem_singleton] at he he'; rw [he, he']
  | _, .table _ _ _, _, e, e', he, he', _ => by
      simp only [leafInfo, List.mem_singleton] at he he'; rw [he, he']

end SymPlGH.Paper.Section14Record
