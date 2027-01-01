module

public import SymPlGH.Even.Direct.TD.TDOracleMix

/-!
# The typed oracle table of the route holds the typed oracle at the lifts of the turn coordinates

Lemma 14.37, at the typed datum (Lemmas 14.24, 14.34 and 14.37). The readers of the enlarged
leaf of an island sit, for every target letter of permutation `π`, at `m, π m, π m, m`, `m` running along the target
word from the left lift of the output (`readLifts_leafFold`); the first letters of its blocks of four are its target
letters (`leafFirsts_blocks`), and the permutations of the letters of a value whose references have at most one letter
are read off its tokens (`valuePerms_tokens`).

So where every word node of an expression has at its turn coordinates either the lifts of an island leaf from its left
lift (at a leaf label) or the running lifts of the letters of its value from its left lift (`RouteNodeLifts`), the typed
oracle table of the route at the left lifts of the word nodes (`wordLeftOffsets`) and their leaf flags
(`wordLeafFlags`) holds at every offset the typed oracle at the lifts of the turn coordinates (`otAt_tdOTabMix_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (DecoTok Tok)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The readers of an island leaf -/

section Leaf

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H)

/-- **The readers of the enlarged leaf of an island** (Lemma 14.37): when the rail letters have the trivial permutation,
the dual letters the inverse permutations, the read cup and the read cap of a letter read at a right lift `ρ` at `ρ`
and after the letter, and the rail coupons and the cap of the rail have no readers, the readers of every target letter
`y` sit at `m, π m, π m, m` with `π` the permutation of `y` and `m` running along the target word from the left lift
of the output (`leafLiftsL`). -/
theorem readLifts_leafFold (lo : Letter → Fin R₀.letters) (A : ℕ)
    (rot : ∀ z : Letter, OExpr R₀.signature [lo z, lo (A, true)] [lo (A, true), lo z])
    (cup : ∀ b : Letter, OExpr R₀.signature [] [lo b, lo (dualLetter b)])
    (cap : ∀ b : Letter, OExpr R₀.signature [lo (dualLetter b), lo b] [])
    (railCap : OExpr R₀.signature [lo (A, true), lo (A, false)] [])
    (hA : T.σ (lo (A, true)) = 1) (hA' : T.σ (lo (A, false)) = 1)
    (hmate : ∀ y, T.σ (lo (dualLetter y)) = (T.σ (lo y))⁻¹)
    (hcup : ∀ b ρ, T.readLifts ρ (cup b) = [ρ, T.σ (lo b) * ρ])
    (hcap : ∀ b ρ, T.readLifts ρ (cap b) = [ρ, T.σ (lo (dualLetter b)) * ρ])
    (hrot : ∀ z ρ, T.readLifts ρ (rot z) = []) (hrail : ∀ ρ, T.readLifts ρ railCap = []) :
    ∀ (Z : Word) (ρ : H), T.readLifts ρ (leafFold lo A rot cup cap railCap Z) =
      leafLiftsL (leftLift T.σ (Z.map lo) ρ) (Z.map fun y => T.σ (lo y))
  | [], ρ => by
      change T.readLifts ρ railCap = _
      rw [hrail]
      rfl
  | y :: Z, ρ => by
      have ih := readLifts_leafFold lo A rot cup cap railCap hA hA' hmate hcup hcap hrot hrail Z ρ
      simp only [leafFold, leftPass, LiftedLetters.readLifts, hcup, hcap, hrot, ih, List.nil_append,
        List.append_nil, List.map_cons, leafLiftsL]
      have e1 : leftLift T.σ (Z.map lo ++ [lo (A, false)]) ρ = leftLift T.σ (Z.map lo) ρ := by
        simp [leftLift, wordPerm_append, hA']
      have e2 : leftLift T.σ [lo (A, true), lo y] (leftLift T.σ (Z.map lo) ρ) =
          leftLift T.σ (lo y :: Z.map lo) ρ := by
        simp [leftLift, hA, mul_assoc]
      have e3 : T.σ (lo y) * leftLift T.σ (lo y :: Z.map lo) ρ = leftLift T.σ (Z.map lo) ρ := by
        simp [leftLift, mul_assoc]
      have e4 : T.σ (lo (dualLetter y)) * leftLift T.σ (Z.map lo) ρ = leftLift T.σ (lo y :: Z.map lo) ρ := by
        simp [leftLift, hmate, mul_assoc]
      rw [e1, e2, e4, e3]
      rfl

/-- The leaf firsts of a list of four entries and more start with the first entry. -/
theorem leafFirsts_cons4 (x₀ x₁ x₂ x₃ : H) (rest : List H) :
    leafFirsts (x₀ :: x₁ :: x₂ :: x₃ :: rest) = x₀ :: leafFirsts rest := by
  unfold leafFirsts
  rw [show ((x₀ :: x₁ :: x₂ :: x₃ :: rest).length + 3) / 4 = (rest.length + 3) / 4 + 1 by
    simp only [List.length_cons]
    omega, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1

/-- **The first entries of blocks of four are the first entries of the blocks.** -/
theorem leafFirsts_blocks {β : Type} (a b c e : β → H) :
    ∀ Z : List β, leafFirsts (Z.flatMap fun y => [a y, b y, c y, e y]) = Z.map a
  | [] => by simp [leafFirsts]
  | y :: Z => by
      rw [List.flatMap_cons, show [a y, b y, c y, e y] ++ Z.flatMap (fun y => [a y, b y, c y, e y]) =
        a y :: b y :: c y :: e y :: Z.flatMap (fun y => [a y, b y, c y, e y]) from rfl, leafFirsts_cons4,
        leafFirsts_blocks a b c e Z, List.map_cons]

end Leaf

/-! ## The permutations of the letters of a value -/

section Perms

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (P : DecoProgram)

/-- **The permutations of the letters of a value whose references have at most one letter are read off its
tokens.** -/
theorem valuePerms_tokens : ∀ σs : DecoSel R₀ RT.Perms, RefsOneLetter P σs →
    valuePerms T lo P σs.tokens = (decoSelLetters lo P σs).map T.σ
  | .lit s, _ => by simp [valuePerms, tokPerms, DecoSel.tokens, decoSelLetters]
  | .ref j g b, h => by
      have h' : (decoWordAt P j b).length ≤ 1 := h
      simp only [valuePerms, DecoSel.tokens, List.flatMap_cons, List.flatMap_nil, List.append_nil, tokPerms,
        tokLen, decoSelLetters]
      rcases hw : decoWordAt P j b with _ | ⟨t, w⟩
      · simp
      · rw [hw] at h'
        have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at h'; omega)
        subst hw0
        simp [tokPerm, hw]
  | .cat x y, h => by
      have hx := valuePerms_tokens x h.1
      have hy := valuePerms_tokens y h.2
      simp only [valuePerms] at hx hy ⊢
      simp [DecoSel.tokens, List.flatMap_append, hx, hy, decoSelLetters, tokPerms]
  | .dupRef _ _ _ _, _ => by simp [valuePerms, tokPerms, DecoSel.tokens, decoSelLetters]

end Perms

/-! ## The typed oracle table of the route -/

section Table

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ) (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (P : DecoProgram) (turns : List (ℕ × DecoSel R₀ ℕ)) (val : ℕ → RT.Perms) (isLeaf : ℕ → Bool)

omit [Group H] [Fintype H] in
/-- **The leaf flag of a word node**: at a table node of a leaf label. -/
def leafFlagOf (isLeaf : ℕ → Bool) : CExpr R₀.signature → Bool
  | .table l _ _ => isLeaf l
  | _ => false

omit [Fintype H] in
/-- **The lifts of the turn coordinates of a word node of the route** read at a right lift: at an island leaf the
lifts of the leaf from the left lift of the node along the first letters of the blocks of its value, at every other
word node the running lifts of the letters of its value from the left lift of the node. -/
def RouteNodeLifts (ρ : H) (J : CExpr R₀.signature) (off : ℕ) : Prop :=
  (leafFlagOf isLeaf J = true → nodeSlotLifts T X ws wp ρ J =
      leafLiftsL (leftLift T.σ (outLettersC X ws J) ρ)
        (leafFirsts (valuePerms T X.letterOf P (((turns.lookup off).getD (.lit [])).map val).tokens))) ∧
    (leafFlagOf isLeaf J = false →
      (nodeSlotLifts T X ws wp ρ J).take (decoSelLetters X.letterOf P ((turns.lookup off).getD (.lit []))).length =
        runLifts (leftLift T.σ (outLettersC X ws J) ρ)
          ((decoSelLetters X.letterOf P ((turns.lookup off).getD (.lit []))).map T.σ))

/-- Looking up mapped turns with default is mapping the lookup with default. -/
theorem lookup_map_val (off : ℕ) :
    ((turns.map fun p => (p.1, p.2.map val)).lookup off).getD (.lit []) =
      ((turns.lookup off).getD (.lit [])).map val := by
  rw [lookup_map_sel]
  cases turns.lookup off <;> rfl

/-- **At a word node of the route the typed oracle table holds the typed oracle at the lifts of the turn
coordinates.** -/
theorem otAt_tdOTabMix_node (lifts : List (List H)) (lefts : List H) (flags : List Bool) (ρ : H)
    (J : CExpr R₀.signature) (off : ℕ) (hJ : RouteNodeLifts T X ws wp P turns val isLeaf ρ J off)
    (hl : lifts.getD off [] = nodeSlotLifts T X ws wp ρ J)
    (hlam : lefts.getD off 1 = leftLift T.σ (outLettersC X ws J) ρ) (hf : flags.getD off false = leafFlagOf isLeaf J) :
    EvenProg.otAt (tdOTabMix T X.letterOf hreaders₀ P (turns.map fun p => (p.1, p.2.map val)) lefts flags) off =
      (tdOracleL T X.letterOf hreaders₀ P (tableOracle turns val) lifts off).tokens := by
  rw [otAt_tdOTabMix, lookup_map_val, hf, hlam]
  unfold tdOracleL tableOracle
  rw [hl]
  cases hfl : leafFlagOf isLeaf J
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [typedSelL_eq_typedSelZ T X.letterOf hreaders₀ P _ _ _ ?_]
    rw [decoSelLetters_map]
    exact hJ.2 hfl
  · simp only [↓reduceIte]
    rw [hJ.1 hfl]

omit [Fintype H] in
/-- There is one left word offset per word. -/
theorem length_wordLeftOffsets : ∀ c : CExpr R₀.signature, (wordLeftOffsets T X ws c).length = nWord c
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .occ _ => rfl
  | .read _ => rfl
  | .select _ => rfl
  | .comp f g => by
      simp only [wordLeftOffsets, List.length_append, length_wordLeftOffsets f, length_wordLeftOffsets g, nWord]
  | .tensor f g => by
      simp only [wordLeftOffsets, List.length_append, List.length_map, length_wordLeftOffsets f,
        length_wordLeftOffsets g, nWord]

omit [Group H] [Fintype H] in
/-- There is one leaf flag per word. -/
theorem length_wordLeafFlags : ∀ c : CExpr R₀.signature, (wordLeafFlags isLeaf c).length = nWord c
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .occ _ => rfl
  | .read _ => rfl
  | .select _ => rfl
  | .comp f g => by
      simp only [wordLeafFlags, List.length_append, length_wordLeafFlags f, length_wordLeafFlags g, nWord]
  | .tensor f g => by
      simp only [wordLeafFlags, List.length_append, length_wordLeafFlags f, length_wordLeafFlags g, nWord]

/-- **At every word node of an expression the typed oracle table holds the typed oracle at the lifts of the turn
coordinates**, the lists of the lifts of the turn coordinates, of the left lifts and of the leaf flags reading those of
the word nodes of the expression from the offset. -/
theorem otAt_tdOTabMix_eq (lifts : List (List H)) (lefts : List H) (flags : List Bool) :
    ∀ (c : CExpr R₀.signature) (ρ : H) (off : ℕ),
      (∀ k < nWord c, lifts.getD (off + k) [] = (slotLiftsC T X ws wp (EvenProg.outPC T X ws) ρ c).getD k []) →
      (∀ k < nWord c, lefts.getD (off + k) 1 = ((wordLeftOffsets T X ws c).map (· * ρ)).getD k 1) →
      (∀ k < nWord c, flags.getD (off + k) false = (wordLeafFlags isLeaf c).getD k false) →
      WordNodesFit T X ws (RouteNodeLifts T X ws wp P turns val isLeaf) ρ c off →
      ∀ k < nWord c,
        EvenProg.otAt (tdOTabMix T X.letterOf hreaders₀ P (turns.map fun p => (p.1, p.2.map val)) lefts flags)
            (off + k) =
          (tdOracleL T X.letterOf hreaders₀ P (tableOracle turns val) lifts (off + k)).tokens
  | .table l s t, ρ, off, hl, hlam, hf, hJ, k, hk => by
      obtain rfl : k = 0 := by simp only [nWord] at hk; omega
      refine otAt_tdOTabMix_node T X ws wp hreaders₀ P turns val isLeaf lifts lefts flags ρ _ off hJ ?_ ?_ ?_
      · simpa [slotLiftsC] using hl 0 (by simp [nWord])
      · simpa [wordLeftOffsets, leftLift] using hlam 0 (by simp [nWord])
      · simpa [wordLeafFlags, leafFlagOf] using hf 0 (by simp [nWord])
  | .identity q, ρ, off, hl, hlam, hf, hJ, k, hk => by
      obtain rfl : k = 0 := by simp only [nWord] at hk; omega
      refine otAt_tdOTabMix_node T X ws wp hreaders₀ P turns val isLeaf lifts lefts flags ρ _ off hJ ?_ ?_ ?_
      · simpa [slotLiftsC] using hl 0 (by simp [nWord])
      · simpa [wordLeftOffsets, leftLift] using hlam 0 (by simp [nWord])
      · simpa [wordLeafFlags, leafFlagOf] using hf 0 (by simp [nWord])
  | .cup q, ρ, off, hl, hlam, hf, hJ, k, hk => by
      obtain rfl : k = 0 := by simp only [nWord] at hk; omega
      refine otAt_tdOTabMix_node T X ws wp hreaders₀ P turns val isLeaf lifts lefts flags ρ _ off hJ ?_ ?_ ?_
      · simpa [slotLiftsC] using hl 0 (by simp [nWord])
      · simpa [wordLeftOffsets, leftLift] using hlam 0 (by simp [nWord])
      · simpa [wordLeafFlags, leafFlagOf] using hf 0 (by simp [nWord])
  | .cap q, ρ, off, hl, hlam, hf, hJ, k, hk => by
      obtain rfl : k = 0 := by simp only [nWord] at hk; omega
      refine otAt_tdOTabMix_node T X ws wp hreaders₀ P turns val isLeaf lifts lefts flags ρ _ off hJ ?_ ?_ ?_
      · simpa [slotLiftsC] using hl 0 (by simp [nWord])
      · simpa [wordLeftOffsets, leftLift] using hlam 0 (by simp [nWord])
      · simpa [wordLeafFlags, leafFlagOf] using hf 0 (by simp [nWord])
  | .occ _, _, _, _, _, _, _, k, hk => absurd hk (by simp [nWord])
  | .read _, _, _, _, _, _, _, k, hk => absurd hk (by simp [nWord])
  | .select _, _, _, _, _, _, _, k, hk => absurd hk (by simp [nWord])
  | .comp f g, ρ, off, hl, hlam, hf, hJ, k, hk => by
      have hk' : k < nWord f + nWord g := by simpa only [nWord] using hk
      by_cases hkf : k < nWord f
      · refine otAt_tdOTabMix_eq lifts lefts flags f ρ off (fun k' hk'' => ?_) (fun k' hk'' => ?_)
          (fun k' hk'' => ?_) hJ.1 k hkf
        · rw [hl k' (by simp only [nWord]; omega), slotLiftsC,
            List.getD_append _ _ _ _ (by rw [length_slotLiftsC]; exact hk'')]
        · rw [hlam k' (by simp only [nWord]; omega), wordLeftOffsets, List.map_append,
            List.getD_append _ _ _ _ (by rw [List.length_map, length_wordLeftOffsets]; exact hk'')]
        · rw [hf k' (by simp only [nWord]; omega), wordLeafFlags,
            List.getD_append _ _ _ _ (by rw [length_wordLeafFlags]; exact hk'')]
      · have h := otAt_tdOTabMix_eq lifts lefts flags g ρ (off + nWord f) (fun k' hk'' => ?_) (fun k' hk'' => ?_)
          (fun k' hk'' => ?_) hJ.2 (k - nWord f) (by omega)
        · rwa [show off + nWord f + (k - nWord f) = off + k by omega] at h
        · rw [Nat.add_assoc, hl (nWord f + k') (by simp only [nWord]; omega), slotLiftsC,
            List.getD_append_right _ _ _ _ (by rw [length_slotLiftsC]; omega), length_slotLiftsC,
            Nat.add_sub_cancel_left]
        · rw [Nat.add_assoc, hlam (nWord f + k') (by simp only [nWord]; omega), wordLeftOffsets, List.map_append,
            List.getD_append_right _ _ _ _ (by rw [List.length_map, length_wordLeftOffsets]; omega), List.length_map,
            length_wordLeftOffsets, Nat.add_sub_cancel_left]
        · rw [Nat.add_assoc, hf (nWord f + k') (by simp only [nWord]; omega), wordLeafFlags,
            List.getD_append_right _ _ _ _ (by rw [length_wordLeafFlags]; omega), length_wordLeafFlags,
            Nat.add_sub_cancel_left]
  | .tensor f g, ρ, off, hl, hlam, hf, hJ, k, hk => by
      have hk' : k < nWord f + nWord g := by simpa only [nWord] using hk
      by_cases hkf : k < nWord f
      · refine otAt_tdOTabMix_eq lifts lefts flags f _ off (fun k' hk'' => ?_) (fun k' hk'' => ?_)
          (fun k' hk'' => ?_) hJ.1 k hkf
        · rw [hl k' (by simp only [nWord]; omega), slotLiftsC,
            List.getD_append _ _ _ _ (by rw [length_slotLiftsC]; exact hk'')]
        · rw [hlam k' (by simp only [nWord]; omega), wordLeftOffsets, List.map_append,
            List.getD_append _ _ _ _ (by rw [List.length_map, List.length_map, length_wordLeftOffsets]; exact hk''),
            List.map_map]
          congr 1
          refine List.map_congr_left fun x _ => ?_
          simp [EvenProg.outPC, mul_assoc]
        · rw [hf k' (by simp only [nWord]; omega), wordLeafFlags,
            List.getD_append _ _ _ _ (by rw [length_wordLeafFlags]; exact hk'')]
      · have h := otAt_tdOTabMix_eq lifts lefts flags g ρ (off + nWord f) (fun k' hk'' => ?_) (fun k' hk'' => ?_)
          (fun k' hk'' => ?_) hJ.2 (k - nWord f) (by omega)
        · rwa [show off + nWord f + (k - nWord f) = off + k by omega] at h
        · rw [Nat.add_assoc, hl (nWord f + k') (by simp only [nWord]; omega), slotLiftsC,
            List.getD_append_right _ _ _ _ (by rw [length_slotLiftsC]; omega), length_slotLiftsC,
            Nat.add_sub_cancel_left]
        · rw [Nat.add_assoc, hlam (nWord f + k') (by simp only [nWord]; omega), wordLeftOffsets, List.map_append,
            List.getD_append_right _ _ _ _ (by rw [List.length_map, List.length_map, length_wordLeftOffsets]; omega),
            List.length_map, List.length_map, length_wordLeftOffsets, Nat.add_sub_cancel_left]
        · rw [Nat.add_assoc, hf (nWord f + k') (by simp only [nWord]; omega), wordLeafFlags,
            List.getD_append_right _ _ _ _ (by rw [length_wordLeafFlags]; omega), length_wordLeafFlags,
            Nat.add_sub_cancel_left]

/-- **The typed oracle table of the route holds the typed oracle at the lifts of the turn coordinates** at every
offset of a word node (Lemma 14.37 at the typed datum), at the left lifts of the word nodes from the root lift
`1` and
their leaf flags, when every word node has the lifts of its turn coordinates of the route (`RouteNodeLifts`). -/
theorem otAt_tdOTabMix_route (c : CExpr R₀.signature)
    (hnodes : WordNodesFit T X ws (RouteNodeLifts T X ws wp P turns val isLeaf) 1 c 0) :
    ∀ off < nWord c,
      EvenProg.otAt (tdOTabMix T X.letterOf hreaders₀ P (turns.map fun p => (p.1, p.2.map val))
          (wordLeftOffsets T X ws c) (wordLeafFlags isLeaf c)) off =
        (tdOracleL T X.letterOf hreaders₀ P (tableOracle turns val) (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c)
          off).tokens := by
  intro off hoff
  have h := otAt_tdOTabMix_eq T X ws wp hreaders₀ P turns val isLeaf (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c)
    (wordLeftOffsets T X ws c) (wordLeafFlags isLeaf c) c 1 0 (fun k _ => by rw [Nat.zero_add])
    (fun k _ => by rw [Nat.zero_add]; simp) (fun k _ => by rw [Nat.zero_add]) hnodes off hoff
  rwa [Nat.zero_add] at h

end Table

/-! ## The lifts of the turn coordinates of the word nodes of the route -/

section RouteNodes

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (P : DecoProgram) (turns : List (ℕ × DecoSel R₀ ℕ)) (val : ℕ → RT.Perms) (isLeaf : ℕ → Bool)

omit [Group H] in
/-- Mapping keeps references of one letter. -/
theorem refsOneLetter_map {G G' : Type} (f : G → G') :
    ∀ σs : DecoSel R₀ G, RefsOneLetter P σs → RefsOneLetter P (σs.map f)
  | .lit _, _ => trivial
  | .ref _ _ _, h => h
  | .cat x y, h => ⟨refsOneLetter_map f x h.1, refsOneLetter_map f y h.2⟩
  | .dupRef _ _ _ _, _ => trivial

/-- **The readers of an island leaf on a target word** (Lemma 14.37): at every right lift the lifts of the readers of
the leaf on the target word `Z` from the left lift of the output, and its read word the blocks `y, yᵛ, yᵛ, y` of the
target letters. -/
def LeafReads (lo : Letter → Fin R₀.letters) {u v : List (Fin R₀.letters)} (e : OExpr R₀.signature u v) (Z : Word) :
    Prop :=
  (∀ ρ : H, T.readLifts ρ e = leafLiftsL (leftLift T.σ v ρ) (Z.map fun y => T.σ (lo y))) ∧
    Expr.readLetters e = Z.flatMap fun y => [lo y, lo (dualLetter y), lo (dualLetter y), lo y]

variable (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []) (rail : Letter → Bool)

/-- **Every word node of the route has the lifts of its turn coordinates of the route** (Lemmas 14.24 and 14.37): a
read cup, a cap and every table entry off the leaf labels read one run from the left lift of the output, an island
leaf reads its leaf lifts and its value has references of at most one letter, and the turn coordinates carry the
readers of the letters of the values (`NodeLetterFit`). -/
theorem routeNodeLifts_route (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcup_r : ∀ a, readSlots (letterCup a) = []) (hcapR : ∀ a, readSlots (letterCap a) = [])
    (hcapP : ∀ w, wordPerm T.σ ((WordNode.dualWord w ++ w).map X.letterOf) = 1)
    (htab : ∀ l u v e, X.table l u v = some e →
      (isLeaf l = false → ReadsInRunAt T e) ∧ (isLeaf l = true → ∃ Z, LeafReads T X.letterOf e Z)) (ρ : H) :
    ∀ (J : CExpr R₀.signature) (off : ℕ), (∃ E ps, CExpr.expandVars X ws J = some (E, ps)) →
      NodeLetterFit X ws (turnCoords X letterCup ws) turns P J off →
      (leafFlagOf isLeaf J = true → RefsOneLetter P ((turns.lookup off).getD (.lit []))) →
        RouteNodeLifts T X ws (turnCoords X letterCup ws) P turns val isLeaf ρ J off
  | .table l s t, off, ⟨E, ps, hE⟩, hlet, hone => by
      have hE' := hE
      simp only [CExpr.expandVars, Option.map_eq_some_iff] at hE'
      obtain ⟨e, he, hEe⟩ := hE'
      cases hEe
      have hwp : turnCoords X letterCup ws (.table l s t) = readSlots e := by simp only [turnCoords, he]
      have hls := nodeSlotLifts_eq_readLifts (T := T) (ρ := ρ) hE hwp
      have hL := letters_eq_readLetters hE hwp hlet
      obtain ⟨h₁, h₂⟩ := htab l _ _ e he
      refine ⟨fun hfl => ?_, fun hfl => ?_⟩
      · obtain ⟨Z, hZ₁, hZ₂⟩ := h₂ hfl
        rw [hls, hZ₁ ρ, valuePerms_tokens T X.letterOf P _ (refsOneLetter_map P val _ (hone hfl)), decoSelLetters_map,
          hL, hZ₂, List.map_flatMap]
        simp only [List.map_cons, List.map_nil]
        rw [leafFirsts_blocks]
        rfl
      · rw [hls, h₁ hfl ρ, hL, List.take_of_length_le (by rw [length_runLifts, List.length_map])]
        rfl
  | .identity q, off, ⟨E, ps, hE⟩, hlet, _ => by
      refine ⟨fun hfl => absurd hfl (by simp [leafFlagOf]), fun _ => ?_⟩
      have h := hlet E ps hE
      rw [show turnCoords X letterCup ws (.identity q) = [] from rfl, List.forall₂_nil_left_iff] at h
      rw [h]
      rfl
  | .cup q, off, ⟨E, ps, hE⟩, hlet, _ => by
      refine ⟨fun hfl => absurd hfl (by simp [leafFlagOf]), fun _ => ?_⟩
      have hE' := hE
      simp only [CExpr.expandVars, hcupX, Option.map_some, Option.some.injEq] at hE'
      cases hE'
      have hwp : turnCoords X letterCup ws (.cup q) = readSlots (readCup X.letterOf letterCup (portWordAt ws q)) := by
        change _ = (readSlots (wordCup X.letterOf letterCup (portWordAt ws q))).map (· + 1) ++ _
        rw [readSlots_wordCup_of hcup_r, readSlots_readsOn]
        rfl
      rw [nodeSlotLifts_eq_readLifts (T := T) (ρ := ρ) hE hwp, letters_eq_readLetters hE hwp hlet,
        readsInRunAt_readCup T X.letterOf letterCup hcup_r _ ρ,
        List.take_of_length_le (by rw [length_runLifts, List.length_map])]
      rfl
  | .cap q, off, ⟨E, ps, hE⟩, hlet, _ => by
      refine ⟨fun hfl => absurd hfl (by simp [leafFlagOf]), fun _ => ?_⟩
      have hE' := hE
      simp only [CExpr.expandVars, hcapX, Option.map_some, Option.some.injEq] at hE'
      cases hE'
      have hwp := turnCoords_cap_of (letterCup := letterCup) (hcapX (portWordAt ws q))
      rw [nodeSlotLifts_eq_readLifts (T := T) (ρ := ρ) hE hwp, letters_eq_readLetters hE hwp hlet,
        readsInRunAt_wordCapAt T X.letterOf letterCap hcapR rail _ (hcapP _) ρ,
        List.take_of_length_le (by rw [length_runLifts, List.length_map])]
      rfl
  | .comp f g, off, ⟨E, ps, hE⟩, hlet, _ => by
      refine ⟨fun hfl => absurd hfl (by simp [leafFlagOf]), fun _ => ?_⟩
      have h := hlet E ps hE
      rw [show turnCoords X letterCup ws (.comp f g) = [] from rfl, List.forall₂_nil_left_iff] at h
      rw [h]
      rfl
  | .tensor f g, off, ⟨E, ps, hE⟩, hlet, _ => by
      refine ⟨fun hfl => absurd hfl (by simp [leafFlagOf]), fun _ => ?_⟩
      have h := hlet E ps hE
      rw [show turnCoords X letterCup ws (.tensor f g) = [] from rfl, List.forall₂_nil_left_iff] at h
      rw [h]
      rfl
  | .occ k, off, ⟨E, ps, hE⟩, hlet, _ => by
      refine ⟨fun hfl => absurd hfl (by simp [leafFlagOf]), fun _ => ?_⟩
      have h := hlet E ps hE
      rw [show turnCoords X letterCup ws (.occ k) = [] from rfl, List.forall₂_nil_left_iff] at h
      rw [h]
      rfl
  | .read a, off, ⟨E, ps, hE⟩, hlet, _ => by
      refine ⟨fun hfl => absurd hfl (by simp [leafFlagOf]), fun _ => ?_⟩
      have h := hlet E ps hE
      rw [show turnCoords X letterCup ws (.read a) = [] from rfl, List.forall₂_nil_left_iff] at h
      rw [h]
      rfl
  | .select ls, off, ⟨E, ps, hE⟩, hlet, _ => by
      refine ⟨fun hfl => absurd hfl (by simp [leafFlagOf]), fun _ => ?_⟩
      have h := hlet E ps hE
      rw [show turnCoords X letterCup ws (.select ls) = [] from rfl, List.forall₂_nil_left_iff] at h
      rw [h]
      rfl

/-- **Every word node of the route has the lifts of its turn coordinates of the route**, at an expression with an
expansion whose turn coordinates carry the readers of the letters of the values and whose island leaves have values
with references of at most one letter. -/
theorem wordNodesFit_routeNodeLifts (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcup_r : ∀ a, readSlots (letterCup a) = []) (hcapR : ∀ a, readSlots (letterCap a) = [])
    (hcapP : ∀ w, wordPerm T.σ ((WordNode.dualWord w ++ w).map X.letterOf) = 1)
    (htab : ∀ l u v e, X.table l u v = some e →
      (isLeaf l = false → ReadsInRunAt T e) ∧ (isLeaf l = true → ∃ Z, LeafReads T X.letterOf e Z))
    (c : CExpr R₀.signature) (ρ : H) (off : ℕ) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (E, ps))
    (hlet : WordNodesFit T X ws (fun _ J off => NodeLetterFit X ws (turnCoords X letterCup ws) turns P J off) ρ c off)
    (hone : WordNodesFit T X ws (fun _ J off => leafFlagOf isLeaf J = true →
      RefsOneLetter P ((turns.lookup off).getD (.lit []))) ρ c off) :
    WordNodesFit T X ws (RouteNodeLifts T X ws (turnCoords X letterCup ws) P turns val isLeaf) ρ c off :=
  WordNodesFit.mono (fun ρ J off h => routeNodeLifts_route T X ws P turns val isLeaf letterCup letterCap rail hcupX
      hcapX hcup_r hcapR hcapP htab ρ J off h.1.1 h.1.2 h.2) ρ c off
    (WordNodesFit.and ρ c off (WordNodesFit.and ρ c off (wordNodesFit_expands T X ws c ρ off hE) hlet) hone)

end RouteNodes

end SymPlGH.Record.Direct
