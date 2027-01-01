module

public import SymPlGH.Evaluation.Odd.Record.LiftedStrandNodes

/-!
# Building the compatibility at the lifts through the pieces of the elimination

Section 14 (the elimination: rotations by snakes, fusions and caps of ribbons), Sections 12 and 14, read in the
labelled frame of Section 14: the nodes of the elimination are read at a
right lift, the first arm of a tensor product at the left lift of the output of the second, its part of the input
moved
by the top label of the second at the typed letters of that part.

The converse of the clauses of `snake_compatL`: the compatibility at the lifts of the pieces of the elimination from
the clauses of their parts. A reader layer reads a tuple whose values are the slots of a selected word at its letters
(`readsSel_of_slots`, `readsSel_selTurns`). On input-less states a tensor product asks its two arms, the first at the
left lift of the output of the second, and carries the positions of the two (`compatCL_tensor_nil`,
`flowCL_tensor_nil`); a read cup is compatible when its slots are diagonal, a read cap when its slots are diagonal and
read the positions of its input (`compatCL_cup_of`, `compatCL_cap_of`); a composite when its two arms are, the second on
the carried positions of the first (`compatCL_comp_of`); and the snake that rotates a node when the node is compatible
at the left lift of the rotated port, the cup and cap slots are diagonal, and the cap reads the cup slots moved by the
top label of the node at the typed letters of the dual port followed by the output of the node (`snake_compat_ofL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram OExpr Letter Word dualLetter readsOn readsSlots
  portWordAt idRow)
open LiftedLetters

/-! ## Reader layers at the slots of a selected word -/

section Slots

variable {n : ℕ} {readers : Fin n → ℕ} {d : ℕ}

/-- **A reader layer reads a tuple whose values are the slots of a selected word at its letters.** -/
theorem readsSel_of_slots : ∀ (tw : TSel readers) (t : List (Fin d)),
    t.map Fin.val = tw.map (fun x => x.2.val) → readsSel (readers := readers) tw.letters t = some tw
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | ⟨a, i⟩ :: tw, s :: t, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have hs : s.val < readers a := h1 ▸ i.isLt
      have e : (⟨a, ⟨s.val, hs⟩⟩ : Σ a : Fin n, Fin (readers a)) = ⟨a, i⟩ := by
        congr 1
        exact Fin.ext h1
      change readsSel (a :: TSel.letters tw) (s :: t) = some (⟨a, i⟩ :: tw)
      simp only [readsSel, hs, ↓reduceDIte, readsSel_of_slots tw t h2, Option.map_some, e]

variable {L : ExactFieldPresentation} {R : RecordDatum L} (hr : ∀ a, R.readerCount a ≤ d)

/-- **The slots of a selected word read by a reader layer at the letters of a selected word with the same slots.** -/
theorem readsSel_selTurns (S : SelWord R) (tw : TSel readers)
    (h : S.map (fun x => x.2.val) = tw.map (fun x => x.2.val)) :
    readsSel (readers := readers) tw.letters (selTurns hr S) = some tw :=
  readsSel_of_slots tw _ (by rw [← h]; simp [selTurns])

end Slots

/-! ## The pieces of the elimination at the lifts -/

section Pieces

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)

/-- **A tensor product of input-less states is compatible at the lifts exactly when its arms are**, the first at the
left lift of the output of the second. -/
theorem compatCL_tensor_nil (ρ : H) (f g : CExpr R₀.signature) (y t : List (Fin d)) :
    T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ (.tensor f g) y t
        [] ↔
      T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF
          (permLift (outP g) ρ) f (y.take (nVars f)) (t.take (nTurns X ws letterCup f)) [] ∧
        T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ g
          (y.drop (nVars f)) (t.drop (nTurns X ws letterCup f)) [] := by
  simp only [LiftedLetters.StrandCompatibleCL, List.take_nil, List.drop_nil]
  rfl

/-- **A tensor product of input-less states carries the positions of its arms at the lifts.** -/
theorem flowCL_tensor_nil (ρ : H) (f g : CExpr R₀.signature) (y t : List (Fin d)) :
    T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.tensor f g) y t [] =
      T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF (permLift (outP g) ρ) f (y.take (nVars f))
          (t.take (nTurns X ws letterCup f)) [] ++
        T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ g (y.drop (nVars f))
          (t.drop (nTurns X ws letterCup f)) [] := by
  simp only [LiftedLetters.flowCL, List.take_nil, List.drop_nil]
  rfl

/-- **A read cap is compatible at the lifts when its slots are diagonal and read the positions of its input.** -/
theorem compatCL_cap_of (ρ : H) (q : ℕ × Bool) (y t : List (Fin d)) (σ : TSel R₀.readerCount)
    {tw : TSel R₀.readerCount}
    (h : readsSel (readers := R₀.readerCount)
      ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf) t = some tw)
    (hag : RecordDatum.Agree ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf) σ.pos tw.pos)
    (hd : TurnDiag (portWordAt ws q).length tw.pos) :
    T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ (.cap q) y t σ := by
  simp only [LiftedLetters.StrandCompatibleCL, h]
  split_ifs
  exact ⟨hag, hd⟩

/-- **A composite is compatible at the lifts when its arms are**, the second on the carried positions of the first. -/
theorem compatCL_comp_of (ρ : H) (f g : CExpr R₀.signature) (y t : List (Fin d)) (σ : TSel R₀.readerCount)
    (h1 : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ f
      (y.take (nVars f)) (t.take (nTurns X ws letterCup f)) σ)
    (h2 : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ g
      (y.drop (nVars f)) (t.drop (nTurns X ws letterCup f))
      (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ f (y.take (nVars f))
        (t.take (nTurns X ws letterCup f)) σ)) :
    T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ (.comp f g) y t
      σ := by
  rw [LiftedLetters.StrandCompatibleCL]
  by_cases h : (occReadNode carries f g || occReadLeg carries f g) = true
  · simp only [h, ↓reduceIte]
  · simp only [h]
    exact ⟨h1, h2⟩

variable (e0 : ℕ) (addr : ℕ → ℕ)

/-- **The snake is compatible at the lifts** (Section 14; the converse of `snake_compatL`): the node is
compatible at the left lift of the rotated port, the slots of the cup and of the cap are diagonal, the first half of
the
cap reads the slots of the cup moved by the top label of the node at the typed letters of the dual port, and the
second
half of the cap reads the output of the node. -/
theorem snake_compat_ofL (hact1 : ∀ t, act t 1 = 1) (a : ℕ) (b : Bool) (ce : CExpr R₀.signature)
    (row : List (ℕ × Bool)) (ρ : H) (y t : List (Fin d)) {n₁ m n r : ℕ}
    (hL : (portWordAt ws (a, b)).length = n₁) (hcap : nTurns X ws letterCup (.cap (a, b)) = n₁ + n₁)
    (hm : nTurns X ws letterCup ce = m) (hn : nVars ce = n)
    (hr : inLen ws (idRow (S := R₀.signature) e0 addr row) = r) (hin : inLen ws ce = 0)
    {wcup : TSel R₀.readerCount}
    (hC : readsSel (readers := R₀.readerCount)
      ((portWordAt ws (a, !b) ++ WordNode.dualWord (portWordAt ws (a, !b))).map X.letterOf) (t.take (n₁ + n₁)) =
        some wcup)
    (hcd : TurnDiag n₁ wcup.pos)
    (hce : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF
      (snakeLift outP (a, b) ρ) ce (y.take n) ((t.drop (n₁ + n₁)).take m) [])
    (hlen : (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF (snakeLift outP (a, b) ρ) ce (y.take n)
      ((t.drop (n₁ + n₁)).take m) []).length = n₁ + r)
    {wcap : TSel R₀.readerCount}
    (hK : readsSel (readers := R₀.readerCount)
      ((WordNode.dualWord (portWordAt ws (a, b)) ++ portWordAt ws (a, b)).map X.letterOf)
      ((t.drop (n₁ + n₁ + m)).take (n₁ + n₁)) = some wcap)
    (hkd : TurnDiag n₁ wcap.pos)
    (hk1 : ∀ k < n₁, wcap.pos k = TSel.pos (T.moveSel R₀.readerCount hreaders
      (topCL code act inProgram outP ce (y.take n) (snakeLift outP (a, b) ρ)) (snakeMoveLift inProgram outP (a, b) ce ρ)
      (wcup.take n₁)) k)
    (hk2 : ∀ j < n₁, wcap.pos (n₁ + j) = TSel.pos (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF
      (snakeLift outP (a, b) ρ) ce (y.take n) ((t.drop (n₁ + n₁)).take m) []) j) :
    T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ
      (SymPlGH.Record.Direct.rotateExpr (a, b) ce (idRow e0 addr row)) y t [] := by
  have hLb : (portWordAt ws (a, !b)).length = n₁ := by
    rw [SymPlGH.Record.Direct.portWordAt_flip, SymPlGH.Record.Direct.length_dualWord, hL]
  simp only [SymPlGH.Record.Direct.rotateExpr, LiftedLetters.StrandCompatibleCL, LiftedLetters.flowCL, occReadNode,
    occReadLeg, Bool.false_or, Bool.false_eq_true, ↓reduceIte, true_and, and_true, nVars_comp, nVars_tensor,
    nTurns_comp, nTurns_tensor, nTurns_cup, nTurns_identity, hcap, nVars_idRow, nTurns_idRow, nVars_identity, nVars_cup,
    nVars_cap, topCL_identity, topCL_idRow code act inProgram outP e0 addr hact1, T.moveSel_one, List.drop_zero,
    List.take_take, zero_add, add_zero, Nat.min_self, hLb, hL, hm, hn, inLen, hin, hr,
    compatCL_idRow T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF e0 addr, List.drop_take,
    Nat.add_sub_cancel_left, Nat.sub_zero, Nat.sub_self, List.take_zero]
  rw [min_eq_left (by omega : n₁ + n₁ ≤ n₁ + n₁ + m), min_eq_left (by omega : n₁ + n₁ ≤ n₁ + n₁ + r)]
  simp only [hC, hK, Option.getD_some]
  have hlC : ((portWordAt ws (a, !b) ++ WordNode.dualWord (portWordAt ws (a, !b))).map X.letterOf).length =
      n₁ + n₁ := by
    simp [SymPlGH.Record.Direct.length_dualWord, hLb]
  have hCl := letters_of_readsSel _ _ _ hC
  have hSl : wcup.length = n₁ + n₁ := by
    rw [← hlC, ← hCl, TSel.letters, List.length_map]
  have hA : (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP ce (y.take n) (snakeLift outP (a, b) ρ))
      (snakeMoveLift inProgram outP (a, b) ce ρ) (wcup.take n₁)).length = n₁ := by
    rw [length_moveSel, List.length_take, hSl]; omega
  refine ⟨⟨hcd, hce⟩, ?_⟩
  by_cases h0 : turnCoords X letterCup ws (.cap (a, b)) = []
  · simp only [h0]; trivial
  simp only [h0]
  refine ⟨fun k hk => ?_, hkd⟩
  simp only [List.length_map, List.length_append, SymPlGH.Record.Direct.length_dualWord, hL] at hk
  by_cases hkL : k < n₁
  · rw [hk1 k hkL, TSel.pos_take' _ (by omega), TSel.pos_append_left' _ _ (by simp [hA]; omega),
      TSel.pos_append_left' _ _ (by rw [hA]; exact hkL)]
  · obtain ⟨j, rfl⟩ : ∃ j, k = n₁ + j := ⟨k - n₁, by omega⟩
    rw [hk2 j (by omega), TSel.pos_take' _ (by omega), TSel.pos_append_left' _ _ (by simp [hA, hlen]; omega)]
    have e := TSel.pos_append_right' (T.moveSel R₀.readerCount hreaders
      (topCL code act inProgram outP ce (y.take n) (snakeLift outP (a, b) ρ)) (snakeMoveLift inProgram outP (a, b) ce ρ)
      (wcup.take n₁))
      (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF (snakeLift outP (a, b) ρ) ce (y.take n)
        ((t.drop (n₁ + n₁)).take m) []) j
    rw [hA] at e
    exact e

end Pieces

end SymPlGH.Evaluation.Odd.Record
