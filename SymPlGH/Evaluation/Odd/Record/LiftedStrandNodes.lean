module

public import SymPlGH.Evaluation.Odd.Record.LiftedStrandAnchor
public import SymPlGH.Evaluation.Odd.Record.StrandNodeData
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLiftedRows

/-!
# The carried positions through the nodes of the elimination at the lifts

Section 14 (the elimination: rotations by snakes, fusions and caps of ribbons) and Section 12 (the position of a
strand at a piece is its variable carried along the strand, moved across a branch of the reference by the list of the
branch), read in the labelled frame of Section 14: the nodes of the elimination are read at a right lift, the first
arm of a tensor product at the left lift of the output of the second, its part of the input moved by the top label of
the second at the typed letters of that part.

The carried positions at the lifts (`LiftedLetters.flowCL`) and the compatibility at the lifts
(`LiftedLetters.StrandCompatibleCL`) at the pieces of the elimination: the identities and the identity of a row carry
their input unchanged and have no turn slot (when the lifts fix the list `1`); in the snake that rotates a node the node
is read at the left lift of the rotated port, and the cup slots of the rotated port are moved by the top label of the
node at the typed letters of the dual port (`snake_compatL`, `snake_flowL`).

The invariant of a node at the lifts (`LiftedLetters.NodeHoldsL`) gives, at every right lift and every compatible tuple
of turn slots, values at the end pieces from which the positions at the row and the turn slots are read through the
data of the node at that lift. It is kept by the rotation of a node (`rotate_holdsL`, the data of the node at the left
lift of the rotated port), by the tensor product of two nodes (`tensor_holdsL`, the first at the left lift of the output
of the second) and by the cap of a ribbon (`cap_holdsL`), so by every step of the elimination
(`LiftedLetters.ElimOKL`, `eliminate_okL`). The eliminated network then has a strand correspondence at every right lift
and anchored turn slots (`LiftedLetters.eliminate_anchoredCL`), and every live labelling at a lift reads the oracle turn
tuple (`LiftedLetters.liveAgrees_of_eliminatedL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram OExpr Letter Word dualLetter readsOn readsSlots
  portWordAt idRow readCup wordCup wordCapAt)

/-- The value of a tuple at an index is its position there. -/
theorem slotPos_eq_slotVal {d : ℕ} (t : List (Fin d)) (k : ℕ) : LiftedLetters.slotPos t k = slotVal t k := by
  simp [LiftedLetters.slotPos, slotVal]

/-- The selected word of the readers of a layer read from a tuple has the letters of the layer. -/
theorem letters_of_readsSel {n : ℕ} {readers : Fin n → ℕ} {d : ℕ} :
    ∀ (ls : List (Fin n)) (y : List (Fin d)) (tw : TSel readers), readsSel ls y = some tw → tw.letters = ls
  | [], _, tw, h => by
      simp only [readsSel, Option.some.injEq] at h
      subst h
      rfl
  | a :: w, t :: y, tw, h => by
      simp only [readsSel] at h
      split_ifs at h with ht
      obtain ⟨tw', h', rfl⟩ := Option.map_eq_some_iff.mp h
      change a :: TSel.letters tw' = a :: w
      rw [letters_of_readsSel w y tw' h']
  | _ :: _, [], _, h => by simp [readsSel] at h

namespace TSel

variable {n : ℕ} {readers : Fin n → ℕ}

/-- The positions of an initial segment of a selection agree with those of the selection below its length. -/
theorem pos_take' (s : TSel readers) {m k : ℕ} (hk : k < m) : TSel.pos (s.take m) k = TSel.pos s k := by
  simp [TSel.pos, hk]

/-- The positions of a concatenation agree with those of the first part on its range. -/
theorem pos_append_left' (s₁ s₂ : TSel readers) {k : ℕ} (hk : k < s₁.length) :
    TSel.pos (s₁ ++ s₂) k = TSel.pos s₁ k := by
  simp [TSel.pos, List.getElem?_append_left hk]

/-- The positions of a concatenation past the first part are those of the second part. -/
theorem pos_append_right' (s₁ s₂ : TSel readers) (k : ℕ) : TSel.pos (s₁ ++ s₂) (s₁.length + k) = TSel.pos s₂ k := by
  simp [TSel.pos, List.getElem?_append_right]

end TSel

namespace LiftedLetters

/-! ## Identities -/

section Identities

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (e0 : ℕ) (addr : ℕ → ℕ)

/-- The top label of an identity is the identity. -/
theorem topCL_identity (q : ℕ × Bool) (y : List (Fin d)) (ρ : H) :
    topCL code act inProgram outP (CExpr.identity (S := R₀.signature) q) y ρ = 1 := rfl

/-- The top label of the identity of a row is `1`, when the lifts fix the list `1`. -/
theorem topCL_idRow (hact1 : ∀ t, act t 1 = 1) :
    ∀ (row : List (ℕ × Bool)) (y : List (Fin d)) (ρ : H),
      topCL code act inProgram outP (idRow (S := R₀.signature) e0 addr row) y ρ = 1
  | [], _, _ => rfl
  | p :: row, y, ρ => by
      change topCL code act inProgram outP (CExpr.identity _) _ _ *
        act _ (topCL code act inProgram outP (idRow (S := R₀.signature) e0 addr row) _ ρ) = 1
      rw [topCL_idRow hact1 row, hact1, topCL_identity, one_mul]

/-- **The identity of a row carries its input unchanged at the lifts.** -/
theorem flowCL_idRow (hact1 : ∀ t, act t 1 = 1) :
    ∀ (row : List (ℕ × Bool)) (ρ : H) (y t : List (Fin d)) (σ : TSel R₀.readerCount),
      T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (idRow e0 addr row) y t σ = σ
  | [], _, _, _, _ => rfl
  | p :: row, ρ, y, t, σ => by
      change T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP (idRow e0 addr row) _ ρ) _ (σ.take _) ++
        T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (idRow e0 addr row) _ _ (σ.drop _) = σ
      rw [topCL_idRow code act inProgram outP e0 addr hact1, T.moveSel_one, flowCL_idRow hact1 row,
        List.take_append_drop]

/-- The identity of a row asks nothing at the lifts. -/
theorem compatCL_idRow : ∀ (row : List (ℕ × Bool)) (ρ : H) (y t : List (Fin d)) (σ : TSel R₀.readerCount),
    T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ (idRow e0 addr row)
      y t σ
  | [], _, _, _, _ => trivial
  | _ :: row, _, _, _, _ => ⟨trivial, compatCL_idRow row _ _ _ _⟩

end Identities

/-! ## The snake at the lifts -/

section Snake

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (e0 : ℕ) (addr : ℕ → ℕ)

/-- **The right lift of the node of a snake**: the left lift of the rotated port `w`. -/
abbrev snakeLift (w : ℕ × Bool) (ρ : H) : H := permLift (outP (CExpr.identity (S := R₀.signature) w)) ρ

/-- **The lift of the dual port in a snake**, at which the top label of the node moves the slots of the cup. -/
abbrev snakeMoveLift (w : ℕ × Bool) (ce : CExpr R₀.signature) (ρ : H) : H :=
  permLift (inProgram (CExpr.identity (S := R₀.signature) (w.1, !w.2))) (permLift (outP ce) (snakeLift outP w ρ))

/-- Moving a selection keeps its length. -/
theorem length_moveSel (h : RT.Perms) (l : H) (tw : TSel R₀.readerCount) :
    (T.moveSel R₀.readerCount hreaders h l tw).length = tw.length := by
  have := congrArg List.length (T.letters_moveSel R₀.readerCount hreaders h l tw)
  simpa [TSel.letters] using this

/-- **The clauses of the snake at the lifts** (Section 14): the node is compatible at the left lift of the
rotated port, the slots of the cup and of the cap are diagonal, the cap reads the slots of the cup moved by the top
label of the node at the typed letters of the dual port, and the second half of the cap reads the output of the node. -/
theorem snake_compatL (hact1 : ∀ t, act t 1 = 1) (a : ℕ) (b : Bool) (ce : CExpr R₀.signature)
    (row : List (ℕ × Bool)) (ρ : H) (y t : List (Fin d)) {n₁ m n r : ℕ}
    (hL : (portWordAt ws (a, b)).length = n₁) (hcap : nTurns X ws letterCup (.cap (a, b)) = n₁ + n₁)
    (hm : nTurns X ws letterCup ce = m) (hn : nVars ce = n)
    (hr : inLen ws (idRow (S := R₀.signature) e0 addr row) = r) (hin : inLen ws ce = 0)
    (hc : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ
      (SymPlGH.Record.Direct.rotateExpr (a, b) ce (idRow e0 addr row)) y t []) :
    T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF
      (snakeLift outP (a, b) ρ) ce (y.take n) ((t.drop (n₁ + n₁)).take m) [] ∧
    TurnDiag n₁ (slotVal t) ∧ TurnDiag n₁ (fun k => slotVal t (n₁ + n₁ + m + k)) ∧
    (∀ k < n₁, slotVal t (n₁ + n₁ + m + k) =
      moveAtOpt (topCL code act inProgram outP ce (y.take n) (snakeLift outP (a, b) ρ))
        (T.word ((portWordAt ws (a, !b)).map X.letterOf) (snakeMoveLift inProgram outP (a, b) ce ρ))[k]? (slotVal t k)) ∧
    ((T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF (snakeLift outP (a, b) ρ) ce (y.take n)
        ((t.drop (n₁ + n₁)).take m) []).length = n₁ + r →
      ∀ j < n₁, slotVal t (n₁ + n₁ + m + (n₁ + j)) =
        R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF (snakeLift outP (a, b) ρ) ce
          (y.take n) ((t.drop (n₁ + n₁)).take m) []) j) := by
  have hLb : (portWordAt ws (a, !b)).length = n₁ := by
    rw [SymPlGH.Record.Direct.portWordAt_flip, SymPlGH.Record.Direct.length_dualWord, hL]
  simp only [SymPlGH.Record.Direct.rotateExpr, StrandCompatibleCL, flowCL, occReadNode, occReadLeg, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, true_and, and_true, nVars_comp, nVars_tensor, nTurns_comp, nTurns_tensor,
    nTurns_cup, nTurns_identity, hcap, nVars_idRow, nTurns_idRow, nVars_identity, nVars_cup, nVars_cap,
    topCL_identity, topCL_idRow code act inProgram outP e0 addr hact1, T.moveSel_one, List.drop_zero, List.take_take,
    zero_add, add_zero, Nat.min_self, hLb, hL, hm, hn, inLen, hin, hr,
    compatCL_idRow T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF e0 addr, List.drop_take,
    Nat.add_sub_cancel_left, Nat.sub_zero, Nat.sub_self, List.take_zero] at hc
  rw [min_eq_left (by omega : n₁ + n₁ ≤ n₁ + n₁ + m), min_eq_left (by omega : n₁ + n₁ ≤ n₁ + n₁ + r)] at hc
  rcases hC : readsSel (readers := R₀.readerCount)
      ((portWordAt ws (a, !b) ++ WordNode.dualWord (portWordAt ws (a, !b))).map X.letterOf) (t.take (n₁ + n₁))
      with _ | wcup
  · simp only [hC, false_and] at hc
  by_cases h0 : turnCoords X letterCup ws (.cap (a, b)) = []
  · have hL0 : n₁ = 0 := by
      have h1 : nTurns X ws letterCup (.cap (a, b)) = 0 := by simp only [nTurns, wordCoords, h0, List.length_nil]
      omega
    subst hL0
    simp only [hC, h0, ↓reduceIte, and_true] at hc
    exact ⟨hc.2, fun k hk => absurd hk (Nat.not_lt_zero k), fun k hk => absurd hk (Nat.not_lt_zero k),
      fun k hk => absurd hk (Nat.not_lt_zero k), fun _ j hj => absurd hj (Nat.not_lt_zero j)⟩
  simp only [h0, ↓reduceIte] at hc
  rcases hKK : readsSel (readers := R₀.readerCount)
      ((WordNode.dualWord (portWordAt ws (a, b)) ++ portWordAt ws (a, b)).map X.letterOf)
      ((t.drop (n₁ + n₁ + m)).take (n₁ + n₁)) with _ | wcap
  · simp only [hKK, and_false] at hc
  simp only [hC, hKK, Option.getD_some] at hc
  obtain ⟨⟨hcd, hce⟩, hag, hkd⟩ := hc
  have hlC : ((portWordAt ws (a, !b) ++ WordNode.dualWord (portWordAt ws (a, !b))).map X.letterOf).length =
      n₁ + n₁ := by
    simp [SymPlGH.Record.Direct.length_dualWord, hLb]
  have hlK : ((WordNode.dualWord (portWordAt ws (a, b)) ++ portWordAt ws (a, b)).map X.letterOf).length = n₁ + n₁ := by
    simp [SymPlGH.Record.Direct.length_dualWord, hL]
  have hCl := letters_of_readsSel _ _ _ hC
  have hSl : wcup.length = n₁ + n₁ := by
    rw [← hlC, ← hCl, TSel.letters, List.length_map]
  have hCp : ∀ k < n₁ + n₁, wcup.pos k = slotVal t k := fun k hk => by
    rw [pos_of_readsSel _ _ _ hC k (by rw [hlC]; exact hk), slotPos_eq_slotVal, slotVal_take _ hk]
  have hKp : ∀ k < n₁ + n₁, wcap.pos k = slotVal t (n₁ + n₁ + m + k) := fun k hk => by
    rw [pos_of_readsSel _ _ _ hKK k (by rw [hlK]; exact hk), slotPos_eq_slotVal, slotVal_take _ hk, slotVal_drop]
  have hAl : TSel.letters (wcup.take n₁) = (portWordAt ws (a, !b)).map X.letterOf := by
    rw [TSel.letters_take, hCl, List.map_append, List.take_left' (by rw [List.length_map, hLb])]
  have hA : (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP ce (y.take n) (snakeLift outP (a, b) ρ))
      (snakeMoveLift inProgram outP (a, b) ce ρ) (wcup.take n₁)).length = n₁ := by
    rw [length_moveSel, List.length_take, hSl]; omega
  have hwl : (T.word ((portWordAt ws (a, !b)).map X.letterOf) (snakeMoveLift inProgram outP (a, b) ce ρ)).length = n₁ := by
    rw [T.length_word, List.length_map, hLb]
  have hApos : ∀ k < n₁, TSel.pos (T.moveSel R₀.readerCount hreaders
      (topCL code act inProgram outP ce (y.take n) (snakeLift outP (a, b) ρ)) (snakeMoveLift inProgram outP (a, b) ce ρ)
      (wcup.take n₁)) k = moveAtOpt (topCL code act inProgram outP ce (y.take n) (snakeLift outP (a, b) ρ))
        (T.word ((portWordAt ws (a, !b)).map X.letterOf) (snakeMoveLift inProgram outP (a, b) ce ρ))[k]? (slotVal t k) :=
    fun k hk => by
      rw [T.pos_moveSel R₀.readerCount hreaders _ _ _ hAl, movePos_getElem (R := RT) _ _ _ k (by rw [hwl]; exact hk),
        List.getElem?_eq_getElem (by rw [hwl]; exact hk), moveAtOpt_some, TSel.pos_take' _ hk, hCp k (by omega)]
  refine ⟨hce, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun hlen j hj => ?_⟩
  · have := hcd k hk
    rwa [hCp k (by omega), hCp (n₁ + n₁ - 1 - k) (by omega)] at this
  · have := hkd k hk
    rwa [hKp k (by omega), hKp (n₁ + n₁ - 1 - k) (by omega)] at this
  · have := hag k (by rw [hlK]; omega)
    rw [hKp k (by omega), TSel.pos_take' _ (by omega), TSel.pos_append_left' _ _ (by simp [hA]; omega),
      TSel.pos_append_left' _ _ (by rw [hA]; exact hk), hApos k hk] at this
    exact this.symm
  · have := hag (n₁ + j) (by rw [hlK]; omega)
    rw [hKp (n₁ + j) (by omega), TSel.pos_take' _ (by omega),
      TSel.pos_append_left' _ _ (by simp [hA, hlen]; omega)] at this
    rw [← this]
    have e := TSel.pos_append_right' (T.moveSel R₀.readerCount hreaders
      (topCL code act inProgram outP ce (y.take n) (snakeLift outP (a, b) ρ)) (snakeMoveLift inProgram outP (a, b) ce ρ)
      (wcup.take n₁))
      (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF (snakeLift outP (a, b) ρ) ce (y.take n)
        ((t.drop (n₁ + n₁)).take m) []) j
    rw [hA] at e
    exact e

/-- **The output of the snake at the lifts**: the rest of the row, then the second half of the cup slots. -/
theorem snake_flowL (hact1 : ∀ t, act t 1 = 1) (a : ℕ) (b : Bool) (ce : CExpr R₀.signature)
    (row : List (ℕ × Bool)) (ρ : H) (y t : List (Fin d)) {n₁ m n r : ℕ}
    (hL : (portWordAt ws (a, b)).length = n₁) (hcap : nTurns X ws letterCup (.cap (a, b)) = n₁ + n₁)
    (hm : nTurns X ws letterCup ce = m) (hn : nVars ce = n)
    (hr : inLen ws (idRow (S := R₀.signature) e0 addr row) = r) (hin : inLen ws ce = 0)
    (hc : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ
      (SymPlGH.Record.Direct.rotateExpr (a, b) ce (idRow e0 addr row)) y t [])
    (hlen : (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF (snakeLift outP (a, b) ρ) ce (y.take n)
      ((t.drop (n₁ + n₁)).take m) []).length = n₁ + r) :
    (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ
      (SymPlGH.Record.Direct.rotateExpr (a, b) ce (idRow e0 addr row)) y t []).length = r + n₁ ∧
    (∀ j < r, R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ
      (SymPlGH.Record.Direct.rotateExpr (a, b) ce (idRow e0 addr row)) y t []) j =
        R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF (snakeLift outP (a, b) ρ) ce
          (y.take n) ((t.drop (n₁ + n₁)).take m) []) (n₁ + j)) ∧
    (∀ j < n₁, R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ
      (SymPlGH.Record.Direct.rotateExpr (a, b) ce (idRow e0 addr row)) y t []) (r + j) = slotVal t (n₁ + j)) := by
  have hLb : (portWordAt ws (a, !b)).length = n₁ := by
    rw [SymPlGH.Record.Direct.portWordAt_flip, SymPlGH.Record.Direct.length_dualWord, hL]
  simp only [SymPlGH.Record.Direct.rotateExpr, StrandCompatibleCL, flowCL, occReadNode, occReadLeg, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, true_and, and_true, nVars_comp, nVars_tensor, nTurns_comp, nTurns_tensor,
    nTurns_cup, nTurns_identity, hcap, nVars_idRow, nTurns_idRow, nVars_identity, nVars_cup, nVars_cap,
    topCL_identity, topCL_idRow code act inProgram outP e0 addr hact1, T.moveSel_one, List.drop_zero, List.take_take,
    zero_add, add_zero, Nat.min_self, hLb, hL, hm, hn, inLen, hin, hr,
    compatCL_idRow T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF e0 addr,
    flowCL_idRow T hreaders code act inProgram outP X ws letterCup couponOutL tabF e0 addr hact1, List.drop_take,
    Nat.add_sub_cancel_left, Nat.sub_zero, Nat.sub_self, List.take_zero] at hc ⊢
  simp only [min_eq_left (show n₁ + n₁ ≤ n₁ + n₁ + m by omega)] at hc ⊢
  rcases hC : readsSel (readers := R₀.readerCount)
      ((portWordAt ws (a, !b) ++ WordNode.dualWord (portWordAt ws (a, !b))).map X.letterOf) (t.take (n₁ + n₁))
      with _ | wcup
  · simp only [hC, false_and] at hc
  have hlC : ((portWordAt ws (a, !b) ++ WordNode.dualWord (portWordAt ws (a, !b))).map X.letterOf).length =
      n₁ + n₁ := by
    simp [SymPlGH.Record.Direct.length_dualWord, hLb]
  have hCl := letters_of_readsSel _ _ _ hC
  have hSl : wcup.length = n₁ + n₁ := by
    rw [← hlC, ← hCl, TSel.letters, List.length_map]
  have hCp : ∀ k < n₁ + n₁, wcup.pos k = slotVal t k := fun k hk => by
    rw [pos_of_readsSel _ _ _ hC k (by rw [hlC]; exact hk), slotPos_eq_slotVal, slotVal_take _ hk]
  have hA : (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP ce (y.take n) (snakeLift outP (a, b) ρ))
      (snakeMoveLift inProgram outP (a, b) ce ρ) (wcup.take n₁)).length = n₁ := by
    rw [length_moveSel, List.length_take, hSl]; omega
  have hB : (wcup.drop n₁).length = n₁ := by
    rw [List.length_drop, hSl]; omega
  simp only [Option.getD_some]
  rw [snake_split _ _ _ hA hlen, snake_rest _ _ _ hA hlen, List.nil_append]
  refine ⟨by rw [List.length_append, List.length_drop, hlen, hB]; omega, fun j hj => ?_, fun j hj => ?_⟩
  · rw [posOf_append_left (R := R₀) _ _ (by rw [List.length_drop, hlen]; omega), posOf_drop']
  · have e := posOf_append_right (R := R₀)
      (List.drop n₁ (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF (snakeLift outP (a, b) ρ) ce
        (y.take n) ((t.drop (n₁ + n₁)).take m) [])) (List.drop n₁ wcup) j
    rw [List.length_drop, hlen, show n₁ + r - n₁ = r by omega] at e
    rw [e, posOf_drop']
    exact hCp (n₁ + j) (by omega)

end Snake

/-! ## The invariant of a node at the lifts -/

section Invariant

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (len : ℕ → ℕ)

/-- **The invariant of a node at the lifts** `(row, ce)` (Lemma 14.34 in the labelled frame): at
every right lift `ρ` and
every tuple of turn slots compatible at `ρ`, the reader variables slots of their letters, there are values at the end
pieces from which the positions at the letters of the row and the turn slots are read through the maps of the data
`D ρ` of the node at `ρ`, linked along its steps and fixed at its starts. -/
def NodeHoldsL (row : List (ℕ × Bool)) (ce : CExpr R₀.signature) (D : H → NodeData d) : Prop :=
  inLen ws ce = 0 ∧
  ∀ (ρ : H) (y t : List (Fin d)), t.length = nTurns X ws letterCup ce → ReadsRange ce y →
    T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ ce y t [] →
    (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ ce y t []).length = rowLen len row ∧
    ∃ val : Bool × ℕ × ℕ → ℕ,
      (∀ j < rowLen len row,
        R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ ce y t []) j =
          (D ρ).pm y j (val (pieceOf len row j))) ∧
      (∀ k < t.length, slotVal t k = (D ρ).sm y k (val ((D ρ).nd k))) ∧
      (∀ pq ∈ (D ρ).links, val pq.2 = (D ρ).mv y pq.1 pq.2 (val pq.1)) ∧
      (∀ s ∈ (D ρ).starts, val s = (D ρ).startVal y s)

end Invariant

/-! ## The rotation of a node at the lifts -/

section Rotation

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (len : ℕ → ℕ) (e0 : ℕ) (addr : ℕ → ℕ)

/-- **The data of a rotated node at the lifts**: at the right lift `ρ`, the data of the node at the left lift of
the rotated port, with the moves of the cup slots by its top label at the typed letters of the dual port. -/
def rotDataL (D : H → NodeData d) (p : ℕ × Bool) (row : List (ℕ × Bool)) (ce : CExpr R₀.signature) (ρ : H) :
    NodeData d :=
  rotData (D (snakeLift outP (SymPlGH.Record.Direct.portAt addr p) ρ)) (len p.1) (nTurns X ws letterCup ce)
    (nVars ce) (rowLen len row)
    (fun y => topCL code act inProgram outP ce (y.take (nVars ce)) (snakeLift outP (SymPlGH.Record.Direct.portAt addr p) ρ))
    (T.word ((portWordAt ws ((SymPlGH.Record.Direct.portAt addr p).1, !(SymPlGH.Record.Direct.portAt addr p).2)).map
      X.letterOf) (snakeMoveLift inProgram outP (SymPlGH.Record.Direct.portAt addr p) ce ρ))
    (pieceOf len (p :: row))

/-- **The rotation of a node keeps the invariant at the lifts** (Section 14). -/
theorem rotate_holdsL (hact1 : ∀ t, act t 1 = 1) (hempty : (portWordAt ws (e0, false)).length = 0)
    (p : ℕ × Bool) (row : List (ℕ × Bool)) (ce : CExpr R₀.signature) (D : H → NodeData d)
    (hlen : ∀ q ∈ p :: row, len q.1 = (portWordAt ws (SymPlGH.Record.Direct.portAt addr q)).length)
    (hcap : nTurns X ws letterCup (.cap (SymPlGH.Record.Direct.portAt addr p)) = len p.1 + len p.1)
    (H : T.NodeHoldsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len (p :: row) ce D) :
    T.NodeHoldsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len (row ++ [p])
      (SymPlGH.Record.Direct.rotNode e0 addr p row ce)
      (T.rotDataL code act inProgram outP X ws letterCup len addr D p row ce) := by
  obtain ⟨hin, H⟩ := H
  obtain ⟨e, b⟩ := p
  have hpa : SymPlGH.Record.Direct.portAt addr (e, b) = (addr e, b) := rfl
  have hL : (portWordAt ws (addr e, b)).length = len e := (hlen (e, b) List.mem_cons_self).symm
  have hcap' : nTurns X ws letterCup (.cap (addr e, b)) = len e + len e := hcap
  have hr : inLen ws (idRow (S := R₀.signature) e0 addr row) = rowLen len row := by
    rw [inLen_idRow ws e0 addr hempty, rowLen]
    congr 1
    exact List.map_congr_left fun q hq => (hlen q (List.mem_cons_of_mem _ hq)).symm
  refine ⟨rfl, fun ρ y t ht hrg hc => ?_⟩
  change T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ
    (SymPlGH.Record.Direct.rotateExpr (addr e, b) ce (idRow e0 addr row)) y t [] at hc
  have hrg' : ReadsRange ce (y.take (nVars ce)) := by
    have hid : CExpr.varKinds (idRow (S := R₀.signature) e0 addr row) = [] :=
      List.length_eq_zero_iff.mp (nVars_idRow e0 addr row)
    refine readsRange_same ?_ hrg
    simp [SymPlGH.Record.Direct.rotNode, SymPlGH.Record.Direct.rotateExpr, CExpr.varKinds, hid]
  change t.length = nTurns X ws letterCup
    (SymPlGH.Record.Direct.rotateExpr (addr e, b) ce (idRow e0 addr row)) at ht
  have hLb : (portWordAt ws (addr e, !b)).length = len e := by
    rw [SymPlGH.Record.Direct.portWordAt_flip, SymPlGH.Record.Direct.length_dualWord, hL]
  simp only [SymPlGH.Record.Direct.rotateExpr, nTurns_comp, nTurns_tensor, nTurns_cup, nTurns_identity,
    hcap', nTurns_idRow, hLb] at ht
  obtain ⟨hce, hcd, hkd, hmv, h5⟩ := T.snake_compatL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC
    tabF e0 addr hact1 (addr e) b ce row ρ y t hL hcap' rfl rfl hr hin hc
  have htce : ((t.drop (len e + len e)).take (nTurns X ws letterCup ce)).length = nTurns X ws letterCup ce := by
    simp only [List.length_take, List.length_drop]; omega
  obtain ⟨hlF, val, P1, P2, P3, P4⟩ := H _ _ _ htce hrg' hce
  have hrc : rowLen len ((e, b) :: row) = len e + rowLen len row := by simp [rowLen]
  have hra : rowLen len (row ++ [(e, b)]) = rowLen len row + len e := by simp [rowLen]
  rw [hrc] at hlF P1
  have h5' := h5 hlF
  obtain ⟨fl, f1, f2⟩ := T.snake_flowL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF e0 addr
    hact1 (addr e) b ce row ρ y t hL hcap' rfl rfl hr hin hc hlF
  -- the cup slots of the second half and the moved port
  have hP : ∀ j < len e, moveAtOpt (topCL code act inProgram outP ce (y.take (nVars ce)) (snakeLift outP (addr e, b) ρ))
      (T.word ((portWordAt ws (addr e, !b)).map X.letterOf) (snakeMoveLift inProgram outP (addr e, b) ce ρ))[len e - 1 - j]?
        (slotVal t (len e + j)) =
      R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF (snakeLift outP (addr e, b) ρ) ce
        (y.take (nVars ce)) ((t.drop (len e + len e)).take (nTurns X ws letterCup ce)) []) j := fun j hj => by
    have e1 := hcd (len e - 1 - j) (by omega)
    have e2 := hmv (len e - 1 - j) (by omega)
    have e3 := hkd (len e - 1 - j) (by omega)
    dsimp only at e3
    have e4 := h5' j hj
    rw [show len e + len e - 1 - (len e - 1 - j) = len e + j by omega] at e1 e3
    rw [← e1, ← e2, e3, e4]
  -- the cup slots of the first half
  have hQ : ∀ k < len e, moveAtOpt (topCL code act inProgram outP ce (y.take (nVars ce)) (snakeLift outP (addr e, b) ρ))
      (T.word ((portWordAt ws (addr e, !b)).map X.letterOf) (snakeMoveLift inProgram outP (addr e, b) ce ρ))[k]?
        (slotVal t k) =
      R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF (snakeLift outP (addr e, b) ρ) ce
        (y.take (nVars ce)) ((t.drop (len e + len e)).take (nTurns X ws letterCup ce)) []) (len e - 1 - k) :=
    fun k hk => by
      have e2 := hmv k hk
      have e3 := hkd k hk
      dsimp only at e3
      have e4 := h5' (len e - 1 - k) (by omega)
      rw [show len e + len e - 1 - k = len e + (len e - 1 - k) by omega] at e3
      rw [← e2, e3, e4]
  have hrot : SymPlGH.Record.Direct.rotNode e0 addr (e, b) row ce =
      SymPlGH.Record.Direct.rotateExpr (addr e, b) ce (idRow e0 addr row) := rfl
  rw [hrot]
  refine ⟨by rw [fl, hra], val, fun j hj => ?_, fun k hk => ?_, fun pq hpq => P3 pq hpq, fun s hs => P4 s hs⟩
  · rw [hra] at hj
    simp only [rotDataL, rotData, hpa]
    split_ifs with hjr
    · rw [f1 j hjr, P1 (len e + j) (by omega)]
      congr 2
      rw [show len e = len (e, b).1 from rfl, pieceOf_cons_add, pieceOf_append_left len row _ j hjr]
    · obtain ⟨j', rfl⟩ : ∃ j', j = rowLen len row + j' := ⟨j - rowLen len row, by omega⟩
      rw [f2 j' (by omega), Equiv.trans_apply, Equiv.eq_symm_apply, Nat.add_sub_cancel_left]
      rw [hP j' (by omega), P1 j' (by omega), pieceOf_append_right]
      congr 2
      exact pieceOf_cons_lt len (e, b) row [] (j := j') (show j' < len e by omega)
  · rw [ht] at hk
    simp only [rotDataL, rotData, hpa]
    split_ifs with h1 h2 h3 h4
    · rw [Equiv.trans_apply, Equiv.eq_symm_apply]
      rw [hQ k h1, P1 _ (by omega)]
    · obtain ⟨j, rfl⟩ : ∃ j, k = len e + j := ⟨k - len e, by omega⟩
      rw [Equiv.trans_apply, Equiv.eq_symm_apply, Nat.add_sub_cancel_left]
      rw [hP j (by omega), P1 j (by omega)]
    · obtain ⟨j, rfl⟩ : ∃ j, k = len e + len e + j := ⟨k - (len e + len e), by omega⟩
      rw [Nat.add_sub_cancel_left, ← P2 j (by rw [htce]; omega), slotVal_take _ (by omega), slotVal_drop]
    · obtain ⟨j, rfl⟩ : ∃ j, k = len e + len e + nTurns X ws letterCup ce + j :=
        ⟨k - (len e + len e + nTurns X ws letterCup ce), by omega⟩
      rw [Nat.add_sub_cancel_left, hmv j (by omega), hQ j (by omega), P1 _ (by omega)]
    · obtain ⟨j, rfl⟩ : ∃ j, k = len e + len e + nTurns X ws letterCup ce + len e + j :=
        ⟨k - (len e + len e + nTurns X ws letterCup ce + len e), by omega⟩
      rw [Nat.add_sub_cancel_left, Nat.add_assoc (len e + len e + nTurns X ws letterCup ce), h5' j (by omega),
        P1 j (by omega)]

end Rotation

/-! ## The tensor product of two nodes and the cap of a ribbon at the lifts -/

section TensorCap

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (len : ℕ → ℕ) (e0 : ℕ) (addr : ℕ → ℕ)

/-- **The data of the tensor product of two nodes at the lifts**: the first at the left lift of the output of the
second. -/
def tensDataL (Dx Dy : H → NodeData d) (cx cy : CExpr R₀.signature) (rowx : List (ℕ × Bool)) (ρ : H) :
    NodeData d :=
  tensData (Dx (permLift (outP cy) ρ)) (Dy ρ) (nVars cx) (nTurns X ws letterCup cx) (rowLen len rowx)

/-- **The tensor product of two nodes with disjoint owned sides keeps the invariant at the lifts** (E2, E4). -/
theorem tensor_holdsL (rowx rowy : List (ℕ × Bool)) (cx cy : CExpr R₀.signature) (Dx Dy : H → NodeData d)
    (ownx owny : List (Bool × ℕ))
    (Hx : T.NodeHoldsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len rowx cx Dx)
    (Hy : T.NodeHoldsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len rowy cy Dy)
    (Ox : ∀ ρ, (Dx ρ).Owned ownx (nTurns X ws letterCup cx) rowx)
    (Oy : ∀ ρ, (Dy ρ).Owned owny (nTurns X ws letterCup cy) rowy) (hdisj : ∀ q ∈ ownx, q ∉ owny) :
    T.NodeHoldsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len (rowx ++ rowy)
      (.tensor cx cy) (tensDataL outP X ws letterCup len Dx Dy cx cy rowx) ∧
    ∀ ρ, (tensDataL outP X ws letterCup len Dx Dy cx cy rowx ρ).Owned (ownx ++ owny)
      (nTurns X ws letterCup (.tensor cx cy)) (rowx ++ rowy) := by
  obtain ⟨hinx, Hx⟩ := Hx
  obtain ⟨hiny, Hy⟩ := Hy
  have hny : ∀ q, q ∈ owny → q ∉ ownx := fun q hq hx => hdisj q hx hq
  have hra : rowLen len (rowx ++ rowy) = rowLen len rowx + rowLen len rowy := by simp [rowLen]
  refine ⟨⟨by simp [inLen, hinx, hiny], fun ρ y t ht hrg hc => ?_⟩, fun ρ => ?_⟩
  · rw [nTurns_tensor] at ht
    have htx : (t.take (nTurns X ws letterCup cx)).length = nTurns X ws letterCup cx := by
      simp only [List.length_take]; omega
    have hty : (t.drop (nTurns X ws letterCup cx)).length = nTurns X ws letterCup cy := by
      simp only [List.length_drop]; omega
    obtain ⟨hcx, hcy⟩ := hc
    have hcx' : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF
        (permLift (outP cy) ρ) cx (y.take (nVars cx)) (t.take (nTurns X ws letterCup cx)) [] := by
      simpa [List.take_nil, moveSel] using hcx
    have hcy' : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ cy
        (y.drop (nVars cx)) (t.drop (nTurns X ws letterCup cx)) [] := by simpa [List.drop_nil] using hcy
    obtain ⟨lx, vx, P1x, P2x, P3x, P4x⟩ := Hx _ _ _ htx (readsRange_tensor hrg).1 hcx'
    obtain ⟨ly, vy, P1y, P2y, P3y, P4y⟩ := Hy _ _ _ hty (readsRange_tensor hrg).2 hcy'
    have hflow : T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.tensor cx cy) y t [] =
        T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF (permLift (outP cy) ρ) cx
            (y.take (nVars cx)) (t.take (nTurns X ws letterCup cx)) [] ++
          T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ cy (y.drop (nVars cx))
            (t.drop (nTurns X ws letterCup cx)) [] := by
      simp only [flowCL, List.take_nil, List.drop_nil]
      rfl
    let val : Bool × ℕ × ℕ → ℕ := fun q => if sideOf q ∈ ownx then vx q else vy q
    have vX : ∀ q, sideOf q ∈ ownx → val q = vx q := fun q h => by
      show (if sideOf q ∈ ownx then vx q else vy q) = vx q
      simp only [h, ↓reduceIte]
    have vY : ∀ q, sideOf q ∈ owny → val q = vy q := fun q h => by
      show (if sideOf q ∈ ownx then vx q else vy q) = vy q
      simp only [hny _ h, ↓reduceIte]
    have Oxρ := Ox (permLift (outP cy) ρ)
    have Oyρ := Oy ρ
    refine ⟨by rw [hflow, List.length_append, lx, ly, hra], val, fun j hj => ?_, fun k hk => ?_,
      fun pq hpq => ?_, fun s hs => ?_⟩
    · rw [hra] at hj
      simp only [tensDataL, tensData]
      split_ifs with hjx
      · rw [hflow, posOf_append_left _ _ (by rw [lx]; exact hjx), P1x j hjx, pieceOf_append_left len _ _ j hjx,
          vX _ (sideOf_pieceOf_mem len Oxρ.1 hjx)]
      · obtain ⟨j', rfl⟩ : ∃ j', j = rowLen len rowx + j' := ⟨j - rowLen len rowx, by omega⟩
        have e := posOf_append_right (R := R₀)
          (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF (permLift (outP cy) ρ) cx
            (y.take (nVars cx)) (t.take (nTurns X ws letterCup cx)) [])
          (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ cy (y.drop (nVars cx))
            (t.drop (nTurns X ws letterCup cx)) []) j'
        rw [lx] at e
        rw [hflow, e, P1y j' (by omega), Nat.add_sub_cancel_left, pieceOf_append_right,
          vY _ (sideOf_pieceOf_mem len Oyρ.1 (by omega))]
    · simp only [tensDataL, tensData]
      split_ifs with hkx
      · rw [← slotVal_take t hkx, P2x k (by rw [htx]; exact hkx), vX _ (Oxρ.2.1 k hkx)]
      · obtain ⟨k', rfl⟩ : ∃ k', k = nTurns X ws letterCup cx + k' := ⟨k - nTurns X ws letterCup cx, by omega⟩
        rw [Nat.add_sub_cancel_left, ← slotVal_drop, P2y k' (by rw [hty]; omega),
          vY _ (Oyρ.2.1 k' (by omega))]
    · simp only [tensDataL, tensData] at hpq ⊢
      rcases List.mem_append.mp hpq with h | h
      · simp only [Prod.mk.eta, h, ↓reduceIte]
        rw [vX _ (Oxρ.2.2.1 pq h).2, vX _ (Oxρ.2.2.1 pq h).1]
        exact P3x pq h
      · have hn : (pq.1, pq.2) ∉ (Dx (permLift (outP cy) ρ)).links := fun hx =>
          hny _ (Oyρ.2.2.1 pq h).1 (Oxρ.2.2.1 _ hx).1
        simp only [Prod.mk.eta] at hn
        simp only [Prod.mk.eta, hn, ↓reduceIte]
        rw [vY _ (Oyρ.2.2.1 pq h).2, vY _ (Oyρ.2.2.1 pq h).1]
        exact P3y pq h
    · simp only [tensDataL, tensData] at hs ⊢
      rcases List.mem_append.mp hs with h | h
      · simp only [h, ↓reduceIte]
        rw [vX _ (Oxρ.2.2.2 s h)]
        exact P4x s h
      · have hn : s ∉ (Dx (permLift (outP cy) ρ)).starts := fun hx => hny _ (Oyρ.2.2.2 s h) (Oxρ.2.2.2 _ hx)
        simp only [hn, ↓reduceIte]
        rw [vY _ (Oyρ.2.2.2 s h)]
        exact P4y s h
  · have Oxρ := Ox (permLift (outP cy) ρ)
    have Oyρ := Oy ρ
    refine ⟨fun q hq => ?_, fun k hk => ?_, fun pq hpq => ?_, fun s hs => ?_⟩
    · rcases List.mem_append.mp hq with h | h
      · exact List.mem_append_left _ (Oxρ.1 q h)
      · exact List.mem_append_right _ (Oyρ.1 q h)
    · rw [nTurns_tensor] at hk
      simp only [tensDataL, tensData]
      split_ifs with hkx
      · exact List.mem_append_left _ (Oxρ.2.1 k hkx)
      · exact List.mem_append_right _ (Oyρ.2.1 _ (by omega))
    · rcases List.mem_append.mp hpq with h | h
      · exact ⟨List.mem_append_left _ (Oxρ.2.2.1 pq h).1, List.mem_append_left _ (Oxρ.2.2.1 pq h).2⟩
      · exact ⟨List.mem_append_right _ (Oyρ.2.2.1 pq h).1, List.mem_append_right _ (Oyρ.2.2.1 pq h).2⟩
    · rcases List.mem_append.mp hs with h | h
      · exact List.mem_append_left _ (Oxρ.2.2.2 s h)
      · exact List.mem_append_right _ (Oyρ.2.2.2 s h)

/-- **The cap of the ribbon of the first two ports keeps the invariant at the lifts** (Section 14). -/
theorem cap_holdsL (hact1 : ∀ t, act t 1 = 1) (e : ℕ) (b : Bool) (row : List (ℕ × Bool)) (c : CExpr R₀.signature)
    (D : H → NodeData d) (hL : (portWordAt ws (addr e, !b)).length = len e)
    (hcap : nTurns X ws letterCup (.cap (addr e, !b)) = len e + len e)
    (H : T.NodeHoldsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len
      ((e, b) :: (e, !b) :: row) c D) :
    T.NodeHoldsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len row
      (SymPlGH.Record.Direct.capNode e0 addr (e, !b) row c)
      (fun ρ => capData (D ρ) e (len e) (nTurns X ws letterCup c) (nVars c) b
        (pieceOf len ((e, b) :: (e, !b) :: row))) := by
  obtain ⟨hin, H⟩ := H
  refine ⟨hin, fun ρ y t ht hrg hc => ?_⟩
  change T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ
    (.comp c (.tensor (.cap (addr e, !b)) (idRow e0 addr row))) y t [] at hc
  have hrg' : ReadsRange c (y.take (nVars c)) :=
    (readsRange_comp (g := .tensor (.cap (addr e, !b)) (idRow e0 addr row)) hrg).1
  change t.length = nTurns X ws letterCup (.comp c (.tensor (.cap (addr e, !b)) (idRow e0 addr row))) at ht
  simp only [nTurns_comp, nTurns_tensor, hcap, nTurns_idRow] at ht
  simp only [StrandCompatibleCL, occReadNode_tensor, occReadLeg_tensor_cap, Bool.false_or, Bool.false_eq_true,
    ↓reduceIte, topCL_idRow code act inProgram outP e0 addr hact1, T.moveSel_one,
    compatCL_idRow T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF e0 addr, and_true,
    nVars_cap, add_zero, inLen, hL, hcap, List.drop_drop] at hc
  obtain ⟨hcc, hcapC⟩ := hc
  have htc : (t.take (nTurns X ws letterCup c)).length = nTurns X ws letterCup c := by
    simp only [List.length_take]; omega
  obtain ⟨hlF, val, P1, P2, P3, P4⟩ := H _ _ _ htc hrg' hcc
  have hrc : rowLen len ((e, b) :: (e, !b) :: row) = len e + len e + rowLen len row := by
    simp [rowLen]; omega
  rw [hrc] at hlF P1
  obtain ⟨hAg, hTD⟩ : (∀ k < len e + len e, slotVal t (nTurns X ws letterCup c + k) =
      R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c (y.take (nVars c))
        (t.take (nTurns X ws letterCup c)) []) k) ∧
      (∀ k < len e, R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c
        (y.take (nVars c)) (t.take (nTurns X ws letterCup c)) []) k =
      R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c (y.take (nVars c))
        (t.take (nTurns X ws letterCup c)) []) (len e + len e - 1 - k)) := by
    by_cases h0 : turnCoords X letterCup ws (.cap (addr e, !b)) = []
    · have hl0 : len e = 0 := by
        have h1 : nTurns X ws letterCup (.cap (addr e, !b)) = 0 := by
          simp only [nTurns, wordCoords, h0, List.length_nil]
        omega
      exact ⟨fun k hk => absurd hk (by omega), fun k hk => absurd hk (by omega)⟩
    simp only [h0, ↓reduceIte] at hcapC
    rcases hK : readsSel (readers := R₀.readerCount)
        ((WordNode.dualWord (portWordAt ws (addr e, !b)) ++ portWordAt ws (addr e, !b)).map X.letterOf)
        ((t.drop (nTurns X ws letterCup c)).take (len e + len e)) with _ | wcap
    · simp only [hK] at hcapC
    simp only [hK] at hcapC
    obtain ⟨hag, hkd⟩ := hcapC
    have hlK : ((WordNode.dualWord (portWordAt ws (addr e, !b)) ++ portWordAt ws (addr e, !b)).map
        X.letterOf).length = len e + len e := by
      simp [SymPlGH.Record.Direct.length_dualWord, hL]
    have hKp : ∀ k < len e + len e, wcap.pos k = slotVal t (nTurns X ws letterCup c + k) := fun k hk => by
      rw [pos_of_readsSel _ _ _ hK k (by rw [hlK]; exact hk), slotPos_eq_slotVal, slotVal_take _ hk, slotVal_drop]
    have hAg : ∀ k < len e + len e, slotVal t (nTurns X ws letterCup c + k) =
        R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c (y.take (nVars c))
          (t.take (nTurns X ws letterCup c)) []) k := fun k hk => by
      have := hag k (by rw [hlK]; exact hk)
      rw [TSel.pos_take' _ hk, hKp k hk] at this
      exact this.symm
    refine ⟨hAg, fun k hk => ?_⟩
    have := hkd k hk
    rw [hKp k (by omega), hKp (len e + len e - 1 - k) (by omega)] at this
    rw [← hAg k (by omega), ← hAg _ (by omega), this]
  have hflow : T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ
      (SymPlGH.Record.Direct.capNode e0 addr (e, !b) row c) y t [] =
      List.drop (len e + len e) (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c
        (y.take (nVars c)) (t.take (nTurns X ws letterCup c)) []) := by
    simp only [SymPlGH.Record.Direct.capNode, flowCL,
      flowCL_idRow T hreaders code act inProgram outP X ws letterCup couponOutL tabF e0 addr hact1, nVars_cap, inLen,
      List.nil_append]
    rw [show SymPlGH.Record.Direct.portAt addr (e, !b) = (addr e, !b) from rfl, hL]
  have hpc : ∀ j, pieceOf len ((e, b) :: (e, !b) :: row) (len e + len e + j) = pieceOf len row j := fun j => by
    rw [Nat.add_assoc, show len e = len (e, b).1 from rfl, pieceOf_cons_add,
      show len (e, b).1 = len (e, !b).1 from rfl, pieceOf_cons_add]
  refine ⟨by rw [hflow, List.length_drop, hlF]; omega, val, fun j hj => ?_, fun k hk => ?_,
    fun pq hpq => ?_, fun s hs => P4 s hs⟩
  · simp only [capData]
    rw [hflow, posOf_drop', P1 _ (by omega), hpc]
  · rw [ht] at hk
    simp only [capData]
    split_ifs with hkm
    · rw [← slotVal_take t hkm, P2 k (by rw [htc]; exact hkm)]
    · obtain ⟨k', rfl⟩ : ∃ k', k = nTurns X ws letterCup c + k' := ⟨k - nTurns X ws letterCup c, by omega⟩
      rw [Nat.add_sub_cancel_left, hAg k' (by omega), P1 k' (by omega)]
  · obtain ⟨p, q⟩ := pq
    simp only [capData]
    by_cases hD : (p, q) ∈ (D ρ).links
    · simp only [hD, ↓reduceIte]
      exact P3 _ hD
    · simp only [hD, ↓reduceIte]
      simp only [capData, List.mem_append, hD, false_or, List.mem_map, List.mem_range, Prod.mk.injEq] at hpq
      obtain ⟨j, hj, rfl, rfl⟩ := hpq
      rw [Equiv.trans_apply, Equiv.eq_symm_apply]
      have hT := P1 (capIdx (len e) b true j) (by unfold capIdx; split_ifs <;> omega)
      have hF := P1 (capIdx (len e) b false j) (by unfold capIdx; split_ifs <;> omega)
      rw [pieceOf_capIdx len e b true row hj] at hT
      rw [pieceOf_capIdx len e b false row hj] at hF
      rw [← hT, ← hF]
      cases b
      · simp only [capIdx]
        simp
        rw [hTD j hj]
        congr 1
        omega
      · simp only [capIdx]
        simp
        rw [hTD (len e - 1 - j) (by omega)]
        congr 1
        omega

end TensorCap

end LiftedLetters

/-! ## The pieces of the turn slots -/

/-- **The turn slots of a node read pieces of their ribbons or starts** (Lemma 14.34): every turn slot below `nT` reads
a piece at a position below the length of its ribbon, or a start of the node, whose value is fixed by the lift and the
text tuple (a slot of an internal circle or of a decoder cap, read by the text). -/
def NodeData.Placed {d : ℕ} (D : NodeData d) (len : ℕ → ℕ) (nT : ℕ) : Prop :=
  ∀ k < nT, (D.nd k).2.2 < len (D.nd k).2.1 ∨ D.nd k ∈ D.starts

/-- Turn slots reading pieces of their ribbons are placed. -/
theorem NodeData.InRange.placed {d : ℕ} {D : NodeData d} {len : ℕ → ℕ} {nT : ℕ} (h : D.InRange len nT) :
    D.Placed len nT :=
  fun k hk => Or.inl (h k hk)

/-- **A piece off the length of its ribbon is no piece of a row**: the pieces of a row lie below the lengths of their
ribbons, so a start off them never meets the row. -/
theorem pieceOf_ne_of_le (len : ℕ → ℕ) (row : List (ℕ × Bool)) {q : Bool × ℕ × ℕ} (hq : len q.2.1 ≤ q.2.2) {j : ℕ}
    (hj : j < rowLen len row) : pieceOf len row j ≠ q := by
  intro h
  have := pieceOf_pos_lt len row j hj
  rw [h] at this
  omega

namespace LiftedLetters

/-! ## The steps of the elimination at the lifts -/

section Elimination

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (len : ℕ → ℕ) (e0 : ℕ) (addr : ℕ → ℕ)

/-- **A node of the elimination satisfies the invariant at the lifts** with owned sides `own`, steps `links` and starts
`starts`: its data at every right lift has these steps and starts, owns these sides and names pieces on their
ribbons or starts. -/
def NodeOKL (own : List (Bool × ℕ)) (links : List ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ)))
    (starts : List (Bool × ℕ × ℕ)) (x : List (ℕ × Bool) × CExpr R₀.signature) : Prop :=
  ∃ D : H → NodeData d, (∀ ρ, (D ρ).links = links) ∧ (∀ ρ, (D ρ).starts = starts) ∧
    T.NodeHoldsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len x.1 x.2 D ∧
    (∀ ρ, (D ρ).Owned own (nTurns X ws letterCup x.2) x.1) ∧ (∀ ρ, (D ρ).Placed len (nTurns X ws letterCup x.2))

/-- The node invariant is preserved by rotating the row of a node. -/
theorem rotate_okL (hact1 : ∀ t, act t 1 = 1) (hempty : (portWordAt ws (e0, false)).length = 0)
    (own : List (Bool × ℕ)) (links : List ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ))) (starts : List (Bool × ℕ × ℕ))
    (p : ℕ × Bool) (row : List (ℕ × Bool)) (ce : CExpr R₀.signature) (hlen : LenFits ws len addr (p :: row))
    (hcr : CapsRead X ws letterCup addr (p :: row))
    (H : T.NodeOKL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len own links starts
      (p :: row, ce)) :
    T.NodeOKL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len own links starts
      (row ++ [p], SymPlGH.Record.Direct.rotNode e0 addr p row ce) := by
  obtain ⟨D, hl, hs, HD, O, G⟩ := H
  dsimp only at O G HD
  have hp : len p.1 = (portWordAt ws (SymPlGH.Record.Direct.portAt addr p)).length := hlen p List.mem_cons_self
  have hcp : nTurns X ws letterCup (.cap (SymPlGH.Record.Direct.portAt addr p)) = len p.1 + len p.1 := by
    rw [hcr p List.mem_cons_self, ← hp]
  have hT : nTurns X ws letterCup (SymPlGH.Record.Direct.rotNode e0 addr p row ce) =
      len p.1 + len p.1 + nTurns X ws letterCup ce + (len p.1 + len p.1) := by
    have hLb : (portWordAt ws ((SymPlGH.Record.Direct.portAt addr p).1,
        !(SymPlGH.Record.Direct.portAt addr p).2)).length = len p.1 := by
      rw [SymPlGH.Record.Direct.portWordAt_flip, SymPlGH.Record.Direct.length_dualWord, hp]
    simp only [SymPlGH.Record.Direct.rotNode, SymPlGH.Record.Direct.rotateExpr, nTurns_comp, nTurns_tensor,
      nTurns_cup, nTurns_identity, hcp, nTurns_idRow, hLb]
    omega
  have hrl : len p.1 ≤ rowLen len (p :: row) := by simp [rowLen]
  refine ⟨T.rotDataL code act inProgram outP X ws letterCup len addr D p row ce,
    fun ρ => by simpa [rotDataL, rotData] using hl _, fun ρ => by simpa [rotDataL, rotData] using hs _,
    T.rotate_holdsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len e0 addr hact1 hempty p
      row ce D hlen hcp HD,
    fun ρ => ⟨fun q hq => ?_, fun k hk => ?_, fun pq hpq => (O _).2.2.1 pq hpq, fun s hs' => (O _).2.2.2 s hs'⟩,
    fun ρ k hk => ?_⟩
  · rcases List.mem_append.mp hq with h | h
    · exact (O ρ).1 q (List.mem_cons_of_mem _ h)
    · rw [List.mem_singleton.mp h]; exact (O ρ).1 p List.mem_cons_self
  · rw [hT] at hk
    have hpc : ∀ i < len p.1, sideOf (pieceOf len (p :: row) i) ∈ own := fun i hi =>
      sideOf_pieceOf_mem len (O ρ).1 (j := i) (by omega)
    simp only [rotDataL, rotData]
    split_ifs with h1 h2 h3 h4
    · exact hpc (len p.1 - 1 - k) (by omega)
    · exact hpc (k - len p.1) (by omega)
    · exact (O _).2.1 (k - (len p.1 + len p.1)) (by omega)
    · exact hpc (len p.1 - 1 - (k - (len p.1 + len p.1 + nTurns X ws letterCup ce))) (by omega)
    · exact hpc (k - (len p.1 + len p.1 + nTurns X ws letterCup ce + len p.1)) (by omega)
  · rw [hT] at hk
    have hpc : ∀ i < len p.1, (pieceOf len (p :: row) i).2.2 < len (pieceOf len (p :: row) i).2.1 := fun i hi =>
      pieceOf_pos_lt len (p :: row) i (by omega)
    simp only [rotDataL, rotData]
    split_ifs with h1 h2 h3 h4
    · exact Or.inl (hpc (len p.1 - 1 - k) (by omega))
    · exact Or.inl (hpc (k - len p.1) (by omega))
    · exact G _ (k - (len p.1 + len p.1)) (by omega)
    · exact Or.inl (hpc (len p.1 - 1 - (k - (len p.1 + len p.1 + nTurns X ws letterCup ce))) (by omega))
    · exact Or.inl (hpc (k - (len p.1 + len p.1 + nTurns X ws letterCup ce + len p.1)) (by omega))

/-- The node invariant is preserved by any number of rotations of the row of a node. -/
theorem rotK_okL (hact1 : ∀ t, act t 1 = 1) (hempty : (portWordAt ws (e0, false)).length = 0)
    (own : List (Bool × ℕ)) (links : List ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ))) (starts : List (Bool × ℕ × ℕ)) :
    ∀ (k : ℕ) (x : List (ℕ × Bool) × CExpr R₀.signature), LenFits ws len addr x.1 →
      CapsRead X ws letterCup addr x.1 →
      T.NodeOKL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len own links starts x →
      T.NodeOKL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len own links starts
        (SymPlGH.Record.Direct.rotK e0 addr k x)
  | 0, _, _, _, H => H
  | _ + 1, ([], _), _, _, H => H
  | k + 1, (p :: row, c), hlen, hcr, H => by
      rw [SymPlGH.Record.Direct.rotK]
      refine rotK_okL hact1 hempty own links starts k _ (fun q hq => ?_) (fun q hq => ?_)
        (T.rotate_okL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len e0 addr hact1 hempty
          own links starts p row c hlen hcr H)
      · rcases List.mem_append.mp hq with h | h
        · exact hlen q (List.mem_cons_of_mem _ h)
        · rw [List.mem_singleton.mp h]; exact hlen p List.mem_cons_self
      · rcases List.mem_append.mp hq with h | h
        · exact hcr q (List.mem_cons_of_mem _ h)
        · rw [List.mem_singleton.mp h]; exact hcr p List.mem_cons_self

/-- The node invariant holds for the tensor product of two nodes with disjoint owned turns, from the invariants of the
two nodes. -/
theorem tensor_okL (ownx owny : List (Bool × ℕ)) (lx ly : List ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ)))
    (sx sy : List (Bool × ℕ × ℕ)) (x y : List (ℕ × Bool) × CExpr R₀.signature)
    (Hx : T.NodeOKL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len ownx lx sx x)
    (Hy : T.NodeOKL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len owny ly sy y)
    (hdisj : ∀ q ∈ ownx, q ∉ owny) :
    T.NodeOKL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len (ownx ++ owny) (lx ++ ly)
      (sx ++ sy) (x.1 ++ y.1, .tensor x.2 y.2) := by
  obtain ⟨Dx, hlx, hsx, Hx, Ox, Gx⟩ := Hx
  obtain ⟨Dy, hly, hsy, Hy, Oy, Gy⟩ := Hy
  obtain ⟨H, O⟩ := T.tensor_holdsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len x.1 y.1
    x.2 y.2 Dx Dy ownx owny Hx Hy Ox Oy hdisj
  refine ⟨_, fun ρ => by simp [tensDataL, tensData, hlx, hly], fun ρ => by simp [tensDataL, tensData, hsx, hsy], H, O,
    fun ρ k hk => ?_⟩
  rw [nTurns_tensor] at hk
  simp only [tensDataL, tensData]
  split_ifs with h
  · exact (Gx _ k h).imp_right (List.mem_append_left _)
  · exact (Gy _ (k - nTurns X ws letterCup x.2) (by omega)).imp_right (List.mem_append_right _)

/-- The node invariant is preserved by capping a turn of a node, adding the cap links. -/
theorem cap_okL (hact1 : ∀ t, act t 1 = 1) (own : List (Bool × ℕ))
    (links : List ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ))) (starts : List (Bool × ℕ × ℕ)) (e : ℕ) (b : Bool)
    (row : List (ℕ × Bool)) (c : CExpr R₀.signature) (hL : (portWordAt ws (addr e, !b)).length = len e)
    (hcap : nTurns X ws letterCup (.cap (addr e, !b)) = len e + len e)
    (H : T.NodeOKL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len own links starts
      ((e, b) :: (e, !b) :: row, c)) :
    T.NodeOKL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len own
      (links ++ capLinks e (len e)) starts (row, SymPlGH.Record.Direct.capNode e0 addr (e, !b) row c) := by
  obtain ⟨D, hl, hs, HD, O, G⟩ := H
  dsimp only at O G HD
  have hrl : len e + len e ≤ rowLen len ((e, b) :: (e, !b) :: row) := by simp [rowLen]
  have hT : nTurns X ws letterCup (SymPlGH.Record.Direct.capNode e0 addr (e, !b) row c) =
      nTurns X ws letterCup c + (len e + len e) := by
    simp only [SymPlGH.Record.Direct.capNode, nTurns_comp, nTurns_tensor, nTurns_idRow]
    rw [show SymPlGH.Record.Direct.portAt addr (e, !b) = (addr e, !b) from rfl, hcap]
    omega
  have hsides : ∀ ρ, (false, e) ∈ own ∧ (true, e) ∈ own := fun ρ => by
    have h1 := (O ρ).1 (e, b) List.mem_cons_self
    have h2 := (O ρ).1 (e, !b) (List.mem_cons_of_mem _ List.mem_cons_self)
    cases b
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h1⟩
  refine ⟨fun ρ => capData (D ρ) e (len e) (nTurns X ws letterCup c) (nVars c) b
      (pieceOf len ((e, b) :: (e, !b) :: row)),
    fun ρ => by simp [capData, hl, capLinks], fun ρ => by simpa [capData] using hs ρ,
    T.cap_holdsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len e0 addr hact1 e b row c D hL
      hcap HD,
    fun ρ => ⟨fun q hq => (O ρ).1 q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)), fun k hk => ?_,
      fun pq hpq => ?_, fun s hs' => (O ρ).2.2.2 s hs'⟩, fun ρ k hk => ?_⟩
  · rw [hT] at hk
    simp only [capData]
    split_ifs with hkm
    · exact (O ρ).2.1 k hkm
    · exact sideOf_pieceOf_mem len (O ρ).1 (j := k - nTurns X ws letterCup c) (by omega)
  · simp only [capData, List.mem_append] at hpq
    rcases hpq with h | h
    · exact (O ρ).2.2.1 pq h
    · simp only [List.mem_map, List.mem_range] at h
      obtain ⟨j, -, rfl⟩ := h
      exact ⟨(hsides ρ).1, (hsides ρ).2⟩
  · rw [hT] at hk
    simp only [capData]
    split_ifs with hkm
    · exact G ρ k hkm
    · exact Or.inl (pieceOf_pos_lt len _ (k - nTurns X ws letterCup c) (by omega))

/-- The node invariant holds for the fusion of two nodes at a turn, from the invariants of the two nodes. -/
theorem fuse_okL (hact1 : ∀ t, act t 1 = 1) (hempty : (portWordAt ws (e0, false)).length = 0)
    (ownx owny : List (Bool × ℕ)) (lx ly : List ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ))) (sx sy : List (Bool × ℕ × ℕ))
    (e : ℕ) (b : Bool) (x y : List (ℕ × Bool) × CExpr R₀.signature) (hx : (e, b) ∈ x.1) (hy : (e, !b) ∈ y.1)
    (lfx : LenFits ws len addr x.1) (lfy : LenFits ws len addr y.1)
    (crx : CapsRead X ws letterCup addr x.1) (cry : CapsRead X ws letterCup addr y.1)
    (Hx : T.NodeOKL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len
      ownx lx sx x)
    (Hy : T.NodeOKL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len
      owny ly sy y)
    (hdisj : ∀ q ∈ ownx, q ∉ owny) :
    T.NodeOKL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len
      (ownx ++ owny) (lx ++ ly ++ capLinks e (len e)) (sx ++ sy)
      (SymPlGH.Record.Direct.fuseNodes e0 addr e b x y) := by
  obtain ⟨rx, cx⟩ := x
  obtain ⟨ry, cy⟩ := y
  simp only at hx hy lfx lfy crx cry
  have Hx' := T.rotK_okL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len e0 addr hact1 hempty
    ownx lx sx (rx.idxOf (e, b) + 1) (rx, cx) lfx crx Hx
  have Hy' := T.rotK_okL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len e0 addr hact1 hempty
    owny ly sy (ry.idxOf (e, !b)) (ry, cy) lfy cry Hy
  have HT := T.tensor_okL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len ownx owny lx ly
    sx sy _ _ Hx' Hy' hdisj
  have lfT : LenFits ws len addr ((SymPlGH.Record.Direct.rotK e0 addr (rx.idxOf (e, b) + 1) (rx, cx)).1 ++
      (SymPlGH.Record.Direct.rotK e0 addr (ry.idxOf (e, !b)) (ry, cy)).1) := by
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact lenFits_rotK ws len e0 addr rx cx _ lfx q h
    · exact lenFits_rotK ws len e0 addr ry cy _ lfy q h
  have crT : CapsRead X ws letterCup addr ((SymPlGH.Record.Direct.rotK e0 addr (rx.idxOf (e, b) + 1) (rx, cx)).1 ++
      (SymPlGH.Record.Direct.rotK e0 addr (ry.idxOf (e, !b)) (ry, cy)).1) := by
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact capsRead_rotK X ws letterCup e0 addr rx cx _ crx q h
    · exact capsRead_rotK X ws letterCup e0 addr ry cy _ cry q h
  have Ht := T.rotK_okL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len e0 addr hact1 hempty
    _ _ _
    ((SymPlGH.Record.Direct.rotK e0 addr (rx.idxOf (e, b) + 1) (rx, cx)).1.length - 1) _ lfT crT HT
  set R1 := rx.drop (rx.idxOf (e, b) + 1) ++ rx.take (rx.idxOf (e, b)) with hR1
  set R2 := ry.drop (ry.idxOf (e, !b) + 1) ++ ry.take (ry.idxOf (e, !b)) with hR2
  have hx1 : (SymPlGH.Record.Direct.rotK e0 addr (rx.idxOf (e, b) + 1) (rx, cx)).1 = R1 ++ [(e, b)] := by
    rw [SymPlGH.Record.Direct.rotK_fst, ← List.rotate_rotate, SymPlGH.Record.Direct.rotate_idxOf hx,
      List.rotate_cons_succ, List.rotate_zero]
  have hy1 : (SymPlGH.Record.Direct.rotK e0 addr (ry.idxOf (e, !b)) (ry, cy)).1 = (e, !b) :: R2 := by
    rw [SymPlGH.Record.Direct.rotK_fst, SymPlGH.Record.Direct.rotate_idxOf hy]
  have ht1 : (SymPlGH.Record.Direct.rotK e0 addr
      ((SymPlGH.Record.Direct.rotK e0 addr (rx.idxOf (e, b) + 1) (rx, cx)).1.length - 1)
      ((SymPlGH.Record.Direct.rotK e0 addr (rx.idxOf (e, b) + 1) (rx, cx)).1 ++
        (SymPlGH.Record.Direct.rotK e0 addr (ry.idxOf (e, !b)) (ry, cy)).1,
       .tensor (SymPlGH.Record.Direct.rotK e0 addr (rx.idxOf (e, b) + 1) (rx, cx)).2
        (SymPlGH.Record.Direct.rotK e0 addr (ry.idxOf (e, !b)) (ry, cy)).2)).1 =
      (e, b) :: (e, !b) :: (R2 ++ R1) := by
    rw [SymPlGH.Record.Direct.rotK_fst]
    simp only [hx1, hy1, List.length_append, List.length_singleton, Nat.add_sub_cancel]
    rw [List.append_assoc, List.rotate_append_length_eq]
    simp
  unfold SymPlGH.Record.Direct.fuseNodes
  simp only
  have hL : (portWordAt ws (addr e, !b)).length = len e := (lfy (e, !b) hy).symm
  have hcap : nTurns X ws letterCup (.cap (addr e, !b)) = len e + len e := by
    have h := cry (e, !b) hy
    rw [show SymPlGH.Record.Direct.portAt addr (e, !b) = (addr e, !b) from rfl, hL] at h
    exact h
  obtain ⟨D, hl, hs, HD, O, G⟩ := Ht
  rw [ht1] at HD O
  have := T.cap_okL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len e0 addr hact1 _ _ _ e b
    (R2 ++ R1) _ hL hcap ⟨D, hl, hs, HD, O, G⟩
  rw [ht1]
  simpa using this

/-- The node invariant is preserved by a cap loop at a turn, adding the cap links. -/
theorem capLoop_okL (hact1 : ∀ t, act t 1 = 1) (hempty : (portWordAt ws (e0, false)).length = 0)
    (own : List (Bool × ℕ)) (links : List ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ))) (starts : List (Bool × ℕ × ℕ))
    (e : ℕ) (b : Bool) (x : List (ℕ × Bool) × CExpr R₀.signature) (rest : List (ℕ × Bool))
    (hadj : x.1.rotate (x.1.idxOf (e, b)) = (e, b) :: (e, !b) :: rest) (lfx : LenFits ws len addr x.1)
    (crx : CapsRead X ws letterCup addr x.1)
    (H : T.NodeOKL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len
      own links starts x) :
    T.NodeOKL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len
      own (links ++ capLinks e (len e)) starts (SymPlGH.Record.Direct.capLoop e0 addr e b x) := by
  obtain ⟨rx, cx⟩ := x
  simp only at hadj lfx crx
  have Hx' := T.rotK_okL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len e0 addr hact1 hempty
    own links starts (rx.idxOf (e, b)) (rx, cx) lfx crx H
  have hx1 : (SymPlGH.Record.Direct.rotK e0 addr (rx.idxOf (e, b)) (rx, cx)).1 = (e, b) :: (e, !b) :: rest := by
    rw [SymPlGH.Record.Direct.rotK_fst, hadj]
  have hmem : (e, !b) ∈ rx := List.mem_rotate.mp (by rw [hadj]; simp)
  have hL : (portWordAt ws (addr e, !b)).length = len e := (lfx (e, !b) hmem).symm
  have hcap : nTurns X ws letterCup (.cap (addr e, !b)) = len e + len e := by
    have h := crx (e, !b) hmem
    rw [show SymPlGH.Record.Direct.portAt addr (e, !b) = (addr e, !b) from rfl, hL] at h
    exact h
  unfold SymPlGH.Record.Direct.capLoop
  simp only
  obtain ⟨D, hl, hs, HD, O, G⟩ := Hx'
  rw [hx1] at HD O
  have := T.cap_okL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len e0 addr hact1 _ _ _ e b
    rest _ hL hcap ⟨D, hl, hs, HD, O, G⟩
  rw [hx1]
  simpa using this

/-- The node invariant holds for the closure of a list of nodes with pairwise disjoint owned turns, from the
invariants of the nodes. -/
theorem close_okL (hempty : (portWordAt ws (e0, false)).length = 0) :
    ∀ (data : List (List (Bool × ℕ) × List ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ)) × List (Bool × ℕ × ℕ)))
      (nodes : List (List (ℕ × Bool) × CExpr R₀.signature)),
      List.Forall₂ (fun dt x => T.NodeOKL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len
        dt.1 dt.2.1 dt.2.2 x) data nodes →
      data.Pairwise (fun a b => ∀ q ∈ a.1, q ∉ b.1) →
      T.NodeOKL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len
        (data.flatMap (·.1)) (data.flatMap (·.2.1)) (data.flatMap (·.2.2))
        (nodes.flatMap (·.1), SymPlGH.Record.Direct.closeNodes e0 nodes)
  | [], [], _, _ => by
      refine ⟨fun _ => emptyData d, fun _ => rfl, fun _ => rfl,
        ⟨hempty, fun ρ y t ht _ _ => ⟨rfl, fun _ => 0, fun j hj => ?_, fun k hk => ?_, fun pq h => ?_,
          fun s h => ?_⟩⟩, fun ρ => ⟨fun q hq => ?_, fun k hk => ?_, fun pq h => ?_, fun s h => ?_⟩,
        fun ρ k hk => ?_⟩
      · simp [rowLen] at hj
      · exact absurd (ht ▸ hk) (by simp [SymPlGH.Record.Direct.closeNodes, nTurns_identity])
      · simp [emptyData] at h
      · simp [emptyData] at h
      · simp at hq
      · exact absurd hk (by simp [SymPlGH.Record.Direct.closeNodes, nTurns_identity])
      · simp [emptyData] at h
      · simp [emptyData] at h
      · exact absurd hk (by simp [SymPlGH.Record.Direct.closeNodes, nTurns_identity])
  | dt :: data, x :: nodes, List.Forall₂.cons hx hrest, hp => by
      obtain ⟨hd, hp'⟩ := List.pairwise_cons.mp hp
      have IH := close_okL hempty data nodes hrest hp'
      have hdisj : ∀ q ∈ dt.1, q ∉ data.flatMap (·.1) := fun q hq hq' => by
        obtain ⟨b, hb, hqb⟩ := List.mem_flatMap.mp hq'
        exact hd b hb q hq hqb
      have := T.tensor_okL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len _ _ _ _ _ _ x _
        hx IH hdisj
      simpa [SymPlGH.Record.Direct.closeNodes] using this

/-- **The strand correspondence of a closed node at a right lift**: its slots, steps and starts. -/
def correspondenceOfOkL (ρ : H) (links : List ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ))) (starts : List (Bool × ℕ × ℕ))
    (own : List (Bool × ℕ)) (c : CExpr R₀.signature)
    (HN : T.NodeOKL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len
      own links starts ([], c)) :
    T.StrandCorrespondenceL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c
      (fun p q => (p, q) ∈ links) starts :=
  let D := HN.choose ρ
  { node := D.nd
    slotMove := fun y k v => D.sm y k v
    stepL := fun y p q v => D.mv y p q v
    stepR := fun _ _ _ v => v
    stepL_injective := fun y p q _ => (D.mv y p q).injective
    stepR_injective := fun _ _ _ _ => fun _ _ h => h
    startVal := D.startVal
    vals := fun y t ht hrg hc => by
      obtain ⟨hl, hs, ⟨_, HD⟩, _⟩ := HN.choose_spec
      obtain ⟨_, val, _, P2, P3, P4⟩ := HD ρ y t ht hrg hc
      refine ⟨val, fun k hk => ?_, fun p q hpq => ?_, fun s hsm => ?_⟩
      · rw [← slotVal_eq t k hk]; exact P2 k hk
      · exact (P3 (p, q) (by rw [hl ρ]; exact hpq)).symm
      · exact P4 s (by rw [hs ρ]; exact hsm) }

/-- **The turn slots of the strand correspondence of a closed node at a lift name pieces of its owned sides**, each at
a position below the length of its ribbon or a start. -/
theorem correspondence_of_ok_nodeL (ρ : H) (links : List ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ)))
    (starts : List (Bool × ℕ × ℕ)) (own : List (Bool × ℕ)) (c : CExpr R₀.signature)
    (HN : T.NodeOKL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len
      own links starts ([], c)) :
    ∀ k < nTurns X ws letterCup c,
      sideOf ((T.correspondenceOfOkL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len ρ
        links starts own c HN).node k) ∈ own ∧
      (((T.correspondenceOfOkL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len ρ links
        starts own c HN).node k).2.2 <
        len ((T.correspondenceOfOkL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len ρ links
          starts own c HN).node k).2.1 ∨
        (T.correspondenceOfOkL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len ρ links
          starts own c HN).node k ∈ starts) :=
  fun k hk => ⟨(HN.choose_spec.2.2.2.1 ρ).2.1 k hk,
    (HN.choose_spec.2.2.2.2 ρ k hk).imp_right fun h => by rw [HN.choose_spec.2.1 ρ] at h; exact h⟩

/-- **The invariant of a state of the elimination at the lifts**: every node satisfies the invariant at the lifts
with its data, the owned sides of distinct nodes are disjoint and lie in `own`, the lengths fit, the caps at the ports
of the rows are read, and the data hold the given links and starts. -/
def ElimOKL (own : List (Bool × ℕ)) (links : List ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ)))
    (starts : List (Bool × ℕ × ℕ)) (nodes : List (List (ℕ × Bool) × CExpr R₀.signature)) : Prop :=
  ∃ data : ElimData,
    List.Forall₂ (fun dt x => T.NodeOKL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len
      dt.1 dt.2.1 dt.2.2 x) data nodes ∧
    data.Pairwise (fun a b => ∀ q ∈ a.1, q ∉ b.1) ∧ (∀ x ∈ nodes, LenFits ws len addr x.1) ∧
    (∀ x ∈ nodes, CapsRead X ws letterCup addr x.1) ∧
    (∀ l ∈ links, ∃ dt ∈ data, l ∈ dt.2.1) ∧ (∀ st ∈ starts, ∃ dt ∈ data, st ∈ dt.2.2) ∧
    (∀ dt ∈ data, ∀ q ∈ dt.1, q ∈ own)

/-- **One step of the elimination keeps the invariant at the lifts** and adds the links of the cap of the ribbon it
removes (Section 14). -/
theorem elimStep_okL (hact1 : ∀ t, act t 1 = 1) (hempty : (portWordAt ws (e0, false)).length = 0)
    (own : List (Bool × ℕ)) (links : List ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ))) (starts : List (Bool × ℕ × ℕ))
    (nodes : List (List (ℕ × Bool) × CExpr R₀.signature))
    (H : T.ElimOKL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len addr
      own links starts nodes) :
    T.ElimOKL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len addr
      own (links ++ (stepRibbon nodes).flatMap fun e => capLinks e (len e)) starts
      (SymPlGH.Record.Direct.elimStep e0 addr nodes) := by
  obtain ⟨data, F, PW, LF, CR, HL, HS, HO⟩ := H
  unfold SymPlGH.Record.Direct.elimStep stepRibbon
  cases hf : SymPlGH.Record.Direct.fuseSplit nodes with
  | some qq =>
    obtain ⟨p, x, y, rest⟩ := qq
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    obtain ⟨perm, hpx, hpy⟩ := SymPlGH.Record.Direct.fuseSplit_spec hf
    obtain ⟨data', pd, F'⟩ := forall₂_perm_right F perm
    obtain ⟨dx, dy, drest, rfl⟩ : ∃ dx dy drest, data' = dx :: dy :: drest := by
      cases F' with
      | cons _ F'' => cases F'' with
        | cons _ _ => exact ⟨_, _, _, rfl⟩
    cases F' with
    | cons hx F'' =>
    cases F'' with
    | cons hy Frest =>
    have PW' := (PW.perm pd (fun {a b} h => pairwise_disj_symm a b h))
    obtain ⟨hdx, PWy⟩ := List.pairwise_cons.mp PW'
    obtain ⟨hdy, PWr⟩ := List.pairwise_cons.mp PWy
    have hxy : ∀ q ∈ dx.1, q ∉ dy.1 := hdx dy List.mem_cons_self
    have memN : ∀ z, z ∈ x :: y :: rest → z ∈ nodes := fun z hz => perm.symm.subset hz
    have hnew := T.fuse_okL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len e0 addr hact1
      hempty dx.1 dy.1 dx.2.1 dy.2.1 dx.2.2 dy.2.2 p.1 p.2 x y hpx hpy (LF x (memN x List.mem_cons_self))
      (LF y (memN y (List.mem_cons_of_mem _ List.mem_cons_self))) (CR x (memN x List.mem_cons_self))
      (CR y (memN y (List.mem_cons_of_mem _ List.mem_cons_self))) hx hy hxy
    have HO' : ∀ dt ∈ dx :: dy :: drest, ∀ q ∈ dt.1, q ∈ own := fun dt hdt => HO dt (pd.symm.subset hdt)
    refine ⟨(dx.1 ++ dy.1, dx.2.1 ++ dy.2.1 ++ capLinks p.1 (len p.1), dx.2.2 ++ dy.2.2) :: drest,
      List.Forall₂.cons hnew Frest, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine List.pairwise_cons.mpr ⟨fun b hb q hq hqb => ?_, PWr⟩
      rcases List.mem_append.mp hq with h | h
      · exact hdx b (List.mem_cons_of_mem _ hb) q h hqb
      · exact hdy b hb q h hqb
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · intro q hq
        rcases fuseNodes_row e0 addr p.1 p.2 x y q hq with h | h
        · exact LF x (memN x List.mem_cons_self) q h
        · exact LF y (memN y (List.mem_cons_of_mem _ List.mem_cons_self)) q h
      · exact LF z (memN z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · intro q hq
        rcases fuseNodes_row e0 addr p.1 p.2 x y q hq with h | h
        · exact CR x (memN x List.mem_cons_self) q h
        · exact CR y (memN y (List.mem_cons_of_mem _ List.mem_cons_self)) q h
      · exact CR z (memN z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
    · intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · obtain ⟨dt, hdt, hldt⟩ := HL l hl
        have hdt' := pd.subset hdt
        rcases List.mem_cons.mp hdt' with rfl | hdt'
        · exact ⟨_, List.mem_cons_self, by simp [hldt]⟩
        · rcases List.mem_cons.mp hdt' with rfl | hdt'
          · exact ⟨_, List.mem_cons_self, by simp [hldt]⟩
          · exact ⟨dt, List.mem_cons_of_mem _ hdt', hldt⟩
      · exact ⟨_, List.mem_cons_self, by simp [hl]⟩
    · intro st hst
      obtain ⟨dt, hdt, hsdt⟩ := HS st hst
      have hdt' := pd.subset hdt
      rcases List.mem_cons.mp hdt' with rfl | hdt'
      · exact ⟨_, List.mem_cons_self, by simp [hsdt]⟩
      · rcases List.mem_cons.mp hdt' with rfl | hdt'
        · exact ⟨_, List.mem_cons_self, by simp [hsdt]⟩
        · exact ⟨dt, List.mem_cons_of_mem _ hdt', hsdt⟩
    · intro dt hdt q hq
      rcases List.mem_cons.mp hdt with rfl | hdt
      · rcases List.mem_append.mp hq with h | h
        · exact HO' dx List.mem_cons_self q h
        · exact HO' dy (List.mem_cons_of_mem _ List.mem_cons_self) q h
      · exact HO' dt (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hdt)) q hq
  | none =>
    cases hc : SymPlGH.Record.Direct.capSplit nodes with
    | some qq =>
      obtain ⟨p, x, rest⟩ := qq
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      obtain ⟨perm, hpx, hadj⟩ := SymPlGH.Record.Direct.capSplit_spec hc
      obtain ⟨r, hr⟩ := SymPlGH.Record.Direct.rotate_of_adjacentIn hpx hadj
      obtain ⟨data', pd, F'⟩ := forall₂_perm_right F perm
      obtain ⟨dx, drest, rfl⟩ : ∃ dx drest, data' = dx :: drest := by
        cases F' with
        | cons _ _ => exact ⟨_, _, rfl⟩
      cases F' with
      | cons hx Frest =>
      have PW' := (PW.perm pd (fun {a b} h => pairwise_disj_symm a b h))
      obtain ⟨hdx, PWr⟩ := List.pairwise_cons.mp PW'
      have memN : ∀ z, z ∈ x :: rest → z ∈ nodes := fun z hz => perm.symm.subset hz
      have hnew := T.capLoop_okL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len e0 addr
        hact1 hempty dx.1 dx.2.1 dx.2.2 p.1 p.2 x r hr (LF x (memN x List.mem_cons_self))
        (CR x (memN x List.mem_cons_self)) hx
      have HO' : ∀ dt ∈ dx :: drest, ∀ q ∈ dt.1, q ∈ own := fun dt hdt => HO dt (pd.symm.subset hdt)
      refine ⟨(dx.1, dx.2.1 ++ capLinks p.1 (len p.1), dx.2.2) :: drest, List.Forall₂.cons hnew Frest,
        List.pairwise_cons.mpr ⟨hdx, PWr⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · intro q hq
          exact LF x (memN x List.mem_cons_self) q (capLoop_row e0 addr p.1 p.2 x q hq)
        · exact LF z (memN z (List.mem_cons_of_mem _ hz))
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · intro q hq
          exact CR x (memN x List.mem_cons_self) q (capLoop_row e0 addr p.1 p.2 x q hq)
        · exact CR z (memN z (List.mem_cons_of_mem _ hz))
      · intro l hl
        rcases List.mem_append.mp hl with hl | hl
        · obtain ⟨dt, hdt, hldt⟩ := HL l hl
          rcases List.mem_cons.mp (pd.subset hdt) with rfl | hdt'
          · exact ⟨_, List.mem_cons_self, by simp [hldt]⟩
          · exact ⟨dt, List.mem_cons_of_mem _ hdt', hldt⟩
        · exact ⟨_, List.mem_cons_self, by simp [hl]⟩
      · intro st hst
        obtain ⟨dt, hdt, hsdt⟩ := HS st hst
        rcases List.mem_cons.mp (pd.subset hdt) with rfl | hdt'
        · exact ⟨_, List.mem_cons_self, hsdt⟩
        · exact ⟨dt, List.mem_cons_of_mem _ hdt', hsdt⟩
      · intro dt hdt q hq
        rcases List.mem_cons.mp hdt with rfl | hdt
        · exact HO' dx List.mem_cons_self q hq
        · exact HO' dt (List.mem_cons_of_mem _ hdt) q hq
    | none =>
      simp only [List.flatMap_nil, List.append_nil]
      exact ⟨data, F, PW, LF, CR, HL, HS, HO⟩

/-- The elimination invariant is preserved by `k` elimination steps, adding the cap links of the eliminated ribbons.
-/
theorem eliminate_okL (hact1 : ∀ t, act t 1 = 1) (hempty : (portWordAt ws (e0, false)).length = 0)
    (own : List (Bool × ℕ)) (starts : List (Bool × ℕ × ℕ)) :
    ∀ (k : ℕ) (links : List ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ))) (nodes : List (List (ℕ × Bool) × CExpr R₀.signature)),
      T.ElimOKL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len addr own links starts nodes →
      T.ElimOKL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len addr
        own (links ++ (elimRibbons e0 addr k nodes).flatMap fun e => capLinks e (len e)) starts
        (SymPlGH.Record.Direct.eliminate e0 addr k nodes)
  | 0, links, nodes, H => by simpa [elimRibbons, SymPlGH.Record.Direct.eliminate] using H
  | k + 1, links, nodes, H => by
      have H1 := T.elimStep_okL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len e0 addr hact1
        hempty own links starts nodes H
      have := eliminate_okL hact1 hempty own starts k _ _ H1
      simpa [elimRibbons, SymPlGH.Record.Direct.eliminate, List.flatMap_append, List.append_assoc] using this

/-- **The eliminated network has anchored turn slots at every right lift** (Lemma 14.34 in the labelled frame): from
the
invariant at the lifts at the nodes, after `k` steps that leave every row empty, when every piece of an owned side, at
a
position below the length of its ribbon, lies on a strand of the given links and the caps of the removed ribbons that
holds a given start. -/
theorem eliminate_anchoredCL (hact1 : ∀ t, act t 1 = 1) (hempty : (portWordAt ws (e0, false)).length = 0)
    (own : List (Bool × ℕ)) (links : List ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ))) (starts : List (Bool × ℕ × ℕ)) (k : ℕ)
    (nodes : List (List (ℕ × Bool) × CExpr R₀.signature))
    (HE : T.ElimOKL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len addr
      own links starts nodes)
    (hrows : ∀ x ∈ SymPlGH.Record.Direct.eliminate e0 addr k nodes, x.1 = [])
    (intl : ℕ → Word → Word → List ℕ)
    (hpieces : ∀ q : Bool × ℕ × ℕ, sideOf q ∈ own → q.2.2 < len q.2.1 →
      ∃ s ∈ starts, Relation.EqvGen (fun a b => (a, b) ∈ links ++
        (elimRibbons e0 addr k nodes).flatMap fun e => capLinks e (len e)) q s) (ρ : H) :
    T.AnchoredCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF intl ρ
      (SymPlGH.Record.Direct.closeNodes e0 (SymPlGH.Record.Direct.eliminate e0 addr k nodes)) := by
  obtain ⟨data, F, PW, _, _, HL, HS, HO⟩ := T.eliminate_okL hreaders code act inProgram outP X ws letterCup couponOutL carries
    tabC tabF len e0 addr hact1 hempty own starts k links nodes HE
  have HC := T.close_okL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len e0 hempty data _ F
    PW
  have hnil : (SymPlGH.Record.Direct.eliminate e0 addr k nodes).flatMap (·.1) = [] := by
    rw [List.flatMap_eq_nil_iff]; exact hrows
  rw [hnil] at HC
  refine anchoredCL_of_correspondence (T.correspondenceOfOkL hreaders code act inProgram outP X ws letterCup couponOutL
    carries tabC tabF len ρ _ _ _ _ HC) intl (fun y j _ => fun a b h => ((HC.choose ρ).sm y j).injective h)
    (fun j hj => Or.inl ?_)
  obtain ⟨h1, h2 | h2⟩ := T.correspondence_of_ok_nodeL hreaders code act inProgram outP X ws letterCup couponOutL carries
    tabC tabF len ρ _ _ _ _ HC j hj
  · obtain ⟨dt, hdt, hq⟩ := List.mem_flatMap.mp h1
    obtain ⟨s, hs, hrel⟩ := hpieces _ (HO dt hdt _ hq) h2
    refine ⟨s, ?_, Relation.EqvGen.mono (fun a b hab => ?_) _ _ hrel⟩
    · obtain ⟨dt', hdt', h⟩ := HS s hs
      exact List.mem_flatMap.mpr ⟨dt', hdt', h⟩
    · obtain ⟨dt', hdt', h⟩ := HL (a, b) hab
      exact List.mem_flatMap.mpr ⟨dt', hdt', h⟩
  · exact ⟨_, h2, .refl _⟩

end Elimination

/-! ## The live labelling of the eliminated network at the lifts -/

section Live

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {laws : RT.Laws} {sm : Fin R₀.letters → Bool}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {rail : Letter → Bool} {d : ℕ} {code : RT.Perms ↪ Fin d} {hr : ∀ a, R₀.readerCount a ≤ d}
  {carries : Fin R₀.signature.coupons → Bool} {isStrip : ℕ → Bool} {inProgram outP : CExpr R₀.signature → H}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {len : ℕ → ℕ} {e0 : ℕ} {addr : ℕ → ℕ}

end Live

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
