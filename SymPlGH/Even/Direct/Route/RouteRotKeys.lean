module

public import SymPlGH.Even.Direct.Route.RouteRailKeys
public import SymPlGH.Even.Direct.Route.RouteCopyKeys
public import SymPlGH.Even.Direct.PhysicalEntries
public import SymPlGH.Problem.Marked.MarkedBoundaryRotate

/-!
# The passages of the dual rails from the right are bank members

Theorem 14.1 (the blocks of the passage of a physical strand through an
old letter are a nonzero multiple of the compression of an actual placed crossing), Lemma 14.37 (the passages of the
dual rails).

The crossing of a strand over a word (`ActualLetter.crossing`), a gadget from `s :: x` to `x ++ [s]`, has a turn: the
same marked graph with its boundary rotated by one position, a gadget from `x ++ [s]` to `s :: x` whose entry at the
output `c :: y` and the input `w ++ [c']` is the entry of the crossing at the output `y ++ [c']` and the input
`c :: w` (`strandTurn`, `table_strandTurn`). The coupon of the passage of the dual rail of the shore `s` through an old
letter `z` from the right (words `[z, A_sᵛ] → [A_sᵛ, z]`, entry the block of the dual letter, `rotRailEntry`) is by
the mate law the passage of `A_s` through `z` with its two strand colours exchanged, so it is a nonzero multiple of
the compression of the turn of the crossing of `z`: a bank member at the charts of its words
(`EvenDatumCore.couponMem_rot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Matrix Kronecker

/-! ## The turn of a crossing -/

section Turn

/-- An arithmetic identity for the length of the strand turn. -/
theorem strandTurn_len₁ (n : ℕ) : n + n + 1 + 1 = (n + 1) + (n + 1) := by omega

/-- An arithmetic identity for the length of the strand turn. -/
theorem strandTurn_len₂ (n : ℕ) : (n + 1) + (n + 1) = 1 + (n + n + 1) := by omega

/-- The position on the contour of a crossing read at the position `t` of the contour of its turn: the position
before `t`, cyclically. -/
def strandTurnIdx (n : ℕ) (t : Fin ((n + 1) + (n + 1))) : Fin ((n + 1) + (n + 1)) :=
  Fin.cast (strandTurn_len₁ n)
    ((finAddFlip : Fin ((n + n + 1) + 1) ≃ Fin (1 + (n + n + 1))).symm (Fin.cast (strandTurn_len₂ n) t))

/-- The position after `t`, cyclically: the inverse of `strandTurnIdx`. -/
def strandTurnInv (n : ℕ) (t : Fin ((n + 1) + (n + 1))) : Fin ((n + 1) + (n + 1)) :=
  Fin.cast (strandTurn_len₂ n).symm
    ((finAddFlip : Fin ((n + n + 1) + 1) ≃ Fin (1 + (n + n + 1))) (Fin.cast (strandTurn_len₁ n).symm t))

/-- The strand turn index inverts its inverse. -/
theorem strandTurnIdx_inv (n : ℕ) (t : Fin ((n + 1) + (n + 1))) : strandTurnIdx n (strandTurnInv n t) = t := by
  simp [strandTurnIdx, strandTurnInv]

/-- The strand turn index sends `0` to `n + n + 1` and every other index `t` to `t - 1`. -/
theorem strandTurnIdx_val (n : ℕ) (t : Fin ((n + 1) + (n + 1))) :
    (strandTurnIdx n t).val = if t.val = 0 then n + n + 1 else t.val - 1 := by
  have ht := t.isLt
  unfold strandTurnIdx
  rw [Fin.val_cast]
  split_ifs with h
  · have e : (finAddFlip : Fin ((n + n + 1) + 1) ≃ Fin (1 + (n + n + 1))).symm (Fin.cast (strandTurn_len₂ n) t) =
        Fin.natAdd (n + n + 1) (0 : Fin 1) := by
      rw [Equiv.symm_apply_eq, finAddFlip_apply_natAdd]
      exact Fin.ext (by simp [h])
    rw [e]
    simp
  · have e : (finAddFlip : Fin ((n + n + 1) + 1) ≃ Fin (1 + (n + n + 1))).symm (Fin.cast (strandTurn_len₂ n) t) =
        Fin.castAdd 1 (⟨t.val - 1, by omega⟩ : Fin (n + n + 1)) := by
      rw [Equiv.symm_apply_eq, finAddFlip_apply_castAdd]
      exact Fin.ext (by simp; omega)
    rw [e]
    simp

/-- The operator contour at values, in closed form. -/
theorem operatorContour_val {S : Type} {a b : ℕ} (X : Fin a → S) (Y : Fin b → S) (t : Fin (a + b)) :
    operatorContour X Y t =
      if h : t.val < a then X (Fin.rev ⟨t.val, h⟩) else Y ⟨t.val - a, by have := t.isLt; omega⟩ := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) t
  · simp [operatorContour, Fin.append_left, i.isLt]
  · have hj : ¬ (Fin.natAdd a j).val < a := by simp
    rw [dite_eq_right hj]
    simp [operatorContour, Fin.append_right]

/-- A snoc at an index `k` below `n` is the entry of `w` at `k`, and at `n` it is the appended
    entry. -/
theorem snoc_val {S : Type} {n : ℕ} (w : Fin n → S) (c : S) (k : ℕ) (hk : k < n + 1) :
    (Fin.snoc w c : Fin (n + 1) → S) ⟨k, hk⟩ = if h : k < n then w ⟨k, h⟩ else c := by
  by_cases h : k < n
  · rw [dite_eq_left h]
    have e : (⟨k, hk⟩ : Fin (n + 1)) = Fin.castSucc ⟨k, h⟩ := Fin.ext rfl
    rw [e, Fin.snoc_castSucc]
  · rw [dite_eq_right h]
    have e : (⟨k, hk⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [e, Fin.snoc_last]

/-- A cons at index `0` is the new head, and at any other index `k` it is the entry of the tail at
    `k - 1`. -/
theorem cons_val {S : Type} {n : ℕ} (c : S) (y : Fin n → S) (k : ℕ) (hk : k < n + 1) :
    (Fin.cons c y : Fin (n + 1) → S) ⟨k, hk⟩ = if h : k = 0 then c else y ⟨k - 1, by omega⟩ := by
  cases k with
  | zero =>
    have e : (⟨0, hk⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp)
    rw [e, Fin.cons_zero, dite_eq_left rfl]
  | succ k =>
    have e : (⟨k + 1, hk⟩ : Fin (n + 1)) = Fin.succ ⟨k, by omega⟩ := Fin.ext rfl
    rw [e, Fin.cons_succ, dite_eq_right (by omega : ¬ (k + 1 = 0))]
    exact congrArg y (Fin.mk.inj_iff.mpr (by omega))

/-- The reversal of an index `k` below `n + 1` is `n - k`. -/
theorem rev_val' {n k : ℕ} (hk : k < n + 1) : (Fin.rev (⟨k, hk⟩ : Fin (n + 1))) = ⟨n - k, by omega⟩ :=
  Fin.ext (by simp only [Fin.val_rev]; omega)

/-- **The contour of a turn is the contour of the crossing rotated by one position.** -/
theorem operatorContour_strandTurn {S : Type} {n : ℕ} (w y : Fin n → S) (c c' : S) :
    operatorContour (Fin.snoc w c' : Fin (n + 1) → S) (Fin.cons c y : Fin (n + 1) → S) =
      operatorContour (Fin.cons c w : Fin (n + 1) → S) (Fin.snoc y c' : Fin (n + 1) → S) ∘ strandTurnIdx n := by
  funext t
  have ht := t.isLt
  rw [Function.comp_apply]
  by_cases h0 : t.val = 0
  · have e : strandTurnIdx n t = ⟨n + n + 1, by omega⟩ := Fin.ext (by rw [strandTurnIdx_val, ite_eq_left h0])
    rw [e, operatorContour_val, operatorContour_val]
    dsimp only
    rw [dite_eq_left (show t.val < n + 1 by omega), dite_eq_right (show ¬ (n + n + 1 < n + 1) by omega), rev_val',
      snoc_val, snoc_val, dite_eq_right (show ¬ (n - t.val < n) by omega),
      dite_eq_right (show ¬ (n + n + 1 - (n + 1) < n) by omega)]
  · have e : strandTurnIdx n t = ⟨t.val - 1, by omega⟩ := Fin.ext (by rw [strandTurnIdx_val, ite_eq_right h0])
    rw [e, operatorContour_val, operatorContour_val]
    dsimp only
    by_cases h1 : t.val < n + 1
    · rw [dite_eq_left h1, dite_eq_left (show t.val - 1 < n + 1 by omega), rev_val', rev_val', snoc_val, cons_val,
        dite_eq_left (show n - t.val < n by omega), dite_eq_right (show ¬ (n - (t.val - 1) = 0) by omega)]
      exact congrArg w (Fin.mk.inj_iff.mpr (by omega))
    · rw [dite_eq_right h1, cons_val]
      by_cases h3 : t.val = n + 1
      · rw [dite_eq_left (show t.val - (n + 1) = 0 by omega), dite_eq_left (show t.val - 1 < n + 1 by omega), rev_val',
          cons_val, dite_eq_left (show n - (t.val - 1) = 0 by omega)]
      · rw [dite_eq_right (show ¬ (t.val - (n + 1) = 0) by omega), dite_eq_right (show ¬ (t.val - 1 < n + 1) by omega),
          snoc_val, dite_eq_left (show t.val - 1 - (n + 1) < n by omega)]
        exact congrArg y (Fin.mk.inj_iff.mpr (by omega))

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {s : Bool} {u : Fin n → Bool}
  {p : Fin n → R.PortCurrent}
  (G : MarkedRectangularOperator R (Fin.cons s u : Fin (n + 1) → Bool) (Fin.snoc u s : Fin (n + 1) → Bool)
    (Fin.cons 0 p : Fin (n + 1) → R.PortCurrent) (Fin.snoc p 0 : Fin (n + 1) → R.PortCurrent))

/-- The word of the strand turn, in closed form. -/
theorem strandTurn_word :
    ((operatorContour (Fin.cons s u : Fin (n + 1) → Bool) (Fin.snoc u s : Fin (n + 1) → Bool) ∘
      Fin.cast (strandTurn_len₁ n)) ∘ (finAddFlip : Fin ((n + n + 1) + 1) ≃ Fin (1 + (n + n + 1))).symm) ∘
        Fin.cast (strandTurn_len₂ n) =
      operatorContour (Fin.snoc u s : Fin (n + 1) → Bool) (Fin.cons s u : Fin (n + 1) → Bool) :=
  (operatorContour_strandTurn u u s s).symm

/-- The marked graph of a crossing with its boundary rotated by one position. -/
def strandTurnGadget :
    ResidueBoundaryGadget R (operatorContour (Fin.snoc u s : Fin (n + 1) → Bool) (Fin.cons s u : Fin (n + 1) → Bool)) :=
  (strandTurn_word (s := s) (u := u)) ▸ ((G.gadget.castMarkedBoundary (strandTurn_len₁ n)).rotateMarkedBoundary
    (a := n + n + 1) (b := 1)).castMarkedBoundary (strandTurn_len₂ n)

/-- The port currents of the strand turn gadget are those of the gadget at the turned index. -/
theorem strandTurnGadget_current (t : Fin ((n + 1) + (n + 1))) :
    (strandTurnGadget G).portCurrent t = G.gadget.portCurrent (strandTurnIdx n t) := by
  unfold strandTurnGadget
  rw [ResidueBoundaryGadget.castMarkedWord_current, ResidueBoundaryGadget.castMarkedBoundary_current,
    ResidueBoundaryGadget.rotateMarkedBoundary_current, ResidueBoundaryGadget.castMarkedBoundary_current]
  rfl

/-- The tensor of the strand turn gadget is the tensor of the gadget at the turned pins. -/
theorem strandTurnGadget_tensor (pins : Fin ((n + 1) + (n + 1)) → Fin l ⊕ Fin r) :
    (strandTurnGadget G).tensor pins = G.gadget.tensor (pins ∘ strandTurnInv n) := by
  unfold strandTurnGadget
  rw [ResidueBoundaryGadget.castMarkedWord_tensor, ResidueBoundaryGadget.castMarkedBoundary_tensor,
    ResidueBoundaryGadget.rotateMarkedBoundary_tensor, ResidueBoundaryGadget.castMarkedBoundary_tensor]
  rfl

/-- **The turn of a crossing** (Theorem 14.1 and Lemma 14.37): the crossing of a strand over a word, a gadget from
`s:: x` to `x ++ [s]`, read from `x ++ [s]` to `s:: x` with its marked boundary rotated by one position; the two
strand ports change sides and keep the current `0`. -/
def strandTurn : MarkedRectangularOperator R (Fin.snoc u s : Fin (n + 1) → Bool) (Fin.cons s u : Fin (n + 1) → Bool)
    (Fin.snoc p 0 : Fin (n + 1) → R.PortCurrent) (Fin.cons 0 p : Fin (n + 1) → R.PortCurrent) where
  gadget := strandTurnGadget G
  entry i := by
    rw [strandTurnGadget_current]
    induction i using Fin.lastCases with
    | last =>
      have e : strandTurnIdx n (Fin.castAdd (n + 1) (Fin.last n).rev) = Fin.natAdd (n + 1) (Fin.last n) := by
        apply Fin.ext
        rw [strandTurnIdx_val, Fin.val_castAdd, Fin.val_rev, Fin.val_last, Fin.val_natAdd, Fin.val_last,
          ite_eq_left (by omega)]
        omega
      rw [e]
      simpa using G.exit (Fin.last n)
    | cast i =>
      have hi := i.isLt
      have e : strandTurnIdx n (Fin.castAdd (n + 1) (Fin.castSucc i).rev) = Fin.castAdd (n + 1) (Fin.succ i).rev := by
        apply Fin.ext
        rw [strandTurnIdx_val, Fin.val_castAdd, Fin.val_castAdd, Fin.val_rev, Fin.val_rev, Fin.val_castSucc,
          Fin.val_succ, ite_eq_right (by omega)]
        omega
      rw [e]
      simpa using G.entry (Fin.succ i)
  exit j := by
    rw [strandTurnGadget_current]
    induction j using Fin.cases with
    | zero =>
      have e : strandTurnIdx n (Fin.natAdd (n + 1) (0 : Fin (n + 1))) = Fin.castAdd (n + 1) (0 : Fin (n + 1)).rev := by
        apply Fin.ext
        rw [strandTurnIdx_val, Fin.val_castAdd, Fin.val_rev, Fin.val_natAdd, Fin.val_zero, ite_eq_right (by omega)]
      rw [e]
      simpa using G.entry 0
    | succ j =>
      have hj := j.isLt
      have e : strandTurnIdx n (Fin.natAdd (n + 1) (Fin.succ j)) = Fin.natAdd (n + 1) (Fin.castSucc j) := by
        apply Fin.ext
        rw [strandTurnIdx_val, Fin.val_natAdd, Fin.val_natAdd, Fin.val_succ, Fin.val_castSucc,
          ite_eq_right (by omega)]
        omega
      rw [e]
      simpa using G.exit (Fin.castSucc j)

/-- **The entries of the turn are the entries of the crossing at the rotated cut.** -/
theorem table_strandTurn (c c' : Fin l ⊕ Fin r) (y w : Fin n → Fin l ⊕ Fin r) :
    (strandTurn G).table (Fin.cons c y) (Fin.snoc w c') = G.table (Fin.snoc y c') (Fin.cons c w) := by
  change (strandTurnGadget G).tensor (operatorContour (Fin.snoc w c' : Fin (n + 1) → Fin l ⊕ Fin r)
    (Fin.cons c y : Fin (n + 1) → Fin l ⊕ Fin r)) =
    G.gadget.tensor (operatorContour (Fin.cons c w : Fin (n + 1) → Fin l ⊕ Fin r)
      (Fin.snoc y c' : Fin (n + 1) → Fin l ⊕ Fin r))
  rw [strandTurnGadget_tensor, operatorContour_strandTurn]
  congr 1
  funext t
  simp only [Function.comp_apply, strandTurnIdx_inv]

end Turn

/-! ## The passages of the dual rails -/

/-- Summing the turn sum against the Kronecker deltas at `c1` and `c2` sets the summed letters `y0`
    and `x0` to `c1` and `c2`. -/
theorem collapse_turn {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ] (c1 c2 : α)
    (f : β → ℂ) (h : γ → ℂ) (g : α → β → α → γ → ℂ) :
    ∑ x0, ∑ w, (∑ y0, ∑ y, star ((if y0 = c1 then (1 : ℂ) else 0) * f y) * g y0 y x0 w) *
      (h w * if x0 = c2 then 1 else 0) =
      ∑ w, (∑ y, star (f y) * g c1 y c2 w) * h w := by
  rw [Finset.sum_eq_single c2 (fun x _ hx => by simp [hx]) (by simp)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single c1 (fun y0 _ hy => by simp [hy]) (by simp)]
  simp

section Rot

variable {q : ℕ} {P : Presentation q q} (R₀ : ResiduePalette P) {L : ExactFieldPresentation} [StarRing L.K]
  (ι : P.field.K →+* L.K) (period : ℕ)
  (ι_emb : ∀ z, L.complexEmbedding (ι z) = P.field.complexEmbedding z)
  (star_emb : ∀ z : L.K, L.complexEmbedding (star z) = star (L.complexEmbedding z))

/-- **The rotated passage is the passage with its strand colours exchanged** (Theorem 14.1): by the
mate law, the block of
the dual letter at the strand colours `(m, i)` and the letter indices `(a, a')` is the block of the letter at the
strand colours `(i, m)` and the letter indices `(a', a)`. -/
theorem rotRailEntry_mate {K' : Type} [Field K'] [StarRing K'] {R : ResiduePalette P} {ιK : P.field.K →+* K'}
    {T : ReplayTable K'} {fine : ℕ → List Bool} {embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K'}
    {current : ℕ → List R.PortCurrent} {z1 : ℕ} (A : ActualLetter R ιK T fine embed current z1) (s zo : Bool)
    (m a' a i : ℕ) : T.pass s (z1, !zo) m i a a' = T.pass s (z1, zo) i m a' a := by
  cases zo
  · exact A.mate s m i a a'
  · exact (A.mate s i m a' a).symm

include ι_emb star_emb in
/-- **The passage of a dual rail from the right through an old letter is a bank member at the charts of its words**
(Theorem 14.1 and Lemma 14.37): the coupon on `[z, A_sᵛ] → [A_sᵛ, z]` with the blocks of the passage of `A_s` through
the dual letter of `z`, a nonzero multiple of the compression of the turn of the crossing of `z`. -/
theorem EvenDatumCore.couponMem_rot {names : List ℕ} (T : ReplayTable L.K)
    (C : EvenDatumCore L.K L.complexEmbedding names T.alphabet.dim) (f : ℂ → L.K) (conj : L.K →+* L.K)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    {fine : ℕ → List Bool} {embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → L.K} {current : ℕ → List R₀.PortCurrent}
    {couponType : ℕ → Word × Word} {codeWord : ℕ → List Bool} {codeCurrent : ℕ → List R₀.PortCurrent}
    {codeEmbed : ℕ → ℕ → List (Fin q ⊕ Fin q) → L.K}
    (actual : ReplayTable.ActualFor R₀ ι T fine embed current couponType codeWord codeCurrent codeEmbed)
    (codePl : ∀ s, PortPlacement (localExt R₀ period ι) (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement (localExt R₀ period ι) (Fin (T.alphabet.dim names[i])))
    (placed : ∀ x ∈ T.oldLetters, (pl (C.nameIdx x)).PlacedAs (fine x) ((current x).map (R₀.loosenCurrent period))
      (fun a c => L.complexEmbedding (embed x a c)))
    (old : ∀ x ∈ T.oldLetters, x ∈ names) (s : Bool) (hA : T.L.strand s ∈ names)
    (placedA : (pl (C.nameIdx (T.L.strand s))).PlacedAs [s] [0] (railEmbed s)) (hq : T.q = q)
    (z : Letter) (hz : z.1 ∈ T.oldLetters) (k : Fin C.coupons)
    (hw : C.couponWords k = ([z, (T.L.strand s, true)], [(T.L.strand s, true), z]))
    (ht : ∀ o i, C.couponTable k o i = rotRailEntry T s z o i) :
    C.CouponMem R₀ ι period f conj codePl pl k := by
  obtain ⟨z1, zo⟩ := z
  have hzA : z1 ≠ T.L.strand s := by
    intro h
    rw [h] at hz
    cases s
    · exact T.physicalLetters.1 hz
    · exact T.physicalLetters.2.1 hz
  obtain ⟨c, hc, G, hG⟩ := (actual.letter z1 hz).crossing s zo
  set A := T.L.strand s with hAdef
  have eF : orFine (railFine A s fine) (A, true) = [s] := by simp [orFine, railFine]
  have eFz : orFine (railFine A s fine) (z1, zo) = orFine fine (z1, zo) := by simp [orFine, railFine, hzA]
  have hfU : wordFine (railFine A s fine) [(z1, zo), (A, true)] = orFine fine (z1, zo) ++ [s] := by
    simp [wordFine, eF, eFz]
  have hfV : wordFine (railFine A s fine) [(A, true), (z1, zo)] = s :: orFine fine (z1, zo) := by
    simp [wordFine, eF, eFz]
  have eC : orCurrent (localExt R₀ period ι) (railCur R₀ ι period A current) (A, true) = [0] := by
    simp [orCurrent, railCur]
  have eCz : orCurrent (localExt R₀ period ι) (railCur R₀ ι period A current) (z1, zo) =
      (orCurrent R₀ current (z1, zo)).map (R₀.loosenCurrent period) := by
    cases zo <;> simp [orCurrent, railCur, hzA, List.map_reverse, List.map_map, Function.comp_def,
      loosenCurrent_neg]
  have hcU : wordCurrent (localExt R₀ period ι) (railCur R₀ ι period A current) [(z1, zo), (A, true)] =
      (orCurrent R₀ current (z1, zo)).map (R₀.loosenCurrent period) ++ [0] := by
    simp [wordCurrent, eC, eCz]
  have hcV : wordCurrent (localExt R₀ period ι) (railCur R₀ ι period A current) [(A, true), (z1, zo)] =
      0 :: (orCurrent R₀ current (z1, zo)).map (R₀.loosenCurrent period) := by
    simp [wordCurrent, eC, eCz]
  have hX : (wordFine (railFine A s fine) [(z1, zo), (A, true)]).length = (orFine fine (z1, zo)).length + 1 := by
    rw [hfU, List.length_append]; rfl
  have hY : (wordFine (railFine A s fine) [(A, true), (z1, zo)]).length = (orFine fine (z1, zo)).length + 1 := by
    rw [hfV]; rfl
  have hlen : (orCurrent R₀ current (z1, zo)).length = (orFine fine (z1, zo)).length := by
    cases zo <;> simp [orCurrent, orFine, (actual.letter z1 hz).currentLength]
  have uEq : (Fin.snoc (orFine fine (z1, zo)).get s : Fin ((orFine fine (z1, zo)).length + 1) → Bool) ∘ Fin.cast hX =
      fun j => (wordFine (railFine A s fine) [(z1, zo), (A, true)]).getD j.val false :=
    funext fun j => by
      rw [Function.comp_apply, snoc_get_cast _ _ false hX j]
      exact (congrArg (fun l : List Bool => l.getD j.val false) hfU).symm
  have vEq : (Fin.cons s (orFine fine (z1, zo)).get : Fin ((orFine fine (z1, zo)).length + 1) → Bool) ∘ Fin.cast hY =
      fun j => (wordFine (railFine A s fine) [(A, true), (z1, zo)]).getD j.val false :=
    funext fun j => by
      rw [Function.comp_apply, cons_get_cast _ _ false hY j]
      exact (congrArg (fun l : List Bool => l.getD j.val false) hfV).symm
  have pEq : (R₀.loosenCurrent period ∘ Fin.snoc (currentAt R₀ (orCurrent R₀ current (z1, zo))) 0) ∘ Fin.cast hX =
      fun j => currentAt (localExt R₀ period ι)
        (wordCurrent (localExt R₀ period ι) (railCur R₀ ι period A current) [(z1, zo), (A, true)]) j := by
    funext j
    obtain ⟨v, hv⟩ := j
    rw [hcU]
    simp only [Function.comp_apply, Fin.snoc, Fin.cast_mk]
    unfold currentAt
    by_cases hl : v < (orFine fine (z1, zo)).length
    · simp only [hl, ↓reduceDIte]
      rw [List.getD_append _ _ _ _ (by simp; omega)]
      exact currentAt_map R₀ _ (R₀.loosenCurrent_zero period) _ (⟨v, hl⟩ : Fin _)
    · have hv' : v = (orFine fine (z1, zo)).length := by omega
      subst hv'
      simp only [hl, ↓reduceDIte]
      rw [cast_eq, R₀.loosenCurrent_zero, List.getD_append_right _ _ _ _ (by simp; omega)]
      simp [hlen]
  have qEq : (R₀.loosenCurrent period ∘ Fin.cons 0 (currentAt R₀ (orCurrent R₀ current (z1, zo)))) ∘ Fin.cast hY =
      fun j => currentAt (localExt R₀ period ι)
        (wordCurrent (localExt R₀ period ι) (railCur R₀ ι period A current) [(A, true), (z1, zo)]) j := by
    funext j
    obtain ⟨v, hv⟩ := j
    rw [hcV]
    cases v with
    | zero =>
      change R₀.loosenCurrent period 0 = _
      rw [R₀.loosenCurrent_zero]
      rfl
    | succ v =>
      change R₀.loosenCurrent period ((orCurrent R₀ current (z1, zo)).getD v 0) = _
      unfold currentAt
      rw [List.getD_cons_succ]
      exact currentAt_map R₀ _ (R₀.loosenCurrent_zero period) _ (⟨v, by omega⟩ : Fin (v + 1))
  have hG1 := ResiduePalette.currentCodeMapBank_coefficientExtend ι ι_emb
    (ResiduePalette.currentCodeMapBank_phaseLoosened period (R₀.table_mem (strandTurn G)))
  have hN := (localExt R₀ period ι).currentCodeMapBank_recastCuts hG1 hX hY uEq vEq pEq qEq
    (colouringCast hX) (colouringCast hY) (Matrix.submatrix_one_equiv (colouringCast hX))
    (Matrix.submatrix_one_equiv (colouringCast hY))
  have pA : (pl (C.nameIdx A)).PlacedAs (railFine A s fine A) (railCur R₀ ι period A current A)
      (railEmb A s embed A) := by
    rw [show railFine A s fine A = [s] from ite_eq_left rfl,
      show railCur R₀ ι period A current A = [0] from ite_eq_left rfl,
      show railEmb A s embed A = railEmbed s from funext fun _ => funext fun _ => ite_eq_left rfl]
    exact placedA
  have pz : (pl (C.nameIdx z1)).PlacedAs (railFine A s fine z1) (railCur R₀ ι period A current z1)
      (railEmb A s embed z1) := by
    rw [show railFine A s fine z1 = fine z1 from ite_eq_right hzA,
      show railCur R₀ ι period A current z1 = (current z1).map (R₀.loosenCurrent period) from ite_eq_right hzA,
      show railEmb A s embed z1 = fun a c => L.complexEmbedding (embed z1 a c) from
        funext fun _ => funext fun _ => ite_eq_right hzA]
    exact placed z1 hz
  have hpl : ∀ a ∈ [(z1, zo), (A, true)], a.1 ∈ names ∧ (pl (C.nameIdx a.1)).PlacedAs (railFine A s fine a.1)
      (railCur R₀ ι period A current a.1) (railEmb A s embed a.1) := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨old z1 hz, pz⟩
    · exact ⟨hA, pA⟩
  refine C.couponMem_of_physical R₀ ι period f conj hf codePl pl (railFine A s fine) (railEmb A s embed)
    (railCur R₀ ι period A current) k [(z1, zo), (A, true)] [(A, true), (z1, zo)] (by rw [hw]) (by rw [hw])
    hpl (fun a ha => hpl a (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢; tauto)) hN c hc ?_
  have dimz : T.alphabet.dim z1 = T.old.dim z1 := by
    have h1 : z1 ≠ T.L.strandL := fun e => T.physicalLetters.1 (e ▸ hz)
    have h2 : z1 ≠ T.L.strandR := fun e => T.physicalLetters.2.1 (e ▸ hz)
    have h3 : z1 ≠ T.L.host := fun e => T.physicalLetters.2.2 (e ▸ hz)
    simp [ReplayTable.alphabet, physicalAlphabet, h1, h2, h3]
  have dimA : T.alphabet.dim A = q := (T.dim_strand s).trans hq
  have eE : orEmbed (railEmb A s embed) (A, true) = orEmbed (fun _ => railEmbed s) (A, true) := by
    funext a w
    simp [orEmbed, railEmb]
  have eEz : orEmbed (railEmb A s embed) (z1, zo) =
      orEmbed (fun m a w => L.complexEmbedding (embed m a w)) (z1, zo) := by
    funext a w
    simp [orEmbed, railEmb, hzA]
  intro o i ho hi
  obtain ⟨m, a', rfl, hm, ha'⟩ := valid_pair ho
  obtain ⟨a, i', rfl, ha, hi'⟩ := valid_pair hi
  have hmq : m < q := dimA ▸ hm
  have hi'q : i' < q := dimA ▸ hi'
  have hlz : ∀ y : Fin (orFine fine (z1, zo)).length → Fin q ⊕ Fin q,
      (List.ofFn y).length = (orFine fine (z1, zo)).length := fun y => List.length_ofFn
  have wU : ∀ (w : Fin (orFine fine (z1, zo)).length → Fin q ⊕ Fin q) (x0 : Fin q ⊕ Fin q),
      wordEmbed (railFine A s fine) (railEmb A s embed) [(z1, zo), (A, true)] [a, i'] (List.ofFn w ++ [x0]) =
        orEmbed (fun m a w => L.complexEmbedding (embed m a w)) (z1, zo) a (List.ofFn w) *
          (if x0 = strandColour s ⟨i', hi'q⟩ then 1 else 0) := by
    intro w x0
    simp only [wordEmbed, eF, eFz, eE, eEz]
    rw [List.take_left' (hlz w), List.drop_left' (hlz w)]
    simp [wordEmbed, orEmbed_rail s A true hi'q x0]
  have wV : ∀ (y0 : Fin q ⊕ Fin q) (y : Fin (orFine fine (z1, zo)).length → Fin q ⊕ Fin q),
      wordEmbed (railFine A s fine) (railEmb A s embed) [(A, true), (z1, zo)] [m, a'] (y0 :: List.ofFn y) =
        (if y0 = strandColour s ⟨m, hmq⟩ then 1 else 0) *
          orEmbed (fun m a w => L.complexEmbedding (embed m a w)) (z1, zo) a' (List.ofFn y) := by
    intro y0 y
    simp only [wordEmbed, eF, eFz, eE, eEz, List.length_singleton, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero]
    rw [List.take_of_length_le (hlz y).le, List.drop_of_length_le (hlz y).le]
    simp [wordEmbed, orEmbed_rail s A true hmq y0]
  rw [ht]
  change L.complexEmbedding (T.pass s (z1, !zo) m i' a a') = _
  rw [rotRailEntry_mate (actual.letter z1 hz) s zo m a' a i']
  change L.complexEmbedding (T.pass s (z1, zo) (⟨i', hi'q⟩ : Fin q) (⟨m, hmq⟩ : Fin q) a' a) = _
  rw [hG _ _ a' a (dimz ▸ ha') (dimz ▸ ha), sum_colouringCast hX, sum_fin_snoc]
  simp only [sum_colouringCast hY, Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.map_apply,
    ofFn_colouringCast_symm, sum_fin_cons, List.ofFn_cons, ofFn_snoc_eq, wU, wV, table_strandTurn, map_mul, map_sum,
    star_emb, ι_emb, orEmbed_map L.complexEmbedding star_emb]
  simp only [collapse_turn]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

end Rot

end SymPlGH.Record.Direct
