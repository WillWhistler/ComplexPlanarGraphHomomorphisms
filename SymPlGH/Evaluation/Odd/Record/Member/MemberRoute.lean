module

public import SymPlGH.Evaluation.Odd.Record.RoutePlace
public import SymPlGH.Evaluation.Odd.Record.Cut.CutExchange
public import SymPlGH.Evaluation.Odd.Record.ElemGenCoords
public import SymPlGH.Evaluation.Odd.Record.CombLaws
public import SymPlGH.Evaluation.Odd.Record.CombChainLaws
public import SymPlGH.Evaluation.Odd.Record.Cut.CutWordMul
public import SymPlGH.Evaluation.Odd.Record.LetterLawsWords
public import SymPlGH.Evaluation.Odd.Record.LetterNaturalCable
public import SymPlGH.Evaluation.Odd.Record.PassageCap
public import SymPlGH.Evaluation.Odd.Record.TransferCodes

/-!
# The words along the routing of a member of the canonical family

Lemma 15.24 (the stable placement; an adjacent exchange conjugates the class subgroups).

The exchanges of the routing of a member (`memberJs`, the exchanges `CombExt.routeJs` of its source positions) carry
every list of the length of the exponent word to the list read at the source positions (`swapsWord_routeJs`). So the
routing carries the exponent word to the target word and its classes to the class map of the target word
(`swapsWord_memberJs_word`, `swapsWord_memberJs_colours`). Along the exchanges, the letters of the word after `t`
exchanges (`CombExt.routeLetters`) are the letters of its classes (`letterOf_routeLetters`), and an exchange permutes
the positions by the transposition of the exchanged pair (`getD_swapAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open RecordDatum
open scoped BigOperators

namespace CombExt

variable {α β : Type}

/-- **An exchange permutes the positions by the transposition of the exchanged pair.** -/
theorem getD_swapAt (d₀ : α) : ∀ (l : List α) (J : ℕ), J + 1 < l.length → ∀ i,
    (swapAt l J).getD i d₀ = l.getD (Equiv.swap J (J + 1) i) d₀
  | [], _, h, _ => absurd h (by simp)
  | [_], 0, h, _ => absurd h (by simp)
  | x :: y :: Q, 0, _, i => by
    rcases i with _ | _ | i
    · rw [Equiv.swap_apply_left]
      rfl
    · rw [Equiv.swap_apply_right]
      rfl
    · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      rfl
  | b :: l, J + 1, h, i => by
    rcases i with _ | i
    · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      rfl
    · show (swapAt l J).getD i d₀ = _
      rw [getD_swapAt d₀ l J (by simp only [List.length_cons] at h; omega) i, VerificationData.swap_succ_succ]
      rfl

/-- Erasing position `q` and reading at the adjusted index `dropAdj q r` gives the entry at `r`, for
`r ≠ q`. -/
theorem getD_eraseAt_dropAdj (d₀ : α) (L : List α) {q r : ℕ} (hr : r < L.length) (hrq : r ≠ q) (hq : q < L.length) :
    (L.take q ++ L.drop (q + 1)).getD (dropAdj q r) d₀ = L.getD r d₀ := by
  have hlen : (L.take q).length = q := List.length_take_of_le hq.le
  unfold dropAdj
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_take, List.length_drop]; omega),
      List.getElem_append_left (by omega), List.getElem_take, List.getD_eq_getElem _ _ hr]
  · rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_take, List.length_drop]; omega),
      List.getElem_append_right (by omega), List.getElem_drop, List.getD_eq_getElem _ _ hr]
    congr 1
    omega

/-- **The exchanges from distinct source positions carry a list to the list read at the source positions.** -/
theorem swapsWord_routeJs (d₀ : α) : ∀ (n : ℕ) (ord : List ℕ) (L : List α), ord.length = n → L.length = n →
    ord.Nodup → (∀ r ∈ ord, r < L.length) → swapsWord L (routeJs ord) = ord.map fun r => L.getD r d₀
  | 0, ord, L, h, hL, _, _ => by
    rw [List.eq_nil_of_length_eq_zero h, List.eq_nil_of_length_eq_zero hL]
    simp [routeJs, swapsWord]
  | _ + 1, [], _, h, _, _, _ => by simp at h
  | n + 1, q :: ord, L, h, hL, hnd, hlt => by
    have hq : q ∉ ord := (List.nodup_cons.mp hnd).1
    have hqL : q < L.length := hlt q List.mem_cons_self
    have hnd' : (ord.map (dropAdj q)).Nodup := by
      refine List.Nodup.map_on (fun a ha b hb e => ?_) (List.nodup_cons.mp hnd).2
      exact dropAdj_inj (fun e' : a = q => hq (e' ▸ ha)) (fun e' : b = q => hq (e' ▸ hb)) e
    have hlt' : ∀ r ∈ ord.map (dropAdj q), r < (L.take q ++ L.drop (q + 1)).length := by
      intro r hr
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
      have h1 := hlt r' (List.mem_cons_of_mem _ hr')
      have h2 : r' ≠ q := fun e => hq (e ▸ hr')
      simp only [List.length_append, List.length_take, List.length_drop]
      unfold dropAdj
      split_ifs <;> omega
    have hsplit : L = L.take q ++ L[q] :: L.drop (q + 1) := by
      rw [← List.drop_eq_getElem_cons hqL, List.take_append_drop]
    have hml : swapsWord L (mlPos q) = L[q] :: (L.take q ++ L.drop (q + 1)) := by
      have h0 := swapsWord_mlPos L[q] (L.take q) (L.drop (q + 1))
      rw [List.length_take_of_le hqL.le, ← hsplit] at h0
      exact h0
    rw [routeJs_cons q ord hq, swapsWord_append, hml, swapsWord_cons_map,
      swapsWord_routeJs d₀ n (ord.map (dropAdj q)) (L.take q ++ L.drop (q + 1))
        (by simp only [List.length_map]; simp only [List.length_cons] at h; omega)
        (by simp only [List.length_append, List.length_take, List.length_drop]; omega) hnd' hlt',
      List.map_cons, List.map_map, List.getD_eq_getElem _ _ hqL]
    congr 1
    refine List.map_congr_left fun r hr => ?_
    exact getD_eraseAt_dropAdj d₀ L (hlt r (List.mem_cons_of_mem _ hr)) (fun e => hq (e ▸ hr)) hqL

/-- Routing letters commutes with mapping a function over the word. -/
theorem map_routeLetters (f : α → β) (w : List α) (js : List ℕ) (d₀ : α) (t i : ℕ) :
    f (routeLetters w js d₀ t i) = routeLetters (w.map f) js (f d₀) t i := by
  show f ((swapsWord w (js.take t)).getD i d₀) = (swapsWord (w.map f) (js.take t)).getD i (f d₀)
  rw [← map_swapsWord f w (js.take t), List.getD_map]

/-- The level of `i` is the total length of the first `i` words when the step sizes are their
lengths. -/
theorem lvl_eq_length_flatten (r : ℕ → ℕ) (ws : List (List α)) :
    ∀ i ≤ ws.length, (∀ j < i, r j = (ws.getD j []).length) → CChain.lvl r 0 i = ((ws.take i).flatten).length
  | 0, _, _ => rfl
  | i + 1, hi, h => by
    have hlt : i < ws.length := by omega
    rw [CChain.lvl, lvl_eq_length_flatten r ws i (by omega) (fun j hj => h j (by omega)), h i (by omega),
      List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.flatten_append, List.length_append,
      List.flatten_singleton, List.getD_eq_getElem _ _ hlt]

/-- Reading the flattened list at offset `t` past the first `i` words gives the `t`-th entry of the
`i`-th word. -/
theorem getD_flatten_offset (d₀ : α) : ∀ (ws : List (List α)) (i : ℕ) (hi : i < ws.length) (t : ℕ)
    (ht : t < (ws[i]).length), ws.flatten.getD ((ws.take i).flatten.length + t) d₀ = ws[i][t]
  | [], _, hi, _, _ => absurd hi (by simp)
  | w :: ws, 0, _, t, ht => by
    simp only [List.take_zero, List.flatten_nil, List.length_nil, Nat.zero_add, List.flatten_cons]
    have ht' : t < w.length := ht
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append]; exact Nat.lt_add_right _ ht'),
      List.getElem_append_left ht']
    rfl
  | w :: ws, i + 1, hi, t, ht => by
    have ih := getD_flatten_offset d₀ ws i (by simp only [List.length_cons] at hi; omega) t ht
    rw [List.getD_eq_getElem?_getD] at ih ⊢
    simp only [List.take_succ_cons, List.flatten_cons, List.length_append]
    rw [List.getElem?_append_right (by omega), show w.length + (ws.take i).flatten.length + t - w.length =
      (ws.take i).flatten.length + t by omega, ih]
    rfl

/-- A nonempty list is its head followed by its tail. -/
theorem cons_headD_tail {w : List α} (d₀ : α) (h : w ≠ []) : w = w.headD d₀ :: w.tail := by
  cases w with
  | nil => exact absurd rfl h
  | cons x w => rfl

end CombExt

namespace VerificationData
open VerShared (routePos routePos_eq_routeJs)
open VerShared (classAverageOp opCoords)

open CombExt (pfx clsPfx length_pfx getElem_pfx clsPfx_refines)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {W : VerificationData R laws} {C : Type} [DecidableEq C] {letterOf : C → Fin W.pieces}

section Counts

variable (gens : List (W.ColouredGen C letterOf)) (U : List (Fin W.pieces)) (cls : Fin U.length → C)
  (nb : (Fin gens.length → ℕ) × (C → Bool))
  (hc : ∀ c, (expColours gens (List.ofFn nb.1)).count c = classCount cls c)

include hc

end Counts

/-! ## The coordinates of a member at the end of its routing -/
variable (W) in
/-- A generator of one letter with the zero state, padding the copies of a member beyond their number. -/
def padGen (c₀ : C) : W.ColouredGen C letterOf where
  word := [letterOf c₀]
  colour := fun _ => c₀
  colour_letter := fun ⟨0, _⟩ => rfl
  state := ⟨0, Submodule.zero_mem _⟩


/-- **The exchange carries a corner to the corner of the exchanged class map**, for any word equal to the exchanged
word. -/
theorem swapN_comp_corner_gen (w : List (Fin W.pieces)) (J : ℕ) (hJ : J + 1 < w.length) {C' : Type} [DecidableEq C']
    (cls : Fin w.length → C') (hcls : ∀ i j, cls i = cls j → w.get i = w.get j) :
    ∀ (w' : List (Fin W.pieces)) (_hw : CombExt.swapAt w J = w') (cls' : Fin w'.length → C')
      (_hcls' : ∀ (i : Fin w'.length) (k : Fin w.length), k.val = Equiv.swap J (J + 1) i.val → cls' i = cls k)
      (D : W.NMor [] w) (_hD : D.ω = opCoords w (W.classAverageOp w cls)) (D' : W.NMor [] w')
      (_hD' : D'.ω = opCoords w' (W.classAverageOp w' cls')), HEq ((W.swapN w J).comp D) D' := by
  intro w' hw
  subst hw
  intro cls' hcls' D hD D' hD'
  exact swapN_comp_corner_heq w J hJ cls hcls cls' (fun i => hcls' i _ rfl) D hD D' hD'

end VerificationData

end SymPlGH.Evaluation.Odd.Record
