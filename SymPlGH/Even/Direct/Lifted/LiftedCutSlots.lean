module

public import SymPlGH.Even.Direct.Lifted.LiftedStrandAgreeCuts
public import SymPlGH.Even.Direct.Lifted.LiftedReadTrees
public import SymPlGH.Even.Direct.OwnerCuts

/-!
# The returns of the cut circles of an owner at the lifts

Lemma 14.34, read at the lifts.

A circle inside an owner is cut at a read cap and read there by its variable; it returns to the cap on the dual of the
cut letter. A read layer of a cut compatible at a lift reads at its variable the position of the cut letter and leaves
its input (`cutLayer_flowL`, `cutLayer_flowL_eq`); a read cap compatible off the pairs reads the positions of its input
at its turn slots, diagonal off the pairs (`cap_partsL`, `cutCap_partsL`). So the variable of a cut holds the slot of
its cut letter, and the slot of the dual letter, the return, when the pair is off the pairs (`cutCap_slotsL`). The
hypotheses of a reading split at composites and tensor products (`flowHypsFL_comp_split`,
`flowHypsFL_tensor_split`), and at every reading of a recipe, and of an owner with its reads, compatible off the pairs
the variable of every cut holds the slot of its return when that slot is off the pairs (`passCuts_slotsL`,
`compatFL_of_withReads`, `retSlots_ownerL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section CutLayer

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (free : List ℕ)

/-- A cut layer satisfies the flow at the lifts when its letter is the cut letter. -/
theorem cutLayer_flowL (a : Fin R₀.letters) (A : ℕ) (t : ℕ × ℕ × ℕ) (ρ : H) (tb : ℕ)
    (yl tl : List (Fin d)) (σ : TSel R₀.readerCount) {x : Letter} (hx : ws.word t.2.1 = [x])
    (h : T.StrandCompatibleCFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF free ρ
      (cutLayer a A t) tb yl tl σ) :
    1 ≤ yl.length ∧ TSel.pos σ ((ws.word A).length + (ws.word t.1).length) = slotVal yl 0 := by
  simp only [cutLayer, readPiece, LiftedLetters.StrandCompatibleCFL, occReadNode, occReadLeg, Bool.or_false,
    Bool.false_eq_true, nVars, CExpr.varKinds, List.length_nil, List.length_append, List.drop_zero,
    LiftedLetters.flowCL, topCL, LiftedLetters.moveSel_one, inLen, portWordAt, ↓reduceIte,
    length_dualWord, true_and, and_true, hx] at h
  rcases yl with _ | ⟨y0, yl⟩
  · simp at h
  · simp [TSel.pos, slotVal, List.getElem?_drop] at h ⊢
    exact h

/-- The flow of a cut layer at the lifts, in closed form. -/
theorem cutLayer_flowL_eq (hact1 : ∀ t, act t 1 = 1) (a : Fin R₀.letters) (A : ℕ) (t : ℕ × ℕ × ℕ) (ρ : H)
    (yl tl : List (Fin d)) (σ : TSel R₀.readerCount) {x : Letter} (hx : ws.word t.2.1 = [x])
    (i : Fin (R₀.readerCount a)) (he : σ[(ws.word A).length + (ws.word t.1).length]? = some ⟨a, i⟩)
    (hy : slotVal yl 0 = i.val) (hyl : 1 ≤ yl.length) :
    T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (cutLayer a A t) yl tl σ = σ := by
  simp only [cutLayer, readPiece, LiftedLetters.flowCL, nVars, CExpr.varKinds, List.length_nil, List.length_append,
    List.drop_zero, topCL, hact1, mul_one, LiftedLetters.moveSel_one, inLen, portWordAt, ↓reduceIte,
    length_dualWord, hx, Bool.false_eq_true]
  obtain ⟨y0, yr, rfl⟩ : ∃ y0 yr, yl = y0 :: yr := by
    cases yl with
    | nil => simp at hyl
    | cons y0 yr => exact ⟨y0, yr, rfl⟩
  have hy0 : y0.val = i.val := by simpa [slotVal] using hy
  have hrd : (readsSel [a] (List.take (0 + [some a].length) (y0 :: yr))).getD [] =
      ([⟨a, i⟩] : TSel R₀.readerCount) := by
    simp [readsSel, hy0, i.isLt]
  have hd : (σ.drop (ws.word A).length).drop (ws.word t.1).length =
      ⟨a, i⟩ :: σ.drop ((ws.word A).length + (ws.word t.1).length + 1) := by
    rw [List.drop_drop, List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp he).1]
    congr 1
    exact (List.getElem?_eq_some_iff.mp he).2
  rw [hrd, List.length_singleton, List.singleton_append, hd, List.drop_one, List.tail_cons, ← hd,
    List.take_append_drop, List.take_append_drop]

/-- **A read cap compatible off the pairs** reads the positions of its input at its turn slots, diagonal off the
pairs. -/
theorem cap_partsL (A : ℕ) (ρ : H) (tb : ℕ) (y tl : List (Fin d)) (σ : TSel R₀.readerCount)
    (hA : ¬turnCoords X letterCup ws (.cap (A, false)) = [])
    (h : T.StrandCompatibleCFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF free ρ
      (.cap (A, false)) tb y tl σ) :
    (∀ k < (ws.word A).length + (ws.word A).length, TSel.pos σ k = slotVal tl k) ∧
      TurnDiagF (ws.word A).length tb free (slotVal tl) := by
  simp only [LiftedLetters.StrandCompatibleCFL, hA, ↓reduceIte] at h
  split at h
  · rename_i tw htw
    have hl : ((WordNode.dualWord (portWordAt ws (A, false)) ++ portWordAt ws (A, false)).map X.letterOf).length =
        (ws.word A).length + (ws.word A).length := by
      simp [length_dualWord, portWordAt]
    have hp : ∀ k < (ws.word A).length + (ws.word A).length, tw.pos k = slotVal tl k := fun k hk => by
      rw [pos_of_readsSel _ tl tw htw k (by rw [hl]; exact hk), slotPos_eq_slotVal]
    refine ⟨fun k hk => (h.1 k (by rw [hl]; exact hk)).trans (hp k hk), fun k hk hf => ?_⟩
    have hk' : k < (portWordAt ws (A, false)).length := hk
    rw [← hp k (by omega), ← hp _ (by omega)]
    exact h.2 k hk' hf
  · exact h.elim

variable (letter : ℕ × Bool → Fin R₀.letters) (A : ℕ)

/-- The cuts of a compiled cap: every cut letter is one letter, read by its reader, between the prefix and the suffix
of the word of the cap. -/
def CutPiecesOK (ts : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ t ∈ ts, letter (t.2.1, false) = X.letterOf ((ws.word t.2.1).headD (0, false)) ∧
    ∃ x, ws.word t.2.1 = [x] ∧ ws.word t.1 ++ ([x] ++ ws.word t.2.2) = ws.word A

/-- The letter of the selection at the cut is the cut letter. -/
theorem letter_at_cut {t : ℕ × ℕ × ℕ} {x : Letter}
    (hW : ws.word t.1 ++ ([x] ++ ws.word t.2.2) = ws.word A) (σ : TSel R₀.readerCount)
    (hσ : TSel.letters σ = (WordNode.dualWord (ws.word A) ++ ws.word A).map X.letterOf) :
    (ws.word t.1).length < (ws.word A).length ∧ ∃ i : Fin (R₀.readerCount (X.letterOf x)),
      σ[(ws.word A).length + (ws.word t.1).length]? = some ⟨X.letterOf x, i⟩ := by
  have hm : (ws.word t.1).length < (ws.word A).length := by
    rw [← hW]; simp
  refine ⟨hm, ?_⟩
  have hL : (TSel.letters σ)[(ws.word A).length + (ws.word t.1).length]? = some (X.letterOf x) := by
    rw [hσ, List.getElem?_map, List.getElem?_append_right (by rw [length_dualWord]; omega), length_dualWord,
      Nat.add_sub_cancel_left, ← hW]
    simp
  simp only [TSel.letters, List.getElem?_map] at hL
  obtain ⟨e, he, hea⟩ := Option.map_eq_some_iff.mp hL
  obtain ⟨a', i⟩ := e
  simp only at hea
  subst hea
  exact ⟨i, he⟩

/-- **A compiled cap compatible off the pairs** reads at its cap the positions of its input, diagonal off the pairs:
the read layers of its cuts leave the input. -/
theorem cutCap_partsL (hact1 : ∀ t, act t 1 = 1) (ρ : H) (tb : ℕ)
    (hA : ¬turnCoords X letterCup ws (.cap (A, false)) = []) :
    ∀ (ts : List (ℕ × ℕ × ℕ)) (y tl : List (Fin d)) (σ : TSel R₀.readerCount), CutPiecesOK X ws letter A ts →
      TSel.letters σ = (WordNode.dualWord (ws.word A) ++ ws.word A).map X.letterOf →
      T.StrandCompatibleCFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF free ρ
        (cutCap letter A ts) tb y tl σ →
      (∀ k < (ws.word A).length + (ws.word A).length, TSel.pos σ k = slotVal tl k) ∧
        TurnDiagF (ws.word A).length tb free (slotVal tl) ∧
        ∀ i t, ts[i]? = some t → TSel.pos σ ((ws.word A).length + (ws.word t.1).length) = slotVal y i
  | [], y, tl, σ, _, _, h => by
      obtain ⟨h1, h2⟩ := cap_partsL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF free A ρ
        tb y tl σ hA (by simpa [cutCap] using h)
      exact ⟨h1, h2, fun i t hi => by simp at hi⟩
  | t :: ts, y, tl, σ, hts, hσ, h => by
      obtain ⟨hlet, x, hx, hW⟩ := hts t List.mem_cons_self
      have hnvL : nVars (cutLayer (S := R₀.signature) (letter (t.2.1, false)) A t) = 1 := by
        simp [nVars, cutLayer, readPiece, CExpr.varKinds]
      have hntL : nTurns X ws letterCup (cutLayer (S := R₀.signature) (letter (t.2.1, false)) A t) = 0 :=
        nTurns_freshLayer X ws letterCup (isFreshLayer_cutLayer _ A t)
      have hor : (occReadNode carries (cutLayer (S := R₀.signature) (letter (t.2.1, false)) A t)
          (cutCap letter A ts) || occReadLeg carries (cutLayer (letter (t.2.1, false)) A t) (cutCap letter A ts)) =
          false := by
        simp [cutLayer, occReadNode, occReadLeg]
      have hla : letter (t.2.1, false) = X.letterOf x := by rw [hlet, hx]; rfl
      rw [show cutCap letter A (t :: ts) = .comp (cutLayer (letter (t.2.1, false)) A t) (cutCap letter A ts)
        from rfl] at h
      simp only [LiftedLetters.StrandCompatibleCFL, hor, Bool.false_eq_true, ↓reduceIte] at h
      rw [hnvL, hntL, Nat.add_zero, List.drop_zero, hla] at h
      obtain ⟨hyl, hpos⟩ := cutLayer_flowL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF
        free _ A t ρ tb _ _ σ hx h.1
      obtain ⟨-, i, he⟩ := letter_at_cut X ws A hW σ hσ
      have hf := cutLayer_flowL_eq T hreaders code act inProgram outP X ws letterCup couponOutL tabF hact1
        (X.letterOf x) A t ρ (y.take 1) (tl.take 0) σ hx i he
        (by rw [← hpos]; simp [TSel.pos, he]) hyl
      rw [hf] at h
      obtain ⟨r1, r2, r3⟩ := cutCap_partsL hact1 ρ tb hA ts (y.drop 1) tl σ
        (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')) hσ h.2
      refine ⟨r1, r2, fun j t' hj => ?_⟩
      rcases j with _ | j
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        rw [hpos, slotVal_take _ Nat.zero_lt_one]
      · rw [r3 j t' (by simpa using hj), slotVal_drop, Nat.add_comm]

/-- **At a compiled cap compatible off the pairs the read variable of every cut holds the slot of its cut letter**,
and the slot of the dual of that letter when its pair is off the pairs (Section 12). -/
theorem cutCap_slotsL (hact1 : ∀ t, act t 1 = 1) (ρ : H) (tb : ℕ)
    (hA : ¬turnCoords X letterCup ws (.cap (A, false)) = []) (ts : List (ℕ × ℕ × ℕ)) (y tl : List (Fin d))
    (σ : TSel R₀.readerCount) (hts : CutPiecesOK X ws letter A ts)
    (hσ : TSel.letters σ = (WordNode.dualWord (ws.word A) ++ ws.word A).map X.letterOf)
    (h : T.StrandCompatibleCFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF free ρ
      (cutCap letter A ts) tb y tl σ) (i : ℕ) (t : ℕ × ℕ × ℕ) (hi : ts[i]? = some t) :
    slotVal tl ((ws.word A).length + (ws.word t.1).length) = slotVal y i ∧
      (tb + ((ws.word A).length - 1 - (ws.word t.1).length) ∉ free →
        slotVal tl ((ws.word A).length - 1 - (ws.word t.1).length) = slotVal y i) := by
  obtain ⟨h1, h2, h3⟩ := cutCap_partsL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF free
    letter A hact1 ρ tb hA ts y tl σ hts hσ h
  obtain ⟨-, x, hx, hW⟩ := hts t (List.mem_of_getElem? hi)
  have hm := (letter_at_cut X ws A hW σ hσ).1
  have e1 : slotVal tl ((ws.word A).length + (ws.word t.1).length) = slotVal y i := by
    rw [← h1 _ (by omega), h3 i t hi]
  refine ⟨e1, fun hf => ?_⟩
  rw [h2 _ (by omega) hf, ← e1]
  congr 1
  omega

end CutLayer

/-! ## The hypotheses of a reading at the factors -/

section SplitF

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {occVal : ℕ → Fin d} {free : List ℕ}

/-- **The hypotheses of a reading of a composite off the occurrence reads at a lift split to its factors** (as
`flowHyps_comp_split`), the second at the output of the first when that output carries its input letters. -/
theorem flowHypsFL_comp_split {f g : CExpr R₀.signature}
    (hor : (occReadNode carries f g || occReadLeg carries f g) = false) {ρ : H} {vb tb : ℕ} {y t : List (Fin d)}
    {σ : TSel R₀.readerCount}
    (h : T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ (.comp f g)
      vb tb y t σ) :
    T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ f vb tb y t σ ∧
      (TSel.letters (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ f
          ((y.drop vb).take (nVars f)) ((t.drop tb).take (nTurns X ws letterCup f)) σ) = inLettersC X ws g →
        T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ g
          (vb + nVars f) (tb + nTurns X ws letterCup f) y t
          (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ f ((y.drop vb).take (nVars f))
            ((t.drop tb).take (nTurns X ws letterCup f)) σ)) := by
  obtain ⟨hor1, hor2⟩ := Bool.or_eq_false_iff.mp hor
  have hnv := nVars_comp f g
  have hnt := nTurns_comp X ws letterCup f g
  obtain ⟨hl, hlen, hr, ho, hT, hc⟩ := h
  obtain ⟨⟨hlf, hrf, hof⟩, ⟨hlg, hrg, hog⟩⟩ :=
    flowHyps_split_vars (occVal := occVal) f g (.comp f g) rfl vb y hlen hr ho
  simp only [LiftedLetters.StrandCompatibleCFL, hor1, hor2, Bool.or_self, Bool.false_eq_true, ite_false] at hc
  rw [loc_take y vb f g _ hnv, loc_drop y vb f g _ hnv, hnt, take_loc, drop_loc] at hc
  rw [hnt] at hT
  exact ⟨⟨hl, hlf, hrf, hof, by omega, hc.1⟩, fun hlet => ⟨hlet, by omega, hrg, hog, by omega, hc.2⟩⟩

/-- **The hypotheses of a reading of a tensor product at a lift split to its factors** (as
`flowHyps_tensor_split`), the first at the left lift of the output of the second, on its part of the input moved by the
top label of the second. -/
theorem flowHypsFL_tensor_split {f g : CExpr R₀.signature} {ρ : H} {vb tb : ℕ} {y t : List (Fin d)}
    {σ : TSel R₀.readerCount}
    (h : T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ
      (.tensor f g) vb tb y t σ) :
    T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free
        (permLift (outP g) ρ) f vb tb y t
        (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
          (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f))) ∧
      T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ g
        (vb + nVars f) (tb + nTurns X ws letterCup f) y t (σ.drop (inLen ws f)) := by
  have hnv := nVars_tensor f g
  have hnt := nTurns_tensor X ws letterCup f g
  have hn : (inLettersC X ws f).length = inLen ws f := length_inLettersC X ws f
  obtain ⟨hl, hlen, hr, ho, hT, hc⟩ := h
  obtain ⟨⟨hlf, hrf, hof⟩, ⟨hlg, hrg, hog⟩⟩ :=
    flowHyps_split_vars (occVal := occVal) f g (.tensor f g) rfl vb y hlen hr ho
  simp only [LiftedLetters.StrandCompatibleCFL] at hc
  rw [loc_take y vb f g _ hnv, loc_drop y vb f g _ hnv, hnt, take_loc, drop_loc] at hc
  rw [hnt] at hT
  have hlt : TSel.letters σ = inLettersC X ws f ++ inLettersC X ws g := hl
  refine ⟨⟨?_, hlf, hrf, hof, by omega, hc.1⟩, ⟨?_, by omega, hrg, hog, by omega, hc.2⟩⟩
  · rw [LiftedLetters.letters_moveSel]
    simp only [TSel.letters, List.map_take] at hlt ⊢
    rw [hlt, ← hn, List.take_left' rfl]
  · simp only [TSel.letters, List.map_drop] at hlt ⊢
    rw [hlt, ← hn, List.drop_left' rfl]

end SplitF

/-! ## The variable of a cut holds the slot of its return at the lifts -/

section ReturnsL

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)) (occVal : ℕ → Fin d) (free : List ℕ)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (rail : Letter → Bool) (P : DecoProgram)

/-- **At a reading of a recipe compatible off the pairs at a lift the variable of every cut holds the slot of the
return of its circle** when that slot is off the pairs (as `passCuts_slots`; Lemma 14.34): at the cap of the
cut the variable holds the position of the cut letter, the slot of that letter, and the slots of the cap are diagonal
off the pairs. -/
theorem passCuts_slotsL (hact1 : ∀ t, act t 1 = 1)
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (hrl : ∀ a, NT.readLetter a = X.letterOf a)
    (hcutRail : ∀ w, cutsAt w ≠ [] → railWord rail (portWordAt ws (ra w, false)) = false) (y t : List (Fin d)) :
    ∀ (r : Expr) (offW vb tb : ℕ) (ms : List AccTerm) (ρ : H) (σ : TSel R₀.readerCount),
      RecipeCapsRead ws ra rail X letterCup r → WordsOK NT ws ra cutsAt segs P X carries r →
      LetTyped X ws (recipeC NT ws ra cutsAt r) →
      LiftedLetters.TablesOKL X ws letterCup tabC tabF tabOrig tabSteps (recipeC NT ws ra cutsAt r) →
      T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ
        (recipeC NT ws ra cutsAt r) vb tb y t σ →
      ∀ p ∈ passCuts NT ws ra cutsAt segs cw cv X letterCup r offW vb tb ms, p.2 ∉ free →
        slotVal t p.2 = slotVal y p.1.2.2
  | .coupon _ _ _, _, _, _, _, _, _, _, _, _, _, _, p, hp => by simp [passCuts] at hp
  | .identity _, _, _, _, _, _, _, _, _, _, _, _, p, hp => by simp [passCuts] at hp
  | .cup _, _, _, _, _, _, _, _, _, _, _, _, p, hp => by simp [passCuts] at hp
  | .cap w, offW, vb, tb, ms, ρ, σ, hcr, hW, _, _, hF, p, hp => by
      simp only [passCuts, List.mem_map] at hp
      obtain ⟨ci, hci, rfl⟩ := hp
      intro hfree
      have hget : (cutsAt w)[ci.2]? = some ci.1 := List.mem_zipIdx_iff_getElem?.mp hci
      have hcm : ci.1 ∈ cutsAt w := List.mem_of_getElem? hget
      simp only [RecipeCapsRead, hcutRail w (List.ne_nil_of_mem hcm), Bool.false_eq_true, ↓reduceIte] at hcr
      obtain ⟨hWw, hWc⟩ := hW
      have hcw : ∀ c ∈ cutsAt w, ∃ x, ws.word c.2.2.1 = [x] ∧
          ws.word c.2.1 ++ ([x] ++ ws.word c.2.2.2) = ws.word (ra w) := fun c hc => by
        obtain ⟨hk, h1, h2, h3, h4⟩ := hWc c hc
        exact cut_words ws P hws hWw hk h1 h2 h3 h4
      have htsOK : CutPiecesOK X ws (readLetterAt NT ws) (ra w) ((cutsAt w).map Prod.snd) := by
        intro t ht
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
        exact ⟨hrl _, hcw c hc⟩
      obtain ⟨x, hx, hxw⟩ := hcw ci.1 hcm
      have hm : (ws.word ci.1.2.1).length < (ws.word (ra w)).length := by
        rw [← hxw]
        simp only [List.length_append, List.length_singleton]
        omega
      have hpw : portWordAt ws (ra w, false) = ws.word (ra w) := rfl
      have hA : ¬turnCoords X letterCup ws (.cap (ra w, false)) = [] := by
        intro h0
        have h1 : (turnCoords X letterCup ws (.cap (ra w, false))).length =
            (portWordAt ws (ra w, false)).length + (portWordAt ws (ra w, false)).length := hcr
        rw [h0, List.length_nil, hpw] at h1
        omega
      obtain ⟨hl, -, -, -, -, hc⟩ := hF
      have hσl : TSel.letters σ = (WordNode.dualWord (ws.word (ra w)) ++ ws.word (ra w)).map X.letterOf :=
        hl.trans (inLettersC_cutCap ws X (readLetterAt NT ws) (ra w) _ fun t ht => (htsOK t ht).2)
      have hts : ((cutsAt w).map Prod.snd)[ci.2]? = some ci.1.2 := by rw [List.getElem?_map, hget]; rfl
      have e := (cutCap_slotsL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF free
        (readLetterAt NT ws) (ra w) hact1 ρ tb hA ((cutsAt w).map Prod.snd) _ _ σ htsOK hσl hc ci.2 ci.1.2 hts).2
        hfree
      have hnt : nTurns X ws letterCup (recipeC NT ws ra cutsAt (.cap w)) =
          (ws.word (ra w)).length + (ws.word (ra w)).length :=
        (nTurns_cutCap X ws letterCup (readLetterAt NT ws) (ra w) _).trans hcr
      have hil : ci.2 < nVars (recipeC NT ws ra cutsAt (.cap w)) := by
        rw [show recipeC NT ws ra cutsAt (.cap w) = cutCap (readLetterAt NT ws) (ra w) ((cutsAt w).map Prod.snd)
          from rfl, nVars_cutCap, List.length_map]
        exact (List.getElem?_eq_some_iff.mp hget).1
      have hb : (ws.word (ra w)).length - 1 - (ws.word ci.1.2.1).length <
          nTurns X ws letterCup (recipeC NT ws ra cutsAt (.cap w)) := by
        rw [hnt]
        omega
      rw [slotVal_loc t tb _ hb, slotVal_loc y vb _ hil] at e
      exact e
  | .comp f g, offW, vb, tb, ms, ρ, σ, hcr, hW, htyp, htabs, hF, p, hp => by
      simp only [passCuts, List.mem_append] at hp
      obtain ⟨htf, htg, hfg⟩ := htyp
      obtain ⟨hFf, hFg⟩ := flowHypsFL_comp_split (occRead_recipeC NT ws ra cutsAt carries f g) hF
      have hlet := (LiftedLetters.agree_flowFL (T := T) (tabOrig := tabOrig) (tabSteps := tabSteps) couponLettersL
        y t y t (recipeC NT ws ra cutsAt f) ρ vb tb σ σ htf htabs.1 hFf hFf).1
      rcases hp with hp | hp
      · exact passCuts_slotsL hact1 couponLettersL hws hrl hcutRail y t f offW vb tb ms ρ σ hcr.1 hW.1 htf htabs.1
          hFf p hp
      · exact passCuts_slotsL hact1 couponLettersL hws hrl hcutRail y t g _ _ _ _ ρ _ hcr.2 hW.2.1 htg htabs.2
          (hFg (hlet.trans hfg)) p hp
  | .tensor f g, offW, vb, tb, ms, ρ, σ, hcr, hW, htyp, htabs, hF, p, hp => by
      simp only [passCuts, List.mem_append] at hp
      obtain ⟨hFf, hFg⟩ := flowHypsFL_tensor_split hF
      rcases hp with hp | hp
      · exact passCuts_slotsL hact1 couponLettersL hws hrl hcutRail y t f offW vb tb _ _ _ hcr.1 hW.1 htyp.1
          htabs.1 hFf p hp
      · exact passCuts_slotsL hact1 couponLettersL hws hrl hcutRail y t g _ _ _ _ _ _ hcr.2 hW.2 htyp.2 htabs.2 hFg
          p hp

/-- **A reading of a node with its reads compatible off the pairs at a lift is one of the node** (as
`compat_of_compat_withReads`): the reads are read layers after the node, reading no turns. -/
theorem compatFL_of_withReads (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) (ρ : H) (y t : List (Fin d)) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R₀.signature),
      t.length = nTurns X ws letterCup c →
      T.StrandCompatibleCFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF free ρ
        (withReads letter endOf e0 addr row pieces c) 0
        (y.take (nVars (withReads letter endOf e0 addr row pieces c))) t [] →
      T.StrandCompatibleCFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF free ρ c 0
        (y.take (nVars c)) t []
  | [], _, _, hc => hc
  | st :: rest, c, ht, hc => by
      by_cases hin : readPort endOf st ∈ row
      · have hW : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
            (.comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row)) := by
          simp only [withReads, List.foldl_cons, hin, ite_true]
        rw [hW] at hc
        have hnt : nTurns X ws letterCup (CExpr.comp c (readLayer e0 addr (readPort endOf st)
            (readPieceOf letter endOf st) row)) = nTurns X ws letterCup c := by
          have h0 := SymPlGH.Evaluation.Odd.Record.nTurns_readLayer X ws letterCup e0 addr (readPort endOf st)
            (letter (st.2.2.1, endOf st.2.2.1)) (readPorts st.2 (endOf st.2.2.1)) row
          simp only [nTurns] at h0 ⊢
          simp [wordCoords, h0, readPieceOf]
        have h1 := compatFL_of_withReads letter endOf e0 addr row ρ y t rest _ (by rw [hnt]; exact ht) hc
        simp only [LiftedLetters.StrandCompatibleCFL, occReadNode_readLayer, occReadLeg_readLayer_of, Bool.or_self,
          Bool.false_eq_true, ite_false] at h1
        have hv : nVars c ≤ nVars (CExpr.comp c (readLayer e0 addr (readPort endOf st)
            (readPieceOf letter endOf st) row)) := by
          simp [nVars, CExpr.varKinds]
        rw [List.take_take, Nat.min_eq_left hv, ← ht, List.take_length] at h1
        exact h1.1
      · have hW : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest c := by
          simp only [withReads, List.foldl_cons, hin, ite_false]
        rw [hW] at hc
        exact compatFL_of_withReads letter endOf e0 addr row ρ y t rest c ht hc

/-- **At a reading of an owner with its reads compatible off the pairs at a lift the variable of every cut holds the
slot of the return of its circle** when that slot is off the pairs (as `retSlots_owner`; Lemma 14.34): the
reads keep the recipe compatible, whose source is empty. -/
theorem retSlots_ownerL (hact1 : ∀ t, act t 1 = 1)
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (hrl : ∀ a, NT.readLetter a = X.letterOf a)
    (hcutRail : ∀ w, cutsAt w ≠ [] → railWord rail (portWordAt ws (ra w, false)) = false)
    (recipe : Expr) (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) (pieces : List (StrandStart × (ℕ × ℕ × ℕ)))
    (hcr : RecipeCapsRead ws ra rail X letterCup recipe) (hW : WordsOK NT ws ra cutsAt segs P X carries recipe)
    (hin : inLen ws (recipeC NT ws ra cutsAt recipe) = 0) (htc : LetTyped X ws (recipeC NT ws ra cutsAt recipe))
    (htabs : LiftedLetters.TablesOKL X ws letterCup tabC tabF tabOrig tabSteps (recipeC NT ws ra cutsAt recipe)) :
    ∀ q ∈ passCuts NT ws ra cutsAt segs cw cv X letterCup recipe 0 0 0 [], ∀ (ρ : H) (y t : List (Fin d)),
      y.length = nVars (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt recipe)) →
      (∀ i a, (CExpr.varKinds (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt recipe)))[i]? =
        some (some a) → slotVal y i < R₀.readerCount a) →
      (∀ i, (CExpr.varKinds (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt recipe)))[i]? =
        some none → y[i]? = some (occVal i)) →
      t.length = nTurns X ws letterCup (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt recipe)) →
      T.StrandCompatibleCFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF free ρ
        (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt recipe)) 0 y t [] →
      q.2 ∉ free → slotVal t q.2 = slotVal y q.1.2.2 := by
  intro q hq ρ y t hyl hrange hocc ht hcomp hfree
  have hnv := nVars_le_withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt recipe)
  have ht' : t.length = nTurns X ws letterCup (recipeC NT ws ra cutsAt recipe) :=
    ht.trans (nTurns_withReads X ws letterCup addr letter endOf e0 row pieces _)
  have hcc := compatFL_of_withReads T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF free
    letter endOf e0 addr row ρ y t pieces _ ht' (by rw [List.take_of_length_le (le_of_eq hyl)]; exact hcomp)
  obtain ⟨tail, htail⟩ := varKinds_withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt recipe)
  have hil : (inLettersC X ws (recipeC NT ws ra cutsAt recipe)) = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [length_inLettersC, hin]
  have hF : T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ
      (recipeC NT ws ra cutsAt recipe) 0 0 y t [] := by
    refine ⟨by rw [hil]; rfl, by omega, fun i a hi => ?_, fun i hi => ?_, by omega, ?_⟩
    · have hil' : i < nVars (recipeC NT ws ra cutsAt recipe) := (List.getElem?_eq_some_iff.mp hi).1
      rw [Nat.zero_add]
      exact hrange i a (by rw [htail, List.getElem?_append_left hil']; exact hi)
    · have hil' : i < nVars (recipeC NT ws ra cutsAt recipe) := (List.getElem?_eq_some_iff.mp hi).1
      rw [Nat.zero_add]
      exact hocc i (by rw [htail, List.getElem?_append_left hil']; exact hi)
    · rw [List.drop_zero, List.drop_zero, ← ht', List.take_length]
      exact hcc
  exact passCuts_slotsL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF tabOrig tabSteps
    occVal free NT ra cutsAt segs cw cv rail P hact1 couponLettersL hws hrl hcutRail y t recipe 0 0 0 [] ρ []
    hcr hW htc htabs hF q hq hfree

end ReturnsL

end SymPlGH.Record.Direct
