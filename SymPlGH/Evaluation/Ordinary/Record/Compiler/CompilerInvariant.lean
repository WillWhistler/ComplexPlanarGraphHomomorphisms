module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerKeys
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerStep

/-!
# The invariant of the scan

See Section 17. Before the step `k` of the scan the lines are those of the
weights with key at least `2k` (`linesFrom`), the done legs are the legs before `k` with their
letters (`doneAt`), and the items are rendered from the stack (`renderItems`). Each step keeps
this invariant and runs the word of the state before it to the word of the state after it
(`scanStep_inv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Geometry

variable {N : ℕ} {W : Type} (words : W → List (LineLetter N)) (hN : 0 < N)

variable (steps : List WalkStep) in
/-- The done legs before position `k`, with their letters. -/
def doneAt (k : ℕ) : List (ℕ × Bool) :=
  ((List.range k).filter fun j => tagAt steps j = 2).map fun j => (edgeAt steps j, outN steps j)

variable {steps : List WalkStep}

/-- The done legs after step `k + 1` are those after step `k`, plus the edge of step `k` if it is a
    leg. -/
theorem doneAt_succ (k : ℕ) :
    doneAt steps (k + 1) = doneAt steps k ++
      (if tagAt steps k = 2 then [(edgeAt steps k, outN steps k)] else []) := by
  unfold doneAt
  rw [List.range_succ, List.filter_append, List.map_append]
  by_cases h : tagAt steps k = 2 <;> simp [h]

variable (steps) in
/-- **The invariant before the step `k`.** -/
structure ScanInv (k : ℕ) (st : ScanState N W) : Prop where
  lines : st.lines = linesFrom hN steps (2 * k)
  done : st.done = doneAt steps k
  items : st.items = renderItems steps k

/-- The line of a vertex of odd degree. -/
theorem vertexLine_odd {u : ℕ} (hodd : degreeAt steps u % 2 = 1) (hK : 1 ≤ legCount steps u) :
    vertexLine hN steps u =
      (residue hN (degreeAt steps u), !outN steps (legPos steps u (legCount steps u - 1))) := by
  have hnl : ¬ (u ≠ 0 ∧ legCount steps u = 0) := by omega
  simp [vertexLine, show degreeAt steps u % 2 ≠ 0 by omega, fieldLegOf, hnl]

/-- The head leg with its done letter (the edge coupon on an out-leg). -/
theorem wordStep_leg_done (st1 : ScanState N W) (o : Bool) (e : ℕ) (R : List Item)
    (hitems : st1.items = Item.leg o :: R) :
    WordStep words st1
      (let st2 := if o then st1.emit [Group.guarded st1.focus (.edge o)] else st1
       { st2 with done := st2.done ++ [(e, o)], items := st2.items.tail }) := by
  cases o
  · refine wordStep_congr words (wordStep_refl words st1) (by simp) ?_
    simp [ScanState.word, hitems, itemLetter]
  · refine wordStep_congr words (wordStep_emit_edge words st1 (st1.emit [Group.guarded st1.focus
      (.edge true)]) true R hitems rfl rfl rfl rfl) (by simp [ScanState.emit]) ?_
    simp [ScanState.word, ScanState.emit, hitems, itemLetter]

variable (hv : ValidWalk steps) (hl : LegsPaired steps)
include hv hl

/-- **The head of a leg step**: the centre event of the vertex if its centre is at the focus;
afterwards the leg is at the focus with its letter, followed by the items left at the vertex. -/
theorem leg_head {k u j : ℕ} (hk : k < steps.length) (hleg : isLegAt steps k = true)
    (hu : vertexAt steps k = u) (hj : legIndex steps k = j)
    (st : ScanState N W) (R : List Item)
    (hitems : st.items = headItems steps u j ++ R)
    (hlines : st.lines = linesFrom hN steps (2 * k)) :
    WordStep words st (if st.items.head? = some (Item.centre u) then
        centreEvent hN steps u j false st else st) ∧
      (if st.items.head? = some (Item.centre u) then
        centreEvent hN steps u j false st else st).lines = linesFrom hN steps (2 * k + 1) ∧
      (if st.items.head? = some (Item.centre u) then
        centreEvent hN steps u j false st else st).done = st.done ∧
      (if st.items.head? = some (Item.centre u) then
        centreEvent hN steps u j false st else st).items =
        Item.leg (outN steps k) :: frameItems steps u j ++ R := by
  have hjK : j < legCount steps u := hu ▸ hj ▸ legIndex_lt_legCount hk hleg
  have hpos : legPos steps u j = k := hu ▸ hj ▸ legPos_legIndex hk hleg
  -- the parity data of `u`: `c = 0` at the root, `c = 1` elsewhere
  obtain ⟨c, hc, hdeg, hfop, hdue, hc0⟩ : ∃ c : ℕ, c ≤ 1 ∧
      degreeAt steps u = legCount steps u + c ∧
      (∀ i, FirstOfPair steps u i ↔ (i + c) % 2 = 0 ∧ i + 1 < legCount steps u) ∧
      (EvenDue steps u j false ↔ degreeAt steps u % 2 = 0 ∧ j = c) ∧ (c = 0 ↔ u = 0) := by
    have hd := degreeAt_eq hv (visited hv (hu ▸ vertexAt_lt hv hk))
    by_cases h0 : u = 0
    · refine ⟨0, by omega, by simpa [h0] using hd, fun i => ?_, ?_, by simp [h0]⟩
      · simp [FirstOfPair, h0]
      · simp [EvenDue, h0]
    · refine ⟨1, le_rfl, by simpa [h0] using hd, fun i => ?_, ?_, by simp [h0]⟩
      · simp only [FirstOfPair, h0, ↓reduceIte]; omega
      · simp [EvenDue, h0]
  have hkey : vertexKey steps u = 2 * k ↔
      (degreeAt steps u % 2 = 0 ∧ j = c) ∨ (degreeAt steps u % 2 = 1 ∧ j + 1 = legCount steps u) := by
    rw [vertexKey_leg hv hk hleg hu, hj]
    by_cases h0 : u = 0
    · simp only [h0, ↓reduceIte, show c = 0 from hc0.mpr h0]
    · simp only [h0, ↓reduceIte, show c = 1 by have := hc0.not.mpr h0; omega]
  have hcp : ∀ i, CentrePresent steps u i ↔
      1 ≤ legCount steps u ∧ (degreeAt steps u % 2 = 0 ∨ i + 1 < legCount steps u) := fun i => Iff.rfl
  have heven := linesFrom_even hv hN hk
  rw [hu] at heven
  rw [heven] at hlines
  by_cases hcase : (j = 0 ∧ c = 0) ∨ (1 ≤ j ∧ ¬ FirstOfPair steps u (j - 1))
  · -- the centre is at the focus
    have hhead : headItems steps u j = [Item.centre u] := by
      rcases hcase with ⟨h0, h1⟩ | ⟨h1, hfp⟩
      · simp [headItems, h0, hc0.mp h1]
      · have hcp1 : CentrePresent steps u (j - 1) := (hcp _).mpr ⟨by omega, Or.inr (by omega)⟩
        simp [headItems, show j ≠ 0 by omega, frameItems, hcp1, hfp]
    rw [hhead] at hitems
    have hitems' : st.items = Item.centre u :: R := hitems
    simp only [hitems', List.head?_cons, ↓reduceIte]
    have hpar' : ¬ (j = 0 ∧ c = 0) → 1 ≤ j ∧ ¬ ((j - 1 + c) % 2 = 0) := by
      intro h
      rcases hcase with h' | ⟨h1, hfp⟩
      · exact absurd h' h
      · rw [hfop] at hfp; exact ⟨h1, fun e => hfp ⟨e, by omega⟩⟩
    have hpar : EvenDue steps u j false ∨ ¬ 2 ≤ legCount steps u - j ↔ vertexKey steps u = 2 * k := by
      rw [hkey, hdue]
      by_cases h : j = 0 ∧ c = 0
      · omega
      · have := hpar' h; omega
    have hboth : EvenDue steps u j false → 2 ≤ legCount steps u - j := by
      rw [hdue]
      by_cases h : j = 0 ∧ c = 0
      · omega
      · have := hpar' h; omega
    have hoddDeg : ¬ 2 ≤ legCount steps u - j → degreeAt steps u % 2 = 1 := by
      by_cases h : j = 0 ∧ c = 0
      · omega
      · have := hpar' h; omega
    have hlines' : st.lines = linesFrom hN steps (2 * k + 1) ++
        (if EvenDue steps u j false ∨ ¬ 2 ≤ legCount steps u - j then [vertexLine hN steps u]
         else []) := by
      rw [hlines]
      congr 1
      exact if_congr hpar.symm rfl rfl
    have hodd : ¬ 2 ≤ legCount steps u - j →
        vertexLine hN steps u = (residue hN (degreeAt steps u), !outN steps (legPos steps u j)) := by
      intro h2
      rw [vertexLine_odd hN (hoddDeg h2) (by omega), show legCount steps u - 1 = j by omega]
    obtain ⟨hw, hl1, hd1, hi1⟩ := centreEvent_open words hN steps st u j R
      (linesFrom hN steps (2 * k + 1)) hitems' hboth hlines' hodd
    refine ⟨hw, hl1, hd1, ?_⟩
    rw [hi1, hpos]
    by_cases h2 : 2 ≤ legCount steps u - j
    · have hfp : FirstOfPair steps u j := by
        rw [hfop]
        by_cases h : j = 0 ∧ c = 0
        · omega
        · have := hpar' h; omega
      have hcp' : CentrePresent steps u j := (hcp _).mpr ⟨by omega, Or.inr (by omega)⟩
      simp [h2, frameItems, hfp, hcp', hpos]
    · have hfp : ¬ FirstOfPair steps u j := fun h => by have := ((hfop _).mp h).2; omega
      have hcp' : ¬ CentrePresent steps u j := by
        rw [hcp]
        have := hoddDeg h2
        omega
      simp [h2, frameItems, hfp, hcp']
  · -- a leg is at the focus
    have hcase' : (j = 0 ∧ c = 1) ∨ (1 ≤ j ∧ (j - 1 + c) % 2 = 0 ∧ j < legCount steps u) := by
      by_cases hj0 : j = 0
      · left; refine ⟨hj0, ?_⟩; by_contra h; exact hcase (Or.inl ⟨hj0, by omega⟩)
      · right
        have hfp : FirstOfPair steps u (j - 1) := by
          by_contra h; exact hcase (Or.inr ⟨by omega, h⟩)
        rw [hfop] at hfp
        exact ⟨by omega, hfp.1, by omega⟩
    have hcp' : CentrePresent steps u j := by rw [hcp]; omega
    have hfp' : ¬ FirstOfPair steps u j := by rw [hfop]; omega
    have hnokey : ¬ vertexKey steps u = 2 * k := by rw [hkey]; omega
    have hhead : headItems steps u j = [Item.leg (outN steps k), Item.centre u] := by
      rcases hcase' with ⟨hj0, h1⟩ | ⟨h1, hpar, -⟩
      · have h0 : u ≠ 0 := fun e => by have := hc0.mpr e; omega
        rw [← hpos, hj0]
        simp [headItems, h0, show legCount steps u ≠ 0 by omega]
      · have hfp : FirstOfPair steps u (j - 1) := (hfop _).mpr ⟨hpar, by omega⟩
        have hcp1 : CentrePresent steps u (j - 1) := (hcp _).mpr ⟨by omega, Or.inr (by omega)⟩
        have hpair := outN_pair hv hl hfp
        rw [show j - 1 + 1 = j by omega, hpos] at hpair
        simp [headItems, show j ≠ 0 by omega, frameItems, hfp, hcp1, hpair]
    rw [hhead] at hitems
    have hne : ¬ (st.items.head? = some (Item.centre u)) := by simp [hitems]
    simp only [hne, ↓reduceIte]
    refine ⟨wordStep_refl words st, by simp [hlines, hnokey], by simp, ?_⟩
    simp [hitems, frameItems, hfp', hcp']
omit hl in
/-- The items before a step: those of its vertex, then those of the ancestors. -/
theorem renderItems_at {k : ℕ} (hk : k < steps.length) :
    renderItems steps k = headItems steps (vertexAt steps k) (legIndex steps k) ++
      (stackState steps k).1.tail.flatMap (fun w => frameItems steps w (legsBefore steps w k - 1)) := by
  unfold renderItems; rw [stack_cons hv hk]; rfl

/-- **One step of the scan** keeps the invariant and runs the word. -/
theorem scanStep_inv {k : ℕ} (hk : k < steps.length) (st : ScanState N W)
    (hI : ScanInv hN steps k st) :
    WordStep words st (scanStep hN steps st k) ∧ ScanInv hN steps (k + 1) (scanStep hN steps st k) := by
  have hodd := linesFrom_odd hv hN hk
  rcases tag_cases hv hk with h0 | h1 | h2
  · -- a down step into `c`
    have hleg : isLegAt steps k = true := by simp [isLegAt, h0]
    obtain ⟨hw1, hl1, hd1, hi1⟩ := leg_head words hN hv hl hk hleg rfl rfl st _
      (hI.items.trans (renderItems_at hv hk)) hI.lines
    unfold scanStep
    simp only [h0, Nat.zero_ne_one, ↓reduceIte, OfNat.zero_ne_ofNat]
    generalize (if st.items.head? = some (Item.centre (vertexAt steps k)) then
      centreEvent hN steps (vertexAt steps k) (legIndex steps k) false st else st) = X at hw1 hl1 hd1 hi1 ⊢
    have hw2 : WordStep words X (X.emit [Group.guarded X.focus (.edge (outN steps k))]) :=
      wordStep_emit_edge words X _ (outN steps k) _ hi1 rfl rfl rfl rfl
    have hc0 : childAt steps k ≠ 0 := childAt_ne_zero k
    have hdegc := degreeAt_eq hv (visited hv (childAt_lt hk h0))
    simp only [hc0, ↓reduceIte] at hdegc
    have hdone : doneAt steps (k + 1) = doneAt steps k := by
      rw [doneAt_succ]; simp [h0]
    have hr := renderItems_down hv hk h0
    by_cases hK : legCount steps (childAt steps k) = 0
    · simp only [hK, ↓reduceIte]
      simp only [h0, hK, and_self, ↓reduceIte] at hodd
      have hline : vertexLine hN steps (childAt steps k) =
          (residue hN (degreeAt steps (childAt steps k)), outN steps k) := by
        have hf : fieldLegOf steps (childAt steps k) = upOf steps (childAt steps k) := by
          simp [fieldLegOf, hc0, hK]
        simp [vertexLine, hdegc, hK, hf, outN_up hv hl hk h0]
      have hl2 : (X.emit [Group.guarded X.focus (.edge (outN steps k))]).lines =
          linesFrom hN steps (2 * (k + 1)) ++ [vertexLine hN steps (childAt steps k)] := by
        simp [ScanState.emit, hl1, hodd]
      obtain ⟨b1, b2, b3⟩ := bringLine_of hl2
      refine ⟨wordStep_trans words hw1 (wordStep_trans words hw2 (wordStep_field' words _ _ _ _ _
        (Item.leg (outN steps k)) []
        (frameItems steps (vertexAt steps k) (legIndex steps k) ++
          (stackState steps k).1.tail.flatMap (fun w => frameItems steps w (legsBefore steps w k - 1))) hl2 (by simp [ScanState.emit, hi1]) (by simp [b1])
        (by simp [b2]) (by simp only [b3]; simp [ScanState.emit, hi1]) rfl (by rw [hline]; rfl) rfl)), ?_, ?_, ?_⟩
      · simp [b1]
      · simp only [b2]; simp [ScanState.emit, hd1, hI.done, hdone]
      · simp only [b3]; simp [ScanState.emit, hi1, hr, headItems, hc0, hK]
    · simp only [hK, ↓reduceIte]
      simp only [hK, and_false, ↓reduceIte, List.append_nil] at hodd
      have hfirst := outN_first_leg hv hl hk h0 (by omega)
      refine ⟨wordStep_trans words hw1 (wordStep_trans words hw2 (wordStep_guarded' words _ _
        (.split (outN steps k)) [Item.leg (outN steps k)]
        [Item.leg (outN steps k), Item.centre (childAt steps k)]
        (frameItems steps (vertexAt steps k) (legIndex steps k) ++
          (stackState steps k).1.tail.flatMap (fun w => frameItems steps w (legsBefore steps w k - 1))) (by simp [ScanState.emit])
        (by simp [ScanState.emit]) (by simp [ScanState.emit, hi1]) (by simp [ScanState.emit, hi1])
        rfl rfl rfl)), ?_, ?_, ?_⟩
      · simp [ScanState.emit, hl1, hodd]
      · simp [ScanState.emit, hd1, hI.done, hdone]
      · simp [ScanState.emit, hi1, hr, headItems, hc0, hK, hfirst]
  · -- an up step from `u`
    have hu0 : vertexAt steps k ≠ 0 := vertexAt_up_ne_zero hv hk h1
    have hdeg := degreeAt_eq hv (visited hv (vertexAt_lt hv hk))
    simp only [hu0, ↓reduceIte] at hdeg
    have hr := renderItems_up hv hk h1
    have heven := linesFrom_even hv hN hk
    simp only [show ¬ tagAt steps k = 0 by omega, false_and, ↓reduceIte, List.append_nil] at hodd
    have hkey := vertexKey_up hv hk h1 rfl
    have hdone : doneAt steps (k + 1) = doneAt steps k := by
      rw [doneAt_succ]; simp [h1]
    unfold scanStep
    simp only [h1, ↓reduceIte]
    by_cases hev : degreeAt steps (vertexAt steps k) % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hhead : headItems steps (vertexAt steps k) (legCount steps (vertexAt steps k)) =
          [Item.centre (vertexAt steps k)] := by
        have hfp : ¬ FirstOfPair steps (vertexAt steps k) (legCount steps (vertexAt steps k) - 1) :=
          fun h => by have := h.2; omega
        have hcp : CentrePresent steps (vertexAt steps k) (legCount steps (vertexAt steps k) - 1) :=
          ⟨by omega, Or.inl hev⟩
        simp [headItems, show legCount steps (vertexAt steps k) ≠ 0 by omega, frameItems, hfp, hcp]
      have hitems : st.items = Item.centre (vertexAt steps k) :: renderItems steps (k + 1) := by
        rw [hI.items, hr, hhead]; rfl
      have hlines : st.lines = linesFrom hN steps (2 * (k + 1)) ++
          (if EvenDue steps (vertexAt steps k) 0 true then [vertexLine hN steps (vertexAt steps k)]
           else []) := by
        rw [hI.lines, heven, hodd]
        congr 1
        exact if_congr (by rw [hkey]; simp [EvenDue]) rfl rfl
      obtain ⟨hw, hl1, hd1, hi1⟩ := centreEvent_close words hN steps st _ _ _ hitems hlines
      exact ⟨hw, ⟨hl1, by rw [hd1, hI.done, hdone], hi1⟩⟩
    · simp only [hev, ↓reduceIte]
      have hhead : headItems steps (vertexAt steps k) (legCount steps (vertexAt steps k)) = [] := by
        by_cases hK : legCount steps (vertexAt steps k) = 0
        · simp [headItems, hK, hu0]
        · have hfp : ¬ FirstOfPair steps (vertexAt steps k) (legCount steps (vertexAt steps k) - 1) :=
            fun h => by have := h.2; omega
          have hcp : ¬ CentrePresent steps (vertexAt steps k) (legCount steps (vertexAt steps k) - 1) :=
            fun h => by rcases h.2 with h | h <;> omega
          simp [headItems, hK, frameItems, hfp, hcp]
      refine ⟨wordStep_refl words st, ⟨?_, by rw [hI.done, hdone], by rw [hI.items, hr, hhead]; rfl⟩⟩
      rw [hI.lines, heven, hodd]
      simp [hkey, hev]
  · -- a leg
    have hleg : isLegAt steps k = true := by simp [isLegAt, h2]
    obtain ⟨hr1, hr2⟩ := renderItems_leg hv hk h2
    obtain ⟨hw1, hl1, hd1, hi1⟩ := leg_head words hN hv hl hk hleg rfl rfl st _
      (hI.items.trans hr1) hI.lines
    simp only [show ¬ tagAt steps k = 0 by omega, false_and, ↓reduceIte, List.append_nil] at hodd
    have hdone : doneAt steps (k + 1) = doneAt steps k ++ [(edgeAt steps k, outN steps k)] := by
      rw [doneAt_succ]; simp [h2]
    unfold scanStep
    simp only [h2, OfNat.ofNat_ne_one, ↓reduceIte]
    generalize (if st.items.head? = some (Item.centre (vertexAt steps k)) then
      centreEvent hN steps (vertexAt steps k) (legIndex steps k) false st else st) = X at hw1 hl1 hd1 hi1 ⊢
    refine ⟨wordStep_trans words hw1 (wordStep_leg_done words X (outN steps k) (edgeAt steps k) _ hi1),
      ?_, ?_, ?_⟩ <;> cases ho : outN steps k <;>
      simp [ScanState.emit, hl1, hodd, hd1, hI.done, hdone, hi1, hr2, headItems, ho]

/-- **The scan of a prefix** keeps the invariant and runs the word. -/
theorem scan_fold (st : ScanState N W) (hI : ScanInv hN steps 0 st) : ∀ n, n ≤ steps.length →
    WordStep words st ((List.range n).foldl (scanStep hN steps) st) ∧
      ScanInv hN steps n ((List.range n).foldl (scanStep hN steps) st)
  | 0, _ => ⟨wordStep_refl words st, hI⟩
  | n + 1, hn => by
    obtain ⟨hw, hI'⟩ := scan_fold st hI n (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hw', hI''⟩ := scanStep_inv words hN hv hl (show n < steps.length by omega) _ hI'
    exact ⟨wordStep_trans words hw hw', hI''⟩

end SymPlGH.Evaluation.Ordinary.TypedRecord
