module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerFrames

/-!
# Steps of the scan on words

See Section 17. A scan state is followed by another (`WordStep`) when the
groups appended run the word of the first to the word of the second. A guarded role at the focus
(`wordStep_guarded`) and a weight consumed at the focus after its line is brought across the
done legs (`wordStep_field`) are such steps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

variable {N : ℕ} {W : Type} (words : W → List (LineLetter N))

/-- The groups appended from `st` to `st'` run the word of `st` to the word of `st'`. -/
def WordStep (st st' : ScanState N W) : Prop :=
  ∃ gs : List (Group N W), st'.groups = st.groups ++ gs ∧
    runLayers words st.word (gs.flatMap (Group.layers words)) = some st'.word

/-- Every scan state steps to itself. -/
theorem wordStep_refl (st : ScanState N W) : WordStep words st st :=
  ⟨[], by simp, rfl⟩

/-- Word steps of the scan compose. -/
theorem wordStep_trans {st st' st'' : ScanState N W} (h₁ : WordStep words st st')
    (h₂ : WordStep words st' st'') : WordStep words st st'' := by
  obtain ⟨g₁, e₁, r₁⟩ := h₁
  obtain ⟨g₂, e₂, r₂⟩ := h₂
  refine ⟨g₁ ++ g₂, by rw [e₂, e₁, List.append_assoc], ?_⟩
  rw [List.flatMap_append, runLayers_append, r₁, Option.bind_some, r₂]

/-- The word of a scan state is its lines, its done legs and its items, in order. -/
theorem word_eq (st : ScanState N W) :
    st.word = (st.lines.map CompiledLetter.ofLine ++ st.done.map (fun d : ℕ × Bool => CompiledLetter.odd d.2)) ++
      st.items.map itemLetter := rfl

/-- The focus of a scan state is the position after its lines and done legs. -/
theorem focus_eq (st : ScanState N W) :
    st.focus = (st.lines.map CompiledLetter.ofLine ++ st.done.map (fun d : ℕ × Bool => CompiledLetter.odd d.2)).length := by
  simp [ScanState.focus]

/-- **A guarded role at the focus.** -/
theorem wordStep_guarded (st : ScanState N W) (k : CompiledRole N W) (I J rest : List Item)
    (hitems : st.items = I ++ rest) (hin : I.map itemLetter = k.input)
    (hout : J.map itemLetter = k.output words) :
    WordStep words st { st with items := J ++ rest, groups := st.groups ++ [Group.guarded st.focus k] } := by
  refine ⟨[Group.guarded st.focus k], rfl, ?_⟩
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [word_eq, hitems, List.map_append, hin, focus_eq, ← List.append_assoc, run_guarded]
  simp [ScanState.word, hout]

/-- **A weight at the focus**: the last line brought across the done legs, then the role
consuming it with the head item. -/
theorem wordStep_field (st : ScanState N W) (k : CompiledRole N W) (L : List (LineLetter N))
    (ℓ : LineLetter N) (it : Item) (J rest : List Item)
    (hlines : st.lines = L ++ [ℓ]) (hitems : st.items = it :: rest)
    (hin : k.input = [CompiledLetter.ofLine ℓ, itemLetter it])
    (hout : J.map itemLetter = k.output words) :
    WordStep words st
      { lines := L, done := st.done, items := J ++ rest,
        groups := st.bringLine.groups ++ [Group.guarded st.bringLine.focus k] } := by
  have hbl : st.bringLine = { st with lines := L, groups := st.groups ++
      (st.done.zipIdx.map fun p => Group.guarded (st.lines.length - 1 + p.2) (.exch ℓ p.1.2)) } := by
    simp [ScanState.bringLine, hlines]
  rw [hbl]
  refine ⟨(st.done.zipIdx.map fun p => Group.guarded (st.lines.length - 1 + p.2) (.exch ℓ p.1.2)) ++
    [Group.guarded (L.length + st.done.length) k], ?_, ?_⟩
  · simp [ScanState.focus, List.append_assoc]
  · rw [List.flatMap_append, runLayers_append, word_eq, hlines, hitems]
    have hex := run_exchanges words ℓ ((it :: rest).map itemLetter) (L.length) st.done
      (L.map CompiledLetter.ofLine) 0 (by simp)
    have hpos : (st.done.zipIdx.map fun p => Group.guarded ((L ++ [ℓ]).length - 1 + p.2)
        (CompiledRole.exch (W := W) ℓ p.1.2)) =
        (st.done.zipIdx 0).map fun p => Group.guarded (L.length + p.2) (.exch ℓ p.1.2) := by
      simp
    rw [hpos]
    have hw : (L ++ [ℓ]).map CompiledLetter.ofLine ++ st.done.map (fun d : ℕ × Bool => CompiledLetter.odd d.2) ++
        (it :: rest).map itemLetter = L.map CompiledLetter.ofLine ++ [CompiledLetter.ofLine ℓ] ++
          st.done.map (fun d : ℕ × Bool => CompiledLetter.odd d.2) ++ (it :: rest).map itemLetter := by simp
    rw [hw, hex, Option.bind_some]
    have hw2 : L.map CompiledLetter.ofLine ++ st.done.map (fun d : ℕ × Bool => CompiledLetter.odd d.2) ++
        [CompiledLetter.ofLine ℓ] ++ (it :: rest).map itemLetter =
        (L.map CompiledLetter.ofLine ++ st.done.map (fun d : ℕ × Bool => CompiledLetter.odd d.2)) ++ k.input ++
          rest.map itemLetter := by simp [hin]
    have hlen : L.length + st.done.length =
        (L.map CompiledLetter.ofLine ++ st.done.map (fun d : ℕ × Bool => CompiledLetter.odd d.2)).length := by simp
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hw2, hlen, run_guarded]
    simp [ScanState.word, hout]

/-- `WordStep` depends on the target only through its groups and its word. -/
theorem wordStep_congr {st st₁ st₂ : ScanState N W} (h : WordStep words st st₁)
    (hg : st₂.groups = st₁.groups) (hw : st₂.word = st₁.word) : WordStep words st st₂ := by
  obtain ⟨gs, e, r⟩ := h
  exact ⟨gs, hg.trans e, hw ▸ r⟩

/-- **A guarded role at the focus**, the target given by its fields. -/
theorem wordStep_guarded' (st st' : ScanState N W) (k : CompiledRole N W) (I J rest : List Item)
    (hl : st'.lines = st.lines) (hd : st'.done = st.done) (hitems : st.items = I ++ rest)
    (hitems' : st'.items = J ++ rest) (hg : st'.groups = st.groups ++ [Group.guarded st.focus k])
    (hin : I.map itemLetter = k.input) (hout : J.map itemLetter = k.output words) :
    WordStep words st st' :=
  wordStep_congr words (wordStep_guarded words st k I J rest hitems hin hout) hg
    (by simp [ScanState.word, hl, hd, hitems'])

/-- **A weight at the focus**, the target given by its fields. -/
theorem wordStep_field' (st st' : ScanState N W) (k : CompiledRole N W) (L : List (LineLetter N))
    (ℓ : LineLetter N) (it : Item) (J rest : List Item)
    (hlines : st.lines = L ++ [ℓ]) (hitems : st.items = it :: rest)
    (hl : st'.lines = L) (hd : st'.done = st.done) (hitems' : st'.items = J ++ rest)
    (hg : st'.groups = st.bringLine.groups ++ [Group.guarded st.bringLine.focus k])
    (hin : k.input = [CompiledLetter.ofLine ℓ, itemLetter it])
    (hout : J.map itemLetter = k.output words) :
    WordStep words st st' :=
  wordStep_congr words (wordStep_field words st k L ℓ it J rest hlines hitems hin hout) hg
    (by simp [ScanState.word, hl, hd, hitems'])

/-- Bringing the last line into focus removes it from the lines and keeps the rest. -/
theorem bringLine_of {st : ScanState N W} {L : List (LineLetter N)} {ℓ : LineLetter N}
    (h : st.lines = L ++ [ℓ]) :
    st.bringLine.lines = L ∧ st.bringLine.done = st.done ∧ st.bringLine.items = st.items := by
  simp [ScanState.bringLine, h]

/-- Unchanged lines, done legs and items with appended groups whose run leaves the word. -/
theorem wordStep_emit_edge (st st' : ScanState N W) (o : Bool) (R : List Item)
    (hitems : st.items = Item.leg o :: R)
    (hl : st'.lines = st.lines) (hd : st'.done = st.done) (hi : st'.items = st.items)
    (hg : st'.groups = st.groups ++ [Group.guarded st.focus (.edge o)]) :
    WordStep words st st' :=
  wordStep_guarded' words st st' (.edge o) [Item.leg o] [Item.leg o] R hl hd hitems
    (by rw [hi, hitems]; rfl) hg rfl rfl

variable (hN : 0 < N) (steps : List SymPlGH.Geometry.WalkStep)

/-- **The centre of `u` before its leg `i`**: the even weight if due, then a pair of legs or the
odd weight. -/
theorem centreEvent_open (st : ScanState N W) (u i : ℕ) (R : List Item) (L : List (LineLetter N))
    (hitems : st.items = Item.centre u :: R)
    (hboth : EvenDue steps u i false → 2 ≤ legCount steps u - i)
    (hlines : st.lines = L ++
      (if EvenDue steps u i false ∨ ¬ 2 ≤ legCount steps u - i then [vertexLine hN steps u] else []))
    (hodd : ¬ 2 ≤ legCount steps u - i →
      vertexLine hN steps u = (residue hN (degreeAt steps u), !outN steps (legPos steps u i))) :
    WordStep words st (centreEvent hN steps u i false st) ∧
      (centreEvent hN steps u i false st).lines = L ∧
      (centreEvent hN steps u i false st).done = st.done ∧
      (centreEvent hN steps u i false st).items =
        (if 2 ≤ legCount steps u - i then
          [Item.leg (outN steps (legPos steps u i)), Item.leg (!outN steps (legPos steps u i)),
            Item.centre u]
         else [Item.leg (outN steps (legPos steps u i))]) ++ R := by
  set o := outN steps (legPos steps u i) with ho
  -- the state after the even weight
  obtain ⟨st1, h1, hl1, hd1, hi1, hst1⟩ : ∃ st1 : ScanState N W, WordStep words st st1 ∧
      st1.lines = (L ++ if ¬ 2 ≤ legCount steps u - i then [vertexLine hN steps u] else []) ∧
      st1.done = st.done ∧ st1.items = st.items ∧
      centreEvent hN steps u i false st =
        if 2 ≤ legCount steps u - i then
          { st1.emit [Group.guarded st1.focus .copy, Group.guarded st1.focus (.cup o)] with
            items := Item.leg o :: Item.leg (!o) :: st1.items }
        else
          { st1.bringLine with
            items := Item.leg o :: st1.bringLine.items.tail
            groups := st1.bringLine.groups ++
              [Group.guarded st1.bringLine.focus (.oddField (residue hN (degreeAt steps u)) o)] } := by
    by_cases he : EvenDue steps u i false
    · have h2 := hboth he
      have hl' : st.lines = L ++ [vertexLine hN steps u] := by simpa [he] using hlines
      have hev : vertexLine hN steps u = (residue hN (degreeAt steps u), false) := by
        simp [vertexLine, he.1]
      obtain ⟨b1, b2, b3⟩ := bringLine_of hl'
      refine ⟨{ st.bringLine with groups := st.bringLine.groups ++
          [Group.guarded st.bringLine.focus (.evenField (residue hN (degreeAt steps u)))] }, ?_, ?_,
          ?_, ?_, ?_⟩
      · exact wordStep_field' words st _ _ L (vertexLine hN steps u) (Item.centre u) [Item.centre u] R
          hl' hitems (by simp [b1]) (by simp [b2]) (by simp [b3, hitems]) rfl
          (by rw [hev]; rfl) rfl
      · simp [b1, h2]
      · simp [b2]
      · simp [b3]
      · simp only [centreEvent, he, ↓reduceIte]; rfl
    · refine ⟨st, wordStep_refl words st, by simpa [he] using hlines, rfl, rfl, ?_⟩
      simp only [centreEvent, he, ↓reduceIte]; rfl
  rw [hst1]
  by_cases h2 : 2 ≤ legCount steps u - i
  · simp only [h2, not_true_eq_false, ↓reduceIte, List.append_nil] at hl1 ⊢
    let stA : ScanState N W :=
      { st1 with
        items := Item.centre u :: Item.centre u :: R
        groups := st1.groups ++ [Group.guarded st1.focus .copy] }
    have hA : WordStep words st1 stA :=
      wordStep_guarded' words st1 stA .copy [Item.centre u] [Item.centre u, Item.centre u] R rfl rfl
        (by rw [hi1, hitems]; rfl) rfl rfl rfl rfl
    have hB : WordStep words stA
        { st1.emit [Group.guarded st1.focus .copy, Group.guarded st1.focus (.cup o)] with
          items := Item.leg o :: Item.leg (!o) :: st1.items } :=
      wordStep_guarded' words stA _ (.cup o) [Item.centre u] [Item.leg o, Item.leg (!o)]
        (Item.centre u :: R) rfl rfl rfl (by simp [hi1, hitems])
        (by simp [stA, ScanState.emit, ScanState.focus]) rfl rfl
    refine ⟨wordStep_trans words h1 (wordStep_trans words hA hB), hl1, hd1, ?_⟩
    simp [hi1, hitems]
  · simp only [h2, not_false_eq_true, ↓reduceIte] at hl1 ⊢
    have hv : vertexLine hN steps u = (residue hN (degreeAt steps u), !o) := hodd h2
    obtain ⟨b1, b2, b3⟩ := bringLine_of hl1
    refine ⟨wordStep_trans words h1 (wordStep_field' words st1 _ _ L (vertexLine hN steps u)
      (Item.centre u) [Item.leg o] R hl1 (by rw [hi1, hitems]) (by simp [b1]) (by simp [b2])
      (by simp [b3, hi1, hitems]) rfl (by rw [hv]; rfl) rfl), by simp [b1], by simp [b2, hd1], ?_⟩
    simp [b3, hi1, hitems]

/-- **The closing of the centre of `u`**: the even weight if due, then the counit. -/
theorem centreEvent_close (st : ScanState N W) (u : ℕ) (R : List Item) (L : List (LineLetter N))
    (hitems : st.items = Item.centre u :: R)
    (hlines : st.lines = L ++ (if EvenDue steps u 0 true then [vertexLine hN steps u] else [])) :
    WordStep words st (centreEvent hN steps u 0 true st) ∧
      (centreEvent hN steps u 0 true st).lines = L ∧
      (centreEvent hN steps u 0 true st).done = st.done ∧
      (centreEvent hN steps u 0 true st).items = R := by
  obtain ⟨st1, h1, hl1, hd1, hi1, hst1⟩ : ∃ st1 : ScanState N W, WordStep words st st1 ∧
      st1.lines = L ∧ st1.done = st.done ∧ st1.items = st.items ∧
      centreEvent hN steps u 0 true st =
        { st1.emit [Group.guarded st1.focus .counit] with items := st1.items.tail } := by
    by_cases he : EvenDue steps u 0 true
    · have hl' : st.lines = L ++ [vertexLine hN steps u] := by simpa [he] using hlines
      have hev : vertexLine hN steps u = (residue hN (degreeAt steps u), false) := by
        simp [vertexLine, he.1]
      obtain ⟨b1, b2, b3⟩ := bringLine_of hl'
      refine ⟨{ st.bringLine with groups := st.bringLine.groups ++
          [Group.guarded st.bringLine.focus (.evenField (residue hN (degreeAt steps u)))] }, ?_, ?_,
          ?_, ?_, ?_⟩
      · exact wordStep_field' words st _ _ L (vertexLine hN steps u) (Item.centre u) [Item.centre u] R
          hl' hitems (by simp [b1]) (by simp [b2]) (by simp [b3, hitems]) rfl
          (by rw [hev]; rfl) rfl
      · simp [b1]
      · simp [b2]
      · simp [b3]
      · simp only [centreEvent, he, ↓reduceIte]
    · refine ⟨st, wordStep_refl words st, by simpa [he] using hlines, rfl, rfl, ?_⟩
      simp only [centreEvent, he, ↓reduceIte]
  rw [hst1]
  refine ⟨wordStep_trans words h1 (wordStep_guarded' words st1 _ .counit [Item.centre u] [] R
    (by simp [ScanState.emit]) (by simp [ScanState.emit]) (by rw [hi1, hitems]; rfl)
    (by simp [hi1, hitems]) rfl rfl rfl), by simp [ScanState.emit, hl1], by simp [ScanState.emit, hd1], by simp [hi1, hitems]⟩

end SymPlGH.Evaluation.Ordinary.TypedRecord
