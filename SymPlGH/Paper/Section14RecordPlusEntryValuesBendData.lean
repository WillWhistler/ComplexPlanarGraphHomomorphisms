module

public import SymPlGH.Even.Direct.TurnValues
public import SymPlGH.Even.Direct.Elim.ElimTurnsLetters
public import SymPlGH.Evaluation.Odd.Record.Even.EvenDecoMemoSegs

/-!
# The data of the turn slots of a read bend (Section 14.10, Lemma 14.47; Lemma 14.37)

The oracle value of a read cup on the port `(j, b)` under the member `m` (`cupSegs [(j, b, m)]`) reads the port in
the orientation `!b` and then in the orientation `b`. Its datum at the coordinate `i` is the member `m` with a typed
letter whose label and decorations are those of the letter of the decorated port word at the place of `i`
(`selDataL_cupSegs`); likewise for a read cap (`selDataL_capSegs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)

/-- The default decorated letter of a port. -/
def portDflt : DecoLetter := ((0, false), (0, 0), [])

/-- **A typed letter of a typed port at a place** carries the label and the decorations of the letter of the
decorated port word there. -/
theorem typedDecoPortWord_getElem (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (P : DecoProgram) (j : ℕ) (b : Bool)
    (l : H) {i : ℕ} (hi : i < P.len j) :
    ∃ t, (typedDecoPortWord T lo tl P j b l)[i]? = some t ∧
      t.2.1 = ((decoWordAt P j b).getD i portDflt).2.1 ∧
      t.2.2.map (decoOfAddr H P) = ((decoWordAt P j b).getD i portDflt).2.2 := by
  have herase := map_erase_typedDecoPortWord hmate hdual P j b l
  have hlen : (typedDecoPortWord T lo tl P j b l).length = P.len j := by
    have := congrArg List.length herase
    simpa [length_typedDecoWordAt] using this
  have hlab : (typedDecoPortWord T lo tl P j b l).map (fun t => t.2.1) = (decoWordAt P j b).map (fun t => t.2.1) := by
    have h := congrArg (List.map Prod.snd) herase
    simp only [List.map_map] at h
    rw [← labels_typedDecoWordAt T lo tl (decoWordAt P j b) l]
    exact h
  have hdec := decos_typedDecoPortWord T lo tl P j b l
  have hi' : i < (typedDecoPortWord T lo tl P j b l).length := by rw [hlen]; exact hi
  have hi'' : i < (decoWordAt P j b).length := by rw [length_decoWordAt]; exact hi
  refine ⟨_, List.getElem?_eq_getElem hi', ?_, ?_⟩
  · have := congrArg (fun w => w[i]?) hlab
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi'', Option.map_some,
      Option.some.injEq] at this
    rw [this, List.getD_eq_getElem _ _ hi'']
  · have := congrArg (fun w => w[i]?) hdec
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi'', Option.map_some,
      Option.some.injEq] at this
    rw [this, List.getD_eq_getElem _ _ hi'']

/-- **The datum of a reference at a place** is its member with the typed letter of its port there. -/
theorem selDataL_ref_getElem (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (P : DecoProgram) (j m : ℕ)
    (b : Bool) (ls : List H) {i : ℕ} (hi : i < P.len j) :
    ∃ t, (selDataL T lo tl hreaders₀ P (.ref j m b) ls)[i]? = some (.inl (m, t)) ∧
      t.2.1 = ((decoWordAt P j b).getD i portDflt).2.1 ∧
      t.2.2.map (decoOfAddr H P) = ((decoWordAt P j b).getD i portDflt).2.2 := by
  obtain ⟨t, ht, h1, h2⟩ := typedDecoPortWord_getElem T lo tl hmate hdual P j b (ls.headD 1) hi
  refine ⟨t, ?_, h1, h2⟩
  simp only [selDataL, List.getElem?_map, ht, Option.map_some]

theorem length_selDataL_ref (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (P : DecoProgram) (j m : ℕ)
    (b : Bool) (ls : List H) : (selDataL T lo tl hreaders₀ P (.ref j m b) ls).length = P.len j := by
  have herase := map_erase_typedDecoPortWord hmate hdual P j b (ls.headD 1)
  have := congrArg List.length herase
  simp only [List.length_map, length_typedDecoWordAt, length_decoWordAt] at this
  simp only [selDataL, List.length_map]
  exact this

/-- **The data of two references side by side**: at a place before the length of the port of the first, the datum
of the first; after it, the datum of the second at the place less that length. -/
theorem selDataL_two_getElem (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (P : DecoProgram) (j m : ℕ)
    (b₁ b₂ : Bool) (ls : List H) {i : ℕ} (hi : i < P.len j + P.len j) :
    ∃ t, (selDataL T lo tl hreaders₀ P (.cat (.ref j m b₁) (.cat (.ref j m b₂) (.lit []))) ls)[i]? =
        some (.inl (m, t)) ∧
      t.2.1 = ((decoWordAt P j (if i < P.len j then b₁ else b₂)).getD
        (if i < P.len j then i else i - P.len j) portDflt).2.1 ∧
      t.2.2.map (decoOfAddr H P) = ((decoWordAt P j (if i < P.len j then b₁ else b₂)).getD
        (if i < P.len j then i else i - P.len j) portDflt).2.2 := by
  have hl1 := length_selDataL_ref T lo tl hreaders₀ hmate hdual P j m b₁ ls
  have hl2 := length_selDataL_ref T lo tl hreaders₀ hmate hdual P j m b₂
    (ls.drop (decoSelLetters lo P (DecoSel.ref j m b₁ : DecoSel R₀ ℕ)).length)
  show ∃ t, (selDataL T lo tl hreaders₀ P (.ref j m b₁) ls ++
      (selDataL T lo tl hreaders₀ P (.ref j m b₂)
        (ls.drop (decoSelLetters lo P (DecoSel.ref j m b₁ : DecoSel R₀ ℕ)).length) ++
      selDataL T lo tl hreaders₀ P (.lit [])
        ((ls.drop (decoSelLetters lo P (DecoSel.ref j m b₁ : DecoSel R₀ ℕ)).length).drop
          (decoSelLetters lo P (DecoSel.ref j m b₂ : DecoSel R₀ ℕ)).length)))[i]? = _ ∧ _ ∧ _
  by_cases h : i < P.len j
  · simp only [h, ↓reduceIte]
    rw [List.getElem?_append_left (by omega)]
    exact selDataL_ref_getElem T lo tl hreaders₀ hmate hdual P j m b₁ ls h
  · simp only [h, ↓reduceIte]
    rw [List.getElem?_append_right (by omega), hl1]
    obtain ⟨t, ht, h1, h2⟩ := selDataL_ref_getElem T lo tl hreaders₀ hmate hdual P j m b₂
      (ls.drop (decoSelLetters lo P (DecoSel.ref j m b₁ : DecoSel R₀ ℕ)).length) (i := i - P.len j) (by omega)
    refine ⟨t, ?_, h1, h2⟩
    rw [List.getElem?_append_left (by omega)]
    exact ht

/-- **The data of a read cup**: at the coordinate `i` of the cup on the port `(j, b)` under the member `m`, the
member `m` with a typed letter carrying the label and the decorations of the letter of the port read in the
orientation `!b` (before the length of the port) or `b` (after it). -/
theorem selDataL_cupSegs (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (P : DecoProgram) (j m : ℕ)
    (b : Bool) (ls : List H) {i : ℕ} (hi : i < P.len j + P.len j) :
    ∃ t, (selDataL T lo tl hreaders₀ P (cupSegs [(j, b, m)]) ls)[i]? = some (.inl (m, t)) ∧
      t.2.1 = ((decoWordAt P j (if i < P.len j then !b else b)).getD
        (if i < P.len j then i else i - P.len j) portDflt).2.1 ∧
      t.2.2.map (decoOfAddr H P) = ((decoWordAt P j (if i < P.len j then !b else b)).getD
        (if i < P.len j then i else i - P.len j) portDflt).2.2 :=
  selDataL_two_getElem T lo tl hreaders₀ hmate hdual P j m (!b) b ls hi

/-- **The data of a read cap**: as for a cup, the orientations `b` then `!b`. -/
theorem selDataL_capSegs (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (P : DecoProgram) (j m : ℕ)
    (b : Bool) (ls : List H) {i : ℕ} (hi : i < P.len j + P.len j) :
    ∃ t, (selDataL T lo tl hreaders₀ P (capSegs [(j, b, m)]) ls)[i]? = some (.inl (m, t)) ∧
      t.2.1 = ((decoWordAt P j (if i < P.len j then b else !b)).getD
        (if i < P.len j then i else i - P.len j) portDflt).2.1 ∧
      t.2.2.map (decoOfAddr H P) = ((decoWordAt P j (if i < P.len j then b else !b)).getD
        (if i < P.len j then i else i - P.len j) portDflt).2.2 :=
  selDataL_two_getElem T lo tl hreaders₀ hmate hdual P j m b (!b) ls hi

end SymPlGH.Paper.Section14Record
