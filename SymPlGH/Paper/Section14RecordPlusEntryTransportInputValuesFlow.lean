module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesTyping
public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputsTyped
public import SymPlGH.Even.Direct.Route.RouteCapDiag
public import SymPlGH.Even.Direct.TD.TDMemberReadingTD

/-!
# The input word of a transport read at the positions of its source letters (Section 14.10,
Lemma 14.46; proof of Lemma 14.23)

At a transport table at the leaf `o` and the word node `u` of a compressed expression, the walk reads its input word as
one reference `j` of a decorated program, under the member `m`, typed from the lift of the input of the word node
(`wordInOffsets`), which is the lift of the input of the leaf (`getD_wordInOffsets`). Suppose every letter `k` of the
word of `j` is joined, from the reader of the variable of its label, to the source letter `(o, k)` of the table by a
chain of letters whose transport follows the product of the member and of the values of its decorations (the
letter-wise value theorem with its endpoint at the source letter). Then:

* the port of `j` is typed at that lift times the twist of the member (`typesPort_transportInput`);
* the untyped selected word read there has the letters of the source of the table, and at every source letter `k`
  the position that the reading carries at `(o, k)` (`transportInput_letterVals`): the hypothesis of
  `flowInputsL_root`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Lifts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The lift of the input of a word node is the lift of the input of its leaf**: the relative lift of the input of
the word node (`wordInOffsets`) moved by the right lift `ρ` is the lift of the input of the leaf at its right lift
(`wordLiftsC`). -/
theorem getD_wordInOffsets : ∀ (c : CExpr R₀.signature) (ρ : H) (off o : ℕ) (e : ℕ × ℕ × CExpr R₀.signature),
    e ∈ wordNodesFrom c off o →
      (wordInOffsets T X ws c).getD (e.1 - off) 1 * ρ =
        permLift (inPC T X ws e.2.2) ((wordLiftsC (outPC T X ws) ρ c).getD (e.1 - off) 1)
  | .comp f g, ρ, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_append] at he
      have hl := length_wordLiftsC (outPC T X ws) ρ f
      have hl' := length_wordInOffsets T X ws f
      have hw : wordLiftsC (outPC T X ws) ρ (.comp f g) =
          wordLiftsC (outPC T X ws) ρ f ++ wordLiftsC (outPC T X ws) ρ g := rfl
      have hi : wordInOffsets T X ws (.comp f g) = wordInOffsets T X ws f ++ wordInOffsets T X ws g := rfl
      rw [hw, hi]
      rcases he with he | he
      · have hb := offset_mem_wordNodesFrom he
        rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
        exact getD_wordInOffsets f ρ off o e he
      · have hb := offset_mem_wordNodesFrom he
        rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hl, hl',
          show e.1 - off - nWord f = e.1 - (off + nWord f) by omega]
        exact getD_wordInOffsets g ρ _ _ e he
  | .tensor f g, ρ, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_append] at he
      have hl := length_wordLiftsC (outPC T X ws) ((outPC T X ws g)⁻¹ * ρ) f
      have hl' := length_wordInOffsets T X ws f
      have hw : wordLiftsC (outPC T X ws) ρ (.tensor f g) =
          wordLiftsC (outPC T X ws) ((outPC T X ws g)⁻¹ * ρ) f ++ wordLiftsC (outPC T X ws) ρ g := rfl
      have hi : wordInOffsets T X ws (.tensor f g) =
          (wordInOffsets T X ws f).map (· * (wordPerm T.σ (outLettersC X ws g))⁻¹) ++ wordInOffsets T X ws g := rfl
      rw [hw, hi]
      rcases he with he | he
      · have hb := offset_mem_wordNodesFrom he
        have hlt : e.1 - off < (wordInOffsets T X ws f).length := by omega
        rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by omega),
          List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, mul_assoc,
          ← List.getD_eq_getElem _ 1 hlt]
        exact getD_wordInOffsets f _ off o e he
      · have hb := offset_mem_wordNodesFrom he
        rw [List.getD_append_right _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by omega), hl,
          List.length_map, hl', show e.1 - off - nWord f = e.1 - (off + nWord f) by omega]
        exact getD_wordInOffsets g ρ _ _ e he
  | .table _ _ _, ρ, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_singleton] at he
      subst he
      simp [wordInOffsets, wordLiftsC, permLift, inPC]
  | .identity _, ρ, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_singleton] at he
      subst he
      simp [wordInOffsets, wordLiftsC, permLift, inPC]
  | .cup _, ρ, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_singleton] at he
      subst he
      simp [wordInOffsets, wordLiftsC, permLift, inPC]
  | .cap _, ρ, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_singleton] at he
      subst he
      simp [wordInOffsets, wordLiftsC, permLift, inPC]
  | .occ _, _, _, _, _, he => by simp [wordNodesFrom] at he
  | .read _, _, _, _, _, he => by simp [wordNodesFrom] at he
  | .select _, _, _, _, _, he => by simp [wordNodesFrom] at he

/-- **The typed letter of a source letter of a table** at a reading from the right lift `1`: the letter `k` of the
source, typed at the permutation of the letters before it times the lift of the input of the word node. -/
theorem leafEntry_table_src {c : CExpr R₀.signature} {u o l : ℕ} {s t : ℕ × Bool}
    (he : (u, o, CExpr.table l s t) ∈ wordNodesFrom c 0 0) {k : ℕ} (hk : k < (portWordAt ws s).length) :
    LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 (o, k)
      (T.lo (wordPerm T.σ (((portWordAt ws s).map X.letterOf).take k) * (wordInOffsets T X ws c).getD u 1)
        (X.letterOf ((portWordAt ws s).get ⟨k, hk⟩))) := by
  have hm := mem_leafInfo_of_wordNodes (outP := outPC T X ws) 1 c 0 0 _ he
  have hlift := getD_wordInOffsets T X ws c 1 0 0 _ he
  simp only [Nat.sub_zero, mul_one] at hm hlift
  refine ⟨_, hm, k, Or.inl ⟨?_, ?_⟩⟩
  · simp [runSrc, lettersAt, hk]
  · show (T.word (inLettersC X ws (.table l s t)) (permLift (inPC T X ws (.table l s t)) _))[k]? = _
    rw [← hlift, getElem?_word]
    simp only [inLettersC]
    rw [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some, Option.map_some]
    rfl

end Lifts

section Main

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  (st : ℕ × ℕ → H × Fin R₀.letters) (P : DecoProgram) (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)

/-- **The letter-wise values of a reference at the source letters of a table** (Lemma 14.47, with the endpoint
moved to a source letter): every letter `k` of the word of the node `j` is joined, from the reader of the variable of
its label, to the source letter `(o, k)` by a chain of letters whose transport follows the product of the member `m`
and of the values of its decorations. -/
def SrcChains (c : CExpr R₀.signature) (y : List (Fin d)) (o j m : ℕ) : Prop :=
  ∀ k (hk : k < (P.word j).length), ∃ x₀, (x₀, ((P.word j)[k]).2.1.1) ∈ varLetters c 0 0 ∧
    PairChainOK T code act (inPC T X ws) (outPC T X ws) X ws passes 1 c y x₀ (o, k)
      (listHom hτ.act hτ.mul (pv m * decoPairU hτ.act hτ.mul pv (P.word j)[k]))

/-- **The starts of the labels have the sorts of the readers of their variables.** -/
def StartSorts (c : CExpr R₀.signature) : Prop :=
  ∀ x₀ (lab : ℕ × ℕ) a, (x₀, lab.1) ∈ varLetters c 0 0 →
    LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x₀ a →
    RT.letterSort (T.lo (st lab).1 (st lab).2) = RT.letterSort a

theorem decoPairU_right (v : List ℕ) :
    ((v.map pv).prod).right = (v.map fun h => (pv h).right).prod := by
  rw [← SemidirectProduct.rightHom_eq_right, map_list_prod, List.map_map]
  rfl

/-- **The port of the input reference of a transport is typed** at the lift of the input of its word node times the
twist of its member, when its letters are joined to their starts along chains following their
values (`SrcChains`). -/
theorem typesPort_transportInput (hpos : ∀ a, 0 < R₀.readerCount a)
    (hlo : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hσ : ∀ x, T.σ (X.letterOf (dualLetter x)) * T.σ (X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter),
      T.lo (T.σ (X.letterOf x) * l) (X.letterOf (dualLetter x)) = RT.dual (T.lo l (X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    {c : CExpr R₀.signature} {y : List (Fin d)} {u o l : ℕ} {s t : ℕ × Bool}
    (he : (u, o, CExpr.table l s t) ∈ wordNodesFrom c 0 0) {j m : ℕ}
    (hw : (P.word j).map Prod.fst = portWordAt ws s)
    (hch : SrcChains hτ code X ws passes P pv c y o j m) (hst : StartSorts (T := T) X ws st c) :
    TypesPort T X.letterOf st (fun h => (pv h).right) P (j, true)
      ((wordInOffsets T X ws c).getD u 1 * (pv m).right) := by
  have hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H),
      RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
        RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b) :=
    fun _ _ _ _ v h => letterSort_mul_right_congr hτ hpos v h
  rw [CutGraph.typesPort_iff_typedLetters st (fun h => (pv h).right) hsortR hlo hdual hsd hmate P j true _ _]
  intro w hw'
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw'
  have hdw : decoWordAt P j true = P.word j := rfl
  have hk' : k < (P.word j).length := by rw [length_typedDecoWordAt, hdw] at hk; exact hk
  have hpl : (portWordAt ws s).length = (P.word j).length := by rw [← hw, List.length_map]
  have hkp : k < (portWordAt ws s).length := by omega
  simp only [hdw]
  rw [CutGraph.getElem_typedDecoWordAt (T := T) (lo := X.letterOf) (tl := tl) _ _ k hk']
  obtain ⟨x₀, hv, sc, hsc, a, a', ha, ha', -, hf⟩ := hch k hk'
  obtain ⟨la, aa, rfl⟩ := leafEntry_lo ha
  set V := pv m * decoPairU hτ.act hτ.mul pv (P.word j)[k] with hV
  have hF := follows_listHom_sort hτ hpos hf
  have hsa := hst x₀ (P.word j)[k].2.1 _ hv ha
  have hS := letterSort_mul_right_congr hτ hpos V.right⁻¹ hsa
  have hcan := leafEntry_table_src T X ws he hkp
  have hsort := leafEntry_sort (fun _ => rfl) (fun _ => rfl) hσ hdualL hds 1 c 0 ha' hcan
  have hVr : (pv m).right * (((P.word j)[k].2.2).map fun h => (pv h).right).prod = V.right := by
    rw [hV, SemidirectProduct.mul_right]
    congr 1
    exact (decoPairU_right hτ pv _).symm
  show RT.letterSort (T.lo ((st (P.word j)[k].2.1).1 * ((pv m).right *
      (((P.word j)[k].2.2).map fun h => (pv h).right).prod)⁻¹) (st (P.word j)[k].2.1).2) =
    RT.letterSort (loT (tl (P.word j)[k].1 (wordPerm T.σ ((((P.word j).take k).map Prod.fst).map X.letterOf) *
      (wordInOffsets T X ws c).getD u 1)))
  rw [hVr, hS, ← hF, hsort, hlo]
  have e1 : (((P.word j).take k).map Prod.fst).map X.letterOf = ((portWordAt ws s).map X.letterOf).take k := by
    rw [List.map_take, List.map_take, hw]
  have e2 : (portWordAt ws s).get ⟨k, hkp⟩ = (P.word j)[k].1 := by
    have := congrArg (fun w => w[k]?) hw
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk', List.getElem?_eq_getElem hkp, Option.map_some,
      Option.some.injEq] at this
    exact this.symm
  rw [e1, e2]

/-- **The letters of a typed decorated word read back to the datum** are the letters of the word. -/
theorem untyped_typedDecoWordAt (lo : Letter → Fin R₀.letters) (un : Fin RT.letters → Fin R₀.letters)
    (hunlo : ∀ l a, un (T.lo l a) = a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) :
    ∀ (w : DecoWord) (l : H), (typedDecoWordAt T lo tl w l).map (fun t => un (loT t.1)) = (w.map Prod.fst).map lo
  | [], _ => rfl
  | t :: w, l => by
      simp only [typedDecoWordAt_cons, List.map_cons, hlo, hunlo, untyped_typedDecoWordAt lo un hunlo hlo w]

variable (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)) (D₀ : DecoReading R₀) (un : Fin RT.letters → Fin R₀.letters)
  (hcount : ∀ a, R₀.readerCount (un a) = RT.readerCount a) (hun : ∀ x, RT.readerCount x = R₀.readerCount (un x))
  (κ : ℕ → H)

/-- **The input of a transport at the positions of its source letters** (Lemma 14.46, Lemma
14.37): at a reading whose leaves have their facts (`LettersOK`, `SelsOK`), the input reference `j` of the transport
table at the leaf `o` and the word node `u`, under the member `m`, read from the lift of the input of the word node at
the typed datum and untyped, has the letters of the source of the table and at every source letter `k` the position
that the reading carries at `(o, k)`, when the word of `j` has the letters of the source, its letters are joined to
their starts along chains following their values (`SrcChains`), the starts have the sorts of the readers of their
variables (`StartSorts`) and the variables of the labels read the starts. -/
theorem transportInput_letterVals (hpos : ∀ a, 0 < R₀.readerCount a)
    (hlo : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hσ : ∀ x, T.σ (X.letterOf (dualLetter x)) * T.σ (X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter),
      T.lo (T.σ (X.letterOf x) * l) (X.letterOf (dualLetter x)) = RT.dual (T.lo l (X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b) (hunlo : ∀ l a, un (T.lo l a) = a)
    (hκ : ∀ i v, TypesNode T X.letterOf st (fun h => (pv h).right) P i v →
      TypesNode T X.letterOf st (fun h => (pv h).right) P i (κ i))
    {c : CExpr R₀.signature} {y t₀ : List (Fin d)}
    (hL : LettersOK T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF passes tabTurns
      1 c 0 0 0 y t₀ [])
    (hS : SelsOK T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF 1 c 0 0 y t₀ [])
    {u o l : ℕ} {s t : ℕ × Bool} (he : (u, o, CExpr.table l s t) ∈ wordNodesFrom c 0 0) {j m : ℕ}
    (hw : (P.word j).map Prod.fst = portWordAt ws s)
    (hch : SrcChains hτ code X ws passes P pv c y o j m) (hst : StartSorts (T := T) X ws st c)
    (hstart : ∀ k (hk : k < (P.word j).length), (y[((P.word j)[k]).2.1.1]?).map Fin.val =
      some (D₀.start ((P.word j)[k]).2.1 (X.letterOf ((P.word j)[k]).1)).val) :
    TSel.letters (untypeSel R₀.readerCount un hun (DecoSel.den (typedDecoProgram T X.letterOf tl P)
        (tdReading D₀ loT un hcount (fun h => (pv h).left) P act κ)
        (typedSelZ T X.letterOf hreaders P (.ref j (pv m).left true) ((wordInOffsets T X ws c).getD u 1)))) =
      (portWordAt ws s).map X.letterOf ∧
    ∀ k < (portWordAt ws s).length, ((o, k), (untypeSel R₀.readerCount un hun (DecoSel.den
        (typedDecoProgram T X.letterOf tl P) (tdReading D₀ loT un hcount (fun h => (pv h).left) P act κ)
        (typedSelZ T X.letterOf hreaders P (.ref j (pv m).left true) ((wordInOffsets T X ws c).getD u 1)))).pos k) ∈
      letterVals T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF 1 c 0 0 0 y t₀ [] := by
  set l0 := (wordInOffsets T X ws c).getD u 1 with hl0
  set DT := tdReading D₀ loT un hcount (fun h => (pv h).left) P act κ with hDT
  have hty := typesPort_transportInput hτ code X ws passes tl loT st P pv hpos hlo hdual hsd hmate hσ hdualL hds he hw
    hch hst
  have hdw : decoWordAt P j true = P.word j := rfl
  have hpl : (portWordAt ws s).length = (P.word j).length := by rw [← hw, List.length_map]
  set W := typedDecoPortWord T X.letterOf tl P j true l0 with hW
  have hWl : W.length = (P.word j).length := by
    rw [hW, length_typedDecoPortWord_eq, hdw]
  have hden : DecoSel.den (typedDecoProgram T X.letterOf tl P) DT
      (typedSelZ T X.letterOf hreaders P (.ref j (pv m).left true) l0) = W.map (DT.selOf (pv m).left) := by
    by_cases h0 : (decoWordAt P j true).length = 0
    · have h1 : typedDecoPortWord T X.letterOf tl P j true (refLiftZ P j true l0) = [] :=
        List.eq_nil_of_length_eq_zero (by rw [length_typedDecoPortWord_eq]; exact h0)
      have h2 : W = [] := List.eq_nil_of_length_eq_zero (by rw [hW, length_typedDecoPortWord_eq]; exact h0)
      show (decoWordAt _ _ _).map _ = _
      rw [decoWordAt_typedDecoProgram, h1, h2]
    · have hr : refLiftZ P j true l0 = l0 := by unfold refLiftZ; exact ite_eq_right_iff.mpr (fun h => absurd h h0)
      show (decoWordAt _ _ _).map _ = _
      rw [decoWordAt_typedDecoProgram, hr]
  have hmap := map_decoPair_typedDecoPortWord hτ pv hmate hdual P j true l0
  rw [← hW, hdw] at hmap
  set U := typedDecoWordAt T X.letterOf tl (P.word j) l0 with hU
  have hUl : U.length = (P.word j).length := length_typedDecoWordAt _ _ _ _ _
  -- the letters
  have hlet : W.map (fun t => t.1) = U.map (fun t => t.1) := by
    have := congrArg (List.map fun p => p.1.1) hmap
    simpa [List.map_map, Function.comp_def, DecoLetter.erase] using this
  -- the letter `k`
  have hWk : ∀ k (hk : k < (P.word j).length), DecoLetter.erase (W[k]'(by omega)) =
      ((tl (P.word j)[k].1 (wordPerm T.σ ((((P.word j).take k).map Prod.fst).map X.letterOf) * l0)),
        (P.word j)[k].2.1) ∧
      decoPair hτ pv P (W[k]'(by omega)) = decoPairU hτ.act hτ.mul pv (P.word j)[k] := by
    intro k hk
    have h1 := congrArg (fun w => w[k]?) hmap
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show k < W.length by omega),
      List.getElem?_eq_getElem (show k < U.length by omega), Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at h1
    have hUk : U[k]'(by omega) = (tl (P.word j)[k].1
        (wordPerm T.σ ((((P.word j).take k).map Prod.fst).map X.letterOf) * l0), (P.word j)[k].2) :=
      CutGraph.getElem_typedDecoWordAt (T := T) (lo := X.letterOf) (tl := tl) (P.word j) l0 k hk
    rw [hUk] at h1
    exact ⟨h1.1, h1.2⟩
  refine ⟨?_, fun k hkp => ?_⟩
  · rw [letters_untypeSel, hden]
    simp only [SelWord.letters, List.map_map, Function.comp_def]
    have e : (W.map fun t => un (DT.selOf (pv m).left t).1) = W.map fun t => un (loT t.1) := rfl
    rw [e, show (W.map fun t => un (loT t.1)) = (W.map fun t => t.1).map (fun a => un (loT a)) by
      rw [List.map_map]; rfl, hlet, List.map_map]
    rw [show (U.map ((fun a => un (loT a)) ∘ fun t => t.1)) = U.map (fun t => un (loT t.1)) from rfl, hU,
      untyped_typedDecoWordAt tl loT X.letterOf un hunlo hlo, hw]
  · have hk : k < (P.word j).length := by omega
    obtain ⟨hEk, hDk⟩ := hWk k hk
    have hWmem : W[k]'(by omega) ∈ W := List.getElem_mem _
    obtain ⟨is, his, hslot⟩ := selOf_typesPort hτ st hpos hlo hdual hsd D₀ un hcount P pv κ hκ j true l0 m hty _ hWmem
    have hlab : (W[k]'(by omega)).2.1 = (P.word j)[k].2.1 := congrArg Prod.snd hEk
    have hlt : (W[k]'(by omega)).1 = tl (P.word j)[k].1
        (wordPerm T.σ ((((P.word j).take k).map Prod.fst).map X.letterOf) * l0) := congrArg Prod.fst hEk
    -- the chain
    obtain ⟨x₀, hv, sc, hsc, a, a', ha, -, -, hf⟩ := hch k hk
    rw [← hlab] at hv
    have hsa := hst x₀ (W[k]'(by omega)).2.1 _ hv ha
    have his' : is.val = slotVal y (W[k]'(by omega)).2.1.1 := by
      rw [his, hlt, hlo, hunlo, hlab]
      simp [slotVal, hstart k hk]
    have hn : is.val < RT.slots (RT.letterSort a) := by rw [← hsa]; exact is.isLt
    obtain ⟨hφ, -⟩ := Follows.val hf is.val hn
    have hsig : (⟨RT.letterSort a, ⟨is.val, hn⟩⟩ : Σ s, Fin (RT.slots s)) =
        ⟨RT.letterSort (T.lo (st (W[k]'(by omega)).2.1).1 (st (W[k]'(by omega)).2.1).2), is⟩ :=
      sigma_slot_ext hsa.symm rfl
    rw [hsig, ← hDk, ← hslot] at hφ
    have hv0 := var_mem 1 c 0 0 0 y t₀ [] hL x₀ _ hv
    have hv1 := chain_val 1 c y t₀ hL hS sc x₀ (o, k) _ hsc hv0
    rw [← his', ← hφ] at hv1
    rw [pos_untypeSel, hden]
    have hpos' : RT.posOf (W.map (DT.selOf (pv m).left)) k = ((DT.selOf (pv m).left (W[k]'(by omega))).2 : ℕ) := by
      unfold RecordDatum.posOf
      rw [List.getElem?_map, List.getElem?_eq_getElem (show k < W.length by omega)]
      rfl
    rw [hpos']
    have hrs : ((RT.readerSlot (loT (W[k]'(by omega)).1) (DT.selOf (pv m).left (W[k]'(by omega))).2 : Fin _) : ℕ) =
        ((DT.selOf (pv m).left (W[k]'(by omega))).2 : ℕ) :=
      RecordDatum.readerSlot_val (R := RT) (loT (W[k]'(by omega)).1) (DT.selOf (pv m).left (W[k]'(by omega))).2
    rw [hrs] at hv1
    exact hv1

/-- **The inputs of the transports at the input table, at the positions of the source letters** (Lemma
14.46, Lemma 14.37; the hypothesis of `flowInputsL_root`): at a reading whose leaves have their facts, the
input oracle at the input table of the transports (`mixSel` of `inTurns`, the members read by `v`, from the lifts of
the inputs of the word nodes), read at the typed datum and untyped, has at every transport word node the letters of
the source of the table and at every source letter `k` the position that the reading carries at `(o, k)`, when at
every transport word node the source node is a concatenation, the word of the input reference has the letters of the
source, its letters are joined to their starts along chains following their values and the variables of their labels
read the starts. -/
theorem transportInputs_letterVals (hpos : ∀ a, 0 < R₀.readerCount a)
    (hlo : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hσ : ∀ x, T.σ (X.letterOf (dualLetter x)) * T.σ (X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter),
      T.lo (T.σ (X.letterOf x) * l) (X.letterOf (dualLetter x)) = RT.dual (T.lo l (X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b) (hunlo : ∀ l a, un (T.lo l a) = a)
    (hκ : ∀ i v, TypesNode T X.letterOf st (fun h => (pv h).right) P i v →
      TypesNode T X.letterOf st (fun h => (pv h).right) P i (κ i))
    {c : CExpr R₀.signature} {y t₀ : List (Fin d)}
    (hL : LettersOK T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF passes tabTurns
      1 c 0 0 0 y t₀ [])
    (hS : SelsOK T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF 1 c 0 0 y t₀ [])
    (hst : StartSorts (T := T) X ws st c) (trL base m : ℕ) (v : ℕ → RT.Perms) (hv : v 0 = (pv m).left)
    (hnode : ∀ u o s t, (u, o, CExpr.table trL s t) ∈ wordNodesFrom c 0 0 →
      (∃ x y, ws.getD s.1 .empty = .cat x y) ∧ (P.word (base + 5 * u + 4)).map Prod.fst = portWordAt ws s ∧
      SrcChains hτ code X ws passes P pv c y o (base + 5 * u + 4) m ∧
      ∀ k (hk : k < (P.word (base + 5 * u + 4)).length),
        (y[((P.word (base + 5 * u + 4))[k]).2.1.1]?).map Fin.val =
          some (D₀.start ((P.word (base + 5 * u + 4))[k]).2.1 (X.letterOf ((P.word (base + 5 * u + 4))[k]).1)).val) :
    ∀ u o l s t, (u, o, CExpr.table l s t) ∈ wordNodesFrom c 0 0 → l = trL →
      TSel.letters (untypeSel R₀.readerCount un hun (DecoSel.den (typedDecoProgram T X.letterOf tl P)
          (tdReading D₀ loT un hcount (fun h => (pv h).left) P act κ)
          (mixSel T X.letterOf hreaders P ((inTurns ws trL base c).map fun p => (p.1, p.2.map v))
            (wordInOffsets T X ws c) [] u))) = (portWordAt ws s).map X.letterOf ∧
      ∀ k < (portWordAt ws s).length, ((o, k), (untypeSel R₀.readerCount un hun (DecoSel.den
          (typedDecoProgram T X.letterOf tl P) (tdReading D₀ loT un hcount (fun h => (pv h).left) P act κ)
          (mixSel T X.letterOf hreaders P ((inTurns ws trL base c).map fun p => (p.1, p.2.map v))
            (wordInOffsets T X ws c) [] u))).pos k) ∈
        letterVals T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF 1 c 0 0 0 y t₀ [] := by
  intro u o l s t he hl
  rw [hl] at he
  obtain ⟨⟨x, x', hs⟩, hw, hch, hstart⟩ := hnode u o s t he
  have hmix : mixSel T X.letterOf hreaders P ((inTurns ws trL base c).map fun p => (p.1, p.2.map v))
      (wordInOffsets T X ws c) [] u =
      typedSelZ T X.letterOf hreaders P (.ref (base + 5 * u + 4) (pv m).left true) ((wordInOffsets T X ws c).getD u 1) := by
    rw [mixSel_inTurns_cat T X.letterOf hreaders P ws trL base c v _ he hs, hv]
    rfl
  rw [hmix]
  exact transportInput_letterVals hτ code X ws passes tl loT st P pv letterCup couponOutL tabF tabTurns D₀ un hcount hun
    κ hpos hlo hdual hsd hmate hσ hdualL hds hunlo hκ hL hS he hw hch hst hstart

end Main

end SymPlGH.Paper.Section14Record
