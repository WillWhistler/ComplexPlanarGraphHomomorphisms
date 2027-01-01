module

public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputValuesHit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootInputsKit
public import SymPlGH.Paper.Section14RecordPlusEntryLetterValsMasked
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootOracleChains
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootInConcrete
public import SymPlGH.Paper.Section14RecordPlusEntryPrivInputTypingRec
public import SymPlGH.Paper.Section14RecordPlusEntryWordInOffsetsAppend
public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputsTyped
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxTurnValuesKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootOracleHyps
public import SymPlGH.Paper.Section14RecordPlusEntryPrivLeafBaseP
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxSlotFollowsLeafKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootSiteCtx
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootPubFill
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTransportOffHoles
public import SymPlGH.Paper.Section14RecordPlusEntryPrivPublicStarts

/-!
# The inputs of the transports of the private entry at the closed record of an outcome (Lemmas 14.34, 14.37 and 14.43)

At a transport of an expression, the input reference of its word node read at the typed datum has the letters of the
source of its table and carries at every source letter the position of a predicate `Hit`, when its letters are joined
to the source letters by chains with share steps and the starts of the labels of its letters have the sorts of the
readers of their variables (`transportInput_hitW`, as `transportInput_hitS` with the sorts and the starts asked at
the labels of the word only).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Word

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  (st : ℕ × ℕ → H × Fin R₀.letters) (P : DecoProgram) (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
  (D₀ : DecoReading R₀) (un : Fin RT.letters → Fin R₀.letters)
  (hcount : ∀ a, R₀.readerCount (un a) = RT.readerCount a) (hun : ∀ x, RT.readerCount x = R₀.readerCount (un x))
  (κ : ℕ → H) (sm : Fin R₀.letters → Bool)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

/-- **The port of the input reference of a transport is typed**, from chains with share steps, when the starts of the
labels of the letters of its word have the sorts of the readers of their variables (as `typesPort_transportInputS`). -/
theorem typesPort_transportInputW (hpos : ∀ a, 0 < R₀.readerCount a)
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
    (hch : SrcChainsS hτ code X ws passes P pv sm letterCup tabTurns c y o j m)
    (hstW : ∀ k (_ : k < (P.word j).length) x₀ a, (x₀, ((P.word j)[k]).2.1.1) ∈ varLetters c 0 0 →
      LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x₀ a →
      RT.letterSort (T.lo (st ((P.word j)[k]).2.1).1 (st ((P.word j)[k]).2.1).2) = RT.letterSort a) :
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
  have hsa := hstW k hk' x₀ a hv ha
  obtain ⟨la, aa, rfl⟩ := leafEntry_lo ha
  set V := pv m * decoPairU hτ.act hτ.mul pv (P.word j)[k] with hV
  have hF := follows_listHom_sort hτ hpos hf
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

/-- **The input of a transport at its source letters, at any target, with the starts asked at the labels of its word**
(Lemma 14.46, Lemma 14.37): as `transportInput_hitS`, when the starts of the labels of the
letters of the word of the input reference have the sorts of the readers of their variables (`hstW`) and the tuple at
the variable of every such label is its start slot at every lift of its letter of the sort of the reader (`hstartW`). -/
theorem transportInput_hitW (hpos : ∀ a, 0 < R₀.readerCount a)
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
    {c : CExpr R₀.signature} {y : List (Fin d)}
    {u o l : ℕ} {s t : ℕ × Bool} (he : (u, o, CExpr.table l s t) ∈ wordNodesFrom c 0 0) {j m : ℕ}
    (hw : (P.word j).map Prod.fst = portWordAt ws s)
    (hch : SrcChainsS hτ code X ws passes P pv sm letterCup tabTurns c y o j m)
    (hstW : ∀ k (_ : k < (P.word j).length) x₀ a, (x₀, ((P.word j)[k]).2.1.1) ∈ varLetters c 0 0 →
      LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x₀ a →
      RT.letterSort (T.lo (st ((P.word j)[k]).2.1).1 (st ((P.word j)[k]).2.1).2) = RT.letterSort a)
    (hstartW : ∀ k (_ : k < (P.word j).length) x₀ (a₀ : Fin RT.letters) (l' : H),
      (x₀, ((P.word j)[k]).2.1.1) ∈ varLetters c 0 0 → LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x₀ a₀ →
      RT.letterSort (T.lo l' (X.letterOf ((P.word j)[k]).1)) = RT.letterSort a₀ →
      (y[((P.word j)[k]).2.1.1]?).map Fin.val =
        some (D₀.start ((P.word j)[k]).2.1 (X.letterOf ((P.word j)[k]).1)).val)
    (Hit : ℕ → ℕ → Prop)
    (hcarry : ∀ k, k < (portWordAt ws s).length → ∀ (x : ℕ × ℕ) (v : ℕ) (sc : List (Option FlowStep × Bool)),
      (x, v) ∈ varLetters c 0 0 → LetterChainS sm X ws letterCup passes tabTurns c x sc (o, k) →
        Hit k (chainTransportS T code act (inPC T X ws) (outPC T X ws) X ws 1 c y sc (slotVal y v))) :
    TSel.letters (untypeSel R₀.readerCount un hun (DecoSel.den (typedDecoProgram T X.letterOf tl P)
        (tdReading D₀ loT un hcount (fun h => (pv h).left) P act κ)
        (typedSelZ T X.letterOf hreaders P (.ref j (pv m).left true) ((wordInOffsets T X ws c).getD u 1)))) =
      (portWordAt ws s).map X.letterOf ∧
    ∀ k < (portWordAt ws s).length, Hit k ((untypeSel R₀.readerCount un hun (DecoSel.den
        (typedDecoProgram T X.letterOf tl P) (tdReading D₀ loT un hcount (fun h => (pv h).left) P act κ)
        (typedSelZ T X.letterOf hreaders P (.ref j (pv m).left true) ((wordInOffsets T X ws c).getD u 1)))).pos k) := by
  set l0 := (wordInOffsets T X ws c).getD u 1 with hl0
  set DT := tdReading D₀ loT un hcount (fun h => (pv h).left) P act κ with hDT
  have hty := typesPort_transportInputW hτ code X ws passes tl loT st P pv sm letterCup tabTurns hpos hlo hdual hsd
    hmate hσ hdualL hds he hw hch hstW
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
  have hlet : W.map (fun t => t.1) = U.map (fun t => t.1) := by
    have := congrArg (List.map fun p => p.1.1) hmap
    simpa [List.map_map, Function.comp_def, DecoLetter.erase] using this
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
    obtain ⟨x₀, hv, sc, hsc, a, a', ha, ha', -, hf⟩ := hch k hk
    -- a lift of the letter with the sort of the reader
    have hsw : ∃ l', RT.letterSort (T.lo l' (X.letterOf ((P.word j)[k]).1)) = RT.letterSort a := by
      obtain ⟨la, aa, hla⟩ := leafEntry_lo ha
      subst hla
      have hF := follows_listHom_sort hτ hpos hf
      have hcan := leafEntry_table_src T X ws he hkp
      have hsort := leafEntry_sort (fun _ => rfl) (fun _ => rfl) hσ hdualL hds 1 c 0 ha' hcan
      have e2 : (portWordAt ws s).get ⟨k, hkp⟩ = (P.word j)[k].1 := by
        have := congrArg (fun w => w[k]?) hw
        simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hkp, Option.map_some,
          Option.some.injEq] at this
        exact this.symm
      rw [e2] at hsort
      have h1 := letterSort_mul_right_congr hτ hpos (pv m * decoPairU hτ.act hτ.mul pv (P.word j)[k]).right
        (hsort.symm.trans hF)
      rw [inv_mul_cancel_right] at h1
      exact ⟨_, h1⟩
    obtain ⟨lw, hlw⟩ := hsw
    have hstk := hstartW k hk x₀ a lw hv ha hlw
    have hsa := hstW k hk x₀ a hv ha
    rw [← hlab] at hv hsa
    have his' : is.val = slotVal y (W[k]'(by omega)).2.1.1 := by
      rw [his, hlt, hlo, hunlo, hlab]
      simp [slotVal, hstk]
    have hn : is.val < RT.slots (RT.letterSort a) := by rw [← hsa]; exact is.isLt
    obtain ⟨hφ, -⟩ := Follows.val hf is.val hn
    have hsig : (⟨RT.letterSort a, ⟨is.val, hn⟩⟩ : Σ s, Fin (RT.slots s)) =
        ⟨RT.letterSort (T.lo (st (W[k]'(by omega)).2.1).1 (st (W[k]'(by omega)).2.1).2), is⟩ :=
      sigma_slot_ext hsa.symm rfl
    rw [hsig, ← hDk, ← hslot] at hφ
    have hv1 := hcarry k hkp x₀ _ sc hv hsc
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

end Word

section InRef

variable {n : ℕ} {S : CouponSignature n}

/-- **The word of the input reference of a transport after a decorated program extending a word program**: when the
erased decorated program extends `ws` and the source node of the transport is the concatenation of a node `y` and a
node `y'` of one letter, both before it in `ws`, the letters of the input reference are the source word. -/
theorem inRef_word_portWordAt (P0C : DecoProgram) (ws more : WordProgram) (hm : eraseDecorated P0C = ws ++ more)
    (trL : ℕ) (lab : ℕ → ℕ → ℕ → ℕ × ℕ) (c : CExpr S) {u o : ℕ} {s t : ℕ × Bool}
    (he : (u, o, CExpr.table trL s t) ∈ wordNodesFrom c 0 0) {y y' : ℕ} (hs : ws.getD s.1 .empty = .cat y y')
    (hy : y < s.1) (hy' : y' < s.1) (hs1 : s.1 < ws.length) (hs2 : s.2 = false)
    (hone : ∃ a, ws.word y' = [a]) :
    ((P0C ++ inSuffix (eraseDecorated P0C) trL P0C.length lab c).word (P0C.length + 5 * u + 4)).map Prod.fst =
      portWordAt ws s := by
  have hlen : (eraseDecorated P0C).length = P0C.length := by simp [eraseDecorated]
  have hs' : (eraseDecorated P0C).getD s.1 .empty = .cat y y' := by
    rw [hm, List.getD_append _ _ _ _ hs1]
    exact hs
  have hx : y < P0C.length := by
    have := congrArg List.length hm
    rw [hlen, List.length_append] at this
    omega
  rw [word_inSuffix_cat P0C lab c he hs' hx (word_eraseDecorated P0C y), hm,
    WordProgram.word_append ws more (by omega : y < ws.length),
    WordProgram.word_append ws more (by omega : y' < ws.length)]
  obtain ⟨a, ha⟩ := hone
  unfold portWordAt
  rw [hs2, word_cat_read hs hy hy', ha]
  simp

end InRef

section CarryKit

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (kitExtra X B V))
set_option hygiene false in
local notation "𝐡𝐫𝐝" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (kitExtra X B V)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (kitExtra X B V))
  ((plusCore X (routeTyping X) (kitExtra X B V)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)) (routeRail X) (plusIslandTableI X B V)

variable {d : ℕ} (code : (plusTDatum X 𝐑 𝐱).Perms ↪ Fin d) (ws : WordProgram)

set_option hygiene false in
local notation "𝐓𝐂" => privTabC X 𝐑 𝐱 (routeRail X) (plusIslandTableI X B V) (coreLeafL (𝐤)) (coreStripL (𝐤)) ws (d := d)
set_option hygiene false in
local notation "𝐓𝐅" => privTabF X 𝐑 𝐱 (routeRail X) (plusIslandTableI X B V) ws (d := d)
set_option hygiene false in
local notation "𝐏𝐒" => privPasses X 𝐑 (coreLeafL (𝐤)) ws
set_option hygiene false in
local notation "𝐓𝐓" => privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws
set_option hygiene false in
local notation "𝐈𝐏" => EvenProg.inPC (𝐓𝐋𝐔) (𝐗) ws
set_option hygiene false in
local notation "𝐎𝐏" => EvenProg.outPC (𝐓𝐋𝐔) (𝐗) ws

/-- **A chain with share steps to a source letter of a table carries the slot of its variable to the position of the
compatible reading there** (Lemma 14.46): at a closed expansion of the private expression of the
kit with its leaf tables on the words of the leaves, whose readers and selections read unsummed letters, at a
compatible reading (`letterVals_of_chainS` at the tables of the private expression of the kit). -/
theorem privRoot_hcarry {c : CExpr (plusRD X 𝐑 𝐱).signature} {e : OExpr (plusRD X 𝐑 𝐱).signature [] []}
    {ps : List ℕ} (h : CExpr.expandVars (𝐗) ws c = some (⟨[], [], e⟩, ps))
    (hLN : LeafNodesAt (coreLeafL (𝐤)) (plusIslandI_Zs X B) ws c) (y t : List (Fin d)) (hR : ReadsRange c y)
    (ht : t.length = nTurns (𝐗) ws (𝐜𝐮) c)
    (hc : (𝐓𝐋𝐔).StrandCompatibleCL (𝐡𝐫𝐝) code (plusAct X 𝐑 𝐱) (𝐈𝐏) (𝐎𝐏) (𝐗) ws (𝐜𝐮) (plusCouponOutLS X 𝐑 𝐱)
      (fun _ => false) (𝐓𝐂) (𝐓𝐅) 1 c y t [])
    (hread : ∀ o a, (o, CExpr.read a) ∈ leavesFrom c 0 → plusSm X 𝐑 𝐱 a = false)
    (hsel : ∀ o ls, (o, CExpr.select ls) ∈ leavesFrom c 0 → ∀ a ∈ ls, plusSm X 𝐑 𝐱 a = false)
    {u o l : ℕ} {s t' : ℕ × Bool} (he : (u, o, CExpr.table l s t') ∈ wordNodesFrom c 0 0) :
    ∀ k, k < (portWordAt ws s).length → ∀ (x : ℕ × ℕ) (v : ℕ) (sc : List (Option FlowStep × Bool)),
      (x, v) ∈ varLetters c 0 0 → LetterChainS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) c x sc (o, k) →
        ((o, k), chainTransportS (𝐓𝐋𝐔) code (plusAct X 𝐑 𝐱) (𝐈𝐏) (𝐎𝐏) (𝐗) ws 1 c y sc (slotVal y v)) ∈
          letterVals (𝐓𝐋𝐔) (𝐡𝐫𝐝) code (plusAct X 𝐑 𝐱) (𝐈𝐏) (𝐎𝐏) (𝐗) ws (𝐜𝐮) (plusCouponOutLS X 𝐑 𝐱) (𝐓𝐅) 1 c 0 0 0
            y t [] := by
  have hP := privTablesPassL_kit (routeRail X) ws (d := d) (fun _ => false) c h hLN
  have hV := privTablesValL_kit (routeRail X) ws (d := d) c h hP
  have hin : inLen ws c = 0 := by
    rw [← length_inLettersC (𝐗) ws c, ← EvenProg.inLettersC_spec (𝐗) ws c h]
    rfl
  intro k hk x v sc hv hch
  exact letterVals_of_chainS (plusCouponOutLS_letters X 𝐑 𝐱) (plusSm_dual X 𝐑 𝐱) c
    (letTyped_of_expandVars (𝐗) ws c h) hV hP (privCapsReadSm X 𝐑 𝐱 (plusIslandTableI X B V) ws c)
    (privCrossMask_kit (routeRail X) ws c h) hin 1 y t hR ht hc hv
    (tgtUnsummed_of_varLetters (X := 𝐗) (ws := ws) c hread hsel x v hv) hch (mem_leavesFrom_of_wordNodes c he) hk

end CarryKit

section Kit

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐱" => concExtra X
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)) (routeRail X) (plusIslandTableI X (routeBlocks X) (routeBanks X))
set_option hygiene false in
local notation "𝐝" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
set_option hygiene false in
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X (routeTyping X) (concExtra X))
set_option hygiene false in
local notation "𝐂𝐚" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐫𝐤" => recordKit X Cp.tagPeriod
set_option hygiene false in
local notation "𝐬𝐭" => Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X Cp.tagPeriod) r
set_option hygiene false in
local notation "𝐞𝐯" => (Record.evalWith (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r).2
set_option hygiene false in
local notation "𝐰𝐬" => Record.tws (𝐂𝐚) (𝐫𝐤) r
set_option hygiene false in
local notation "𝐰𝐬𝐩" => (Record.evalWith (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r).1
set_option hygiene false in
local notation "𝐃𝐩" => Record.plusD (𝐂𝐚) (𝐫𝐤) r
set_option hygiene false in
local notation "𝐒𝐒" => Record.SpecSite (𝐂𝐚) ((𝐂𝐚).stdLegS r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭)) (𝐫𝐤) (𝐄) r
set_option hygiene false in
local notation "𝐬𝐫𝐜𝐬" => (siteFrom (𝐐).X (𝐰𝐬) (fun l : ℕ => l = plusTrLabel X (routeTyping X))
    (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
      ((𝐐).code (1 : (plusTDatum X (routeTyping X) (concExtra X)).Perms))) (𝐃𝐩) (𝐞𝐯)).1
set_option hygiene false in
local notation "𝐬𝐫𝐜𝐬𝐅" => (siteFrom (𝐐).X (𝐰𝐬) (fun l : ℕ => l = plusTrLabel X (routeTyping X))
    (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
      ((𝐐).code (1 : (plusTDatum X (routeTyping X) (concExtra X)).Perms))) (𝐃𝐩) (𝐞𝐯)).2
set_option hygiene false in
local notation "𝐲𝐩" => fillTuple dflt (𝐬𝐫𝐜𝐬) yP w
set_option hygiene false in
local notation "𝐭𝐮𝐫𝐧𝐬" => renameMembers (· + Record.publicM (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r)
  (Record.plusTurnsR (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r)
set_option hygiene false in
local notation "𝐏𝐩" => Record.plusP0R (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r
set_option hygiene false in
local notation "𝐍𝐩" => Record.publicN (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r
set_option hygiene false in
local notation "𝐥𝐞𝐚𝐟𝐏" => Record.publicLeaf (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) (concTL X) (concHτ X)
  (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) r yP
set_option hygiene false in
local notation "𝐏𝐪" => Record.privP0I (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
  (Record.privVarOf (𝐬𝐫𝐜𝐬)) r
set_option hygiene false in
local notation "𝐕𝐪" => Record.privValues (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (𝐗) (coreStripL (𝐤)) (coreLeafL (𝐤))
  (concTL X) (concHτ X) (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r yP
set_option hygiene false in
local notation "𝐥𝐞𝐚𝐟𝐐" => leafOfList (concHτ X).act (concHτ X).mul (𝐕𝐪)
set_option hygiene false in
local notation "𝐭𝐮𝐫𝐧𝐬𝐪" => renameMembers (· + (𝐏𝐪).length)
  (privTurns (Record.evalProgram (𝐂𝐚) (𝐄) (𝐫𝐤) r) (routeRail X) (𝐂𝐚).transLabel (coreStripL (𝐤)) (coreLeafL (𝐤))
    (Record.privCopyBase (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
      (Record.privVarOf (𝐬𝐫𝐜𝐬)) r)
    (privDecoPrefix (Record.privPlusDeco (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r)
      (Record.privIsl (𝐂𝐚) (𝐄) (𝐫𝐤) r)).length (𝐞𝐯))
set_option hygiene false in
local notation "𝐏𝐒" => privPasses X 𝐑 (coreLeafL (𝐤)) (𝐰𝐬𝐩)
set_option hygiene false in
local notation "𝐓𝐓" => privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) (𝐰𝐬𝐩)
set_option hygiene false in
local notation "𝐥𝐢𝐟𝐭𝐬𝐪" => routeSlotLifts (plusCore X 𝐑 𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (plusIslandTableI X (routeBlocks X) (routeBanks X)) (concTL X)
  (eraseDecorated (𝐏𝐪)) (𝐞𝐯)
set_option hygiene false in
local notation "𝐝𝐚𝐭𝐚" => turnDataL (concTL X) (𝐗).letterOf (concTl X) (concReaders X) (𝐭𝐮𝐫𝐧𝐬𝐪) (𝐥𝐢𝐟𝐭𝐬𝐪) (𝐏𝐪) (𝐞𝐯) 0

set_option hygiene false in
local notation "𝐂𝐘" => prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝))
set_option hygiene false in
local notation "𝐕𝐕" => (plusTDatum X 𝐑 𝐱).Perms ⋊[actHom (plusSlotTwist X 𝐑 𝐱).act (plusSlotTwist X 𝐑 𝐱).mul]
  Equiv.Perm 𝐕

set_option hygiene false in
local notation "𝐤𝐢𝐧𝐝" => fun j : ℕ => ((concTL X).liftKinds 1 e').getD j .unit
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
  SymPlGH.UnitEquation SymPlGH.Record SymPlGH.Core SymPlGH.Bridge


open SymPlGH.Record.Direct.CompileProg (NB BB PB)

variable (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
  (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
  (hval : ∀ c ∈ plusEntryF X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))
      (plusGateFam X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))),
    ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)
  (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = ((datumExpansionAt (plusLo X (routeTyping X)
    (kitExtra X (routeBlocks X) (routeBanks X)))
    ((plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).lo_dual_datum
      (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (routeRail X)
        (plusIslandTableI X (routeBlocks X) (routeBanks X))).letterOf x).val)
  (NT : NodeTables (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature)

set_option hygiene false in
/-- The blocks of the route. -/
local notation "𝐁" => routeBlocks X
set_option hygiene false in
/-- The banks of the route. -/
local notation "𝐁𝐊" => routeBanks X
set_option hygiene false in
/-- The printer of the evaluation expression with its decorated program at the record kit. -/
local notation "𝐄𝐃" => privKitED X NT (Cp := Cp)
set_option hygiene false in
/-- The input of a pair of a record and a tuple. -/
local notation "𝐢𝐧" => projectFirst recordData (listBitEncoding (finBitEncoding 𝐝))
set_option hygiene false in
/-- The tokens of the printed expression at a tuple. -/
local notation "𝐭𝐨𝐤𝐏" => (edToksP (R₀ := plusRD X 𝐑 𝐱) 𝐄𝐃).comp 𝐢𝐧
set_option hygiene false in
/-- The printed decorated program at a tuple. -/
local notation "𝐩𝐝𝐏" => ((projectSecond compressBits decoProgramBits).comp 𝐄𝐃).comp 𝐢𝐧
set_option hygiene false in
/-- The word program of the printed decorated program at a tuple. -/
local notation "𝐰𝐬𝐏" => (edWsP (R₀ := plusRD X 𝐑 𝐱) 𝐄𝐃).comp 𝐢𝐧
set_option hygiene false in
/-- The length of the printed decorated program at a tuple. -/
local notation "𝐌𝐏" => (edLenP (R₀ := plusRD X 𝐑 𝐱) 𝐄𝐃).comp 𝐢𝐧
set_option hygiene false in
/-- The printed list of values at a tuple. -/
local notation "𝐋𝐯𝐏" => valListP 𝐩𝐝𝐏 pdP dvP cvP memP
set_option hygiene false in
/-- The oracle table of the record as a program. -/
local notation "𝐭𝐮𝐫𝐧𝐬𝐏" => privTurnsP (R₀ := plusRD X 𝐑 𝐱) ewP baseP (CutGraph.routeRailP X) (plusTrLabel X 𝐑)
  (routeStripLP (routeTable X 𝐑) (routeTable X 𝐑).islandLabel) (plusLeafFP X) cbP (plusIslandC X 𝐁 𝐁𝐊 NT).K 𝐭𝐨𝐤𝐏
set_option hygiene false in
/-- The lifted letters of the route. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐱)
set_option hygiene false in
/-- The typed letters of the names of the route. -/
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X 𝐑).names (routePerm X)
set_option hygiene false in
/-- The word program of the decorated program of the record. -/
local notation "𝐖𝐒" => eraseDecorated (𝐄𝐃.run r).2
set_option hygiene false in
/-- The typed decorated program of the record. -/
local notation "𝐏𝐓" => typedDecoProgram 𝐓𝐋𝐔 (plusLo X 𝐑 𝐱) 𝐭𝐥 (𝐄𝐃.run r).2
set_option hygiene false in
/-- The reading at the typed datum of the record and the tuple. -/
local notation "𝐃𝐓" => tdReading (marksReading (plusLo X 𝐑 𝐱) (plusSlot0 X 𝐁 𝐁𝐊)
    ((privTupMarksP X 𝐁 𝐁𝐊 recordData 𝐭𝐨𝐤𝐏).run (r, List.ofFn z)) (List.ofFn z) (privTupVals₀ X 𝐁 𝐁𝐊))
  (plusTD X 𝐑 𝐱).lo (routeUntyped X 𝐑) (plusUntyped_readerCountT X 𝐑 𝐱)
  (fun h => ((privTupVzP X 𝐁 𝐁𝐊 recordData 𝐋𝐯𝐏).run (r, List.ofFn z)).getD h 1)
  (𝐄𝐃.run r).2 (plusAct X 𝐑 𝐱)
  (fun i => ((privTupKappaP X 𝐁 𝐁𝐊 recordData letterP letter_run 𝐋𝐯𝐏 𝐭𝐨𝐤𝐏 𝐰𝐬𝐏 𝐩𝐝𝐏).run (r, List.ofFn z)).getD i 1)
set_option hygiene false in
/-- The turn oracle of the record and the tuple. -/
local notation "𝐎𝐫" => plusTupOr X 𝐑 𝐱 (plusIslandTableI X 𝐁 𝐁𝐊) (routeRail X) recordData 𝐄𝐃 𝐭𝐮𝐫𝐧𝐬𝐏
  (privTupTvP X 𝐁 𝐁𝐊 recordData 𝐋𝐯𝐏 𝐌𝐏) (plusLeafFP X) r (List.ofFn z)
set_option hygiene false in
/-- The island data of the kit. -/
local notation "𝐃𝐩𝐊" => plusIslandC X 𝐁 𝐁𝐊 NT
set_option hygiene false in
/-- The private variables of the public variables of the record. -/
local notation "𝐯𝐨𝐫" => fun v => (privVarKP X 𝐁 𝐁𝐊 (concreteCataloguePrograms X) (recordKit X Cp.tagPeriod)
  (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)).run (v, r)


set_option hygiene false in
/-- The typed datum of the expansion. -/
local notation "𝐑𝐓" => plusTDatum X 𝐑 𝐱
set_option hygiene false in
/-- The readers of the letters of the datum of the expansion. -/
local notation "𝐫𝐝" => fun a => (plusRD X 𝐑 𝐱).readerCount a
set_option hygiene false in
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X 𝐑 𝐱 (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
set_option hygiene false in
/-- The matrices of the coupons of the datum of the expansion. -/
local notation "𝐦𝐚𝐭" => routeMat (plusCore X 𝐑 𝐱) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
set_option hygiene false in
/-- The datum letters of the expansion are dual to their duals. -/
local notation "𝐡𝐝₀" => (plusCore X 𝐑 𝐱).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
set_option hygiene false in
/-- The word program of the data. -/
local notation "𝐖𝐝" => eraseDecorated Dt.P₀
set_option hygiene false in
/-- The typed decorated program of the data. -/
local notation "𝐏𝐓𝐝" => typedDecoProgram 𝐓𝐋𝐔 (plusLo X 𝐑 𝐱) 𝐭𝐥 Dt.P₁
set_option hygiene false in
/-- The reading at the typed datum of the data. -/
local notation "𝐃𝐓𝐝" => tdReading Dt.D₀ (plusTD X 𝐑 𝐱).lo (routeUntyped X 𝐑) (plusUntyped_readerCountT X 𝐑 𝐱) Dt.vz
  Dt.P₁ (plusAct X 𝐑 𝐱) Dt.κ
set_option hygiene false in
/-- The permutations of the input words over the word program of the data. -/
local notation "𝐈𝐏𝐝" => inPC 𝐓𝐋𝐔 (𝐗) (𝐖𝐝)
set_option hygiene false in
/-- The permutations of the output words over the word program of the data. -/
local notation "𝐎𝐏𝐝" => outPC 𝐓𝐋𝐔 (𝐗) (𝐖𝐝)
set_option hygiene false in
/-- The table clause over the word program of the data. -/
local notation "𝐓𝐂𝐝" => privTabC X 𝐑 𝐱 (routeRail X) (plusIslandTableI X 𝐁 𝐁𝐊) (coreLeafL (𝐤)) (coreStripL (𝐤)) (𝐖𝐝)
  (d := 𝐝)
set_option hygiene false in
/-- The table output over the word program of the data. -/
local notation "𝐓𝐅𝐝" => privTabF X 𝐑 𝐱 (routeRail X) (plusIslandTableI X 𝐁 𝐁𝐊) (𝐖𝐝) (d := 𝐝)
set_option hygiene false in
/-- The permutations of the input words over the program of the evaluation expression. -/
local notation "𝐈𝐏₀" => inPC 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩)
set_option hygiene false in
/-- The permutations of the output words over the program of the evaluation expression. -/
local notation "𝐎𝐏₀" => outPC 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩)
set_option hygiene false in
/-- The table clause over the program of the evaluation expression. -/
local notation "𝐓𝐂₀" => privTabC X 𝐑 𝐱 (routeRail X) (plusIslandTableI X 𝐁 𝐁𝐊) (coreLeafL (𝐤)) (coreStripL (𝐤))
  (𝐰𝐬𝐩) (d := 𝐝)
set_option hygiene false in
/-- The table output over the program of the evaluation expression. -/
local notation "𝐓𝐅₀" => privTabF X 𝐑 𝐱 (routeRail X) (plusIslandTableI X 𝐁 𝐁𝐊) (𝐰𝐬𝐩) (d := 𝐝)
set_option hygiene false in
/-- The turn tuple of the oracle of the data at the root. -/
local notation "𝐎𝐓𝐝" => oracleTurns (readerCount_le_textLabelCount (𝐑𝐓)) (decoAlg (𝐏𝐓𝐝) (𝐃𝐓𝐝)) Dt.Or Dt.c 0
set_option hygiene false in
/-- The word coordinates of the root of the data. -/
local notation "𝐖𝐂𝐝" => wordCoords (𝐖𝐝) (𝐗) (turnCoords (𝐗) (𝐜𝐮) (𝐖𝐝)) Dt.c
set_option hygiene false in
/-- Consistency at the root lift. -/
local notation "𝐂𝐎𝐍𝐒" => (plusTDatum X 𝐑 𝐱).LiftConsistentNode (plusTD_laws X 𝐑 𝐱) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
  ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱)) (𝐦𝐚𝐭) (plusTwist X 𝐑 𝐱) (plusAct X 𝐑 𝐱) (𝐫𝐝) 1
set_option hygiene false in
/-- The untyped decorated input words of the transports of the data. -/
local notation "𝐈𝐍𝐏" => fun j => untypeSel (fun a => (plusRD X 𝐑 𝐱).readerCount a) (routeUntyped X 𝐑)
  (fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm) (DecoSel.den (𝐏𝐓𝐝) (𝐃𝐓𝐝) (Dt.Ir j))
set_option hygiene false in
/-- The values of the base of leaves at the printed list of values at the record and the tuple. -/
local notation "𝐩𝐯" => pairValue (plusSlotTwist X 𝐑 𝐱).act (plusSlotTwist X 𝐑 𝐱).mul
  (leafBase (𝐋𝐯𝐏.run (r, List.ofFn z)).length)
  (leafOfList (plusSlotTwist X 𝐑 𝐱).act (plusSlotTwist X 𝐑 𝐱).mul (𝐋𝐯𝐏.run (r, List.ofFn z)))
set_option hygiene false in
/-- The start readers of the route at the marks of the variables. -/
local notation "𝐬𝐭𝐚" => routeStart 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩) (𝐞𝐯) (varMarks (nVars (𝐞𝐯)), []) (labelDefault (𝐗) (𝐄𝐃.run r).2)
set_option hygiene false in
/-- The input reference of the transport at the word node `u` after the decorated program `P0C`. -/
local notation "𝐣" => P0C.length + 5 * u + 4

set_option maxHeartbeats 4000000 in
/-- **The source of a transport of the evaluation expression at the closed record of an outcome** (Lemma 14.37): it is
read forwards, at the concatenation of a node and a node of one letter, both before it in the program of the
evaluation expression: the transport lies in a common subterm of the context of the sites (`kit_transport_offAtR`), so
it is a transport of `D⁺` with the same source (`privSiteCtx_route`, `plusD_table_src`, `plusD_table_word`), and the
program of the evaluation expression extends the one of `D⁺` (`evalProgram_eq_append`). -/
theorem privRoot_srcShape {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (x : Input D) {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (dflt : Fin 𝐝) (t : List (Fin 𝐝))
    (ht : ReadsRange (𝐞𝐯) t) {u o : ℕ} {s t' : ℕ × Bool}
    (he : (u, o, CExpr.table (plusTrLabel X 𝐑) s t') ∈ wordNodesFrom (𝐞𝐯) 0 0) :
    s.2 = false ∧ ∃ y y', (𝐰𝐬𝐩).getD s.1 .empty = .cat y y' ∧ y < s.1 ∧ y' < s.1 ∧ s.1 < (𝐰𝐬𝐩).length ∧
      ∃ a, (𝐰𝐬𝐩).word y' = [a] := by
  obtain ⟨hinv, hp, hcl⟩ := outcome_record_facts X H x h
  obtain ⟨hwt, hcov, -⟩ := outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hp hcl
  have hsP := evalRoot_outcome X Cp.tagPeriod hinv hp hcl
  have hsQ := plusRoot_outcome X Cp.tagPeriod hinv hp hcl
  obtain ⟨⟨hyl, hForced, -, -⟩, -⟩ := privPubFill_facts X H h dflt t ht
  obtain ⟨Kc, -, hKR, -, hStrip, -, hS, -⟩ := privSiteCtx_route X H h (plusTypedImage X 𝐑 𝐱) (plusTD_laws X 𝐑 𝐱)
    (fun _ _ _ s => s) (fun _ => false) dflt _ t hyl hForced
  have hoff := kit_transport_offAtR X 𝐁 𝐁𝐊 (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) r hsP hsQ hStrip hKR he
  obtain ⟨k', hk', -⟩ := hS u o _ he hoff
  have hD := mem_leavesFrom_of_wordNodes _ hk'
  have htr := plusCatalogue_transColour X 𝐁 𝐁𝐊
  obtain ⟨hs2, q, b, a, hq, ha, hnode, -⟩ := plusD_table_src (𝐂𝐚) (𝐫𝐤) r htr hwt hcov hD
  have hpn := (𝐂𝐚).portNode_lt r.program q hq b
  have hla := (𝐂𝐚).leafAddr_lt r.program a ha
  have hsA := plusD_table_srcAddr (𝐂𝐚) (𝐫𝐤) r hwt hcov hD
  have hn0 := PlusCatalogue.n0_lt_n1 (Cat := 𝐂𝐚) (ws := r.program)
  have hwa : (Record.tws (𝐂𝐚) (𝐫𝐤) r).word ((𝐂𝐚).leafAddr r.program a) = [a] := (𝐂𝐚).word_leafAddr r.program a ha
  obtain ⟨more, hmore⟩ := evalProgram_eq_append (𝐂𝐚) (𝐄) (𝐫𝐤) r
  have hW : (𝐰𝐬𝐩) = Record.tws (𝐂𝐚) (𝐫𝐤) r ++ more := hmore
  have hs1 : s.1 < (Record.tws (𝐂𝐚) (𝐫𝐤) r).length := by
    by_contra hc
    rw [List.getD_eq_default _ _ (by omega)] at hnode
    cases hnode
  have hy : (𝐂𝐚).portNode r.program q b < s.1 := by omega
  have hy' : (𝐂𝐚).leafAddr r.program a < s.1 := by unfold PlusCatalogue.leafAddr at hla ⊢; omega
  refine ⟨hs2, _, _, ?_, hy, hy', ?_, a, ?_⟩
  · rw [hW, List.getD_append _ _ _ _ hs1]
    exact hnode
  · rw [hW, List.length_append]
    omega
  · rw [hW, WordProgram.word_append _ _ (by omega)]
    exact hwa

set_option maxHeartbeats 4000000 in
/-- **The inputs of the transports of the private entry at the closed record of an outcome** (Lemma
14.46; Lemmas 14.34, 14.37 and 14.43): for data at a tuple whose expression, decorated programs, reading of the
decorations and twists are those printed at the record, the decorated program being a decorated program `P0C`
extending the program of the evaluation expression followed by the input nodes of its transports (`hPI`), whose input
oracle is the typed term of the input table of the evaluation expression after `P0C` (`hins`), with the member values
`1`, inside the gate (`hcomp₀`), when at every transport of the evaluation expression the labels of the input
reference are `(v, 0)` and its letters are joined to the source letters along chains with share steps following their
values (`hsrc`): the input of every transport of the evaluation expression has the letters of
the source of its table, and at every source letter the position that the reading carries there. -/
theorem privRoot_hI₀ {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (x : Input D) {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {islP tabOP itok closeL localL s₀ KT Cw ew BaseP}
    (pdP : Program (Record × List (Fin 𝐝)) ℕ (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝))) NB)
    (dvP : Program (Record × List (Fin 𝐝)) (List 𝐕𝐕) (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (valB 𝐕𝐕)))
    (cvP : Program (ℕ × (Record × List (Fin 𝐝))) 𝐕𝐕
      (prodBitEncoding NB (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝)))) (valB 𝐕𝐕))
    (memP : Program (Record × List (Fin 𝐝)) (List 𝐕𝐕) (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (valB 𝐕𝐕)))
    (z : Fin (evalClosedPs X H x h).length → Fin 𝐝)
    (Dt : PrivTupKit X 𝐁 𝐁𝐊 (plusGateFam X 𝐑 𝐱) Γ k val hval recordData (fun r => eraseDecorated (𝐄𝐃.run r).2)
      (fun r => (𝐄𝐃.run r).1) 𝐄𝐃 letterP letter_run islP tabOP itok closeL localL s₀ KT Cw ew BaseP r
      (List.ofFn z))
    (hc : Dt.c = (𝐄𝐃.run r).1) (hP₀ : Dt.P₀ = (𝐄𝐃.run r).2) (hP₁ : Dt.P₁ = (𝐄𝐃.run r).2)
    (hD₀ : Dt.D₀ = marksReading (plusLo X 𝐑 𝐱) (plusSlot0 X 𝐁 𝐁𝐊)
      ((privTupMarksP X 𝐁 𝐁𝐊 recordData 𝐭𝐨𝐤𝐏).run (r, List.ofFn z)) (List.ofFn z) (privTupVals₀ X 𝐁 𝐁𝐊))
    (hvz : Dt.vz = fun h => ((privTupVzP X 𝐁 𝐁𝐊 recordData 𝐋𝐯𝐏).run (r, List.ofFn z)).getD h 1)
    (hκ : Dt.κ = fun i =>
      ((privTupKappaP X 𝐁 𝐁𝐊 recordData letterP letter_run 𝐋𝐯𝐏 𝐭𝐨𝐤𝐏 𝐰𝐬𝐏 𝐩𝐝𝐏).run (r, List.ofFn z)).getD i 1)
    (P0C : DecoProgram) (hP0C : ∃ m, eraseDecorated P0C = (𝐰𝐬𝐩) ++ m)
    (insP : Program (Record × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (hins : insP.run (r, List.ofFn z) = inTurns (eraseDecorated P0C) (plusTrLabel X 𝐑) P0C.length (𝐞𝐯))
    (hIr : Dt.Ir = plusTupIr X 𝐑 𝐱 (plusIslandTableI X 𝐁 𝐁𝐊) (routeRail X) recordData 𝐄𝐃 insP
      (inputsIvP (cb := recordData)) r (List.ofFn z))
    (hdef : ∃ ℓ, (𝐂𝐎𝐍𝐒) (evalClosedE X H x h) ℓ ∧
      Agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X 𝐑 𝐱) (evalClosedE X H x h) ℓ (evalClosedPs X H x h) (List.ofFn z) ∧
      Agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X 𝐑 𝐱) (evalClosedE X H x h) ℓ (𝐖𝐂𝐝) (𝐎𝐓𝐝))
    (hcomp₀ : 𝐓𝐋𝐔.StrandCompatibleCL (𝐡𝐫) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐈𝐏₀) (𝐎𝐏₀) (𝐗) (𝐰𝐬𝐩) (𝐜𝐮)
      (plusCouponOutLS X 𝐑 𝐱) (fun _ => false) (𝐓𝐂₀) (𝐓𝐅₀) 1 (𝐞𝐯) (List.ofFn z) (𝐎𝐓𝐝) [])
    (lab : ℕ → ℕ → ℕ → ℕ × ℕ)
    (hPI : (𝐄𝐃.run r).2 = P0C ++ inSuffix (eraseDecorated P0C) (plusTrLabel X 𝐑) P0C.length lab (𝐞𝐯))
    (hsrc : ∀ u o s t', (u, o, CExpr.table (plusTrLabel X 𝐑) s t') ∈ wordNodesFrom (𝐞𝐯) 0 0 →
      (∀ k (hk : k < ((𝐄𝐃.run r).2.word 𝐣).length), (((𝐄𝐃.run r).2.word 𝐣)[k]).2.1.2 = 0) ∧
      SrcChainsS (plusSlotTwist X 𝐑 𝐱) (𝐜𝐨𝐝𝐞) (𝐗) (𝐰𝐬𝐩) (𝐏𝐒) (𝐄𝐃.run r).2 𝐩𝐯 (plusSm X 𝐑 𝐱) (𝐜𝐮) (𝐓𝐓) (𝐞𝐯)
        (List.ofFn z) o 𝐣 (𝐋𝐯𝐏.run (r, List.ofFn z)).length) :
    ∀ u o l s t', (u, o, CExpr.table l s t') ∈ wordNodesFrom (𝐞𝐯) 0 0 → l = plusTrLabel X 𝐑 →
      TSel.letters ((𝐈𝐍𝐏) u) = (portWordAt (𝐰𝐬𝐩) s).map (𝐗).letterOf ∧
        ∀ j < (portWordAt (𝐰𝐬𝐩) s).length, ((o, j), ((𝐈𝐍𝐏) u).pos j) ∈
          letterVals 𝐓𝐋𝐔 (𝐡𝐫) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐈𝐏₀) (𝐎𝐏₀) (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (plusCouponOutLS X 𝐑 𝐱) (𝐓𝐅₀) 1
            (𝐞𝐯) 0 0 0 (List.ofFn z) (𝐎𝐓𝐝) [] := by
  obtain ⟨hinv, hp, hcl⟩ := outcome_record_facts X H x h
  obtain ⟨hwt, hcov, -⟩ := outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hp hcl
  obtain ⟨ℓ, -, hy, hw⟩ := hdef
  have hrun := privKitED_run X NT H x h
  obtain ⟨m, hm⟩ := rec_hws X 𝐁 𝐁𝐊 recordData (𝐄𝐃) (routeBlocks X).wl (𝐫𝐤) _ 𝐯𝐨𝐫 r rfl r hrun
  have hW : (𝐖𝐝) = (𝐰𝐬𝐩) ++ m := by
    rw [hP₀]
    exact hm
  have hcE : Dt.c = 𝐞𝐯 := by
    rw [hc, hrun]
  have hc1 : (𝐄𝐃.run r).1 = 𝐞𝐯 := by rw [hrun]
  have hPB : (𝐞𝐯).PortsBelow (𝐰𝐬𝐩).length := Record.evalWith_portsBelow_kit X 𝐁 𝐁𝐊 (𝐫𝐤) _ r hwt hcov
  have hE₀ : CExpr.expandVars (𝐗) (𝐰𝐬𝐩) (𝐞𝐯) = some (⟨[], [], evalClosedE X H x h⟩, evalClosedPs X H x h) :=
    evalClosed_spec X H x h
  have hLN₀ : LeafNodesAt (coreLeafL (𝐤)) (plusIslandI_Zs X 𝐁) (𝐰𝐬𝐩) (𝐞𝐯) :=
    kit_leafNodesAt X 𝐁 𝐁𝐊 (𝐫𝐤) r hcov (kit_oldWords X 𝐁 𝐁𝐊 r.program) (Record.exprLegs_inProgram (𝐫𝐤) r hwt)
      (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭) _ ⟨[], (List.append_nil _).symm⟩ (routeRail X) hE₀
  have hR := readsRange_of_agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X 𝐑 𝐱) (𝐗) (𝐰𝐬𝐩) hE₀ ℓ (List.ofFn z) hy
  have hlen : (𝐎𝐓𝐝).length = nTurns (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐞𝐯) :=
    (List.Forall₂.length_eq hw).symm.trans
      ((congrArg₂ (fun w c => nTurns (𝐗) w (𝐜𝐮) c) hW hcE).trans
        (nTurns_append (𝐗) (𝐰𝐬𝐩) m (𝐜𝐮) (𝐞𝐯) hPB))
  have hread := kit_readsUnsummed (X := X) (K := 𝐫𝐤) r hcov (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭)
  have hsel := kit_selectsUnsummed (X := X) (K := 𝐫𝐤) r hcov (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭)
  intro u o l s t' he hl
  subst hl
  obtain ⟨hlab0, hch⟩ := hsrc u o s t' he
  -- the source node and the word of the input reference
  obtain ⟨hs2, y₁, y₂, hs, hy₁, hy₂, hs1, hone⟩ :=
    privRoot_srcShape X H x h ⟨0, textLabelCount_pos _⟩ (List.ofFn z) hR he
  obtain ⟨m', hm'⟩ := hP0C
  have hsC : (eraseDecorated P0C).getD s.1 .empty = .cat y₁ y₂ := by
    rw [hm', List.getD_append _ _ _ _ hs1]
    exact hs
  have hwd : ((𝐄𝐃.run r).2.word 𝐣).map Prod.fst = portWordAt (𝐰𝐬𝐩) s := by
    rw [hPI]
    exact inRef_word_portWordAt P0C (𝐰𝐬𝐩) m' hm' _ lab (𝐞𝐯) he hs hy₁ hy₂ hs1 hs2 hone
  -- the member value of the input reference
  have hpv1 : 𝐩𝐯 (𝐋𝐯𝐏.run (r, List.ofFn z)).length = 1 := by
    rw [pairValue_leafBase_list]
    cases hL : 𝐋𝐯𝐏.run (r, List.ofFn z) with
    | nil => rfl
    | cons a l => simp
  -- the input oracle at the word node
  have hiv : (fun k => ((inputsIvP (cb := recordData) (RT := plusTDatum X 𝐑 𝐱)).run (r, List.ofFn z)).getD k 1) =
      fun _ => 1 := funext fun k => inputsIvP_getD _ k
  have hoff : wordInOffsets 𝐓𝐋𝐔 (𝐗) (eraseDecorated (𝐄𝐃.run r).2) (𝐄𝐃.run r).1 =
      wordInOffsets 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩) (𝐞𝐯) := by
    rw [hm, hc1]
    exact wordInOffsets_append 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩) m (𝐞𝐯) hPB
  have hIu : Dt.Ir u = typedSelZ 𝐓𝐋𝐔 (𝐗).letterOf (𝐡𝐫) (𝐄𝐃.run r).2
      (.ref 𝐣 (𝐩𝐯 (𝐋𝐯𝐏.run (r, List.ofFn z)).length).left true)
      ((wordInOffsets 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩) (𝐞𝐯)).getD u 1) := by
    rw [hIr]
    unfold plusTupIr
    rw [hins, hiv, hoff, mixSel_inTurns_cat 𝐓𝐋𝐔 (𝐗).letterOf (𝐡𝐫) (𝐄𝐃.run r).2 (eraseDecorated P0C)
      (plusTrLabel X 𝐑) P0C.length (𝐞𝐯) (fun _ => 1) _ he hsC, hpv1]
    rfl
  -- the typing data at the record
  have hvz' : Dt.vz = fun h => (𝐩𝐯 h).left := by
    rw [hvz]
    funext h
    exact privTupVzP_getD X 𝐁 𝐁𝐊 recordData 𝐋𝐯𝐏 (r, List.ofFn z) h
  have hκ' : ∀ i v, TypesNode 𝐓𝐋𝐔 (𝐗).letterOf 𝐬𝐭𝐚 (fun g => (𝐩𝐯 g).right) (𝐄𝐃.run r).2 i v →
      TypesNode 𝐓𝐋𝐔 (𝐗).letterOf 𝐬𝐭𝐚 (fun g => (𝐩𝐯 g).right) (𝐄𝐃.run r).2 i (Dt.κ i) := by
    intro i v hv
    have h1 := privInTyping_hκ X letterP letter_run NT H x h pdP dvP cvP memP (List.ofFn z) i v hv
    rw [hκ]
    exact h1
  have hstW : ∀ k (_ : k < ((𝐄𝐃.run r).2.word 𝐣).length) x₀ a,
      (x₀, (((𝐄𝐃.run r).2.word 𝐣)[k]).2.1.1) ∈ varLetters (𝐞𝐯) 0 0 →
      LeafEntry 𝐓𝐋𝐔 (inPC 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩)) (outPC 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩)) (𝐗) (𝐰𝐬𝐩) 1 (𝐞𝐯) 0 x₀ a →
      (𝐑𝐓).letterSort (𝐓𝐋𝐔.lo (𝐬𝐭𝐚 (((𝐄𝐃.run r).2.word 𝐣)[k]).2.1).1 (𝐬𝐭𝐚 (((𝐄𝐃.run r).2.word 𝐣)[k]).2.1).2) =
        (𝐑𝐓).letterSort a :=
    fun k hk x₀ a hv ha => privInTyping_hst X NT H x h x₀ _ a (hlab0 k hk) hv ha
  have hstartW : ∀ k (_ : k < ((𝐄𝐃.run r).2.word 𝐣).length) x₀ (a₀ : Fin (𝐑𝐓).letters) (l' : Equiv.Perm 𝐕),
      (x₀, (((𝐄𝐃.run r).2.word 𝐣)[k]).2.1.1) ∈ varLetters (𝐞𝐯) 0 0 →
      LeafEntry 𝐓𝐋𝐔 (inPC 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩)) (outPC 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩)) (𝐗) (𝐰𝐬𝐩) 1 (𝐞𝐯) 0 x₀ a₀ →
      (𝐑𝐓).letterSort (𝐓𝐋𝐔.lo l' ((𝐗).letterOf (((𝐄𝐃.run r).2.word 𝐣)[k]).1)) = (𝐑𝐓).letterSort a₀ →
      ((List.ofFn z)[(((𝐄𝐃.run r).2.word 𝐣)[k]).2.1.1]?).map Fin.val =
        some (Dt.D₀.start (((𝐄𝐃.run r).2.word 𝐣)[k]).2.1 ((𝐗).letterOf (((𝐄𝐃.run r).2.word 𝐣)[k]).1)).val := by
    intro k hk x₀ a₀ l' hv ha hs'
    have hl0 : (((𝐄𝐃.run r).2.word 𝐣)[k]).2.1 = ((((𝐄𝐃.run r).2.word 𝐣)[k]).2.1.1, 0) :=
      Prod.ext rfl (hlab0 k hk)
    rw [hl0, hD₀]
    exact privInTyping_hstart X NT H x h (List.ofFn z) hR x₀ _ a₀ _ l' hv ha hs'
  have hcarry := privRoot_hcarry X 𝐁 𝐁𝐊 (𝐜𝐨𝐝𝐞) (𝐰𝐬𝐩) hE₀ hLN₀ (List.ofFn z) (𝐎𝐓𝐝) hR hlen hcomp₀ hread hsel he
  show TSel.letters (untypeSel _ _ _ (DecoSel.den (𝐏𝐓𝐝) (𝐃𝐓𝐝) (Dt.Ir u))) = _ ∧ ∀ j < _, ((o, j),
    (untypeSel _ _ _ (DecoSel.den (𝐏𝐓𝐝) (𝐃𝐓𝐝) (Dt.Ir u))).pos j) ∈ _
  generalize (𝐎𝐓𝐝) = OT at hcarry ⊢
  rw [hIu, hP₁, hvz']
  exact transportInput_hitW (plusSlotTwist X 𝐑 𝐱) (𝐜𝐨𝐝𝐞) (𝐗) (𝐰𝐬𝐩) (𝐏𝐒) 𝐭𝐥 (plusTD X 𝐑 𝐱).lo 𝐬𝐭𝐚
    (𝐄𝐃.run r).2 𝐩𝐯 Dt.D₀ (routeUntyped X 𝐑) (plusUntyped_readerCountT X 𝐑 𝐱)
    (fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm) Dt.κ (plusSm X 𝐑 𝐱) (𝐜𝐮) (𝐓𝐓)
    (plusRD_readerCount_pos X 𝐑 𝐱) (fun y l => plusWord_hlo X 𝐑 𝐱 y l) (fun y l => plusWord_hdual X 𝐑 𝐱 y l)
    (plusTD_sort_dualLetter X 𝐁 𝐁𝐊) (plusWord_hmate X 𝐑 𝐱) (plusLifts_mate X 𝐑 𝐱) (plusLifts_dual X 𝐑 𝐱)
    (plusTDatum_sort_dual X 𝐑 𝐱) (plusUntyped_loT X 𝐑 𝐱) hκ' he hwd hch hstW hstartW
    (fun j p => ((o, j), p) ∈ letterVals 𝐓𝐋𝐔 (𝐡𝐫) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐈𝐏₀) (𝐎𝐏₀) (𝐗) (𝐰𝐬𝐩) (𝐜𝐮)
      (plusCouponOutLS X 𝐑 𝐱) (𝐓𝐅₀) 1 (𝐞𝐯) 0 0 0 (List.ofFn z) OT []) hcarry

end Kit

end SymPlGH.Paper.Section14Record
