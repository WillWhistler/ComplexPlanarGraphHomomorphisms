module

public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputValuesPrivSteps
public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputValuesDen

/-!
# The inputs of the transports of the evaluation expression (Section 14.10, Lemma 14.46; proof of
Lemma 14.23)

A leaf off the sites of two matched expressions has the same right lift in both (`leafInfo_leafIn`), so a transport
word node of the first and its word node of the second read their inputs from the same lift (`wordInOffsets_leafIn`).
When the input reference of the second reads the same letters with the same values and starts as the input reference of
the first (`untypeSel_den_ref_eq`), its untyped selected word is the input word of the first; that word carries the
positions of the first expression at the source letters (`transportInputs_letterVals`), and those positions transfer to
the second along the match (`letterVals_leafIn`): the input of the transport of the second expression carries the
positions that its reading carries at its source letters (`transportInput_private`).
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
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {y y' t t' : List (Fin d)}

variable (hlo : X'.letterOf = X.letterOf)
include hlo

/-- **Off the sites the leaves have the same right lifts.** -/
theorem leafInfo_sameOK : ∀ (c : CExpr R₀.signature), SameOK X X' ws ws' letterCup letterCup' tabF tabF' c →
    ∀ (ρ : H) (o o' : ℕ) (e : ℕ × CExpr R₀.signature × H), e ∈ leafInfo (outP := outPC T X ws) ρ c o →
      (e.1 - o + o', e.2.1, e.2.2) ∈ leafInfo (outP := outPC T X' ws') ρ c o'
  | .comp f g, hs, ρ, o, o', e, he => by
      simp only [leafInfo, List.mem_append] at he ⊢
      rcases he with he | he
      · exact Or.inl (leafInfo_sameOK f hs.1 ρ o o' e he)
      · right
        have hr := (leafInfo_range ρ g _ e he).1
        have := leafInfo_sameOK g hs.2 ρ (o + leafCount f) (o' + leafCount f) e he
        rwa [show e.1 - (o + leafCount f) + (o' + leafCount f) = e.1 - o + o' by omega] at this
  | .tensor f g, hs, ρ, o, o', e, he => by
      have hog : outPC T X' ws' g = outPC T X ws g := by
        simp only [outPC, (sameOK_letters hlo g hs.2).2.1]
      simp only [leafInfo, List.mem_append] at he ⊢
      rw [hog]
      rcases he with he | he
      · exact Or.inl (leafInfo_sameOK f hs.1 _ o o' e he)
      · right
        have hr := (leafInfo_range ρ g _ e he).1
        have := leafInfo_sameOK g hs.2 ρ (o + leafCount f) (o' + leafCount f) e he
        rwa [show e.1 - (o + leafCount f) + (o' + leafCount f) = e.1 - o + o' by omega] at this
  | .occ _, _, ρ, o, o', e, he | .read _, _, ρ, o, o', e, he | .select _, _, ρ, o, o', e, he
  | .table _ _ _, _, ρ, o, o', e, he | .identity _, _, ρ, o, o', e, he | .cup _, _, ρ, o, o', e, he
  | .cap _, _, ρ, o, o', e, he => by
      simp only [leafInfo, List.mem_singleton] at he ⊢
      subst he
      simp

/-- **A leaf off the sites has the same right lift in both expressions.** -/
theorem leafInfo_leafIn {c c' : CExpr R₀.signature} {vb vb' tb tb' o o' p p' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (h : LeafIn T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' c c'
      vb vb' tb tb' ρ σ o o' p p') :
    ∀ (J : CExpr R₀.signature) (lf : H), (p, J, lf) ∈ leafInfo (outP := outPC T X ws) ρ c o →
      (p', J, lf) ∈ leafInfo (outP := outPC T X' ws') ρ c' o' := by
  induction h with
  | @same c vb vb' tb tb' ρ σ o o' i hs _ _ hi =>
      intro J lf he
      have := leafInfo_sameOK hlo c hs ρ o o' _ he
      simpa [Nat.add_comm] using this
  | @compL f g f' g' vb vb' tb tb' ρ σ o o' p p' _ hf _ ih =>
      intro J lf he
      have hr := LeafIn.range hf
      simp only [leafInfo, List.mem_append] at he ⊢
      rcases he with he | he
      · exact Or.inl (ih J lf he)
      · have := (leafInfo_range ρ g _ _ he).1; simp only at this; omega
  | @compR f g f' g' vb vb' tb tb' ρ σ o o' p p' _ _ hg ih =>
      intro J lf he
      have hr := LeafIn.range hg
      simp only [leafInfo, List.mem_append] at he ⊢
      rcases he with he | he
      · have := (leafInfo_range ρ f _ _ he).2.1; simp only at this; omega
      · exact Or.inr (ih J lf he)
  | @tensorL f g f' g' vb vb' tb tb' ρ σ o o' p p' hf hg ih =>
      intro J lf he
      have hr := LeafIn.range hf
      have lg := letters_flowMatch hlo hg
      have hog : outPC T X' ws' g' = outPC T X ws g := by simp only [outPC, lg.2]
      simp only [leafInfo, List.mem_append] at he ⊢
      rw [hog]
      rcases he with he | he
      · exact Or.inl (ih J lf he)
      · have := (leafInfo_range ρ g _ _ he).1; simp only at this; omega
  | @tensorR f g f' g' vb vb' tb tb' ρ σ o o' p p' hf hg ih =>
      intro J lf he
      have hr := LeafIn.range hg
      simp only [leafInfo, List.mem_append] at he ⊢
      rcases he with he | he
      · have := (leafInfo_range _ f _ _ he).2.1; simp only at this; omega
      · exact Or.inr (ih J lf he)

/-- **The input of a word node off the sites is read from the same lift in both expressions**: at word nodes `u` of
the first and `u'` of the second over corresponding leaves off the sites, with the same source letters. -/
theorem wordInOffsets_leafIn {c c' : CExpr R₀.signature} {o o' : ℕ} {σ : TSel R₀.readerCount}
    (h : LeafIn T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' c c'
      0 0 0 0 1 σ 0 0 o o')
    {u u' : ℕ} {J : CExpr R₀.signature} (he : (u, o, J) ∈ wordNodesFrom c 0 0) (he' : (u', o', J) ∈ wordNodesFrom c' 0 0)
    (hJ : inLettersC X' ws' J = inLettersC X ws J) :
    (wordInOffsets T X' ws' c').getD u' 1 = (wordInOffsets T X ws c).getD u 1 := by
  have h1 := getD_wordInOffsets T X ws c 1 0 0 _ he
  have h1' := getD_wordInOffsets T X' ws' c' 1 0 0 _ he'
  simp only [Nat.sub_zero, mul_one] at h1 h1'
  have hm := mem_leafInfo_of_wordNodes (outP := outPC T X ws) 1 c 0 0 _ he
  have hm' := mem_leafInfo_of_wordNodes (outP := outPC T X' ws') 1 c' 0 0 _ he'
  simp only [Nat.sub_zero] at hm hm'
  have ht := leafInfo_leafIn hlo h _ _ hm
  have hu := leafInfo_unique 1 c' 0 _ _ hm' ht rfl
  simp only [Prod.mk.injEq] at hu
  rw [h1, h1', hu.2.2]
  simp only [inPC, hJ]

end Lifts

section Inputs

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ) {d : ℕ}
  {code : RT.Perms ↪ Fin d}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {y y' t t' : List (Fin d)}
  (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters) (st st' : ℕ × ℕ → H × Fin R₀.letters)
  (D₀ D₀' : DecoReading R₀) (un : Fin RT.letters → Fin R₀.letters)
  (hcount : ∀ a, R₀.readerCount (un a) = RT.readerCount a) (hun : ∀ x, RT.readerCount x = R₀.readerCount (un x))

/-- **The input of a transport of the second of two matched expressions carries the positions at its source letters**
(Lemma 14.46, Lemma 14.37): at a transport word node `u'` of the second over the leaf `o'`
corresponding off the sites to the leaf `o` of the transport word node `u` of the first (`LeafIn`), with the same
source letters, when the input reference `j'` of the second reads the same letters as the input reference `j` of the
first with the same starts and the same values, and the input of the first carries the positions of the first at its
source letters (`transportInputs_letterVals`): the input of the second has the source letters and carries at every
source letter `(o', k)` a position of the second there. -/
theorem transportInput_private (hlo : X'.letterOf = X.letterOf) (hpos : ∀ a, 0 < R₀.readerCount a)
    (hloT : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x))
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (P P' : DecoProgram) (pv pv' : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (κ κ' : ℕ → H)
    (hκ : ∀ i v, TypesNode T X.letterOf st (fun h => (pv h).right) P i v →
      TypesNode T X.letterOf st (fun h => (pv h).right) P i (κ i))
    (hκ' : ∀ i v, TypesNode T X.letterOf st' (fun h => (pv' h).right) P' i v →
      TypesNode T X.letterOf st' (fun h => (pv' h).right) P' i (κ' i))
    {c c' : CExpr R₀.signature} {u u' o o' l : ℕ} {s t₀ : ℕ × Bool}
    (he : (u, o, CExpr.table l s t₀) ∈ wordNodesFrom c 0 0) (he' : (u', o', CExpr.table l s t₀) ∈ wordNodesFrom c' 0 0)
    (hs : portWordAt ws' s = portWordAt ws s)
    (hLI : LeafIn T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' c c'
      0 0 0 0 1 [] 0 0 o o')
    (j j' m m' : ℕ)
    (hw : (P'.word j').map Prod.fst = (P.word j).map Prod.fst)
    (hlab : ∀ k (hk : k < (P.word j).length) (hk' : k < (P'.word j').length),
      st' (P'.word j')[k].2.1 = st (P.word j)[k].2.1 ∧
        ∀ a, (D₀'.start (P'.word j')[k].2.1 a).val = (D₀.start (P.word j)[k].2.1 a).val)
    (hv : ∀ k (hk : k < (P.word j).length) (hk' : k < (P'.word j').length),
      pv' m' * decoPairU hτ.act hτ.mul pv' (P'.word j')[k] = pv m * decoPairU hτ.act hτ.mul pv (P.word j)[k])
    (hty : TypesPort T X.letterOf st (fun h => (pv h).right) P (j, true) ((wordInOffsets T X ws c).getD u 1 * (pv m).right))
    (hpub : TSel.letters (untypeSel R₀.readerCount un hun (DecoSel.den (typedDecoProgram T X.letterOf tl P)
        (tdReading D₀ loT un hcount (fun h => (pv h).left) P act κ)
        (typedSelZ T X.letterOf hreaders P (.ref j (pv m).left true) ((wordInOffsets T X ws c).getD u 1)))) =
      (portWordAt ws s).map X.letterOf ∧
      ∀ k < (portWordAt ws s).length, ((o, k), (untypeSel R₀.readerCount un hun (DecoSel.den
        (typedDecoProgram T X.letterOf tl P) (tdReading D₀ loT un hcount (fun h => (pv h).left) P act κ)
        (typedSelZ T X.letterOf hreaders P (.ref j (pv m).left true) ((wordInOffsets T X ws c).getD u 1)))).pos k) ∈
        letterVals T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF 1 c 0 0 0 y t []) :
    TSel.letters (untypeSel R₀.readerCount un hun (DecoSel.den (typedDecoProgram T X.letterOf tl P')
        (tdReading D₀' loT un hcount (fun h => (pv' h).left) P' act κ')
        (typedSelZ T X.letterOf hreaders P' (.ref j' (pv' m').left true) ((wordInOffsets T X' ws' c').getD u' 1)))) =
      (portWordAt ws' s).map X'.letterOf ∧
      ∀ k < (portWordAt ws' s).length, ((o', k), (untypeSel R₀.readerCount un hun (DecoSel.den
        (typedDecoProgram T X.letterOf tl P') (tdReading D₀' loT un hcount (fun h => (pv' h).left) P' act κ')
        (typedSelZ T X.letterOf hreaders P' (.ref j' (pv' m').left true) ((wordInOffsets T X' ws' c').getD u' 1)))).pos k)
        ∈ letterVals T hreaders code act (inPC T X' ws') (outPC T X' ws') X' ws' letterCup' couponOutL tabF' 1 c' 0 0 0
          y' t' [] := by
  have hJ : inLettersC X' ws' (CExpr.table (S := R₀.signature) l s t₀) = inLettersC X ws (CExpr.table l s t₀) := by
    show (portWordAt ws' s).map X'.letterOf = (portWordAt ws s).map X.letterOf
    rw [hs, hlo]
  have hl := wordInOffsets_leafIn hlo hLI he he' hJ
  rw [hl]
  obtain ⟨-, hden⟩ := untypeSel_den_ref_eq hτ X.letterOf tl loT st D₀ un hcount hun hpos hloT hmate hdual hsd st' D₀'
    P P' pv pv' κ κ' hκ hκ' j j' m m' _ hw hlab hv hty
  rw [hden, hs, hlo]
  exact ⟨hpub.1, fun k hk => letterVals_leafIn hlo hLI k _ (hpub.2 k hk)⟩

end Inputs

end SymPlGH.Paper.Section14Record
