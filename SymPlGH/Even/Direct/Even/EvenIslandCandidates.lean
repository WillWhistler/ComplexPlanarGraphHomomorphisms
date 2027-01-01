module

public import SymPlGH.Even.Direct.IslandResponse
public import SymPlGH.Even.Direct.IslandNative
public import SymPlGH.Even.Direct.Even.EvenIslandBank
public import SymPlGH.Even.Direct.Table.TableDualChain

/-!
# The equality candidate of every island exists in the bank

Lemmas 14.13 and 14.20 (the reader channel of a filled state is native and its range lies in a saturated current of the
bank), Lemma 14.22 (such a current exists). On the replay
table of an even datum, the response of a nonzero placed island state to the passage of its strand is an actual placed
operator; read in `ℂ` through the orthonormal coordinates of its contour word it is the filled reader response of the
state, so the occupied projector of a current of the bank fixes its reader (`exists_label_of_state`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle
open scoped BigOperators Matrix Kronecker

/-- On a word of old letters the assignments of the alphabet are those of the old table. -/
theorem ReplayTable.sumOver_alphabet_old {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {M : Type}
    [AddCommMonoid M] :
    ∀ (Y : Word), (∀ a ∈ Y, a.1 ∈ T.oldLetters) → ∀ f : List ℕ → M,
      sumOver T.alphabet.dim Y f = sumOver T.old.dim Y f
  | [], _, _ => rfl
  | a :: Y, h, f => by
      simp only [sumOver]
      exact Fintype.sum_equiv (finCongr (T.dim_old (h a List.mem_cons_self))) _ _ fun i => by
        rw [T.sumOver_alphabet_old Y (fun b hb => h b (List.mem_cons_of_mem a hb))]
        rfl

section Zero

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- A chain ending at a vanishing decoder has the state zero. -/
theorem graftState_zero (s : Bool) (word : ℕ → Word) (dec input : ℕ)
    (hz : ∀ o, T.old.coupon dec [] (word input ++ [(T.L.strand s, false)]) o [] = 0) :
    ∀ (links : List StripLink) (u : List ℕ) (x : ℕ), graftState T s word dec input links u x = 0
  | [], u, x => hz _
  | (_, _, _, _) :: rest, u, x => by
      simp only [graftState]
      exact Finset.sum_eq_zero fun v _ => by rw [graftState_zero s word dec input hz rest, mul_zero]

/-- The island split has one part per given length. -/
theorem length_islandSplit : ∀ (ns u : List ℕ), (islandSplit ns u).length = ns.length
  | [], _ => rfl
  | _ :: ns, u => by simp [islandSplit, length_islandSplit ns]

/-- **A root tree with a vanishing decoder has the state zero** (Lemma 14.22). -/
theorem RootTree.state_zero {word : ℕ → Word} {t : RootTree} {g : GraftedDecoder} (hg : g ∈ t.grafts)
    (hz : ∀ o, T.old.coupon g.decoder [] (word g.input ++ [(T.L.strand t.shore, false)]) o [] = 0) (u : List ℕ) :
    t.state T word u = 0 := by
  unfold RootTree.state
  refine Finset.sum_eq_zero fun x _ => List.prod_eq_zero ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
  set parts := islandSplit (t.grafts.map fun g =>
    ((graftPorts g.links g.input).flatMap (SymPlGH.Record.Direct.portWord word)).length) u
  have hlen : parts.length = t.grafts.length := by simp [parts, length_islandSplit]
  have hz' : i < (t.grafts.zip parts).length := by simp [hlen, hi]
  refine List.mem_map.mpr ⟨(t.grafts.zip parts)[i], List.getElem_mem hz', ?_⟩
  simp only [List.getElem_zip]
  exact graftState_zero T t.shore word _ _ hz _ _ _

end Zero

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableInputs

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  (I : EvenTableInputs E St Cat)

/-- **A nonzero placed island state finds a current of the bank** (Lemmas 14.13, 14.20 and 14.22): the occupied
projector of some current of the native bank of its shore fixes its reader, read in `ℂ`. -/
theorem exists_label_of_state (FD : I.FieldDecoderSquares) (typing : RouteTyping)
    {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    {Cm : NativeUniformCodeModel (P := D.presentation) D.residuePalette side colour D.presentation.field.complexEmbedding}
    (Dn : NativeBankShoreData Cm) (s : Bool) (hside : side = s) (hcol : ∀ j, colour j = strandColour s j)
    {fine : ℕ → List Bool} {embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → E.K.K}
    {current : ℕ → List D.residuePalette.PortCurrent} {letters : List ℕ}
    (hc : RailCoords D.residuePalette E.ι (I.replayTable FD typing) fine embed current letters)
    (Y : Word) (hY : ∀ a ∈ Y, a.1 ∈ letters ∧ a.1 ∈ (I.replayTable FD typing).oldLetters) {ψ : List ℕ → E.K.K}
    (hψ : RangeMap D.residuePalette E.ι (tableRailFine (I.replayTable FD typing).L fine)
      (tableRailEmbed (I.replayTable FD typing).L embed) (tableRailCurrent D.residuePalette (I.replayTable FD typing).L
        current) (I.replayTable FD typing).alphabet.dim [] Y (fun o _ => ψ o))
    (live : ∃ u : WordAssign E.dim Y, ψ (WordAssign.toList Y u) ≠ 0) :
    ∃ b : Dn.Label, b.selected.occupiedProjector * I.readerC FD typing s Y ψ = I.readerC FD typing s Y ψ := by
  subst side
  set Tb := I.replayTable FD typing with hTb
  have hYold : ∀ a ∈ Y, a.1 ∈ Tb.oldLetters := fun a ha => (hY a ha).2
  have lY : ∀ a ∈ Y, a.1 ∈ letters := fun a ha => (hY a ha).1
  -- validity in the alphabet and in the old table agree on old words
  have validA : ∀ (u : WordAssign E.dim Y), Valid Tb.alphabet.dim Y (WordAssign.toList Y u) := by
    intro u
    have v := WordAssign.valid_toList (dim := E.dim) Y u
    clear hψ live
    induction Y with
    | nil => cases v; exact List.Forall₂.nil
    | cons a W ih =>
        rcases v with _ | ⟨h1, h2⟩
        refine List.Forall₂.cons ?_ (ih (fun b hb => hY b (List.mem_cons_of_mem a hb))
          (fun b hb => hYold b (List.mem_cons_of_mem a hb)) (fun b hb => lY b (List.mem_cons_of_mem a hb)) u.2 h2)
        rw [Tb.dim_old (hYold a List.mem_cons_self)]
        exact h1
  -- the orthonormal coordinates of the contour word, read in `ℂ`
  let J : Matrix (Fin (wordFine (tableRailFine Tb.L fine) Y).length → (Fin q ⊕ Fin q)) (WordAssign E.dim Y) ℂ :=
    Matrix.of fun yn u => E.K.complexEmbedding (wordEmbed (tableRailFine Tb.L fine) (tableRailEmbed Tb.L embed) Y (WordAssign.toList Y u)
      (List.ofFn yn))
  have iso : Jᴴ * J = 1 := by
    ext u u'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [J, Matrix.conjTranspose_apply, Matrix.of_apply, ← E.star_emb, ← map_mul, ← map_sum]
    rw [wordEmbed_isometry hc.iso Y lY _ _ (validA u) (validA u')]
    by_cases h : u = u'
    · subst h; simp
    · have h' : ¬ WordAssign.toList Y u = WordAssign.toList Y u' := fun e => h (WordAssign.toList_injective Y e)
      simp [h, h']
  obtain ⟨G, c, hc₀, hG⟩ := exists_responseOperator hc rfl s Y hY hψ
  let ψC : WordAssign E.dim Y → ℂ := fun u => E.K.complexEmbedding (ψ (WordAssign.toList Y u))
  let ψ' : WordAssign E.dim Y → ℂ := E.K.complexEmbedding c • ψC
  let pass : Matrix (WordAssign E.dim Y × Fin q) (Fin q × WordAssign E.dim Y) ℂ :=
    IslandGram.wordPassC Tb s E.K.complexEmbedding Y
  have blocks : CheckerboardBlockProjections pass := IslandGram.wordPassC_blocks (T := Tb) s E.star_emb Y hYold
  have cC : E.K.complexEmbedding c ≠ 0 := (map_ne_zero _).mpr hc₀
  have live' : ψ' ≠ 0 := by
    obtain ⟨u, hu⟩ := live
    intro h
    have := congrFun h u
    simp only [ψ', ψC, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero, map_eq_zero] at this
    rcases this with h1 | h1
    exacts [hc₀ h1, hu h1]
  have read : (G.table.submatrix (fun p : (Fin (wordFine (tableRailFine Tb.L fine) Y).length → (Fin q ⊕ Fin q)) × Fin q =>
      Fin.snoc ((Function.Embedding.refl _) p.1) (colour p.2)) (fun x : Fin q => (fun _ : Fin 1 => colour x))).map
        D.presentation.field.complexEmbedding =
      (J ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * filledReaderResponse pass ψ' := by
    ext ⟨yn, z⟩ x
    simp only [Matrix.map_apply, Matrix.submatrix_apply, Function.Embedding.refl_apply, hcol, ← E.ι_emb, hG,
      Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Tb.sumOver_alphabet_old Y hYold, sumOver_eq_sum_wordAssign, map_mul, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have lu : (WordAssign.toList Y u).length = Y.length := (WordAssign.valid_toList (dim := E.dim) Y u).length_eq.symm
    have hresp : responseMatrix Tb s Y ψ (WordAssign.toList Y u ++ [z.val]) [x.val] =
        sumOver Tb.old.dim Y (fun v => wordBlock Tb.q (Tb.pass s) Y z.val x.val (WordAssign.toList Y u) v * ψ v) := by
      unfold responseMatrix
      rw [Tb.sumOver_alphabet_old Y hYold]
      congr 1
      funext v
      rw [← lu]
      simp
    rw [hresp, sumOver_eq_sum_wordAssign, map_mul, map_sum, Finset.mul_sum, Finset.mul_sum]
    simp only [filledReaderResponse, filledReaderKraus, Matrix.mulVec, dotProduct, pass, IslandGram.wordPassC,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    erw [passageBlock_letterWordPassage]
    rw [IslandGram.wordBlock_natBlock Tb s E.K.complexEmbedding Y z.val x.val x.isLt _ _
      (WordAssign.valid_toList Y u) (WordAssign.valid_toList Y v)]
    simp only [J, ψ', ψC, map_mul]
    erw [Matrix.of_apply]
    erw [Pi.smul_apply, smul_eq_mul]
    ring_nf
    rw [mul_right_comm (E.K.complexEmbedding c)]
    rfl
  obtain ⟨b, hb⟩ := Dn.exists_label_of_response (Function.Embedding.refl _) (fun a _ => ⟨a, rfl⟩) G
    (by simp) blocks ψ' live' J iso read
  refine ⟨b, ?_⟩
  have hR : I.readerC FD typing s Y ψ = filledReaderMap pass ψC := by
    unfold readerC
    exact IslandGram.reader_map Tb s E.K.complexEmbedding Y ψ
  rw [hR]
  rw [show ψ' = E.K.complexEmbedding c • ψC from rfl, NativeBankShoreData.filledReaderMap_smul, Matrix.mul_smul,
    (smul_right_injective _ cC).eq_iff] at hb
  exact hb

/-- On either shore, a nonzero placed island state finds a current of the table bank whose occupied projector fixes
its reader. -/
theorem exists_bank_of_state (FD : I.FieldDecoderSquares) (typing : RouteTyping)
    {fine : ℕ → List Bool} {embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → E.K.K}
    {current : ℕ → List D.residuePalette.PortCurrent} {letters : List ℕ}
    (hc : RailCoords D.residuePalette E.ι (I.replayTable FD typing) fine embed current letters) (s : Bool)
    (Y : Word) (hY : ∀ a ∈ Y, a.1 ∈ letters ∧ a.1 ∈ (I.replayTable FD typing).oldLetters) {ψ : List ℕ → E.K.K}
    (hψ : RangeMap D.residuePalette E.ι (tableRailFine (I.replayTable FD typing).L fine)
      (tableRailEmbed (I.replayTable FD typing).L embed) (tableRailCurrent D.residuePalette (I.replayTable FD typing).L
        current) (I.replayTable FD typing).alphabet.dim [] Y (fun o _ => ψ o))
    (live : ∃ u : WordAssign E.dim Y, ψ (WordAssign.toList Y u) ≠ 0) :
    ∃ M : TableBank DL DR s,
      EvenTableLetters.bankProjector s M * I.readerC FD typing s Y ψ = I.readerC FD typing s Y ψ := by
  cases s
  · exact I.exists_label_of_state FD typing DL false rfl (fun _ => rfl) hc Y hY hψ live
  · exact I.exists_label_of_state FD typing DR true rfl (fun _ => rfl) hc Y hY hψ live

/-- **The equality candidate of every island exists in the bank** (Lemmas 14.13, 14.20 and 14.22): on the replay
table of an even datum, in coordinates of the table with the strands where COPY of the strands and every decoder at
the input word of a graft are placed (or the decoder vanishes there), for every well placed root tree of the shore
`s` the individual range of its island state lies in the current of a vacuum of the bank. -/
theorem replayTable_islandCandidates (FD : I.FieldDecoderSquares) (typing : RouteTyping)
    (Xf : (I.replayTable FD typing).FoldedExtraction)
    (letter : ∀ s (M : TableBank DL DR s),
      Xf.vacLetter (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)) = E.bankN s M)
    {fine : ℕ → List Bool} {embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → E.K.K}
    {current : ℕ → List D.residuePalette.PortCurrent} {letters : List ℕ}
    (hc : RailCoords D.residuePalette E.ι (I.replayTable FD typing) fine embed current letters)
    (hold : ∀ x ∈ (I.replayTable FD typing).oldLetters, x ∈ letters)
    (hcopy : ∀ s n, RangeMap D.residuePalette E.ι (tableRailFine (I.replayTable FD typing).L fine)
      (tableRailEmbed (I.replayTable FD typing).L embed) (tableRailCurrent D.residuePalette (I.replayTable FD typing).L
        current) (I.replayTable FD typing).alphabet.dim [] (List.replicate n ((I.replayTable FD typing).L.strand s, true))
      ((I.replayTable FD typing).alphabet.coupon (I.replayTable FD typing).L.copy []
        (List.replicate n ((I.replayTable FD typing).L.strand s, true))))
    (hdec : ∀ s, ∀ l ∈ (I.replayTable FD typing).decoders s, ∀ Z : Word,
      (∀ a ∈ Z, a.1 ∈ (I.replayTable FD typing).oldLetters) →
      RangeMap D.residuePalette E.ι (tableRailFine (I.replayTable FD typing).L fine)
        (tableRailEmbed (I.replayTable FD typing).L embed) (tableRailCurrent D.residuePalette (I.replayTable FD typing).L
          current) (I.replayTable FD typing).alphabet.dim [] (Z ++ [((I.replayTable FD typing).L.strand s, false)])
        ((I.replayTable FD typing).alphabet.coupon l [] (Z ++ [((I.replayTable FD typing).L.strand s, false)])) ∨
      ∀ o, (I.replayTable FD typing).old.coupon l [] (Z ++ [((I.replayTable FD typing).L.strand s, false)]) o [] = 0)
    (hbank : ∀ s, Nonempty (TableBank DL DR s)) (s : Bool) :
    (I.replayTable FD typing).IslandCandidates Xf s (I.replayTable_islandCompletion FD typing Xf letter s) := by
  intro word t hts good
  subst hts
  have vac : ∀ M : TableBank DL DR t.shore,
      labelNumber (.vacuum t.shore M : TableLabel (TableBank DL DR) St Cat) ∈ (I.replayTable FD typing).vacua t.shore := by
    intro M
    rw [(I.replayTable_fit FD typing).vacua]
    exact (TableLabel.mem_numbersWhere _ _).mpr ⟨.vacuum t.shore M, by simp [TableLabel.isVacuum], rfl⟩
  obtain ⟨M₀⟩ := hbank t.shore
  have hY : ∀ a ∈ t.portWord word, a.1 ∈ letters ∧ a.1 ∈ (I.replayTable FD typing).oldLetters :=
    fun a ha => ⟨hold _ (good.portWord_old (I.replayTable FD typing) a ha), good.portWord_old (I.replayTable FD typing) a ha⟩
  by_cases hd : ∀ g ∈ t.grafts, RangeMap D.residuePalette E.ι (tableRailFine (I.replayTable FD typing).L fine) (tableRailEmbed (I.replayTable FD typing).L embed)
      (tableRailCurrent D.residuePalette (I.replayTable FD typing).L current) (I.replayTable FD typing).alphabet.dim [] (word g.input ++ [((I.replayTable FD typing).L.strand t.shore, false)])
      ((I.replayTable FD typing).alphabet.coupon g.decoder [] (word g.input ++ [((I.replayTable FD typing).L.strand t.shore, false)]))
  · have hψ := RootTree.stateRange hc hold good (hcopy t.shore) hd
    by_cases hl : ∃ u : WordAssign E.dim (t.portWord word), t.state (I.replayTable FD typing) word (WordAssign.toList (t.portWord word) u) ≠ 0
    · obtain ⟨M, hM⟩ := I.exists_bank_of_state FD typing hc t.shore (t.portWord word) hY hψ hl
      exact ⟨_, vac M, I.rangeConj_of_occupied FD typing Xf letter E.star_emb t.shore M _ _ hM⟩
    · refine ⟨_, vac M₀, IslandGram.rangeConj_of_zero (I.replayTable FD typing) Xf t.shore _ _ _ _ fun y hy => ?_⟩
      obtain ⟨u, rfl⟩ := exists_wordAssign_of_valid hy
      by_contra h
      exact hl ⟨u, h⟩
  · push Not at hd
    obtain ⟨g, hg, hng⟩ := hd
    rcases hdec t.shore g.decoder (good.decoders g hg) (word g.input) (good.inputsOld g hg) with h | h
    · exact absurd h hng
    · exact ⟨_, vac M₀, IslandGram.rangeConj_of_zero (I.replayTable FD typing) Xf t.shore _ _ _ _ fun y _ => RootTree.state_zero (I.replayTable FD typing) hg h y⟩

end EvenTableInputs

end SymPlGH.Record.Direct
