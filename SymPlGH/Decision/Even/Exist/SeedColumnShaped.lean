module

public import SymPlGH.Decision.Even.Exist.SeedTypedAt

/-!
# The column decoders of the seed in their explicit form

The entrance input of the seed at the period (`exists_entranceInput_typed_at_period`) can be chosen with every field
decoder of the shore `R` the explicit decoder of a column vertex (`EvenTableLetters.columnDatum`, the readout of a weight
of Step 5 of the proof of Lemma 14.13): the carry of the opposite power of the string of its grade on `1 → u`, followed
by a current of `Bank_L` whose carried atom chart contains the class range of the requested rows of the field at the
exponents `u`, `1`, the mass being the number of colours at which the field does not vanish (`ColumnShaped`).

* `EvenTableLetters.ColumnShaped`: a decoder datum in the explicit column form.
* `exists_columnVertexData_shaped`, `exists_entranceSeedData_shaped`: the column vertex data and the data of the
  entrance at the period, with the explicit column decoders.
* `exists_entranceInput_typed_at_period_shaped`: the entrance input of the seed at the period, with the explicit column
  decoders.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.Envelope
  SymPlGH.TwoSorted.FieldReaderCycle MarkedRectangularOperator
open scoped BigOperators Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable (E : EvenTableLetters D DL DR C) (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

open scoped Classical in
/-- **A decoder datum in the explicit form of a column vertex** (Step 5 of the proof of Lemma 14.13) for the
normalized state `m` of the shore `R`: the column decoder `columnDatum` at the carry of the opposite power of the string
of the grade of `m`, from the source one to the start `u` of that string, with the field current of a label `x` of
`Bank_L`, the rows the requested rows of the field of `m` at the exponents `u` and `1`, and the mass the number of
colours at which the field does not vanish. -/
def _root_.SymPlGH.Record.Direct.EvenTableLetters.ColumnShaped (dd : E.FieldDecoderDatum) (m : NormalState D period true) : Prop :=
  ∃ (x : DL.Label) (rows : Fin q → Fin q × Fin q → D.presentation.field.K) (mass : ℕ)
    (inst : Fintype (FieldReaderClass rows)) (chart : FieldReaderClassChart DR.control.conjugate rows mass)
    (positive : 0 < mass)
    (contained : L.carriedAtomProbeChart x.selected.representative DL.root *
        (L.carriedAtomProbeChart x.selected.representative DL.root)ᴴ *
          fieldRangeInclusion D.presentation.field.complexEmbedding rows mass =
        fieldRangeInclusion D.presentation.field.complexEmbedding rows mass),
    rows = rightRequestedRows DR.control.conjugate
        (D.presentation.rightFields.get ⟨m.1.1.val, lt_of_lt_of_eq m.1.1.isLt (colourFields_length _)⟩)
        (stringLabel C divides twoPower (m.1.2.val + 1)).start.val
        (nativeSourceOne (phasePeriod := phasePeriod) C.large).val ∧
      mass = Finset.card (Finset.filter (fun k : Fin q => D.presentation.rightFields.get
        ⟨m.1.1.val, lt_of_lt_of_eq m.1.1.isLt (colourFields_length _)⟩ k ≠ 0) Finset.univ) ∧
      (letI := inst
       dd = E.columnDatum (stringLabel C divides twoPower (m.1.2.val + 1)).mate.power
        (stringLabel C divides twoPower (m.1.2.val + 1)).start
        (stringLabel C divides twoPower (m.1.2.val + 1)).mate.property
        (E.columnFieldLetter x _) chart positive contained)

/-- **The column vertex of a normalized state, in its explicit form**: the data of `exists_columnVertexData`, with the
decoder the explicit column decoder (`ColumnShaped`). -/
theorem exists_columnVertexData_shaped (m : NormalState D period true) :
    ∃ (dd : E.FieldDecoderDatum)
      (pk : E.WordPacket (paddedWord D DL DR C (stringLabel C divides twoPower (m.1.2.val + 1)) ++ dd.word))
      (v : pk.Index → ℂ) (st : (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).PaidMap
        pk.packet.cut (Matrix.of fun x (_ : Unit) => v x)),
      E.ColumnShaped divides twoPower dd m ∧
      dd.word.length = 2 ∧ PathChain E.letterPath 1 (WordNode.dualWord dd.word) ∧
      (∀ j i : Fin q, dd.decoder j ᵥ* passageBlock (packetPassage dd.packet.packet true).operator j i =
        if i = j then dd.decoder i else 0) ∧
      (∀ x f c : Fin q, ∑ y : Fin q, E.K.complexEmbedding (star (crossingEntry E.H x.val y.val c.val f.val)) •
        dd.decoder y = dd.decoder c ᵥ* passageBlock (packetPassage dd.packet.packet false).operator f x) ∧
      (∀ {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat] (I : EvenTableInputs E St Cat)
        (FD : I.FieldDecoderSquares) (typing : RouteTyping),
        RangeMap D.residuePalette E.ι (tableRailFine (I.replayTable FD typing).L E.fine)
          (tableRailEmbed (I.replayTable FD typing).L E.embed)
          (tableRailCurrent D.residuePalette (I.replayTable FD typing).L E.current)
              (I.replayTable FD typing).alphabet.dim
          dd.word [((I.replayTable FD typing).L.strand true, false)] (fun o i => dd.entry (i.reverse ++ o))) ∧
      ∃ κ : E.K.K, κ ≠ 0 ∧ ∀ a, a < q → ∀ t,
        Valid E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower (m.1.2.val + 1)))) t →
        sumOver E.dim (WordNode.dualWord dd.word) (fun z => pk.stateEntry st (t.reverse ++ z.reverse) *
          dd.entry (z ++ [a])) =
          κ * (E.ι (((framedFieldsOf D true).getD m.1.1.val fun _ => 0) a) * columnGauge E a ^ (m.1.2.val + 1) *
            E.columnVec divides twoPower (m.1.2.val + 1) a t) := by
  classical
  set g := m.1.2.val + 1 with hg_def
  have hk : m.1.1.val < D.presentation.rightFields.length :=
    lt_of_lt_of_eq m.1.1.isLt (colourFields_length _)
  set mark : Fin D.presentation.rightFields.length := ⟨m.1.1.val, hk⟩ with hmark
  have hgrade : D.residuePalette.right_grade mark ≡ 2 * g [MOD D.residuePalette.rightOrder] := by
    have h := m.2.1
    change (if h : m.1.1.val < D.presentation.rightFields.length then D.residuePalette.right_grade ⟨m.1.1.val, h⟩
      else 0) ≡ 2 * (m.1.2.val + 1) [MOD D.residuePalette.rightOrder] at h
    rwa [dite_eq_left hk] at h
  have hF : ∀ a (ha : a < q), ((framedFieldsOf D true).getD m.1.1.val fun _ => 0) a =
      D.presentation.rightFields.get mark ⟨a, ha⟩ := fun a ha => colourFields_getD _ mark a ha
  have live : ∃ a, D.presentation.rightFields.get mark a ≠ 0 := by
    obtain ⟨a, ha, h⟩ := m.2.2
    exact ⟨⟨a, ha⟩, by rw [← hF a ha]; exact h⟩
  have markCharge := column_markCharge (C := C) divides twoPower C.rightDivides g mark hgrade
  have grade : fieldDegree (stringLabel C divides twoPower g).start.val
      (nativeSourceOne (phasePeriod := phasePeriod) C.large).val % period ≡
        D.residuePalette.right_grade mark [MOD D.residuePalette.rightOrder] :=
    fieldDegree_grade_of_charge C.rightDivides _ _ _ _ (column_path divides twoPower g) markCharge
  obtain ⟨x, chart, positive, contained, own, oppR⟩ := E.exists_columnDatum divides
    (stringLabel C divides twoPower g).mate.power (stringLabel C divides twoPower g).start
    (stringLabel C divides twoPower g).mate.property mark markCharge live
  obtain ⟨κ, hκ, law⟩ := columnVertex_fieldLaw E divides twoPower g (E.columnFieldLetter x _) mark grade chart
    positive contained _ hF
  refine ⟨E.columnDatum (stringLabel C divides twoPower g).mate.power (stringLabel C divides twoPower g).start
      (stringLabel C divides twoPower g).mate.property (E.columnFieldLetter x _) chart positive contained,
    E.vertexPacket divides twoPower g (E.columnFieldLetter x _), _,
    E.vertexState divides twoPower g (E.columnFieldLetter x _)
      (E.columnFieldState _ (E.columnFieldLetter x _) mark grade chart positive contained),
    ⟨x, _, _, _, chart, positive, contained, rfl, rfl, rfl⟩, rfl, ?_, own, oppR, ?_,
    κ, hκ, law⟩
  · exact columnDatumWord_based E _ _ _ x
  · intro St Cat _ _ I FD typing
    exact EvenTableInputs.columnDatumRange I FD typing _ _ _ (E.columnFieldLetter x _) mark grade chart positive
      contained

section Assembly

variable (leftFine : FieldReaderClassChart DR.control.conjugate (leftPowerRows D.presentation 2) q)
  [Fintype (FieldReaderClass (leftPowerRows D.presentation 2))]
  (leftCoarse : (k : ℕ) → FieldReaderClassChart DR.control.conjugate (leftPowerRows D.presentation (2 * k)) q)
  [∀ k : ℕ, Fintype (FieldReaderClass (leftPowerRows D.presentation (2 * k)))]

include leftFine leftCoarse divides twoPower in
/-- **The data of the entrance at the period, with the explicit column decoders**: the data of
`exists_entranceSeedData`, every decoder of the shore `R` in the explicit column form. -/
theorem exists_entranceSeedData_shaped : ∃ data : EntranceSeedData E period,
    (∀ s j, 1 ≤ j → j ≤ period → (data.str s j).length ≤ 2 * period + 1) ∧
      (∀ s m, (data.dd s m).word.length ≤ period + 1) ∧
      (∀ j, data.str false j = rowStringWord D DL DR C divides twoPower j) ∧
      (∀ m, E.ColumnShaped divides twoPower (data.dd true m) m) ∧ ∀ s j, data.str s j ≠ [] := by
  classical
  choose cdd cpk cv cst cShape cLen cBased cOwn cOpp cPlaced cLaw using exists_columnVertexData_shaped E divides twoPower
  choose rdd rpk rv rst rLen rBased rOwn rOpp rPlaced rLaw using exists_rowVertexData E divides twoPower
  choose rjW rjPk rjV rjSt rjOld rjEq rjLaw using rowJunctionData E divides twoPower leftFine leftCoarse
  choose cjW cjPk cjV cjSt cjOld cjEq cjLaw using columnJunctionData E divides twoPower
  obtain ⟨eκ, heκ, eLaw⟩ := edge_fieldLaw E divides twoPower
  refine ⟨{
    N_pos := Nat.zero_lt_of_lt C.large
    str := fun s j => match s with
      | true => WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower j))
      | false => rowStringWord D DL DR C divides twoPower j
    strOld := fun s j => match s with
      | true => dualWord_old E (E.paddedWord_old _)
      | false => E.rowStringWord_old divides twoPower j
    strBased := fun s j _ _ => match s with
      | true => columnStringWord_based E divides twoPower j
      | false => rowStringWord_based E divides twoPower j
    vec := fun s => match s with
      | true => E.columnVec divides twoPower
      | false => E.rowStringVec divides twoPower
    matched := fun s j _ _ i k hi hk y' hy => match s with
      | true => by
          have h := E.columnVec_matched divides twoPower j ⟨i, hi⟩ ⟨k, hk⟩ y' hy
          by_cases e : k = i
          · subst e
            simpa using h
          · have e' : (⟨k, hk⟩ : Fin q) ≠ ⟨i, hi⟩ := fun h' => e (Fin.mk.inj h')
            rw [ite_eq_right e'] at h
            rw [ite_eq_right e]
            exact h
      | false => by
          have h := E.rowStringVec_matched divides twoPower j ⟨i, hi⟩ ⟨k, hk⟩ y' hy
          by_cases e : k = i
          · subst e
            simpa using h
          · have e' : (⟨k, hk⟩ : Fin q) ≠ ⟨i, hi⟩ := fun h' => e (Fin.mk.inj h')
            rw [ite_eq_right e'] at h
            rw [ite_eq_right e]
            exact h
    gauge := fun s => match s with
      | true => columnGauge E
      | false => fun _ => 1
    gauge_pow := fun s x _ => match s with
      | true => columnGauge_pow E x
      | false => one_pow _
    dd := fun s => match s with
      | true => cdd
      | false => rdd
    ddWord := fun s m => match s, m with
      | true, m => fun h => by
          have := cLen m
          rw [h] at this
          simp at this
      | false, m => fun h => by
          have := rLen m
          rw [h] at this
          simp at this
    zBased := fun s m => match s, m with
      | true, m => cBased m
      | false, m => rBased m
    own := fun s m => match s, m with
      | true, m => cOwn m
      | false, m => rOwn m
    oppR := cOpp
    oppL := rOpp
    placed := fun Cpl FD typing s m => match s, m with
      | true, m => cPlaced m _ FD typing
      | false, m => rPlaced m _ FD typing
    word := fun c => match c with
      | .inl (true, j) => cjW j
      | .inl (false, j) => rjW j
      | .inr (.inl ⟨true, m⟩) => paddedWord D DL DR C (stringLabel C divides twoPower (m.1.2.val + 1)) ++ (cdd m).word
      | .inr (.inl ⟨false, m⟩) =>
          WordNode.dualWord (rowStringWord D DL DR C divides twoPower (m.1.2.val + 1)) ++ (rdd m).word
      | .inr (.inr ()) => WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower 1)) ++
          paddedWordR D DL DR C (stringLabel C divides twoPower 1)
    old := fun c => match c with
      | .inl (true, j) => cjOld j
      | .inl (false, j) => rjOld j
      | .inr (.inl ⟨true, m⟩) => append_old E (E.paddedWord_old _) (cdd m).old
      | .inr (.inl ⟨false, m⟩) => append_old E (dualWord_old E (E.rowStringWord_old divides twoPower _)) (rdd m).old
      | .inr (.inr ()) => append_old E (dualWord_old E (E.paddedWord_old _)) (E.paddedWordR_old _)
    packet := fun c => match c with
      | .inl (true, j) => cjPk j
      | .inl (false, j) => rjPk j
      | .inr (.inl ⟨true, m⟩) => cpk m
      | .inr (.inl ⟨false, m⟩) => rpk m
      | .inr (.inr ()) => E.edgePacket divides twoPower
    vector := fun c => match c with
      | .inl (true, j) => cjV j
      | .inl (false, j) => rjV j
      | .inr (.inl ⟨true, m⟩) => cv m
      | .inr (.inl ⟨false, m⟩) => rv m
      | .inr (.inr ()) => E.edgeVector divides twoPower
    state := fun c => match c with
      | .inl (true, j) => cjSt j
      | .inl (false, j) => rjSt j
      | .inr (.inl ⟨true, m⟩) => cst m
      | .inr (.inl ⟨false, m⟩) => rst m
      | .inr (.inr ()) => E.edgeState divides twoPower
    jnWord := fun s j => match s with
      | true => cjEq j
      | false => rjEq j
    vxWord := fun s m => match s, m with
      | true, m => by
          change paddedWord D DL DR C (stringLabel C divides twoPower (m.1.2.val + 1)) ++ (cdd m).word =
            WordNode.dualWord (WordNode.dualWord
              (paddedWord D DL DR C (stringLabel C divides twoPower (m.1.2.val + 1)))) ++ (cdd m).word
          rw [dualWord_dualWord]
      | false, m => rfl
    edgeWord := rfl
    jnValue := fun s j => match s with
      | true => cjLaw j
      | false => rjLaw j
    vxValue := fun s m => match s, m with
      | true, m => cLaw m
      | false, m => by
          obtain ⟨κ, hκ, h⟩ := rLaw m
          refine ⟨κ, hκ, fun a ha t ht => ?_⟩
          rw [h a ha t ht]
          change κ * (E.ι (((framedFieldsOf D false).getD m.1.1.val fun _ => 0) a) *
            E.rowStringVec divides twoPower (m.1.2.val + 1) a t) =
            κ * (E.ι (((framedFieldsOf D false).getD m.1.1.val fun _ => 0) a) * 1 ^ (m.1.2.val + 1) *
              E.rowStringVec divides twoPower (m.1.2.val + 1) a t)
          rw [one_pow, mul_one]
    edgeValue := ⟨eκ, heκ, fun x y hx hy => by
      rw [← eLaw x y hx hy]
      change 1 * columnGauge E y * _ = columnGauge E y * _
      rw [one_mul]⟩ }, fun s j _ h2 => ?_, fun s m => ?_, fun j => rfl, cShape, fun s j => ?_⟩
  · have := C.large
    cases s
    · show (rowStringWord D DL DR C divides twoPower j).length ≤ 2 * period + 1
      rw [length_rowStringWord]
      omega
    · show (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower j))).length ≤ 2 * period + 1
      rw [length_dualWord, length_paddedWord]
      omega
  · cases s
    · show (rdd m).word.length ≤ period + 1
      rw [rLen m]
      have := m.1.2.isLt
      omega
    · show (cdd m).word.length ≤ period + 1
      rw [cLen m]
      have := C.large
      omega
  · cases s
    · show rowStringWord D DL DR C divides twoPower j ≠ []
      cases j <;> simp [rowStringWord]
    · show WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower j)) ≠ []
      simp [WordNode.dualWord, paddedWord]

end Assembly

include divides twoPower in
/-- **The entrance input at the period before the typing of the route, with the explicit column decoders**: the
statement of `exists_entranceInput_typed_at_period`, every field decoder of the shore `R` in the explicit column form
(`ColumnShaped`). -/
theorem exists_entranceInput_typed_at_period_shaped :
    ∃ (dd : ∀ s, NormalState D period s → E.FieldDecoderDatum) (Cpl : E.CompletedCoupons (SeedCat D period))
      (FD : (EvenTableInputs.ofData E Cpl dd E.tableTransport).FieldDecoderSquares), (∀ typing : RouteTyping,
      (EvenTableInputs.ofData E Cpl dd E.tableTransport).FieldDecodersActual FD typing ∧
      EntranceInputTyped (EvenTableInputs.ofData E Cpl dd E.tableTransport) FD typing (framedFieldsOf D)
        (framedLegal D) period) ∧ ∀ m, E.ColumnShaped divides twoPower (dd true m) m := by
  classical
  obtain ⟨leftFine⟩ := nonempty_leftCharts (C := C) 2
  have leftCoarse : (k : ℕ) → FieldReaderClassChart DR.control.conjugate (leftPowerRows D.presentation (2 * k)) q :=
    fun k => Classical.choice (nonempty_leftCharts (C := C) (2 * k))
  obtain ⟨data, hstr, hdd, -, shaped, hne⟩ := exists_entranceSeedData_shaped E divides twoPower leftFine leftCoarse
  have hdvd : ∀ s, framedOrder D s ∣ period := fun s => match s with
    | true => C.rightDivides
    | false => C.leftDivides
  obtain ⟨Cpl, FD, h⟩ := exists_entranceInput_typed E data hdvd hstr hdd hne
  exact ⟨data.dd, Cpl, FD, h, shaped⟩

end SymPlGH.Decision.Even.Exist
