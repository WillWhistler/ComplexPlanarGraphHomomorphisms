module

public import SymPlGH.Decision.Even.Exist.SeedColumnData
public import SymPlGH.Decision.Even.Exist.SeedRowVertex
public import SymPlGH.Even.Direct.RecipeRanges
public import SymPlGH.Problem.Native.NativeLeftPowerGram

/-!
# The states of the seed at the period

Section 14 and Lemma 14.20. At `N` the period of the entrance carriers, the strings of the seed are
the duals of the padded
carries (columns) and the stored row strings (rows), with the encoded class vectors and the vectors of the string reads;
the fixed states are the junctions of every grade of each shore, the vertex states of the normalized states and the edge
coupon, and each of them satisfies its identity up to a nonzero constant of the table field. The grade of a junction of
grade one is `N`: the column carry of degree `1 + N` is the carry of degree one (`endsAt_mod`), and the row junction of
grade one is the junction at grade zero of Section 14, with the left class charts of the finite type
(`nonempty_leftPowerClassChart_of_frt`).

The row decoder data are placed by the native left reader gadget (`EvenTableLetters.rowDatum_placed`), so the entrance
input at the period holds for every even datum.

* `dualWord_old`, `append_old`, `stringLabel_add_period`, `rowZeroJunction_fieldLaw_at`.
* `rowJunctionData`, `columnJunctionData`: the junction of every grade of each shore.
* `exists_entranceSeedData`: the data of the entrance at the period.
* `nonempty_leftCharts`, `exists_entranceInput_at_period`: the entrance input of the seed at the period.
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

/-- The letters of the dual of a word of old letters are old letters. -/
theorem dualWord_old {W : Word} (old : ∀ a ∈ W, a.1 ∈ E.oldLetters) :
    ∀ a ∈ WordNode.dualWord W, a.1 ∈ E.oldLetters := by
  intro a ha
  obtain ⟨b, hb, e⟩ := mem_dualWord_fst ha
  rw [← e]
  exact old b hb

/-- The letters of a concatenation of words of old letters are old letters. -/
theorem append_old {V W : Word} (hV : ∀ a ∈ V, a.1 ∈ E.oldLetters) (hW : ∀ a ∈ W, a.1 ∈ E.oldLetters) :
    ∀ a ∈ V ++ W, a.1 ∈ E.oldLetters := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact hV a h
  · exact hW a h

/-- The carry of a column string of degree `1 + N` at the period is the carry of degree one. -/
theorem stringLabel_add_period :
    stringLabel C divides twoPower (1 + period) = stringLabel C divides twoPower 1 := by
  unfold stringLabel
  rw [← RightCarryLabel.endsAt_mod divides twoPower _ (1 + period),
    ← RightCarryLabel.endsAt_mod divides twoPower _ 1, Nat.add_mod_right]

section Zero

variable (leftFine : FieldReaderClassChart DR.control.conjugate (leftPowerRows D.presentation 2) q)
  [Fintype (FieldReaderClass (leftPowerRows D.presentation 2))]
  (leftCoarse : (k : ℕ) → FieldReaderClassChart DR.control.conjugate (leftPowerRows D.presentation (2 * k)) q)
  [∀ k : ℕ, Fintype (FieldReaderClass (leftPowerRows D.presentation (2 * k)))]

/-- The junction identity of the row strings at grade zero, read at a degree `k = n + 1`. -/
theorem rowZeroJunction_fieldLaw_at (n k : ℕ) (hk : n + 1 = k) (hn : (leftPower n + 1) % period = 1 % period) :
    ∃ κ : E.K.K, κ ≠ 0 ∧ ∀ x, x < q → ∀ w y'', Valid E.dim (rowStringWord D DL DR C divides twoPower 1) w →
      Valid E.dim (rowStringWord D DL DR C divides twoPower k) y'' →
      sumOver E.dim (rowStringWord D DL DR C divides twoPower 1) (fun y =>
        (E.rowZeroJunctionPacket divides twoPower n).stateEntry
          (E.rowZeroJunctionState divides twoPower leftFine leftCoarse n hn)
          (y ++ (w.reverse ++ y''.reverse)) * E.rowStringVec divides twoPower 1 x y) =
        κ * (E.rowStringVec divides twoPower 1 x w * E.rowStringVec divides twoPower k x y'') := by
  subst hk
  exact rowZeroJunction_fieldLaw E divides twoPower leftFine leftCoarse n hn

include leftFine leftCoarse in
/-- **The junction of the row strings of every grade** (Section 14 and Lemma 14.20): at the grade `j + 1 ≥ 2` the
junction of the strings of degrees `j` and one; at the grade one the junction at grade zero with the string of degree
`N`. -/
theorem rowJunctionData (j : Fin period) :
    ∃ (W : Word) (pk : E.WordPacket W) (v : pk.Index → ℂ)
      (st : (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).PaidMap pk.packet.cut
        (Matrix.of fun x (_ : Unit) => v x)),
      (∀ a ∈ W, a.1 ∈ E.oldLetters) ∧
      W = rowStringWord D DL DR C divides twoPower (j.val + 1) ++
        (WordNode.dualWord (rowStringWord D DL DR C divides twoPower 1) ++
          WordNode.dualWord (rowStringWord D DL DR C divides twoPower (predGrade period (j.val + 1)))) ∧
      ∃ κ : E.K.K, κ ≠ 0 ∧ ∀ x, x < q → ∀ w y'', Valid E.dim (rowStringWord D DL DR C divides twoPower 1) w →
        Valid E.dim (rowStringWord D DL DR C divides twoPower (predGrade period (j.val + 1))) y'' →
        sumOver E.dim (rowStringWord D DL DR C divides twoPower (j.val + 1)) (fun y =>
          pk.stateEntry st (y ++ (w.reverse ++ y''.reverse)) * E.rowStringVec divides twoPower (j.val + 1) x y) =
          κ * (E.rowStringVec divides twoPower 1 x w *
            E.rowStringVec divides twoPower (predGrade period (j.val + 1)) x y'') := by
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero =>
      have hp : 1 ≤ period := Nat.le_of_lt C.large
      have hn : (leftPower (period - 1) + 1) % period = 1 % period := by
        rw [leftPower_eq, Nat.sub_add_cancel hp, Nat.add_mod_left]
      have hpred : predGrade period (0 + 1) = period := by simp [predGrade]
      obtain ⟨κ, hκ, law⟩ := rowZeroJunction_fieldLaw_at E divides twoPower leftFine leftCoarse (period - 1) period
        (Nat.sub_add_cancel hp) hn
      refine ⟨_, E.rowZeroJunctionPacket divides twoPower (period - 1), _,
        E.rowZeroJunctionState divides twoPower leftFine leftCoarse (period - 1) hn, ?_, ?_, κ, hκ, ?_⟩
      · exact append_old E (E.rowStringWord_old divides twoPower 1)
          (dualWord_old E (E.rowJoinWord_old divides twoPower (period - 1 + 1)))
      · rw [hpred, WordNode.dualWord_append, Nat.sub_add_cancel hp]
      · rw [hpred]
        exact law
  | succ j =>
      have hpred : predGrade period (j + 1 + 1) = j + 1 := by simp [predGrade]
      obtain ⟨κ, hκ, law⟩ := rowJunction_fieldLaw E divides twoPower (j + 1)
      refine ⟨_, E.rowJunctionPacket divides twoPower (j + 1), _, E.rowJunctionState divides twoPower (j + 1), ?_, ?_,
        κ, hκ, ?_⟩
      · exact append_old E (E.rowStringWord_old divides twoPower (j + 1 + 1))
          (dualWord_old E (E.rowJoinWord_old divides twoPower (j + 1)))
      · rw [hpred, WordNode.dualWord_append]
      · rw [hpred]
        exact law

end Zero

/-- **The junction of the column strings of every grade** (Section 14 and Lemma 14.20): the junction of the
degrees one and `pred (j + 1)`, whose sum has the carry of the degree `j + 1`. -/
theorem columnJunctionData (j : Fin period) :
    ∃ (W : Word) (pk : E.WordPacket W) (v : pk.Index → ℂ)
      (st : (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).PaidMap pk.packet.cut
        (Matrix.of fun x (_ : Unit) => v x)),
      (∀ a ∈ W, a.1 ∈ E.oldLetters) ∧
      W = WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower (j.val + 1))) ++
        (WordNode.dualWord (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower 1))) ++
          WordNode.dualWord (WordNode.dualWord
            (paddedWord D DL DR C (stringLabel C divides twoPower (predGrade period (j.val + 1)))))) ∧
      ∃ κ : E.K.K, κ ≠ 0 ∧ ∀ x, x < q → ∀ w y'',
        Valid E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower 1))) w →
        Valid E.dim (WordNode.dualWord
          (paddedWord D DL DR C (stringLabel C divides twoPower (predGrade period (j.val + 1))))) y'' →
        sumOver E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower (j.val + 1)))) (fun y =>
          pk.stateEntry st (y ++ (w.reverse ++ y''.reverse)) * E.columnVec divides twoPower (j.val + 1) x y) =
          κ * (E.columnVec divides twoPower 1 x w *
            E.columnVec divides twoPower (predGrade period (j.val + 1)) x y'') := by
  have hk : stringLabel C divides twoPower (1 + predGrade period (j.val + 1)) =
      stringLabel C divides twoPower (j.val + 1) := by
    by_cases h : j.val = 0
    · have hpred : predGrade period (j.val + 1) = period := by simp [predGrade, h]
      rw [hpred, h, stringLabel_add_period]
    · have hpred : predGrade period (j.val + 1) = j.val := by simp [predGrade, h]
      rw [hpred, Nat.add_comm]
  obtain ⟨κ, hκ, law⟩ := columnJunction_fieldLaw E divides twoPower 1 (predGrade period (j.val + 1)) (j.val + 1) hk
  refine ⟨_, E.junctionPacket divides twoPower 1 (predGrade period (j.val + 1)), _,
    E.junctionState divides twoPower 1 (predGrade period (j.val + 1)), ?_, ?_, κ, hκ, law⟩
  · exact append_old E (dualWord_old E (E.paddedWord_old _))
      (append_old E (E.paddedWord_old _) (E.paddedWord_old _))
  · rw [dualWord_dualWord, dualWord_dualWord, hk]

section Assembly

variable (leftFine : FieldReaderClassChart DR.control.conjugate (leftPowerRows D.presentation 2) q)
  [Fintype (FieldReaderClass (leftPowerRows D.presentation 2))]
  (leftCoarse : (k : ℕ) → FieldReaderClassChart DR.control.conjugate (leftPowerRows D.presentation (2 * k)) q)
  [∀ k : ℕ, Fintype (FieldReaderClass (leftPowerRows D.presentation (2 * k)))]

include leftFine leftCoarse divides twoPower in
/-- **The data of the entrance at the period** (Section 14 and Lemma 14.20): the column strings (duals of the padded
carries, encoded class vectors, the right gauge), the row strings (stored row strings, vectors of the string reads, the
gauge one), the decoder data of the normalized states, and the junctions, vertex states and edge coupon with their
identities. The strings of the shore L are the stored row strings. -/
theorem exists_entranceSeedData : ∃ data : EntranceSeedData E period,
    (∀ s j, 1 ≤ j → j ≤ period → (data.str s j).length ≤ 2 * period + 1) ∧
      (∀ s m, (data.dd s m).word.length ≤ period + 1) ∧
      (∀ j, data.str false j = rowStringWord D DL DR C divides twoPower j) ∧ ∀ s j, data.str s j ≠ [] := by
  classical
  choose cdd cpk cv cst cLen cBased cOwn cOpp cPlaced cLaw using exists_columnVertexData E divides twoPower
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
      rw [one_mul]⟩ }, fun s j _ h2 => ?_, fun s m => ?_, fun j => rfl, fun s j => ?_⟩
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

include C in
/-- The left class charts of the finite type (Section 14): the class charts of the left power rows of every even
power, from the left channel of the entrance carriers. -/
theorem nonempty_leftCharts (copies : ℕ) :
    Nonempty (FieldReaderClassChart DR.control.conjugate (leftPowerRows D.presentation copies) q) := by
  have edge (x y : Fin q) : D.presentation.block x y ^ (DR.control.mirror.period - 1) =
      DR.control.conjugate (D.presentation.block x y) :=
    (D.presentation.field.complexEmbedding).injective ((DR.control.edge x y).trans (DR.control.compatible _).symm)
  have left (m : Fin D.presentation.leftFields.length) (x : Fin q) :
      D.presentation.leftFields.get (DR.control.mirror.leftLabel m) x =
        DR.control.conjugate (D.presentation.leftFields.get m x) :=
    (D.presentation.field.complexEmbedding).injective ((DR.control.left m x).trans (DR.control.compatible _).symm)
  have right (m : Fin D.presentation.rightFields.length) (y : Fin q) :
      D.presentation.rightFields.get (DR.control.mirror.rightLabel m) y =
        DR.control.conjugate (D.presentation.rightFields.get m y) :=
    (D.presentation.field.complexEmbedding).injective ((DR.control.right m y).trans (DR.control.compatible _).symm)
  have unit (x y : Fin q) : ‖D.presentation.field.complexEmbedding (D.presentation.block x y)‖ = 1 :=
    CStarRing.norm_of_mem_unitary (C.hadamard.apply_mem x y)
  have contour : operatorContour (fun _ : Fin 1 => false) (fun _ : Fin 1 => false) = (fun _ : Fin 2 => false) := by
    funext i
    fin_cases i <;> rfl
  have finite : (ResidueBoundaryGadget.rays D.residuePalette
      (operatorContour (fun _ : Fin 1 => false) (fun _ : Fin 1 => false))).Finite := by
    rw [contour]
    exact C.finiteL
  exact nonempty_leftPowerClassChart_of_frt D.presentation.field.complexEmbedding DR.control.conjugate
    DR.control.compatible DR.control.mirror edge left right copies C.positive C.positive unit finite

include divides twoPower in
/-- **The entrance input at the period** (Lemmas 14.20 and 14.13): the completed coupons and field
decoder squares of the
seed, with actual field decoders, whose replay table carries entrance coupons with the period as their number of grades,
whose vertex states are the normalized states of the framed datum. -/
theorem exists_entranceInput_at_period (typing : RouteTyping) :
    ∃ (dd : ∀ s, NormalState D period s → E.FieldDecoderDatum) (Cpl : E.CompletedCoupons (SeedCat D period))
      (FD : (EvenTableInputs.ofData E Cpl dd E.tableTransport).FieldDecoderSquares),
      (EvenTableInputs.ofData E Cpl dd E.tableTransport).FieldDecodersActual FD typing ∧
      EntranceInput (EvenTableInputs.ofData E Cpl dd E.tableTransport) FD typing (framedFieldsOf D)
        (framedLegal D) period := by
  classical
  obtain ⟨leftFine⟩ := nonempty_leftCharts (C := C) 2
  have leftCoarse : (k : ℕ) → FieldReaderClassChart DR.control.conjugate (leftPowerRows D.presentation (2 * k)) q :=
    fun k => Classical.choice (nonempty_leftCharts (C := C) (2 * k))
  obtain ⟨data, hstr, hdd, -⟩ := exists_entranceSeedData E divides twoPower leftFine leftCoarse
  have hdvd : ∀ s, framedOrder D s ∣ period := fun s => match s with
    | true => C.rightDivides
    | false => C.leftDivides
  obtain ⟨Cpl, FD, actual, input⟩ := exists_entranceInput E data typing hdvd hstr hdd
  exact ⟨data.dd, Cpl, FD, actual, input⟩

end SymPlGH.Decision.Even.Exist
