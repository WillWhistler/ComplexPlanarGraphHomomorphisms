module

public import SymPlGH.Paper.SharpCertificate.GradeOne
public import SymPlGH.Paper.SharpCertificate.Gauges

/-!
# The states of the seed at `h` grades

At `h` grades, with the phase period `2h`, the data of the entrance are those of the period restricted to the grades
`1, …, h`: a normalized state at `h` grades is one at the period (the same mark and grade), with its decoder datum and
its vertex state; the junctions of the grades `2, …, h` are those of the period, the edge coupon is the same, and the
gauge of the right shore is an `h`-th root of unity (`columnGauge_pow_half`). Only the junctions of grade one change:
they take the string of degree one to the strings of degrees one and `h` (`RowGradeOneJunction`,
`ColumnGradeOneJunction`).

* `NormalState.toPeriod`: a normalized state at `h` grades read at the period.
* `row_junction_data_half`, `column_junction_data_half`: the junctions of every grade at `h` grades.
* `exists_entranceSeedData_half`: the data of the entrance at `h` grades, with the strings and vectors of the period.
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

/-- **A normalized state at `h` grades read at `N ≥ h` grades**: the same mark at the same grade. -/
def _root_.SymPlGH.Record.Direct.NormalState.toPeriod {h N : ℕ} (hle : h ≤ N) {s : Bool} (m : NormalState D h s) :
    NormalState D N s :=
  ⟨(m.1.1, Fin.castLE hle m.1.2), m.2⟩

variable (E : EvenTableLetters D DL DR C) (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

section Junctions

variable (leftFine : FieldReaderClassChart DR.control.conjugate (leftPowerRows D.presentation 2) q)
  [Fintype (FieldReaderClass (leftPowerRows D.presentation 2))]
  (leftCoarse : (k : ℕ) → FieldReaderClassChart DR.control.conjugate (leftPowerRows D.presentation (2 * k)) q)
  [∀ k : ℕ, Fintype (FieldReaderClass (leftPowerRows D.presentation (2 * k)))]

include leftFine leftCoarse in
/-- **The junction of the row strings of every grade at `h` grades**: at the grade one the junction of
`RowGradeOneJunction`, at the grades `2, …, h` that of the period. -/
theorem row_junction_data_half {h : ℕ} (hle : h ≤ period) (one : RowGradeOneJunction E divides twoPower h)
    (j : Fin h) :
    ∃ (W : Word) (pk : E.WordPacket W) (v : pk.Index → ℂ)
      (st : (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).PaidMap pk.packet.cut
        (Matrix.of fun x (_ : Unit) => v x)),
      (∀ a ∈ W, a.1 ∈ E.oldLetters) ∧
      W = rowStringWord D DL DR C divides twoPower (j.val + 1) ++
        (WordNode.dualWord (rowStringWord D DL DR C divides twoPower 1) ++
          WordNode.dualWord (rowStringWord D DL DR C divides twoPower (predGrade h (j.val + 1)))) ∧
      ∃ κ : E.K.K, κ ≠ 0 ∧ ∀ x, x < q → ∀ w y'', Valid E.dim (rowStringWord D DL DR C divides twoPower 1) w →
        Valid E.dim (rowStringWord D DL DR C divides twoPower (predGrade h (j.val + 1))) y'' →
        sumOver E.dim (rowStringWord D DL DR C divides twoPower (j.val + 1)) (fun y =>
          pk.stateEntry st (y ++ (w.reverse ++ y''.reverse)) * E.rowStringVec divides twoPower (j.val + 1) x y) =
          κ * (E.rowStringVec divides twoPower 1 x w *
            E.rowStringVec divides twoPower (predGrade h (j.val + 1)) x y'') := by
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero =>
      have hpred : predGrade h (0 + 1) = h := by simp [predGrade]
      rw [hpred]
      exact one
  | succ j =>
      have hpred : predGrade h (j + 1 + 1) = predGrade period (j + 1 + 1) := by simp [predGrade]
      rw [hpred]
      exact rowJunctionData E divides twoPower leftFine leftCoarse ⟨j + 1, by omega⟩

end Junctions

/-- **The junction of the column strings of every grade at `h` grades**: at the grade one the junction of
`ColumnGradeOneJunction`, at the grades `2, …, h` that of the period. -/
theorem column_junction_data_half {h : ℕ} (hle : h ≤ period) (one : ColumnGradeOneJunction E divides twoPower h)
    (j : Fin h) :
    ∃ (W : Word) (pk : E.WordPacket W) (v : pk.Index → ℂ)
      (st : (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).PaidMap pk.packet.cut
        (Matrix.of fun x (_ : Unit) => v x)),
      (∀ a ∈ W, a.1 ∈ E.oldLetters) ∧
      W = WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower (j.val + 1))) ++
        (WordNode.dualWord (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower 1))) ++
          WordNode.dualWord (WordNode.dualWord
            (paddedWord D DL DR C (stringLabel C divides twoPower (predGrade h (j.val + 1)))))) ∧
      ∃ κ : E.K.K, κ ≠ 0 ∧ ∀ x, x < q → ∀ w y'',
        Valid E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower 1))) w →
        Valid E.dim (WordNode.dualWord
          (paddedWord D DL DR C (stringLabel C divides twoPower (predGrade h (j.val + 1))))) y'' →
        sumOver E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower (j.val + 1)))) (fun y =>
          pk.stateEntry st (y ++ (w.reverse ++ y''.reverse)) * E.columnVec divides twoPower (j.val + 1) x y) =
          κ * (E.columnVec divides twoPower 1 x w *
            E.columnVec divides twoPower (predGrade h (j.val + 1)) x y'') := by
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero =>
      have hpred : predGrade h (0 + 1) = h := by simp [predGrade]
      rw [hpred]
      exact one
  | succ j =>
      have hpred : predGrade h (j + 1 + 1) = predGrade period (j + 1 + 1) := by simp [predGrade]
      rw [hpred]
      exact columnJunctionData E divides twoPower ⟨j + 1, by omega⟩

include divides twoPower in
/-- **The data of the entrance at `h` grades** (with the phase period `2h`): the strings, vectors, decoder data, vertex
states and edge coupon of the period restricted to the grades `1, …, h`, the gauge of the right shore, and the
junctions of every grade with those of grade one given. The strings of the shore L are the stored row strings and those
of the shore R the duals of the padded carries, with their vectors, and every decoder word has at most `h + 1`
letters. -/
theorem exists_entranceSeedData_half {h : ℕ} (hpos : 0 < h) (hle : h ≤ period) (hph : phasePeriod = 2 * h)
    (rowOne : RowGradeOneJunction E divides twoPower h) (colOne : ColumnGradeOneJunction E divides twoPower h) :
    ∃ data : EntranceSeedData E h,
      (∀ j, data.str false j = rowStringWord D DL DR C divides twoPower j) ∧
      (∀ j, data.str true j = WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower j))) ∧
      data.vec false = E.rowStringVec divides twoPower ∧ data.vec true = E.columnVec divides twoPower ∧
      ∀ s m, (data.dd s m).word.length ≤ h + 1 := by
  classical
  obtain ⟨leftFine⟩ := nonempty_leftCharts (C := C) 2
  have leftCoarse : (k : ℕ) → FieldReaderClassChart DR.control.conjugate (leftPowerRows D.presentation (2 * k)) q :=
    fun k => Classical.choice (nonempty_leftCharts (C := C) (2 * k))
  choose cdd cpk cv cst cLen cBased cOwn cOpp cPlaced cLaw using exists_columnVertexData E divides twoPower
  choose rdd rpk rv rst rLen rBased rOwn rOpp rPlaced rLaw using exists_rowVertexData E divides twoPower
  choose rjW rjPk rjV rjSt rjOld rjEq rjLaw using
    row_junction_data_half E divides twoPower leftFine leftCoarse hle rowOne
  choose cjW cjPk cjV cjSt cjOld cjEq cjLaw using column_junction_data_half E divides twoPower hle colOne
  obtain ⟨eκ, heκ, eLaw⟩ := edge_fieldLaw E divides twoPower
  let up : ∀ {s : Bool}, NormalState D h s → NormalState D period s := fun m => m.toPeriod hle
  refine ⟨{
    N_pos := hpos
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
      | true => columnGauge_pow_half E hph x
      | false => one_pow _
    dd := fun s m => match s with
      | true => cdd (up m)
      | false => rdd (up m)
    ddWord := fun s m => match s with
      | true => fun hw => by
          have := cLen (up m)
          rw [hw] at this
          simp at this
      | false => fun hw => by
          have := rLen (up m)
          rw [hw] at this
          simp at this
    zBased := fun s m => match s with
      | true => cBased (up m)
      | false => rBased (up m)
    own := fun s m => match s with
      | true => cOwn (up m)
      | false => rOwn (up m)
    oppR := fun m => cOpp (up m)
    oppL := fun m => rOpp (up m)
    placed := fun Cpl FD typing s m => match s with
      | true => cPlaced (up m) _ FD typing
      | false => rPlaced (up m) _ FD typing
    word := fun c => match c with
      | .inl (true, j) => cjW j
      | .inl (false, j) => rjW j
      | .inr (.inl ⟨true, m⟩) =>
          paddedWord D DL DR C (stringLabel C divides twoPower (m.1.2.val + 1)) ++ (cdd (up m)).word
      | .inr (.inl ⟨false, m⟩) =>
          WordNode.dualWord (rowStringWord D DL DR C divides twoPower (m.1.2.val + 1)) ++ (rdd (up m)).word
      | .inr (.inr ()) => WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower 1)) ++
          paddedWordR D DL DR C (stringLabel C divides twoPower 1)
    old := fun c => match c with
      | .inl (true, j) => cjOld j
      | .inl (false, j) => rjOld j
      | .inr (.inl ⟨true, m⟩) => append_old E (E.paddedWord_old _) (cdd (up m)).old
      | .inr (.inl ⟨false, m⟩) =>
          append_old E (dualWord_old E (E.rowStringWord_old divides twoPower _)) (rdd (up m)).old
      | .inr (.inr ()) => append_old E (dualWord_old E (E.paddedWord_old _)) (E.paddedWordR_old _)
    packet := fun c => match c with
      | .inl (true, j) => cjPk j
      | .inl (false, j) => rjPk j
      | .inr (.inl ⟨true, m⟩) => cpk (up m)
      | .inr (.inl ⟨false, m⟩) => rpk (up m)
      | .inr (.inr ()) => E.edgePacket divides twoPower
    vector := fun c => match c with
      | .inl (true, j) => cjV j
      | .inl (false, j) => rjV j
      | .inr (.inl ⟨true, m⟩) => cv (up m)
      | .inr (.inl ⟨false, m⟩) => rv (up m)
      | .inr (.inr ()) => E.edgeVector divides twoPower
    state := fun c => match c with
      | .inl (true, j) => cjSt j
      | .inl (false, j) => rjSt j
      | .inr (.inl ⟨true, m⟩) => cst (up m)
      | .inr (.inl ⟨false, m⟩) => rst (up m)
      | .inr (.inr ()) => E.edgeState divides twoPower
    jnWord := fun s j => match s with
      | true => cjEq j
      | false => rjEq j
    vxWord := fun s m => match s with
      | true => by
          change paddedWord D DL DR C (stringLabel C divides twoPower (m.1.2.val + 1)) ++ (cdd (up m)).word =
            WordNode.dualWord (WordNode.dualWord
              (paddedWord D DL DR C (stringLabel C divides twoPower (m.1.2.val + 1)))) ++ (cdd (up m)).word
          rw [dualWord_dualWord]
      | false => rfl
    edgeWord := rfl
    jnValue := fun s j => match s with
      | true => cjLaw j
      | false => rjLaw j
    vxValue := fun s m => match s with
      | true => cLaw (up m)
      | false => by
          obtain ⟨κ, hκ, hl⟩ := rLaw (up m)
          refine ⟨κ, hκ, fun a ha t ht => ?_⟩
          rw [hl a ha t ht]
          change κ * (E.ι (((framedFieldsOf D false).getD m.1.1.val fun _ => 0) a) *
            E.rowStringVec divides twoPower (m.1.2.val + 1) a t) =
            κ * (E.ι (((framedFieldsOf D false).getD m.1.1.val fun _ => 0) a) * 1 ^ (m.1.2.val + 1) *
              E.rowStringVec divides twoPower (m.1.2.val + 1) a t)
          rw [one_pow, mul_one]
    edgeValue := ⟨eκ, heκ, fun x y hx hy => by
      rw [← eLaw x y hx hy]
      change 1 * columnGauge E y * _ = columnGauge E y * _
      rw [one_mul]⟩ }, fun j => rfl, fun j => rfl, rfl, rfl, fun s m => ?_⟩
  cases s
  · show (rdd (up m)).word.length ≤ h + 1
    rw [rLen (up m)]
    have := m.1.2.isLt
    change m.1.2.val + 2 ≤ h + 1
    omega
  · show (cdd (up m)).word.length ≤ h + 1
    rw [cLen (up m)]
    omega

end SymPlGH.Decision.Even.Exist
