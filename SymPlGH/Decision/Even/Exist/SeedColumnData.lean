module

public import SymPlGH.Decision.Even.Exist.SeedRowData
public import SymPlGH.Even.Direct.ColumnStringVectors
public import SymPlGH.Even.Direct.VertexValue
public import SymPlGH.Even.Direct.EdgeState
public import SymPlGH.Even.Direct.ColumnDecoderRange
public import SymPlGH.Even.Direct.Seed.SeedNormalStates

/-!
# The column side and the edge of the seed in the table field

Section 14 (the junction `J_T(ω_B ⊗ ω_A)`, the vertex state
`β_v = (I ⊗ k_f)(coev ⊗ f)` and the edge coupon), Lemma 14.20 and Lemma 14.13. The column strings
are the duals of the padded carries ending at the source one,
their vectors in the table field are the encoded class vectors (`columnVec_read`), and the column junctions, column
vertex states and the edge coupon satisfy their identities up to nonzero constants of the table field: the junction
copies the class and the encoded class vectors are orthonormal (`classCoord_orthonormal`); the decoder carry of a column
vertex has the opposite power of the string, so its phases are the inverse powers of the fine phases, read by the gauge
of
the right shore (`columnGauge`); on the edge the reading of the letters at a fine class is the square of the block times
the fine phase (`rowReading_class`), which the gauge cancels.

* `columnJunction_fieldLaw`, `columnVertex_fieldLaw`, `edge_fieldLaw`: the identities of the column side and of the
  edge.
* `columnGauge`, `columnGauge_pow`, `block_sq_mul_phase`, `rowReading_class`, `pow_mate_power`: the gauge and the
  phases.
* `paddedWord_based`, `columnStringWord_based`, `columnDatumWord_based`: the words are based at the source one.
* `column_markCharge`, `column_path`, `exists_columnVertexData`: the column vertex of a normalized state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.Envelope
  SymPlGH.TwoSorted.FieldReaderCycle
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

local notation "fineRows" => rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2

set_option maxHeartbeats 300000 in
/-- **The junction identity of the column strings** (Section 14 and Lemma 14.20), in the table field: the
compressed junction of the degrees `a` and `b`, contracted with the vector of the column string of the degree `k` of the
same carry as `a + b`, is a nonzero constant times the vectors of the column strings of degrees `a` and `b`. -/
theorem columnJunction_fieldLaw (a b k : ℕ)
    (hk : stringLabel C divides twoPower (a + b) = stringLabel C divides twoPower k) :
    ∃ κ : E.K.K, κ ≠ 0 ∧ ∀ x, x < q → ∀ w y'',
      Valid E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower a))) w →
      Valid E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower b))) y'' →
      sumOver E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower k))) (fun y =>
        (E.junctionPacket divides twoPower a b).stateEntry (E.junctionState divides twoPower a b)
          (y ++ (w.reverse ++ y''.reverse)) * E.columnVec divides twoPower k x y) =
        κ * (E.columnVec divides twoPower a x w * E.columnVec divides twoPower b x y'') := by
  rw [← E.columnVec_congr divides twoPower hk, ← hk]
  set mult := (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).multiplier
    (E.junctionPacket divides twoPower a b).packet.cut (E.junctionState divides twoPower a b).scale with hmult_def
  have hmult : mult ≠ 0 := by
    rw [hmult_def]
    unfold NativePacketCut.multiplier
    exact mul_ne_zero ((map_ne_zero _).mpr (Units.ne_zero _)) (Units.ne_zero _)
  set lam := EvenTableLetters.columnVecScale (DL := DL) (C := C) with hlam_def
  have hlam : lam ≠ 0 := EvenTableLetters.columnVecScale_ne_zero
  let X := {p : ℕ × List ℕ × List ℕ // p.1 < q ∧
    Valid E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower a))) p.2.1 ∧
    Valid E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower b))) p.2.2}
  let f : X → E.K.K := fun p =>
    sumOver E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower (a + b)))) (fun y =>
      (E.junctionPacket divides twoPower a b).stateEntry (E.junctionState divides twoPower a b)
        (y ++ (p.1.2.1.reverse ++ p.1.2.2.reverse)) * E.columnVec divides twoPower (a + b) p.1.1 y)
  let g : X → E.K.K := fun p =>
    E.columnVec divides twoPower a p.1.1 p.1.2.1 * E.columnVec divides twoPower b p.1.1 p.1.2.2
  suffices key : ∀ p : X, E.K.complexEmbedding (f p) = mult * lam⁻¹ * E.K.complexEmbedding (g p) by
    obtain ⟨κ, hκ, hfg⟩ := exists_fieldConstant E.K.complexEmbedding f g (mult * lam⁻¹)
      (mul_ne_zero hmult (inv_ne_zero hlam)) key
    exact ⟨κ, hκ, fun x hx w y'' vw vy => hfg ⟨(x, w, y''), hx, vw, vy⟩⟩
  rintro ⟨⟨x, w, y''⟩, hx, vw, vy⟩
  obtain ⟨tb, htb⟩ := exists_wordAssign_of_valid (valid_reverse_of_dualWord vw)
  obtain ⟨ta, hta⟩ := exists_wordAssign_of_valid (valid_reverse_of_dualWord vy)
  have hw : w = (WordAssign.toList _ tb).reverse := by rw [htb, List.reverse_reverse]
  have hy : y'' = (WordAssign.toList _ ta).reverse := by rw [hta, List.reverse_reverse]
  subst hw hy
  simp only [f, g, List.reverse_reverse]
  have hlist : ∀ t₀ : WordAssign E.dim
      (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower (a + b)))),
      WordAssign.toList _ t₀ ++ (WordAssign.toList _ tb ++ WordAssign.toList _ ta) =
        WordAssign.toList _ ((assignAppend _ _).symm (t₀, (assignAppend _ _).symm (tb, ta))) := by
    intro t₀
    rw [toList_assignAppend_symm, toList_assignAppend_symm]
  have read := fun t₀ => E.junction_stateEntry_read divides twoPower a b t₀ tb ta
  have vab := fun t => E.columnVec_read divides twoPower (a + b) ⟨x, hx⟩ t
  have va := E.columnVec_read divides twoPower a ⟨x, hx⟩ tb
  have vb := E.columnVec_read divides twoPower b ⟨x, hx⟩ ta
  have orth := fun c c' => E.classCoord_orthonormal divides twoPower (a + b) c c'
  simp only at read vab va vb
  rw [map_mul, va, vb, map_sumOver, sumOver_eq_sum_wordAssign,
    ← (WordAssign.dualEquiv (paddedWord D DL DR C (stringLabel C divides twoPower (a + b)))).symm.sum_comp]
  simp only [map_mul, hlist, read]
  simp only [Equiv.apply_symm_apply, WordAssign.toList_dualEquiv_symm, vab]
  set ua := E.classCoord divides twoPower a
  set ub := E.classCoord divides twoPower b
  set u := E.classCoord divides twoPower (a + b)
  set cx := fieldReaderClass fineRows ⟨x, hx⟩
  calc ∑ t, mult * (∑ c, star (u c t) * ua c tb * ub c ta) * (lam * u cx t)
      = mult * lam * ∑ c, ua c tb * ub c ta * ∑ t, star (u c t) * u cx t := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => ?_
        ring
    _ = mult * lam * (ua cx tb * ub cx ta) := by
        simp only [orth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = mult * lam⁻¹ * (lam * ua cx tb * (lam * ub cx ta)) := by
        field_simp

local notation "phase" => fieldReaderPhase DR.control.conjugate fineRows q

/-- **The gauge of the right shore** (Lemma 14.13): the inverse of the fine phase of a colour, one off the colours. -/
def columnGauge (a : ℕ) : E.K.K :=
  if h : a < q then (E.ι (phase ⟨a, h⟩))⁻¹ else 1

/-- The gauge of the right shore is a root of unity of order dividing the period. -/
theorem columnGauge_pow (a : ℕ) : columnGauge E a ^ period = 1 := by
  unfold columnGauge
  split_ifs with h
  · rw [inv_pow, ← map_pow, D.rightFinePhase_pow_period C.fine C.positive C.torsion, map_one, inv_one]
  · exact one_pow _

omit [Nonempty (Fin q)] in
include C in
/-- **The phases of a fine class read one square** (Section 14): within a fine class of the right shore, the square of
the block times the fine phase does not depend on the colour. -/
theorem block_sq_mul_phase (x : Fin q) {y y' : Fin q}
    (h : fieldReaderClass fineRows y' = fieldReaderClass fineRows y) :
    D.presentation.block x y' ^ 2 * phase y' = D.presentation.block x y ^ 2 * phase y := by
  have cc := conj_conj_of_compatible DR.control.conjugate DR.control.compatible
  have key : ∀ z : Fin q, D.presentation.block x z ^ 2 * phase z =
      D.presentation.block x (fieldReaderRepresentative fineRows (fieldReaderClass fineRows z)) ^ 2 := by
    intro z
    have row := congrArg DR.control.conjugate (C.fine.row z x)
    simp only [rightPowerConjugateRows, map_mul, cc] at row
    rw [row]
    calc DR.control.conjugate (phase z) *
          D.presentation.block x (fieldReaderRepresentative fineRows (fieldReaderClass fineRows z)) ^ 2 * phase z
        = (phase z * DR.control.conjugate (phase z)) *
            D.presentation.block x (fieldReaderRepresentative fineRows (fieldReaderClass fineRows z)) ^ 2 := by ring
      _ = _ := by rw [C.fine.unit z, one_mul]
  rw [key y', key y, h]

/-- **The reading of the letters at a fine class** (Section 14): `Λ(x)` at the class of `y` is the square
root of the width of the classes times the square of the block times the fine phase of `y`. -/
theorem rowReading_class (x y : Fin q) :
    rowReading C x (fieldReaderClass fineRows y) =
      (Real.sqrt (C.fine.width : ℝ) : ℂ) *
        D.presentation.field.complexEmbedding (D.presentation.block x y ^ 2 * phase y) := by
  have one : 2 * (1 % period) = 2 := by rw [Nat.mod_eq_of_lt C.large]
  change (leftPowerSourceMatrix D.presentation.field.complexEmbedding (2 * (1 % period)) * rowCarryChart C) x _ = _
  rw [one, rowCarryChart_eq C, Matrix.mul_apply]
  simp only [leftPowerSourceMatrix, leftPowerRows, Matrix.of_apply, fieldClassInclusion, classDecoder]
  have term : ∀ y' : Fin q, D.presentation.field.complexEmbedding (D.presentation.block x y' ^ 2) *
      (if fieldReaderClass fineRows y' = fieldReaderClass fineRows y then
        (Real.sqrt (C.fine.width : ℝ) : ℂ)⁻¹ * D.presentation.field.complexEmbedding (phase y') else 0) =
      if fieldReaderClass fineRows y' = fieldReaderClass fineRows y then
        (Real.sqrt (C.fine.width : ℝ) : ℂ)⁻¹ *
          D.presentation.field.complexEmbedding (D.presentation.block x y ^ 2 * phase y) else 0 := by
    intro y'
    split_ifs with h
    · rw [← block_sq_mul_phase (C := C) x h, map_mul]
      ring
    · rw [mul_zero]
  rw [Finset.sum_congr rfl fun y' _ => term y', Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul]
  have size : ((Finset.univ.filter fun y' => fieldReaderClass fineRows y' = fieldReaderClass fineRows y).card : ℂ) =
      (C.fine.width : ℂ) := by
    have h := C.fine.size y
    unfold fieldReaderClassSize at h
    rw [h]
  rw [size]
  have hw : (0 : ℝ) < C.fine.width := by exact_mod_cast C.fine.width_pos
  have sq : ((Real.sqrt (C.fine.width : ℝ) : ℂ)) * (Real.sqrt (C.fine.width : ℝ) : ℂ) = (C.fine.width : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hw.le, Complex.ofReal_natCast]
  have ne : (Real.sqrt (C.fine.width : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hw)
  rw [← sq]
  field_simp

/-- **The opposite powers of a phase** (Section 14): the power of a root of unity of order dividing the period at the
mate of a carry label is the inverse power at the label. -/
theorem pow_mate_power (periodPositive : 0 < period) (φ : ℂ) (hφ : φ ^ period = 1)
    (tag : RightCarryLabel period phasePeriod) : φ ^ tag.mate.power.val * φ ^ tag.power.val = 1 := by
  have k := tag.power.isLt
  rw [RightCarryLabel.mate_power, ← pow_add]
  by_cases zero : tag.power.val = 0
  · rw [zero, Nat.sub_zero, Nat.mod_self]
    simp
  · rw [Nat.mod_eq_of_lt (Nat.sub_lt periodPositive (Nat.pos_of_ne_zero zero)), Nat.sub_add_cancel k.le, hφ]

/-- **The edge identity** (Section 14 and Lemma 14.20), in the table field: the compressed edge state,
contracted with the vectors of the column string and of the row string of degree one and multiplied by the gauge of the
right shore, is a nonzero constant times the square of the block. -/
theorem edge_fieldLaw :
    ∃ κ : E.K.K, κ ≠ 0 ∧ ∀ x y, x < q → y < q →
      columnGauge E y * sumOver E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower 1)))
        (fun w => sumOver E.dim (rowStringWord D DL DR C divides twoPower 1) (fun w' =>
          E.columnVec divides twoPower 1 y w *
            (E.edgePacket divides twoPower).stateEntry (E.edgeState divides twoPower) (w ++ w') *
              E.rowStringVec divides twoPower 1 x w')) =
        κ * E.ι (framedBlock D x y ^ 2) := by
  set G : ℂ := ((DR.labelGauge⁻¹ : ℂˣ) : ℂ) with hG
  have hG0 : G ≠ 0 := Units.ne_zero _
  set mult := (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).multiplier
    (E.edgePacket divides twoPower).packet.cut (E.edgeState divides twoPower).scale with hmult_def
  have hmult : mult ≠ 0 := by
    rw [hmult_def]
    unfold NativePacketCut.multiplier
    exact mul_ne_zero ((map_ne_zero _).mpr (Units.ne_zero _)) (Units.ne_zero _)
  set lam := EvenTableLetters.columnVecScale (DL := DL) (C := C) with hlam_def
  have hlam : lam ≠ 0 := EvenTableLetters.columnVecScale_ne_zero
  set sw : ℂ := (Real.sqrt (C.fine.width : ℝ) : ℂ) with hsw_def
  have hsw : sw ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by exact_mod_cast C.fine.width_pos))
  let X := {p : ℕ × ℕ // p.1 < q ∧ p.2 < q}
  let f : X → E.K.K := fun p =>
    columnGauge E p.1.2 * sumOver E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower 1)))
      (fun w => sumOver E.dim (rowStringWord D DL DR C divides twoPower 1) (fun w' =>
        E.columnVec divides twoPower 1 p.1.2 w *
          (E.edgePacket divides twoPower).stateEntry (E.edgeState divides twoPower) (w ++ w') *
            E.rowStringVec divides twoPower 1 p.1.1 w'))
  let g : X → E.K.K := fun p => E.ι (framedBlock D p.1.1 p.1.2 ^ 2)
  suffices key : ∀ p : X, E.K.complexEmbedding (f p) = lam * G ^ (1 + 1) * mult * sw * E.K.complexEmbedding (g p) by
    obtain ⟨κ, hκ, hfg⟩ := exists_fieldConstant E.K.complexEmbedding f g (lam * G ^ (1 + 1) * mult * sw)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hlam (pow_ne_zero _ hG0)) hmult) hsw) key
    exact ⟨κ, hκ, fun x y hx hy => hfg ⟨(x, y), hx, hy⟩⟩
  rintro ⟨⟨x, y⟩, hx, hy⟩
  simp only [f, g]
  have e : ∀ t₀ : WordAssign E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower 1))),
      ∑ t₁ : WordAssign E.dim (rowStringWord D DL DR C divides twoPower 1),
        E.K.complexEmbedding ((E.edgePacket divides twoPower).stateEntry (E.edgeState divides twoPower)
          (WordAssign.toList _ ((assignAppend (WordNode.dualWord
              (paddedWord D DL DR C (stringLabel C divides twoPower 1)))
            (rowStringWord D DL DR C divides twoPower 1)).symm (t₀, t₁)))) *
          E.rowStringCostate divides twoPower ⟨x, hx⟩ 1 t₁ =
        mult * ∑ c, star (E.classCoord divides twoPower 1 c (WordAssign.dualEquiv _ t₀)) * rowReading C ⟨x, hx⟩ c :=
    fun t₀ => E.edge_rowContract divides twoPower t₀ ⟨x, hx⟩
  have inner : ∀ t₀ : WordAssign E.dim
      (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower 1))),
      ∑ t₁ : WordAssign E.dim (rowStringWord D DL DR C divides twoPower 1),
        E.K.complexEmbedding ((E.edgePacket divides twoPower).stateEntry (E.edgeState divides twoPower)
          (WordAssign.toList _ t₀ ++ WordAssign.toList _ t₁)) *
          E.K.complexEmbedding (E.rowStringVec divides twoPower 1 x (WordAssign.toList _ t₁)) =
        G ^ (1 + 1) * (mult * ∑ c, star (E.classCoord divides twoPower 1 c (WordAssign.dualEquiv _ t₀)) *
          rowReading C ⟨x, hx⟩ c) := by
    intro t₀
    rw [← e t₀, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    have rv := E.rowStringVec_read divides twoPower 1 ⟨x, hx⟩ t₁
    simp only at rv
    rw [toList_assignAppend_symm, rv]
    ring
  have orth := fun c c' => E.classCoord_orthonormal divides twoPower 1 c c'
  have cv := fun t => E.columnVec_read divides twoPower 1 ⟨y, hy⟩ t
  simp only at cv
  have rd := rowReading_class (C := C) ⟨x, hx⟩ ⟨y, hy⟩
  rw [map_mul, map_sumOver, sumOver_eq_sum_wordAssign]
  simp only [sumOver_eq_sum_wordAssign, map_sum, map_mul]
  have factor : ∀ t₀ : WordAssign E.dim
      (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower 1))),
      ∑ t₁ : WordAssign E.dim (rowStringWord D DL DR C divides twoPower 1),
        E.K.complexEmbedding (E.columnVec divides twoPower 1 y (WordAssign.toList _ t₀)) *
          E.K.complexEmbedding ((E.edgePacket divides twoPower).stateEntry (E.edgeState divides twoPower)
            (WordAssign.toList _ t₀ ++ WordAssign.toList _ t₁)) *
          E.K.complexEmbedding (E.rowStringVec divides twoPower 1 x (WordAssign.toList _ t₁)) =
        E.K.complexEmbedding (E.columnVec divides twoPower 1 y (WordAssign.toList _ t₀)) *
          (G ^ (1 + 1) * (mult * ∑ c, star (E.classCoord divides twoPower 1 c (WordAssign.dualEquiv _ t₀)) *
            rowReading C ⟨x, hx⟩ c)) := by
    intro t₀
    rw [← inner t₀, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t₁ _ => by ring
  rw [Finset.sum_congr rfl fun t₀ _ => factor t₀,
    ← (WordAssign.dualEquiv (paddedWord D DL DR C (stringLabel C divides twoPower 1))).symm.sum_comp]
  simp only [Equiv.apply_symm_apply, WordAssign.toList_dualEquiv_symm, cv]
  have hgauge : E.K.complexEmbedding (columnGauge E y) =
      (D.presentation.field.complexEmbedding (phase ⟨y, hy⟩))⁻¹ := by
    unfold columnGauge
    rw [dite_eq_left hy, map_inv₀, E.ι_emb]
  have hblock : E.K.complexEmbedding (E.ι (framedBlock D x y ^ 2)) =
      D.presentation.field.complexEmbedding (D.presentation.block ⟨x, hx⟩ ⟨y, hy⟩ ^ 2) := by
    rw [E.ι_emb]
    unfold framedBlock
    rw [dite_eq_left ⟨hx, hy⟩]
  rw [hgauge, hblock]
  have hphase : D.presentation.field.complexEmbedding (phase ⟨y, hy⟩) ≠ 0 := by
    intro h0
    have u := congrArg D.presentation.field.complexEmbedding (C.fine.unit ⟨y, hy⟩)
    rw [map_mul, h0, zero_mul, map_one] at u
    exact zero_ne_one u
  set u := E.classCoord divides twoPower 1
  set cy := fieldReaderClass fineRows ⟨y, hy⟩
  calc (D.presentation.field.complexEmbedding (phase ⟨y, hy⟩))⁻¹ *
        ∑ t, lam * u cy t * (G ^ (1 + 1) * (mult * ∑ c, star (u c t) * rowReading C ⟨x, hx⟩ c))
      = (D.presentation.field.complexEmbedding (phase ⟨y, hy⟩))⁻¹ * (lam * G ^ (1 + 1) * mult) *
          ∑ c, rowReading C ⟨x, hx⟩ c * ∑ t, star (u c t) * u cy t := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => ?_
        ring
    _ = (D.presentation.field.complexEmbedding (phase ⟨y, hy⟩))⁻¹ * (lam * G ^ (1 + 1) * mult) *
          rowReading C ⟨x, hx⟩ cy := by
        simp only [orth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = _ := by
        rw [rd, map_mul, hsw_def]
        field_simp

/-- **The vertex identity of a column vertex** (Lemmas 14.13 and 14.20 and Section 14), in the table field: the
compressed vertex state, contracted with the entry of the column decoder over the dual of its input word, is a nonzero
constant times the field at the colour, the power of the right gauge of the grade, and the vector of the column string.
The decoder carry has the opposite power of the string, whose phases are the inverse powers (`pow_mate_power`). -/
theorem columnVertex_fieldLaw (g : ℕ) {x : DL.Label}
    (fl : E.ColumnFieldLetter x (stringLabel C divides twoPower g).start)
    (mark : Fin D.presentation.rightFields.length)
    (grade : fieldDegree (stringLabel C divides twoPower g).start.val
      (nativeSourceOne (phasePeriod := phasePeriod) C.large).val % period ≡
        D.residuePalette.right_grade mark [MOD D.residuePalette.rightOrder])
    {mass : ℕ} (chart : FieldReaderClassChart DR.control.conjugate (rightRequestedRows DR.control.conjugate
      (D.presentation.rightFields.get mark) (stringLabel C divides twoPower g).start.val
      (nativeSourceOne (phasePeriod := phasePeriod) C.large).val) mass)
    [Fintype (FieldReaderClass (rightRequestedRows DR.control.conjugate (D.presentation.rightFields.get mark)
      (stringLabel C divides twoPower g).start.val (nativeSourceOne (phasePeriod := phasePeriod) C.large).val))]
    (positive : 0 < mass)
    (contained : L.carriedAtomProbeChart x.selected.representative DL.root *
        (L.carriedAtomProbeChart x.selected.representative DL.root)ᴴ *
          fieldRangeInclusion D.presentation.field.complexEmbedding (rightRequestedRows DR.control.conjugate
            (D.presentation.rightFields.get mark) (stringLabel C divides twoPower g).start.val
            (nativeSourceOne (phasePeriod := phasePeriod) C.large).val) mass =
        fieldRangeInclusion D.presentation.field.complexEmbedding (rightRequestedRows DR.control.conjugate
          (D.presentation.rightFields.get mark) (stringLabel C divides twoPower g).start.val
          (nativeSourceOne (phasePeriod := phasePeriod) C.large).val) mass)
    (F : ℕ → D.presentation.field.K) (hF : ∀ a (ha : a < q), F a = D.presentation.rightFields.get mark ⟨a, ha⟩) :
    ∃ κ : E.K.K, κ ≠ 0 ∧ ∀ a, a < q → ∀ t,
      Valid E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower g))) t →
      sumOver E.dim (WordNode.dualWord (E.columnDatum (stringLabel C divides twoPower g).mate.power
          (stringLabel C divides twoPower g).start (stringLabel C divides twoPower g).mate.property fl chart positive
            contained).word) (fun z =>
        (E.vertexPacket divides twoPower g fl).stateEntry
            (E.vertexState divides twoPower g fl (E.columnFieldState (stringLabel C divides twoPower g).start fl mark
              grade chart positive contained)) (t.reverse ++ z.reverse) *
          (E.columnDatum (stringLabel C divides twoPower g).mate.power (stringLabel C divides twoPower g).start
            (stringLabel C divides twoPower g).mate.property fl chart positive contained).entry (z ++ [a])) =
        κ * (E.ι (F a) * columnGauge E a ^ g * E.columnVec divides twoPower g a t) := by
  set dd := E.columnDatum (stringLabel C divides twoPower g).mate.power (stringLabel C divides twoPower g).start
    (stringLabel C divides twoPower g).mate.property fl chart positive contained with hdd
  set st := E.vertexState divides twoPower g fl (E.columnFieldState (stringLabel C divides twoPower g).start fl mark
    grade chart positive contained) with hst
  set mult := (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).multiplier
    (E.vertexPacket divides twoPower g fl).packet.cut st.scale with hmult_def
  have hmult : mult ≠ 0 := by
    rw [hmult_def]
    unfold NativePacketCut.multiplier
    exact mul_ne_zero ((map_ne_zero _).mpr (Units.ne_zero _)) (Units.ne_zero _)
  set sc : ℂ := (Real.sqrt (chart.width : ℝ) : ℂ) * (Real.sqrt (mass : ℝ) : ℂ) *
    (columnFieldScale q mass chart.width / (fl.packet.cut.gauge : ℂ)) with hsc_def
  have hw : (Real.sqrt (chart.width : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by exact_mod_cast chart.width_pos))
  have hm : (Real.sqrt (mass : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by exact_mod_cast positive))
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr C.positive.ne'
  have hsc : sc ≠ 0 := by
    rw [hsc_def]
    unfold columnFieldScale
    exact mul_ne_zero (mul_ne_zero hw hm)
      (div_ne_zero (mul_ne_zero hq (mul_ne_zero hm hw)) (Units.ne_zero _))
  set bcs := balancedCopyScale C.fine.width with hbcs_def
  have hbcs : bcs ≠ 0 := balancedCopyScale_ne_zero _ C.fine.width_pos
  set lam := EvenTableLetters.columnVecScale (DL := DL) (C := C) with hlam_def
  have hlam : lam ≠ 0 := EvenTableLetters.columnVecScale_ne_zero
  let X := {p : ℕ × List ℕ // p.1 < q ∧
    Valid E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower g))) p.2}
  let f : X → E.K.K := fun p => sumOver E.dim (WordNode.dualWord dd.word) (fun z =>
    (E.vertexPacket divides twoPower g fl).stateEntry st (p.1.2.reverse ++ z.reverse) * dd.entry (z ++ [p.1.1]))
  let k : X → E.K.K := fun p => E.ι (F p.1.1) * columnGauge E p.1.1 ^ g * E.columnVec divides twoPower g p.1.1 p.1.2
  suffices key : ∀ p : X, E.K.complexEmbedding (f p) = mult * sc * bcs⁻¹ * lam⁻¹ * E.K.complexEmbedding (k p) by
    obtain ⟨κ, hκ, hfk⟩ := exists_fieldConstant E.K.complexEmbedding f k (mult * sc * bcs⁻¹ * lam⁻¹)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hmult hsc) (inv_ne_zero hbcs)) (inv_ne_zero hlam)) key
    exact ⟨κ, hκ, fun a ha t vt => hfk ⟨(a, t), ha, vt⟩⟩
  rintro ⟨⟨a, t⟩, ha, vt⟩
  obtain ⟨tE, htE⟩ := exists_wordAssign_of_valid (valid_reverse_of_dualWord vt)
  have ht : t = (WordAssign.toList _ tE).reverse := by rw [htE, List.reverse_reverse]
  subst ht
  simp only [f, k, List.reverse_reverse]
  have vd : ∑ tZ : WordAssign E.dim dd.word,
      E.K.complexEmbedding ((E.vertexPacket divides twoPower g fl).stateEntry st
          (WordAssign.toList _ ((assignAppend (paddedWord D DL DR C (stringLabel C divides twoPower g))
            dd.word).symm (tE, tZ)))) *
        E.K.complexEmbedding (dd.entry ((WordAssign.toList _ tZ).reverse ++ [a])) =
      mult * sc * D.presentation.field.complexEmbedding (D.presentation.rightFields.get mark ⟨a, ha⟩) *
        ∑ c, (D.rightCarryChartForControl (half := (stringLabel C divides twoPower g).mate.power.val) DR.control
          C.positive C.hadamard C.fine (C.coarse (stringLabel C divides twoPower g).mate.power)).carryChart ⟨a, ha⟩ c *
          E.classCoord divides twoPower g c tE :=
    E.vertex_decoderSum divides twoPower g fl mark grade chart positive contained tE ⟨a, ha⟩
  have hch : ∀ c, (D.rightCarryChartForControl (half := (stringLabel C divides twoPower g).mate.power.val) DR.control
      C.positive C.hadamard C.fine (C.coarse (stringLabel C divides twoPower g).mate.power)).carryChart ⟨a, ha⟩ c =
      if fieldReaderClass fineRows ⟨a, ha⟩ = c then
        bcs⁻¹ * D.presentation.field.complexEmbedding (phase ⟨a, ha⟩ ^
            (stringLabel C divides twoPower g).mate.power.val)
      else 0 := fun c => rfl
  have hlist : ∀ tZ : WordAssign E.dim dd.word,
      WordAssign.toList _ tE ++ WordAssign.toList _ tZ =
        WordAssign.toList _ ((assignAppend (paddedWord D DL DR C (stringLabel C divides twoPower g))
          dd.word).symm (tE, tZ)) := fun tZ => (toList_assignAppend_symm _ _ _ _).symm
  rw [map_sumOver, sumOver_dualWord, sumOver_eq_sum_wordAssign]
  simp only [List.reverse_reverse, map_mul, hlist]
  rw [vd]
  simp only [hch, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  -- the phases of the mate power
  have hφ : (D.presentation.field.complexEmbedding (phase ⟨a, ha⟩)) ^ period = 1 := C.finePhase_pow_period ⟨a, ha⟩
  have hmate := pow_mate_power (Nat.zero_lt_of_lt C.large) _ hφ (stringLabel C divides twoPower g)
  have hpow : (stringLabel C divides twoPower g).power.val = g % period := rfl
  have hφ0 : D.presentation.field.complexEmbedding (phase ⟨a, ha⟩) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt C.large))] at hφ
    exact zero_ne_one hφ
  have hinv : D.presentation.field.complexEmbedding (phase ⟨a, ha⟩ ^ (stringLabel C divides twoPower g).mate.power.val)
      =
      (D.presentation.field.complexEmbedding (phase ⟨a, ha⟩))⁻¹ ^ g := by
    have hp : (D.presentation.field.complexEmbedding (phase ⟨a, ha⟩)) ^ (stringLabel C divides twoPower g).power.val =
        (D.presentation.field.complexEmbedding (phase ⟨a, ha⟩)) ^ g := by
      rw [hpow, ← pow_eq_pow_mod g hφ]
    rw [hp] at hmate
    rw [map_pow, inv_pow]
    exact eq_inv_of_mul_eq_one_left hmate
  have hgauge : E.K.complexEmbedding (columnGauge E a) = (D.presentation.field.complexEmbedding (phase ⟨a, ha⟩))⁻¹ := by
    unfold columnGauge
    rw [dite_eq_left ha, map_inv₀, E.ι_emb]
  have cv := E.columnVec_read divides twoPower g ⟨a, ha⟩ tE
  simp only at cv
  rw [hinv, map_pow, hgauge, cv, E.ι_emb, hF a ha, ← hlam_def]
  field_simp

/-- **A padded carry is based at the source one** (Lemma 14.20 and Theorem 14.1): the pad on
`1 → a`, the carry on `a → b`, the
pad on `b → 1`. -/
theorem paddedWord_based (tag : RightCarryLabel period phasePeriod) :
    PathChain E.letterPath 1 (paddedWord D DL DR C tag) := by
  simp only [paddedWord, PathChain, E.letterPath_index]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **The column strings are based at the source one** (Section 14). -/
theorem columnStringWord_based (j : ℕ) :
    PathChain E.letterPath 1 (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower j))) :=
  pathChain_dualWord E.letterPath _ (paddedWord_based E _)

/-- **The input word of a column decoder is based at the source one** (Section 14): the carry on `1 → u` and
the field current on `u → 1`; so is its dual. -/
theorem columnDatumWord_based (r : Fin period) (u : NativeSourceUnit period phasePeriod)
    (h : (nativeSourceOne (phasePeriod := phasePeriod) C.large).val.val ≡ 2 * r.val + u.val.val [MOD period])
    (x : DL.Label) :
    PathChain E.letterPath 1 (WordNode.dualWord
      [(tableLetterIndex D DL DR (.inl (.inl (columnCarry C.large r u h))), false),
        (tableLetterIndex D DL DR (E.columnFieldLetter x u).key, false)]) := by
  refine pathChain_dualWord E.letterPath _ ?_
  rw [E.columnFieldLetter_key]
  by_cases hu : u.val.val = 1
  · have hk : fieldCurrentKey D DL DR false x u = .inl (.inr (.inl x)) := by simp [fieldCurrentKey, hu]
    rw [hk]
    simp only [PathChain, E.letterPath_index]
    exact ⟨rfl, hu.symm, rfl⟩
  · have hk : fieldCurrentKey D DL DR false x u = .inr (.inr (.inl (x, ⟨u, hu⟩))) := by simp [fieldCurrentKey, hu]
    rw [hk]
    simp only [PathChain, E.letterPath_index]
    exact ⟨rfl, rfl, rfl⟩

/-- **The charge of a column vertex of grade `g`** (Section 14): the decoder carry has the opposite power `-g` of the
string,
so a right field of grade `2g` has the charge `2 · (-g)` cancelling its grade modulo the right order. -/
theorem column_markCharge (rightDivides : D.residuePalette.rightOrder ∣ period) (g : ℕ)
    (mark : Fin D.presentation.rightFields.length)
    (hgrade : D.residuePalette.right_grade mark ≡ 2 * g [MOD D.residuePalette.rightOrder]) :
    D.residuePalette.right_grade mark + 2 * (stringLabel C divides twoPower g).mate.power.val ≡ 0
      [MOD D.residuePalette.rightOrder] := by
  have hp : 0 < period := Nat.zero_lt_of_lt C.large
  have hm : (stringLabel C divides twoPower g).mate.power.val = (period - g % period) % period := by
    rw [RightCarryLabel.mate_power]
    rfl
  have hmod : (period - g % period) % period ≡ period - g % period [MOD period] := Nat.mod_modEq _ _
  have hg : g % period ≡ g [MOD period] := Nat.mod_modEq _ _
  have hz : ((period : ℕ) : ZMod D.residuePalette.rightOrder) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr rightDivides
  rw [hm]
  rw [← ZMod.natCast_eq_natCast_iff] at hgrade ⊢
  have e1 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hmod.of_dvd rightDivides)
  have e2 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hg.of_dvd rightDivides)
  rw [Nat.cast_sub (Nat.mod_lt g hp).le] at e1
  push_cast at hgrade e1 e2 ⊢
  rw [hgrade, e1, hz, e2]
  ring

/-- The path of the decoder of a column vertex: from the start of the string carry, twice the opposite power reaches the
source one. -/
theorem column_path (g : ℕ) :
    (stringLabel C divides twoPower g).start.val.val + 2 * (stringLabel C divides twoPower g).mate.power.val ≡
      (nativeSourceOne (phasePeriod := phasePeriod) C.large).val.val [MOD period] := by
  have h : (nativeSourceOne (phasePeriod := phasePeriod) C.large).val.val ≡
      2 * (stringLabel C divides twoPower g).mate.power.val + (stringLabel C divides twoPower g).start.val.val
        [MOD period] := (stringLabel C divides twoPower g).mate.property
  rw [Nat.add_comm]
  exact h.symm

/-- **The column vertex of a normalized state** (Section 14 and Lemma 14.20): for a normalized state of the
right shore (a live right field of grade `2g`), the column decoder datum at the carry of the opposite power of the
string
of degree `g`, based at the source one, with the own square of `A_R`, the opposite square of `A_L` and placed on the
ranges of its word and of `A_R`, and the vertex state on the word of the dual string followed by the decoder word, whose
identity holds with the field, the right gauge and the vector of the column string. -/
theorem exists_columnVertexData (m : NormalState D period true) :
    ∃ (dd : E.FieldDecoderDatum)
      (pk : E.WordPacket (paddedWord D DL DR C (stringLabel C divides twoPower (m.1.2.val + 1)) ++ dd.word))
      (v : pk.Index → ℂ) (st : (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).PaidMap
        pk.packet.cut (Matrix.of fun x (_ : Unit) => v x)),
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
      (E.columnFieldState _ (E.columnFieldLetter x _) mark grade chart positive contained), rfl, ?_, own, oppR, ?_,
    κ, hκ, law⟩
  · exact columnDatumWord_based E _ _ _ x
  · intro St Cat _ _ I FD typing
    exact EvenTableInputs.columnDatumRange I FD typing _ _ _ (E.columnFieldLetter x _) mark grade chart positive
      contained

end SymPlGH.Decision.Even.Exist
