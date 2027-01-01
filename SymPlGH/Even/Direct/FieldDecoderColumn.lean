module

public import SymPlGH.Even.Direct.FieldDecoderPlaced
public import SymPlGH.Even.Direct.Table.TableSingleChain
public import SymPlGH.Even.Direct.FieldCurrentKeys
public import SymPlGH.Core.FieldDecoderEnvelopeSlide
public import SymPlGH.Problem.Field.FieldEnvelopeOwnPassage
public import SymPlGH.Problem.Native.NativeSelectedFieldBank

@[expose] public section

attribute [local simp] Function.swap

/-!
# The field decoder of a column vertex in the table

Lemmas 14.13 and 14.21 (Section 14), Lemma 14.7
(Section 14). At a column vertex with a right field of state charge `c = 2r` the decoder is taken at the
units `b := 1`, `a := u = 1 - c` (Lemma 14.20). Its input word `Z_in` is the carry `W_(R,-r)` on the path `1 → u`
followed by the field current: the current `x` of `Bank_L` on the path `u → 1` whose carried atom chart contains the
class range `V` of the field (Section 14). With `J` the class chart of the carry, `K` the class inclusion of the field
and the envelope `S = bank^* V` of the field range in the chart of the current, the decoder is

    k' = k_f (I ⊗ S^*),   k_f = √w √m μ (J ⊗ K),

`w` the width of the field classes and `m` the mass of the field. At this normalization the placed matrix `k' A^*`
(`A` the chart of the packet of `Z_in`) has its entries in the field of the datum: at the colour `x` it is the range
projector of the carry read at `x` times the field rows at `x` (`columnPlaced_read`).

* `EvenTableLetters.ColumnFieldLetter`, `columnFieldLetter`: the field current as the letter of its key.
* `columnCarry`, `EvenTableLetters.columnPacket`, `columnDecoder`, `columnPlaced`, `columnPlaced_read`.
* `EvenTableLetters.columnDatum`: the decoder datum.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Envelope
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

section Helpers

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

omit [Nonempty (Fin q)] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- The entries of the product decoder: `k_f(x; a, b) = s J(x, a) K(x, b)`. -/
theorem fieldPacketDecoder_entry (J : Matrix (Fin q) X ℂ) (G : Matrix (Fin q) Y ℂ) (s : ℂ) (x : Fin q) (a : X)
    (b : Y) : fieldPacketDecoder J G s x (a, b) = s * J x a * G x b := by
  simp only [fieldPacketDecoder, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    coordinateCopy, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  rw [Finset.sum_eq_single x, Finset.sum_eq_single x]
  · simp only [ite_true, star_one, one_mul]
    ring
  · intro c _ hc
    rw [ite_eq_right (by intro h; exact hc (Prod.mk.inj h).2), star_zero, zero_mul]
  · simp
  · intro c _ hc
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [ite_eq_right (by intro h; exact hc (Prod.mk.inj h).1), star_zero, zero_mul]
  · simp

omit [Nonempty (Fin q)] [DecidableEq X] [DecidableEq Y] in
/-- **The placed product decoder on an ordered product chart**: the product of the placed charts of the two
factors, read on the two pieces of the physical colouring. -/
theorem fieldPacketDecoder_mul_orderedProductChart {n m : ℕ} (J : Matrix (Fin q) X ℂ) (G : Matrix (Fin q) Y ℂ)
    (s : ℂ) (A : Matrix (Fin n → Fin q ⊕ Fin q) X ℂ) (B : Matrix (Fin m → Fin q ⊕ Fin q) Y ℂ) (x : Fin q)
    (y : Fin (n + m) → Fin q ⊕ Fin q) :
    (fieldPacketDecoder J G s * (MarkedRectangularOperator.orderedProductChart A B)ᴴ) x y =
      s * (J * Aᴴ) x (fun i => y (Fin.castAdd m i)) * (G * Bᴴ) x (fun i => y (Fin.natAdd n i)) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fieldPacketDecoder_entry]
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hc : MarkedRectangularOperator.orderedProductChart A B y (a, b) =
      A (fun i => y (Fin.castAdd m i)) a * B (fun i => y (Fin.natAdd n i)) b := rfl
  rw [hc, star_mul']
  ring

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- A placed pin chart read at the pin of a colour. -/
theorem physicalPinChart_mul_pin {I B Z : Type} [Fintype I] [DecidableEq B] (f : I ↪ B) (M : Matrix I Z ℂ)
    (x : I) (z : Z) : (physicalPinChart f * M) (f x) z = M x z := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · simp [physicalPinChart]
  · intro b _ hb
    simp [physicalPinChart, f.injective.ne (Ne.symm hb)]
  · simp

omit [Nonempty (Fin q)] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- **The class inclusion against the field range** (Lemma 14.13): `K V^*` is `(√w √m)⁻¹` times the field rows,
the class phases of `K` and of the rows of `V` recombining by `rows_y = phase_y · rows_(rep C(y))`. -/
theorem fieldClassInclusion_mul_rangeInclusion {Kf : Type} [Field Kf] {conj : Kf →+* Kf}
    {rows : Fin q → Fin q × Fin q → Kf} {mass : ℕ} (chart : FieldReaderClassChart conj rows mass)
    [Fintype (FieldReaderClass rows)] (embed : Kf →+* ℂ) (c : Fin q) (p : Fin q × Fin q) :
    (fieldClassInclusion chart embed * (fieldRangeInclusion embed rows mass)ᴴ) c p =
      ((Real.sqrt (chart.width : ℝ) : ℂ)⁻¹ * (Real.sqrt (mass : ℝ) : ℂ)⁻¹) * embed (rows c p) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (fieldReaderClass rows c)]
  · have hrow := congrArg embed (chart.row c p)
    rw [map_mul] at hrow
    simp only [fieldClassInclusion, classDecoder, fieldRangeInclusion, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, star_mul', star_inv₀, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_conj, ite_true]
    rw [hrow]
    ring
  · intro b _ hb
    simp only [fieldClassInclusion, classDecoder]
    rw [ite_eq_right (fun h => hb h.symm), zero_mul]
  · simp

end Helpers

/-- **The carry of a column vertex** (Lemmas 14.13 and 14.21): the power `r` on the path `1 → u`. -/
def columnCarry (large : 1 < period) (r : Fin period) (u : NativeSourceUnit period phasePeriod)
    (h : (nativeSourceOne (phasePeriod := phasePeriod) large).val.val ≡ 2 * r.val + u.val.val [MOD period]) :
    RightCarryLabel period phasePeriod :=
  ⟨(r, (nativeSourceOne large, u)), h⟩

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The field current of a column vertex as a letter** (Section 14): a key whose packet is the current
`x` of `Bank_L` on the path `u → 1`, read as a one-letter word: the carried atom chart, the own passage of the
current for `A_L`, and for `A_R` the restriction of the mixed cable of the crossings at `u` and at `1`. -/
structure ColumnFieldLetter (x : DL.Label) (u : NativeSourceUnit period phasePeriod) where
  key : EntranceTableKey D period phasePeriod DL DR
  packet : NativeMarkedSourcePacket (C.source DL.control) u (nativeSourceOne C.large)
    (MarkedRectangularOperator.neutralChannelWord false) 0 (Fin L.split.blockCount)
  coord : Matrix (Fin (E.dim (tableLetterIndex D DL DR key))) (Fin L.split.blockCount) ℂ
  transport : ∀ s, IsBlockTransport (E.passMatrix s (tableLetterIndex D DL DR key, false))
    (packetPassage packet s).operator coord
  embedRead : ∀ (b : Fin (E.dim (tableLetterIndex D DL DR key))) (y : Fin 2 → Fin q ⊕ Fin q),
    E.K.complexEmbedding (orEmbed E.embed (tableLetterIndex D DL DR key, false) b.val (List.ofFn y)) =
      (packet.cut.chart * coordᴴ) y b
  fine : List.ofFn (MarkedRectangularOperator.neutralChannelWord false) =
    orFine E.fine (tableLetterIndex D DL DR key, false)
  current : List.ofFn (0 : Fin 2 → D.residuePalette.PortCurrent) =
    orCurrent D.residuePalette E.current (tableLetterIndex D DL DR key, false)
  chart : packet.cut.chart = L.physicalCarriedAtomChart x.selected.representative DL.root
  own : packet.left.operator = checkerboardCurrentOppositePassage (Real.sqrt (Fintype.card (Fin q) : ℝ) : ℂ)
    (L.carriedAtomProbeChart x.selected.representative DL.root)
  opposite : packet.right.operator = restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
    (mixedProbePassage (checkerboardSourceCrossing (C.source DL.control u).matrix)
      (checkerboardSourceCrossing (C.source DL.control (nativeSourceOne C.large)).matrix))

/-- The field current on a path `u → 1` with `u ≠ 1`: the field-current key. -/
def pathColumnFieldLetter (x : DL.Label) (u : {u : NativeSourceUnit period phasePeriod // u.val.val ≠ 1}) :
    E.ColumnFieldLetter x u.val where
  key := .inr (.inr (.inl (x, u)))
  packet := (DL.selectedBankPathPacket DR.control x (C.source DL.control u.val)
    (C.source DL.control (nativeSourceOne C.large))).onLeft
  coord := E.orientedCoord (.inr (.inr (.inl (x, u)))) false
  transport := (E.orientedSegment_spec (.inr (.inr (.inl (x, u)))) false).1
  embedRead := (E.orientedSegment_spec (.inr (.inr (.inl (x, u)))) false).2.1
  fine := (E.orientedSegment_spec (.inr (.inr (.inl (x, u)))) false).2.2.1
  current := (E.orientedSegment_spec (.inr (.inr (.inl (x, u)))) false).2.2.2
  chart := (segment_fieldCurrentKey_left D DL DR C x u).1
  own := (DL.selectedBankPathPacket DR.control x (C.source DL.control u.val)
    (C.source DL.control (nativeSourceOne C.large))).ownRead
  opposite := (segment_fieldCurrentKey_left D DL DR C x u).2

/-- The field current on the path `1 → 1`: the bank key. -/
def bankColumnFieldLetter (x : DL.Label) : E.ColumnFieldLetter x (nativeSourceOne C.large) where
  key := .inl (.inr (.inl x))
  packet := (DL.selectedBankPacket DR.control x (C.source DL.control (nativeSourceOne C.large))).onLeft
  coord := E.orientedCoord (.inl (.inr (.inl x))) false
  transport := (E.orientedSegment_spec (.inl (.inr (.inl x))) false).1
  embedRead := (E.orientedSegment_spec (.inl (.inr (.inl x))) false).2.1
  fine := (E.orientedSegment_spec (.inl (.inr (.inl x))) false).2.2.1
  current := (E.orientedSegment_spec (.inl (.inr (.inl x))) false).2.2.2
  chart := (segment_bankKey_left D DL DR C x).1
  own := (DL.selectedBankPacket DR.control x (C.source DL.control (nativeSourceOne C.large))).ownRead
  opposite := (segment_bankKey_left D DL DR C x).2

/-- **The field current of a column vertex** (Section 14): the letter of `fieldCurrentKey false x u`. -/
def columnFieldLetter (x : DL.Label) (u : NativeSourceUnit period phasePeriod) : E.ColumnFieldLetter x u :=
  if hu : u.val.val = 1 then by
    have h := eq_nativeSourceOne_of_val D DR C u hu
    subst h
    exact E.bankColumnFieldLetter x
  else E.pathColumnFieldLetter x ⟨u, hu⟩

/-- The key of a column field letter is its field current key. -/
theorem columnFieldLetter_key (x : DL.Label) (u : NativeSourceUnit period phasePeriod) :
    (E.columnFieldLetter x u).key = fieldCurrentKey D DL DR false x u := by
  unfold columnFieldLetter
  split
  · rename_i hu
    have h := eq_nativeSourceOne_of_val D DR C u hu
    subst h
    simp [fieldCurrentKey, bankColumnFieldLetter, hu]
  · rename_i hu
    simp [fieldCurrentKey, hu, pathColumnFieldLetter]

/-- **The packet of the input word of a column decoder** (Lemmas 14.13 and 14.21): the carry on the
path `1 → u` followed by the field current on the path `u → 1`, based at the source one. -/
def columnPacket (r : Fin period) (u : NativeSourceUnit period phasePeriod)
    (h : (nativeSourceOne (phasePeriod := phasePeriod) C.large).val.val ≡ 2 * r.val + u.val.val [MOD period])
    {x : DL.Label} (fl : E.ColumnFieldLetter x u) :
    E.WordPacket [(tableLetterIndex D DL DR (.inl (.inl (columnCarry C.large r u h))), false),
      (tableLetterIndex D DL DR fl.key, false)] :=
  E.consChain (.inl (.inl (columnCarry C.large r u h))) false
    (E.singleChain (tableLetterIndex D DL DR fl.key, false) fl.packet fl.coord fl.transport fl.embedRead fl.fine
      fl.current)

/-- **The decoder of a column vertex** (Lemmas 14.13 and 14.21): `k' = k_f (I ⊗ S^*)`, `k_f = √w √m μ (J ⊗ K)`, with
`J` the class chart of the carry, `K` the class inclusion of the field, `S = bank^* V` the envelope of the field range
`V` in the chart of the current; `w` is the width of the field classes and `m` the mass of the field. -/
def columnDecoder (r : Fin period) (u : NativeSourceUnit period phasePeriod)
    (h : (nativeSourceOne (phasePeriod := phasePeriod) C.large).val.val ≡ 2 * r.val + u.val.val [MOD period])
    {x : DL.Label} (fl : E.ColumnFieldLetter x u) {rows : Fin q → Fin q × Fin q → D.presentation.field.K} {mass : ℕ}
    (chart : FieldReaderClassChart DR.control.conjugate rows mass) [Fintype (FieldReaderClass rows)] :
    Matrix (Fin q) (E.columnPacket r u h fl).Index ℂ :=
  fieldPacketDecoder
    (D.rightCarryChartForControl (half := (columnCarry C.large r u h).power.val) DR.control C.positive C.hadamard
      C.fine (C.coarse (columnCarry C.large r u h).power)).carryChart
    (fieldClassInclusion chart D.presentation.field.complexEmbedding *
      ((L.carriedAtomProbeChart x.selected.representative DL.root)ᴴ *
        fieldRangeInclusion D.presentation.field.complexEmbedding rows mass)ᴴ)
    ((Real.sqrt (chart.width : ℝ) : ℂ) * (Real.sqrt (mass : ℝ) : ℂ))

end EvenTableLetters

/-- **The placed matrix of a column decoder** (Lemma 14.13): at the colour `x`, the range projector of the carry of the
label `tag` read at the pin of `x` (divided by its scale), times the field rows at `x` on the two pins of the
current. -/
def columnPlaced (DL : NativeBankShoreData L) (C : D.RightEntranceCarriers DR.control period phasePeriod)
    (tag : RightCarryLabel period phasePeriod)
    (rows : Fin q → Fin q × Fin q → D.presentation.field.K) (x : Fin q) (y : Fin (1 + 2) → Fin q ⊕ Fin q) :
    D.presentation.field.K :=
  ((((C.packetAt DL.control tag).val.cut.projectorScale)⁻¹ : D.presentation.field.Kˣ) : D.presentation.field.K) *
      (C.packetAt DL.control tag).val.cut.projector.table (controlEmbedding q q x) (fun i => y (Fin.castAdd 2 i)) *
    ∑ p : Fin q × Fin q, if (fun i => y (Fin.natAdd 1 i)) =
        physicalChannelNumbering (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) p
      then rows x p else 0

omit [Nonempty (Fin q)] in
/-- **The range projector of the carry read at a colour** (Lemma 14.13): the placed projector of the carry cut at the
pin of `x`, divided by its scale, is the class chart `J` against the chart of the carry. -/
theorem carryProjector_read (DL : NativeBankShoreData L) (C : D.RightEntranceCarriers DR.control period phasePeriod)
    (tag : RightCarryLabel period phasePeriod) (x : Fin q) (y : Fin 1 → Fin q ⊕ Fin q) :
    D.presentation.field.complexEmbedding
        (((((C.packetAt DL.control tag).val.cut.projectorScale)⁻¹ : D.presentation.field.Kˣ) :
            D.presentation.field.K) *
          (C.packetAt DL.control tag).val.cut.projector.table (controlEmbedding q q x) y) =
      ((D.rightCarryChartForControl (half := tag.power.val) DR.control C.positive C.hadamard C.fine
          (C.coarse tag.power)).carryChart * (C.packetAt DL.control tag).val.cut.chartᴴ) x y := by
  rw [(C.packetAt DL.control tag).property]
  have read := congrFun (congrFun (C.cut tag.power).projectorRead (controlEmbedding q q x)) y
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at read
  rw [map_mul, read, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  have chartRead : (C.cut tag.power).chart = physicalPinChart (controlEmbedding q q) *
      (D.rightCarryChartForControl (half := tag.power.val) DR.control C.positive C.hadamard C.fine
        (C.coarse tag.power)).carryChart :=
    rfl
  rw [chartRead, Matrix.mul_assoc, physicalPinChart_mul_pin]

omit [Nonempty (Fin q)] in
/-- **The field rows read through the current** (Lemmas 14.13 and 14.21): the decoder chart `K S^*` of the field
against the chart of the current, scaled by `√w √m`, is the field rows on the two pins of the current, the chart
of the current containing the field range. -/
theorem columnField_read {rows : Fin q → Fin q × Fin q → D.presentation.field.K} {mass : ℕ}
    (chart : FieldReaderClassChart DR.control.conjugate rows mass) [Fintype (FieldReaderClass rows)]
    (positive : 0 < mass) {Atom : Type} [Fintype Atom] (bank : Matrix (Fin q × Fin q) Atom ℂ)
    (contained : bank * bankᴴ * fieldRangeInclusion D.presentation.field.complexEmbedding rows mass =
      fieldRangeInclusion D.presentation.field.complexEmbedding rows mass)
    (x : Fin q) (y : Fin 2 → Fin q ⊕ Fin q) :
    D.presentation.field.complexEmbedding (∑ p : Fin q × Fin q, if y =
        physicalChannelNumbering (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) p
      then rows x p else 0) =
      ((Real.sqrt (chart.width : ℝ) : ℂ) * (Real.sqrt (mass : ℝ) : ℂ)) *
        ((fieldClassInclusion chart D.presentation.field.complexEmbedding *
            (bankᴴ * fieldRangeInclusion D.presentation.field.complexEmbedding rows mass)ᴴ) *
          (physicalPinChart (physicalChannelNumbering
            (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)) * bank)ᴴ) x y := by
  set V := fieldRangeInclusion D.presentation.field.complexEmbedding rows mass
  set pins := physicalChannelNumbering (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
  have hV : Vᴴ * (bank * bankᴴ) = Vᴴ := by
    have e := congrArg Matrix.conjTranspose contained
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at e
  have reduce : (fieldClassInclusion chart D.presentation.field.complexEmbedding * (bankᴴ * V)ᴴ) *
      (physicalPinChart pins * bank)ᴴ =
      (fieldClassInclusion chart D.presentation.field.complexEmbedding * Vᴴ) * (physicalPinChart pins)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_assoc bank, ← Matrix.mul_assoc Vᴴ, hV, ← Matrix.mul_assoc]
  have wLive : (Real.sqrt (chart.width : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr chart.width_pos)).ne'
  have mLive : (Real.sqrt (mass : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr positive)).ne'
  rw [reduce, Matrix.mul_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [fieldClassInclusion_mul_rangeInclusion]
  simp only [Matrix.conjTranspose_apply, physicalPinChart, Matrix.of_apply]
  split_ifs with hp
  · rw [star_one, mul_one]
    field_simp
  · rw [map_zero, star_zero, mul_zero, mul_zero]

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The placed column decoder has its entries in the field of the datum** (Lemmas 14.13 and 14.21): the decoder `k'`
against the chart of the packet of `Z_in` is the placed matrix `columnPlaced`. -/
theorem columnPlaced_read (r : Fin period) (u : NativeSourceUnit period phasePeriod)
    (h : (nativeSourceOne (phasePeriod := phasePeriod) C.large).val.val ≡ 2 * r.val + u.val.val [MOD period])
    {x : DL.Label} (fl : E.ColumnFieldLetter x u) {rows : Fin q → Fin q × Fin q → D.presentation.field.K}
    {mass : ℕ} (chart : FieldReaderClassChart DR.control.conjugate rows mass) [Fintype (FieldReaderClass rows)]
    (positive : 0 < mass)
    (contained : L.carriedAtomProbeChart x.selected.representative DL.root *
        (L.carriedAtomProbeChart x.selected.representative DL.root)ᴴ *
          fieldRangeInclusion D.presentation.field.complexEmbedding rows mass =
        fieldRangeInclusion D.presentation.field.complexEmbedding rows mass)
    (c : Fin q) (y : Fin (1 + 2) → Fin q ⊕ Fin q) :
    D.presentation.field.complexEmbedding (columnPlaced DL C (columnCarry C.large r u h) rows c y) =
      (E.columnDecoder r u h fl chart * (E.columnPacket r u h fl).packet.cut.chartᴴ) c y := by
  have hfield : fl.packet.cut.chart = physicalPinChart (physicalChannelNumbering
      (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)) *
      L.carriedAtomProbeChart x.selected.representative DL.root := fl.chart
  change _ = (fieldPacketDecoder
    (D.rightCarryChartForControl (half := (columnCarry C.large r u h).power.val) DR.control C.positive C.hadamard
      C.fine (C.coarse (columnCarry C.large r u h).power)).carryChart
    (fieldClassInclusion chart D.presentation.field.complexEmbedding *
      ((L.carriedAtomProbeChart x.selected.representative DL.root)ᴴ *
        fieldRangeInclusion D.presentation.field.complexEmbedding rows mass)ᴴ)
    ((Real.sqrt (chart.width : ℝ) : ℂ) * (Real.sqrt (mass : ℝ) : ℂ)) *
      (MarkedRectangularOperator.orderedProductChart
        (C.packetAt DL.control (columnCarry C.large r u h)).val.cut.chart fl.packet.cut.chart)ᴴ) c y
  rw [fieldPacketDecoder_mul_orderedProductChart, hfield]
  unfold columnPlaced
  rw [map_mul, carryProjector_read, columnField_read chart positive _ contained]
  ring

/-- **The decoder datum of a column vertex** (Lemmas 14.13 and 14.21): the input word `Z_in` (the carry on
the path `1 → u` and the field current), its packet, the decoder `k'` and its table entry read from the placed
matrix `columnPlaced`. -/
def columnDatum (r : Fin period) (u : NativeSourceUnit period phasePeriod)
    (h : (nativeSourceOne (phasePeriod := phasePeriod) C.large).val.val ≡ 2 * r.val + u.val.val [MOD period])
    {x : DL.Label} (fl : E.ColumnFieldLetter x u) {rows : Fin q → Fin q × Fin q → D.presentation.field.K}
    {mass : ℕ} (chart : FieldReaderClassChart DR.control.conjugate rows mass) [Fintype (FieldReaderClass rows)]
    (positive : 0 < mass)
    (contained : L.carriedAtomProbeChart x.selected.representative DL.root *
        (L.carriedAtomProbeChart x.selected.representative DL.root)ᴴ *
          fieldRangeInclusion D.presentation.field.complexEmbedding rows mass =
        fieldRangeInclusion D.presentation.field.complexEmbedding rows mass) :
    E.FieldDecoderDatum :=
  FieldDecoderDatum.ofPlaced E _ (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact (E.mem_oldLetters _).mpr ⟨_, rfl⟩)
    (E.columnPacket r u h fl) (E.columnDecoder r u h fl chart) (columnPlaced DL C (columnCarry C.large r u h) rows)
    (E.columnPlaced_read r u h fl chart positive contained)

end EvenTableLetters

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- The decoder of a column vertex is the product decoder of the charts `J`, `K` followed by the adjoint envelope. -/
theorem columnDecoder_eq (r : Fin period) (u : NativeSourceUnit period phasePeriod)
    (h : (nativeSourceOne (phasePeriod := phasePeriod) C.large).val.val ≡ 2 * r.val + u.val.val [MOD period])
    {x : DL.Label} (fl : E.ColumnFieldLetter x u) {rows : Fin q → Fin q × Fin q → D.presentation.field.K} {mass : ℕ}
    (chart : FieldReaderClassChart DR.control.conjugate rows mass) [Fintype (FieldReaderClass rows)] :
    (E.columnDecoder r u h fl chart : Matrix (Fin q)
        (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2) ×
          Fin L.split.blockCount) ℂ) =
      fieldPacketDecoder
        (D.rightCarryChartForControl (half := (columnCarry C.large r u h).power.val) DR.control C.positive C.hadamard
          C.fine (C.coarse (columnCarry C.large r u h).power)).carryChart
        (fieldClassInclusion chart D.presentation.field.complexEmbedding)
        ((Real.sqrt (chart.width : ℝ) : ℂ) * (Real.sqrt (mass : ℝ) : ℂ)) *
      ((1 : Matrix (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2))
          (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) ℂ) ⊗ₖ
        ((L.carriedAtomProbeChart x.selected.representative DL.root)ᴴ *
          fieldRangeInclusion D.presentation.field.complexEmbedding rows mass)ᴴ) := by
  rw [fieldPacketDecoder_mul_envelope]
  rfl

/-- **The own matched columns of the column decoder** (Lemmas 14.13 and 14.21): the passage of `A_R` through `Z_in`
fixes `k'^* e_i` at its diagonal block and kills it at the others. The carry keeps its copied class column
(`packetAt_rightPoint`); the mixed cable through the current, restricted to the current, carries the envelope
`S = bank^* V` as the passage of the field range, which keeps the copied column of the field. -/
theorem columnDecoder_ownColumns (r : Fin period) (u : NativeSourceUnit period phasePeriod)
    (h : (nativeSourceOne (phasePeriod := phasePeriod) C.large).val.val ≡ 2 * r.val + u.val.val [MOD period])
    {x : DL.Label} (fl : E.ColumnFieldLetter x u) {rows : Fin q → Fin q × Fin q → D.presentation.field.K}
    {mass : ℕ} (chart : FieldReaderClassChart DR.control.conjugate rows mass) [Fintype (FieldReaderClass rows)]
    (positive : 0 < mass)
    (contained : L.carriedAtomProbeChart x.selected.representative DL.root *
        (L.carriedAtomProbeChart x.selected.representative DL.root)ᴴ *
          fieldRangeInclusion D.presentation.field.complexEmbedding rows mass =
        fieldRangeInclusion D.presentation.field.complexEmbedding rows mass)
    (rightUnitary : (restrictProbePassage (fieldRangeInclusion D.presentation.field.complexEmbedding rows mass)
        (mixedProbePassage (checkerboardSourceCrossing (C.source DL.control u).matrix)
          (checkerboardSourceCrossing (C.source DL.control (nativeSourceOne C.large)).matrix)))ᴴ *
      restrictProbePassage (fieldRangeInclusion D.presentation.field.complexEmbedding rows mass)
        (mixedProbePassage (checkerboardSourceCrossing (C.source DL.control u).matrix)
          (checkerboardSourceCrossing (C.source DL.control (nativeSourceOne C.large)).matrix)) = 1)
    (ownField : ∀ a i, passageBlock (restrictProbePassage (fieldRangeInclusion D.presentation.field.complexEmbedding
        rows mass) (mixedProbePassage (checkerboardSourceCrossing (C.source DL.control u).matrix)
          (checkerboardSourceCrossing (C.source DL.control (nativeSourceOne C.large)).matrix))) a i *ᵥ
        (fieldClassInclusion chart D.presentation.field.complexEmbedding)ᴴ.col i =
      if a = i then (fieldClassInclusion chart D.presentation.field.complexEmbedding)ᴴ.col i else 0)
    (a i : Fin q) :
    passageBlock (packetPassage (E.columnPacket r u h fl).packet true).operator a i *ᵥ
        (E.columnDecoder r u h fl chart)ᴴ.col i =
      if a = i then (E.columnDecoder r u h fl chart)ᴴ.col i else 0 := by
  set tag := columnCarry C.large r u h
  set bank := L.carriedAtomProbeChart x.selected.representative DL.root
  set V := fieldRangeInclusion D.presentation.field.complexEmbedding rows mass
  set Dm := mixedProbePassage (checkerboardSourceCrossing (C.source DL.control u).matrix)
    (checkerboardSourceCrossing (C.source DL.control (nativeSourceOne C.large)).matrix)
  have Viso : Vᴴ * V = 1 := fieldRangeInclusion_isometry chart _ positive DR.control.compatible
  have crossU := checkerboardSourceCrossing_unitary (C.source DL.control u).hadamard
  have crossOne := checkerboardSourceCrossing_unitary (C.source DL.control (nativeSourceOne C.large)).hadamard
  have DmIso : Dmᴴ * Dm = 1 := (mixedProbePassage_unitary _ _ crossU.1 crossU.2 crossOne.1 crossOne.2).1
  have DmSlide := restrictProbePassage_block_slide_of_isometry V Viso Dm DmIso rightUnitary
  have slide : ∀ a b, passageBlock fl.packet.right.operator a b * (bankᴴ * V) =
      (bankᴴ * V) * passageBlock (restrictProbePassage V Dm) a b := by
    intro a b
    rw [fl.opposite, restrictProbePassage_block]
    calc bankᴴ * passageBlock Dm a b * bank * (bankᴴ * V) = bankᴴ * passageBlock Dm a b * (bank * bankᴴ * V) := by
          simp only [Matrix.mul_assoc]
      _ = bankᴴ * (passageBlock Dm a b * V) := by rw [contained, Matrix.mul_assoc]
      _ = bankᴴ * V * passageBlock (restrictProbePassage V Dm) a b := by rw [DmSlide a b, Matrix.mul_assoc]
  let T := D.rightCarryChartForControl (half := tag.power.val) DR.control C.positive C.hadamard C.fine
      (C.coarse tag.power)
  have ownCarry (a i : Fin q) :
      passageBlock (C.packetAt DL.control tag).val.right.operator a i *ᵥ T.carryChartᴴ.col i =
        if a = i then T.carryChartᴴ.col i else 0 :=
    phasedClassChart_ownMatching_of_copiedBasis T.fine T.fineWidth (D.presentation.field.complexEmbedding ∘ T.finePhase)
      (C.packetAt DL.control tag).val.right.operator (C.packetAt_rightPoint DL.control tag) a i
  have ownD (a i : Fin q) := fieldPacketDecoder_ownMatching T.carryChart
    (fieldClassInclusion chart D.presentation.field.complexEmbedding)
    ((Real.sqrt (chart.width : ℝ) : ℂ) * (Real.sqrt (mass : ℝ) : ℂ))
    (C.packetAt DL.control tag).val.right.operator (restrictProbePassage V Dm) ownCarry ownField a i
  have result := decoder_envelope_ownColumns _ (C.packetAt DL.control tag).val.right.operator
    (restrictProbePassage V Dm) fl.packet.right.operator (bankᴴ * V) ownD slide a i
  rw [columnDecoder_eq]
  exact result

/-- **The opposite square of the column decoder** (Lemmas 14.13 and 14.21): `s_1^* (I ⊗ k') = (k' ⊗ I) q_Z` for the
passage `q_Z` of `A_L` through `Z_in`. The product decoder `k_f` has the opposite square on the carry and the field
range (`fieldPacketDecoder_opposite`, the two four-cycles of the sources `1 → u` and `u → 1`); the own passage of the
current carries the envelope as the passage of the field range (`fieldEnvelope_ownSlide`), and its adjoint moves the
square from `k_f` to `k' = k_f (I ⊗ S^*)`. -/
theorem columnDecoder_opposite (r : Fin period) (u : NativeSourceUnit period phasePeriod)
    (h : (nativeSourceOne (phasePeriod := phasePeriod) C.large).val.val ≡ 2 * r.val + u.val.val [MOD period])
    {x : DL.Label} (fl : E.ColumnFieldLetter x u) (f : Fin q → D.presentation.field.K) {mass : ℕ}
    (chart : FieldReaderClassChart DR.control.conjugate (rightRequestedRows DR.control.conjugate f u.val
      (nativeSourceOne (phasePeriod := phasePeriod) C.large).val) mass)
    [Fintype (FieldReaderClass (rightRequestedRows DR.control.conjugate f u.val
      (nativeSourceOne (phasePeriod := phasePeriod) C.large).val))]
    (positive : 0 < mass)
    (contained : L.carriedAtomProbeChart x.selected.representative DL.root *
        (L.carriedAtomProbeChart x.selected.representative DL.root)ᴴ *
          fieldRangeInclusion D.presentation.field.complexEmbedding (rightRequestedRows DR.control.conjugate f u.val
            (nativeSourceOne (phasePeriod := phasePeriod) C.large).val) mass =
        fieldRangeInclusion D.presentation.field.complexEmbedding (rightRequestedRows DR.control.conjugate f u.val
          (nativeSourceOne (phasePeriod := phasePeriod) C.large).val) mass)
    (leftBlocks : CheckerboardBlockProjections (restrictProbePassage
      (fieldClassInclusion chart D.presentation.field.complexEmbedding)
      ((q : ℂ)⁻¹ • leftChargedCycleMatrix D.presentation.field.complexEmbedding u.val
        (nativeSourceOne (phasePeriod := phasePeriod) C.large).val))) :
    (checkerboardSourceCrossing (C.source DL.control (nativeSourceOne C.large)).matrix)ᴴ *
        ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ E.columnDecoder r u h fl chart) =
      (E.columnDecoder r u h fl chart ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        (packetPassage (E.columnPacket r u h fl).packet false).operator := by
  let tag := columnCarry C.large r u h
  let T := D.rightCarryChartForControl (half := tag.power.val) DR.control C.positive C.hadamard C.fine
      (C.coarse tag.power)
  let K := fieldClassInclusion chart D.presentation.field.complexEmbedding
  let V := fieldRangeInclusion D.presentation.field.complexEmbedding (rightRequestedRows DR.control.conjugate f u.val
    (nativeSourceOne (phasePeriod := phasePeriod) C.large).val) mass
  let bank := L.carriedAtomProbeChart x.selected.representative DL.root
  let s := (Real.sqrt (chart.width : ℝ) : ℂ) * (Real.sqrt (mass : ℝ) : ℂ)
  let Pc := (q : ℂ)⁻¹ • leftChargedCycleMatrix D.presentation.field.complexEmbedding tag.start.val tag.finish.val
  let Qf := (q : ℂ)⁻¹ • leftChargedCycleMatrix D.presentation.field.complexEmbedding u.val
    (nativeSourceOne (phasePeriod := phasePeriod) C.large).val
  have pRead : ∀ z y, passageBlock Pc z y = (Fintype.card (Fin q) : ℂ)⁻¹ • Matrix.vecMulVec
      (poweredLeftRatio (C.source DL.control (nativeSourceOne C.large)).matrix (C.source DL.control u).matrix y z)
      (star (poweredLeftRatio (C.source DL.control (nativeSourceOne C.large)).matrix
        (C.source DL.control u).matrix y z)) := by
    intro z y
    rw [Fintype.card_fin]
    change (q : ℂ)⁻¹ • passageBlock (leftChargedCycleMatrix _ _ _) z y = _
    rw [leftChargedCycleMatrix_block]
    rfl
  have qRead : ∀ z y, passageBlock Qf z y = (Fintype.card (Fin q) : ℂ)⁻¹ • Matrix.vecMulVec
      (poweredLeftRatio (C.source DL.control u).matrix (C.source DL.control (nativeSourceOne C.large)).matrix y z)
      (star (poweredLeftRatio (C.source DL.control u).matrix
        (C.source DL.control (nativeSourceOne C.large)).matrix y z)) := by
    intro z y
    rw [Fintype.card_fin]
    change (q : ℂ)⁻¹ • passageBlock (leftChargedCycleMatrix _ _ _) z y = _
    rw [leftChargedCycleMatrix_block]
    rfl
  have Pblocks := powered_left_ratio_block_projections (C.source DL.control (nativeSourceOne C.large)).hadamard
    (C.source DL.control u).hadamard Pc pRead
  have Qblocks := powered_left_ratio_block_projections (C.source DL.control u).hadamard
    (C.source DL.control (nativeSourceOne C.large)).hadamard Qf qRead
  have Kiso : Kᴴ * K = 1 := fieldClassInclusion_isometry chart _ DR.control.compatible
  have leftW : (C.packetAt DL.control tag).val.left.operator = restrictProbePassage T.carryChart Pc :=
    C.packetAt_leftRead DL.control tag
  have Wunit : (restrictProbePassage T.carryChart Pc)ᴴ * restrictProbePassage T.carryChart Pc = 1 := by
    rw [← leftW]
    exact (C.packetAt DL.control tag).val.left.unitary.1
  have pSlide := restrictProbePassage_block_slide_of_isometry T.carryChart T.carryChart_isometry Pc
    Pblocks.unitary.1 Wunit
  have qSlide := restrictProbePassage_block_slide_of_isometry K Kiso Qf Qblocks.unitary.1 leftBlocks.unitary.1
  have square : (checkerboardSourceCrossing (C.source DL.control (nativeSourceOne C.large)).matrix)ᴴ *
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ fieldPacketDecoder T.carryChart K s) =
      (fieldPacketDecoder T.carryChart K s ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        successiveCarrierPassage (C.packetAt DL.control tag).val.left.operator (restrictProbePassage K Qf) := by
    rw [leftW]
    exact fieldPacketDecoder_opposite (C.source DL.control u).matrix
      (C.source DL.control (nativeSourceOne C.large)).matrix (C.source DL.control u).hadamard Pc Qf T.carryChart K s
      pRead qRead pSlide qSlide
  have own : CheckerboardBlockProjections (checkerboardCurrentOppositePassage (Real.sqrt (q : ℝ) : ℂ) bank) := by
    have b := fl.packet.left.blocks
    rw [fl.own, Fintype.card_fin] at b
    exact b
  have slideL : ∀ z y, passageBlock fl.packet.left.operator z y * (bankᴴ * V) =
      (bankᴴ * V) * passageBlock (restrictProbePassage K Qf) z y := by
    intro z y
    rw [fl.own, Fintype.card_fin]
    let _ : Fintype (FieldReaderClass (fieldCurrentHost DR.control.conjugate
        (Matrix.of fun x y => D.presentation.block x y ^ u.val.val)
        (Matrix.of fun x y => D.presentation.block x y ^ (nativeSourceOne (phasePeriod := phasePeriod) C.large).val.val)
        f)) :=
      ‹Fintype (FieldReaderClass (rightRequestedRows DR.control.conjugate f u.val
        (nativeSourceOne (phasePeriod := phasePeriod) C.large).val))›
    exact fieldEnvelope_ownSlide D.presentation.field.complexEmbedding DR.control.conjugate DR.control.compatible
      (Matrix.of fun x y => D.presentation.block x y ^ u.val.val)
      (Matrix.of fun x y => D.presentation.block x y ^ (nativeSourceOne (phasePeriod := phasePeriod) C.large).val.val)
      f positive chart bank own contained
      (leftChargedCycleMatrix D.presentation.field.complexEmbedding u.val
        (nativeSourceOne (phasePeriod := phasePeriod) C.large).val)
      (fun z x => leftChargedCycleMatrix_block_powers _ _ _ z x) leftBlocks z y
  have adj := passageBlock_adjoint_slide fl.packet.left.operator (restrictProbePassage K Qf) (bankᴴ * V)
    fl.packet.left.blocks.hermitian leftBlocks.hermitian slideL
  have result := decoder_envelope_opposite _ _ (C.packetAt DL.control tag).val.left.operator
    (restrictProbePassage K Qf) fl.packet.left.operator (bankᴴ * V) square adj
  rw [columnDecoder_eq]
  exact result

/-- **The own root square of the column datum** (Section 14), the packet identity of
`fieldDecoderSquares_of_data` at the shore `R`: `e_j^* k' p^Z_(j i) = [i = j] e_i^* k'`. -/
theorem columnDatum_own (r : Fin period) (u : NativeSourceUnit period phasePeriod)
    (h : (nativeSourceOne (phasePeriod := phasePeriod) C.large).val.val ≡ 2 * r.val + u.val.val [MOD period])
    {x : DL.Label} (fl : E.ColumnFieldLetter x u) {rows : Fin q → Fin q × Fin q → D.presentation.field.K}
    {mass : ℕ} (chart : FieldReaderClassChart DR.control.conjugate rows mass) [Fintype (FieldReaderClass rows)]
    (positive : 0 < mass)
    (contained : L.carriedAtomProbeChart x.selected.representative DL.root *
        (L.carriedAtomProbeChart x.selected.representative DL.root)ᴴ *
          fieldRangeInclusion D.presentation.field.complexEmbedding rows mass =
        fieldRangeInclusion D.presentation.field.complexEmbedding rows mass)
    (rightUnitary : (restrictProbePassage (fieldRangeInclusion D.presentation.field.complexEmbedding rows mass)
        (mixedProbePassage (checkerboardSourceCrossing (C.source DL.control u).matrix)
          (checkerboardSourceCrossing (C.source DL.control (nativeSourceOne C.large)).matrix)))ᴴ *
      restrictProbePassage (fieldRangeInclusion D.presentation.field.complexEmbedding rows mass)
        (mixedProbePassage (checkerboardSourceCrossing (C.source DL.control u).matrix)
          (checkerboardSourceCrossing (C.source DL.control (nativeSourceOne C.large)).matrix)) = 1)
    (ownField : ∀ a i, passageBlock (restrictProbePassage (fieldRangeInclusion D.presentation.field.complexEmbedding
        rows mass) (mixedProbePassage (checkerboardSourceCrossing (C.source DL.control u).matrix)
          (checkerboardSourceCrossing (C.source DL.control (nativeSourceOne C.large)).matrix))) a i *ᵥ
        (fieldClassInclusion chart D.presentation.field.complexEmbedding)ᴴ.col i =
      if a = i then (fieldClassInclusion chart D.presentation.field.complexEmbedding)ᴴ.col i else 0)
    (j i : Fin q) :
    (E.columnDatum r u h fl chart positive contained).decoder j ᵥ*
        passageBlock (packetPassage (E.columnDatum r u h fl chart positive contained).packet.packet true).operator j i =
      if i = j then (E.columnDatum r u h fl chart positive contained).decoder i else 0 :=
  decoderRows_own_of_columns _ (packetPassage (E.columnPacket r u h fl).packet true).blocks
    (E.columnDecoder r u h fl chart)
    (E.columnDecoder_ownColumns r u h fl chart positive contained rightUnitary ownField) j i

/-- The crossing entries of the table read the adjoint crossing at the source one. -/
theorem star_crossingEntry_read (x y c f : Fin q) :
    E.K.complexEmbedding (star (crossingEntry E.H x.val y.val c.val f.val)) =
      (checkerboardSourceCrossing (C.source DL.control (nativeSourceOne C.large)).matrix)ᴴ (c, f) (x, y) := by
  rw [E.mirrorCrossing_map c f x y]
  rw [show checkerboardSourceCrossing ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control).matrix =
      (checkerboardSourceCrossing (C.source DL.control (nativeSourceOne C.large)).matrix)ᴴ from
    checkerboardSourceCrossing_conjTranspose _]

/-- **The opposite square of the column datum** (Lemmas 14.7, 14.13 and 14.21), the packet identity of
`fieldDecoderSquares_of_data` at the shore `R`: `Σ_y s_1^*(c, f; x, y) e_y^* k' = e_c^* k' q^Z_(f x)`. -/
theorem columnDatum_oppositeR (r : Fin period) (u : NativeSourceUnit period phasePeriod)
    (h : (nativeSourceOne (phasePeriod := phasePeriod) C.large).val.val ≡ 2 * r.val + u.val.val [MOD period])
    {x : DL.Label} (fl : E.ColumnFieldLetter x u) (f : Fin q → D.presentation.field.K) {mass : ℕ}
    (chart : FieldReaderClassChart DR.control.conjugate (rightRequestedRows DR.control.conjugate f u.val
      (nativeSourceOne (phasePeriod := phasePeriod) C.large).val) mass)
    [Fintype (FieldReaderClass (rightRequestedRows DR.control.conjugate f u.val
      (nativeSourceOne (phasePeriod := phasePeriod) C.large).val))]
    (positive : 0 < mass)
    (contained : L.carriedAtomProbeChart x.selected.representative DL.root *
        (L.carriedAtomProbeChart x.selected.representative DL.root)ᴴ *
          fieldRangeInclusion D.presentation.field.complexEmbedding (rightRequestedRows DR.control.conjugate f u.val
            (nativeSourceOne (phasePeriod := phasePeriod) C.large).val) mass =
        fieldRangeInclusion D.presentation.field.complexEmbedding (rightRequestedRows DR.control.conjugate f u.val
          (nativeSourceOne (phasePeriod := phasePeriod) C.large).val) mass)
    (leftBlocks : CheckerboardBlockProjections (restrictProbePassage
      (fieldClassInclusion chart D.presentation.field.complexEmbedding)
      ((q : ℂ)⁻¹ • leftChargedCycleMatrix D.presentation.field.complexEmbedding u.val
        (nativeSourceOne (phasePeriod := phasePeriod) C.large).val)))
    (y₀ f₀ c₀ : Fin q) :
    ∑ y : Fin q, E.K.complexEmbedding (star (crossingEntry E.H y₀.val y.val c₀.val f₀.val)) •
        (E.columnDatum r u h fl chart positive contained).decoder y =
      (E.columnDatum r u h fl chart positive contained).decoder c₀ ᵥ*
        passageBlock (packetPassage (E.columnDatum r u h fl chart positive contained).packet.packet false).operator
          f₀ y₀ := by
  simp only [star_crossingEntry_read]
  exact decoderRows_opposite_of_square _ (E.columnDecoder r u h fl chart) _
    (E.columnDecoder_opposite r u h fl f chart positive contained leftBlocks) y₀ f₀ c₀

open scoped Classical in
/-- **The decoder datum of a column vertex exists with its two squares** (Lemmas 14.13 and 14.21): for a
right field `mark` of state charge `2r`, decoded at the units `(u, 1)` with `1 ≡ 2r + u`, some current `x` of
`Bank_L` contains the class range of the field (Lemma 14.13), and the decoder datum on `Z_in` = (the carry of power `r`
on `1 → u`, the field current `x` on `u → 1`) has the own root square for `A_R` and the opposite square for `A_L`,
the two packet identities of `fieldDecoderSquares_of_data`. -/
theorem exists_columnDatum (divides : phasePeriod ∣ period) (r : Fin period) (u : NativeSourceUnit period phasePeriod)
    (h : (nativeSourceOne (phasePeriod := phasePeriod) C.large).val.val ≡ 2 * r.val + u.val.val [MOD period])
    (mark : Fin D.presentation.rightFields.length)
    [Fintype (FieldReaderClass (rightRequestedRows DR.control.conjugate (D.presentation.rightFields.get mark) u.val
      (nativeSourceOne (phasePeriod := phasePeriod) C.large).val))]
    (markCharge : D.residuePalette.right_grade mark + 2 * r.val ≡ 0 [MOD D.residuePalette.rightOrder])
    (live : ∃ a, D.presentation.rightFields.get mark a ≠ 0) :
    ∃ (x : DL.Label) (chart : FieldReaderClassChart DR.control.conjugate (rightRequestedRows DR.control.conjugate
        (D.presentation.rightFields.get mark) u.val (nativeSourceOne (phasePeriod := phasePeriod) C.large).val)
          (Finset.card (Finset.filter (fun k : Fin q => D.presentation.rightFields.get mark k ≠ 0) Finset.univ)))
      (positive : 0 < Finset.card (Finset.filter (fun k : Fin q => D.presentation.rightFields.get mark k ≠ 0)
        Finset.univ))
      (contained : L.carriedAtomProbeChart x.selected.representative DL.root *
        (L.carriedAtomProbeChart x.selected.representative DL.root)ᴴ *
          fieldRangeInclusion D.presentation.field.complexEmbedding (rightRequestedRows DR.control.conjugate
            (D.presentation.rightFields.get mark) u.val (nativeSourceOne (phasePeriod := phasePeriod) C.large).val)
            (Finset.card (Finset.filter (fun k : Fin q => D.presentation.rightFields.get mark k ≠ 0) Finset.univ)) =
        fieldRangeInclusion D.presentation.field.complexEmbedding (rightRequestedRows DR.control.conjugate
          (D.presentation.rightFields.get mark) u.val (nativeSourceOne (phasePeriod := phasePeriod) C.large).val)
          (Finset.card (Finset.filter (fun k : Fin q => D.presentation.rightFields.get mark k ≠ 0) Finset.univ))),
      (∀ j i : Fin q,
        (E.columnDatum r u h (E.columnFieldLetter x u) chart positive contained).decoder j ᵥ*
          passageBlock (packetPassage (E.columnDatum r u h (E.columnFieldLetter x u) chart positive
            contained).packet.packet true).operator j i =
        if i = j then (E.columnDatum r u h (E.columnFieldLetter x u) chart positive contained).decoder i else 0) ∧
      ∀ y₀ f₀ c₀ : Fin q,
        ∑ y : Fin q, E.K.complexEmbedding (star (crossingEntry E.H y₀.val y.val c₀.val f₀.val)) •
          (E.columnDatum r u h (E.columnFieldLetter x u) chart positive contained).decoder y =
        (E.columnDatum r u h (E.columnFieldLetter x u) chart positive contained).decoder c₀ ᵥ*
          passageBlock (packetPassage (E.columnDatum r u h (E.columnFieldLetter x u) chart positive
            contained).packet.packet false).operator f₀ y₀ := by
  have charge : u.val.val + 2 * r.val ≡ (nativeSourceOne (phasePeriod := phasePeriod) C.large).val.val
      [MOD period] := by
    rw [Nat.add_comm]
    exact h.symm
  have readSource (v : NativeSourceUnit period phasePeriod) :
      (C.source DL.control v).matrix = leftPowerSourceMatrix D.presentation.field.complexEmbedding v.val.val := rfl
  have edge (a b : Fin q) :
      D.presentation.block a b ^ (DR.control.mirror.period - 1) = DR.control.conjugate (D.presentation.block a b) :=
    D.presentation.field.complexEmbedding.injective ((DR.control.edge a b).trans (DR.control.compatible _).symm)
  have left (m : Fin D.presentation.leftFields.length) (a : Fin q) :
      D.presentation.leftFields.get (DR.control.mirror.leftLabel m) a =
        DR.control.conjugate (D.presentation.leftFields.get m a) :=
    D.presentation.field.complexEmbedding.injective ((DR.control.left m a).trans (DR.control.compatible _).symm)
  have right (m : Fin D.presentation.rightFields.length) (b : Fin q) :
      D.presentation.rightFields.get (DR.control.mirror.rightLabel m) b =
        DR.control.conjugate (D.presentation.rightFields.get m b) :=
    D.presentation.field.complexEmbedding.injective ((DR.control.right m b).trans (DR.control.compatible _).symm)
  have support (a : Fin q) (nonzero : D.presentation.rightFields.get mark a ≠ 0) :
      ‖D.presentation.field.complexEmbedding (D.presentation.rightFields.get mark a)‖ = 1 := by
    obtain ⟨n, wide, _, _, _, _, known⟩ := D.exists_commonFramedFieldPeriod
    have root := (known mark a).resolve_left nonzero
    exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, root, map_one]) (by omega)
  have finiteField : (ResidueBoundaryGadget.rays D.residuePalette
      (operatorContour FieldReaderCycle.rightControl FieldReaderCycle.rightControl)).Finite := by
    have same : operatorContour FieldReaderCycle.rightControl FieldReaderCycle.rightControl =
        (fun _ : Fin 2 => true) := by
      funext a
      fin_cases a <;> rfl
    rw [same]
    exact C.finiteR
  have periodPositive : 0 < period := Nat.zero_lt_of_lt C.large
  obtain ⟨-, chart, Y, -, -, -, -, leftY, rightY, -, ownY⟩ := D.exists_placedSelectedFieldPacket DL.control DR.control
    (C.source DL.control) u (nativeSourceOne C.large) u.val (nativeSourceOne (phasePeriod := phasePeriod) C.large).val
    (readSource _) (readSource _) DR.control.conjugate DR.control.mirror mark C.positive C.phasePositive periodPositive
    divides C.leftDivides C.rightDivides DR.control.compatible edge left right C.hadamard C.phaseTorsion u.property
    (nativeSourceOne (phasePeriod := phasePeriod) C.large).property (2 * r.val) markCharge charge live support
    finiteField C.finiteL C.finitePower (Or.inl DL.finiteHost)
  obtain ⟨x, contained, -⟩ := D.selectedField_bankMember DL.control DR.control (C.source DL.control) u
    (nativeSourceOne C.large) u.val (nativeSourceOne (phasePeriod := phasePeriod) C.large).val
    (readSource _) (readSource _) DR.control.conjugate DR.control.mirror mark C.positive C.phasePositive periodPositive
    divides C.leftDivides C.rightDivides DR.control.compatible edge left right C.hadamard C.phaseTorsion u.property
    (nativeSourceOne (phasePeriod := phasePeriod) C.large).property (2 * r.val) markCharge charge live support
    finiteField C.finiteL DL (Or.inl DL.finiteHost)
  have positive : 0 < Finset.card (Finset.filter (fun k : Fin q => D.presentation.rightFields.get mark k ≠ 0)
      Finset.univ) := by
    obtain ⟨i, hi⟩ := live
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have leftBlocks := Y.left.blocks
  rw [leftY] at leftBlocks
  have rightUnitary := Y.right.unitary.1
  rw [rightY] at rightUnitary
  have ownField : ∀ a i, passageBlock (restrictProbePassage (fieldRangeInclusion D.presentation.field.complexEmbedding
      (rightRequestedRows DR.control.conjugate (D.presentation.rightFields.get mark) u.val
        (nativeSourceOne (phasePeriod := phasePeriod) C.large).val)
      (Finset.card (Finset.filter (fun k : Fin q => D.presentation.rightFields.get mark k ≠ 0) Finset.univ)))
      (mixedProbePassage (checkerboardSourceCrossing (C.source DL.control u).matrix)
        (checkerboardSourceCrossing (C.source DL.control (nativeSourceOne C.large)).matrix))) a i *ᵥ
        (fieldClassInclusion chart D.presentation.field.complexEmbedding)ᴴ.col i =
      if a = i then (fieldClassInclusion chart D.presentation.field.complexEmbedding)ᴴ.col i else 0 := by
    intro a i
    have verification : poweredRightVerification (fieldClassInclusion chart D.presentation.field.complexEmbedding) i =
        (fieldClassInclusion chart D.presentation.field.complexEmbedding)ᴴ.col i := by
      funext j
      simp [poweredRightVerification, Matrix.mulVec_apply, dotProduct, Pi.single_apply]
    have matched := ownY a i
    rw [rightY, verification] at matched
    exact matched
  exact ⟨x, chart, positive, contained,
    E.columnDatum_own r u h (E.columnFieldLetter x u) chart positive contained rightUnitary ownField,
    E.columnDatum_oppositeR r u h (E.columnFieldLetter x u) _ chart positive contained leftBlocks⟩

end EvenTableLetters

end SymPlGH.Record.Direct
