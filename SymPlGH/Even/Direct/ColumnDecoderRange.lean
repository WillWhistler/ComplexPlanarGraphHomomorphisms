module

public import SymPlGH.Even.Direct.ColumnReaderGadget
public import SymPlGH.Even.Direct.Even.EvenFieldDecoderPlaced
public import SymPlGH.Even.Direct.FieldClassReindex

@[expose] public section

attribute [local simp] Function.swap

/-!
# The column decoder is placed on the ranges

Lemmas 14.13, 14.20 and 14.21. Reading the field
current of the blocks `(A, B)` with its two left colours exchanged gives the field current of the conjugate blocks in
the exchanged order (`transposedRows_fieldCurrentHost`); for powers of the block this exchanges and negates the two
exponents (`transposedRows_rightRequestedRows`). The native column reader gadget (`exists_columnReaderGadget`) reads
the field rows of its exponents in the port order of the reader, the order of the bank exchanged. Taken at the
negated exchanged exponents `(-1, -u)` of a column vertex with the units `(u, 1)`, it therefore reads the field rows
of the vertex in the order of the bank: it realizes the column decoder datum itself, and that datum is placed on the
ranges of its input word and of the strand `A_R` (`EvenTableInputs.columnDatumRange`), the input of
`fieldDecodersActual_of_data` at a column vertex.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Envelope
open scoped BigOperators Matrix

/-- A placed gadget read on equal input words and currents. -/
def _root_.SymPlGH.TwoSorted.MarkedRectangularOperator.recastInputs {l r n m : ℕ} {P : Presentation l r}
    {R : ResiduePalette P} {u u' : Fin n → Bool} {v : Fin m → Bool} {p p' : Fin n → R.PortCurrent}
    {s : Fin m → R.PortCurrent} (G : MarkedRectangularOperator R u v p s) (hu : u = u') (hp : p = p') :
    MarkedRectangularOperator R u' v p' s := by
  subst hu hp
  exact G

/-- Recasting the inputs of a marked rectangular operator keeps its table. -/
theorem _root_.SymPlGH.TwoSorted.MarkedRectangularOperator.table_recastInputs {l r n m : ℕ} {P : Presentation l r}
    {R : ResiduePalette P} {u u' : Fin n → Bool} {v : Fin m → Bool} {p p' : Fin n → R.PortCurrent}
    {s : Fin m → R.PortCurrent} (G : MarkedRectangularOperator R u v p s) (hu : u = u') (hp : p = p') :
    (G.recastInputs hu hp).table = G.table := by
  subst hu hp
  rfl

/-- The rows of a field reader with the two left colours exchanged. -/
def transposedRows {q : ℕ} {K : Type} (V : Fin q → Fin q × Fin q → K) : Fin q → Fin q × Fin q → K :=
  fun c p => V c p.swap

/-- Transposing the rows twice gives them back. -/
theorem transposedRows_transposedRows {q : ℕ} {K : Type} (V : Fin q → Fin q × Fin q → K) :
    transposedRows (transposedRows V) = V := by
  funext c p
  simp [transposedRows]

section Mirror

variable {q : ℕ} {P : Presentation q q} (conj : P.field.K →+* P.field.K)
  (compatible : ∀ z, P.field.complexEmbedding (conj z) = star (P.field.complexEmbedding z))

include compatible in
/-- Conjugating twice is the identity. -/
theorem conj_conj_of_compatible (z : P.field.K) : conj (conj z) = z :=
  P.field.complexEmbedding.injective (by rw [compatible, compatible, star_star])

include compatible in
/-- **The negated exponent conjugates the block** (Lemma 14.13): at a period of the blocks, the power of the negated
exponent is the conjugate power. -/
theorem block_pow_negate {period : ℕ} (torsion : ∀ i j, P.block i j ^ period = 1) (a : Fin period) (i j : Fin q) :
    P.block i j ^ ((period - a.val) % period) = conj (P.block i j ^ a.val) := by
  have hp : 0 < period := Nat.zero_le _ |>.trans_lt a.isLt
  have sum : ((period - a.val) % period + a.val) % period = 0 := by
    rw [Nat.mod_add_mod, Nat.sub_add_cancel a.isLt.le, Nat.mod_self]
  have one : P.block i j ^ ((period - a.val) % period) * P.block i j ^ a.val = 1 := by
    rw [← pow_add, ← Nat.mod_add_div ((period - a.val) % period + a.val) period, sum, zero_add, pow_mul,
      torsion, one_pow]
  have w1 : ‖P.field.complexEmbedding (P.block i j ^ a.val)‖ = 1 := by
    apply Complex.norm_eq_one_of_pow_eq_one (n := period) _ hp.ne'
    rw [← map_pow, ← pow_mul, mul_comm, pow_mul, torsion, one_pow, map_one]
  have two : conj (P.block i j ^ a.val) * P.block i j ^ a.val = 1 := by
    apply P.field.complexEmbedding.injective
    rw [map_mul, compatible, map_one, Complex.star_def, Complex.conj_mul', w1]
    simp
  rw [eq_inv_of_mul_eq_one_left one, eq_inv_of_mul_eq_one_left two]

end Mirror

section Transpose

variable {q : ℕ} {P : Presentation q q}

/-- **The field current read with its two left colours exchanged** (Lemma 14.13): it is the field current of the
conjugate blocks in the exchanged order. -/
theorem transposedRows_fieldCurrentHost (conj : P.field.K →+* P.field.K) (cc : ∀ z, conj (conj z) = z)
    (A B : Matrix (Fin q) (Fin q) P.field.K) (f : Fin q → P.field.K) :
    transposedRows (fieldCurrentHost conj A B f) = fieldCurrentHost conj (B.map conj) (A.map conj) f := by
  funext y p
  obtain ⟨x, z⟩ := p
  simp only [transposedRows, Prod.swap_prod_mk, fieldCurrentHost, fieldCurrent, fieldCycleTable, Matrix.map_apply, cc]
  have hs : ∑ k, f k * (A z k * conj (B x k)) = ∑ k, f k * (conj (B x k) * A z k) :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [hs]
  ring

/-- **Exchanging the two left colours of the field rows exchanges and conjugates the exponents** (Lemma 14.13): the
transposed rows of the exponents `(a, b)` are the rows of exponents `(a', b')` with `H^a' = conj H^b` and
`H^b' = conj H^a` entrywise, at a period of the blocks the negated exchanged exponents `(-b, -a)`. -/
theorem transposedRows_rightRequestedRows (conj : P.field.K →+* P.field.K) (cc : ∀ z, conj (conj z) = z)
    {period : ℕ} (f : Fin q → P.field.K) (a b a' b' : Fin period)
    (ha : ∀ i j, P.block i j ^ a'.val = conj (P.block i j ^ b.val))
    (hb : ∀ i j, P.block i j ^ b'.val = conj (P.block i j ^ a.val)) :
    transposedRows (rightRequestedRows conj f a b) = rightRequestedRows conj f a' b' := by
  unfold rightRequestedRows
  rw [transposedRows_fieldCurrentHost conj cc]
  have e1 : (Matrix.of fun x y => P.block x y ^ b.val).map conj = Matrix.of fun x y => P.block x y ^ a'.val := by
    ext i j
    simp [ha]
  have e2 : (Matrix.of fun x y => P.block x y ^ a.val).map conj = Matrix.of fun x y => P.block x y ^ b'.val := by
    ext i j
    simp [hb]
  rw [e1, e2]

end Transpose

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

/-- The negated exponent of a source unit. -/
def negatedExponent (a : Fin period) : Fin period :=
  ⟨(period - a.val) % period, Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt a.isLt)⟩

omit [Nonempty (Fin q)] in
/-- The current condition of the reader at the negated exchanged exponents of a column vertex: with `1 ≡ 2r + u`,
`-1 + 2r ≡ -u`. -/
theorem negatedExponent_difference (r : Fin period) (one u : Fin period)
    (h : one.val ≡ 2 * r.val + u.val [MOD period]) :
    (negatedExponent one).val + 2 * r.val ≡ (negatedExponent u).val [MOD period] := by
  rw [← ZMod.natCast_eq_natCast_iff] at h ⊢
  simp only [negatedExponent]
  rw [Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_sub one.isLt.le, Nat.cast_sub u.isLt.le,
    ZMod.natCast_self, Nat.cast_mul]
  push_cast at h
  linear_combination -h

omit [Nonempty (Fin q)] in
/-- The field degree of the negated exchanged exponents is the field degree of the exponents, modulo the period. -/
theorem fieldDegree_negatedExponent (a b : Fin period) :
    fieldDegree (negatedExponent b) (negatedExponent a) % period = fieldDegree a b % period := by
  have key : fieldDegree (negatedExponent b) (negatedExponent a) ≡ fieldDegree a b [MOD period] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp only [fieldDegree, negatedExponent]
    have hb : (period - b.val) % period ≤ period := (Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt b.isLt)).le
    have ha : (period - a.val) % period ≤ period := (Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt a.isLt)).le
    simp only [Nat.cast_add, Nat.cast_sub ha, Nat.cast_sub a.isLt.le, Nat.cast_sub b.isLt.le, ZMod.natCast_mod,
      ZMod.natCast_self]
    ring
  exact key

namespace EvenTableInputs

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  (I : EvenTableInputs E St Cat)

/-- **The column decoder is placed on the ranges** (Lemmas 14.13, 14.20 and 14.21): at a column vertex with the
carry `columnCarry r u h` (on the path `1 → u`), the field current `fl` and a right field `mark` read at the units
`(u, 1)`, the column decoder datum is placed on the ranges of its input word and of `A_R`. The native column reader
gadget is taken at the negated exchanged exponents `(-1, -u)`, where it reads the field rows of the vertex in the order
of the bank (`transposedRows_rightRequestedRows`). -/
theorem columnDatumRange (FD : I.FieldDecoderSquares) (typing : RouteTyping) (r : Fin period)
    (u : NativeSourceUnit period phasePeriod)
    (h : (nativeSourceOne (phasePeriod := phasePeriod) C.large).val.val ≡ 2 * r.val + u.val.val [MOD period])
    {x : DL.Label} (fl : E.ColumnFieldLetter x u) (mark : Fin D.presentation.rightFields.length)
    (grade : fieldDegree u.val (nativeSourceOne (phasePeriod := phasePeriod) C.large).val % period ≡
      D.residuePalette.right_grade mark [MOD D.residuePalette.rightOrder])
    {mass : ℕ} (chart : FieldReaderClassChart DR.control.conjugate
      (rightRequestedRows DR.control.conjugate (D.presentation.rightFields.get mark) u.val
        (nativeSourceOne (phasePeriod := phasePeriod) C.large).val) mass)
    [Fintype (FieldReaderClass (rightRequestedRows DR.control.conjugate (D.presentation.rightFields.get mark) u.val
        (nativeSourceOne (phasePeriod := phasePeriod) C.large).val))]
    (positive : 0 < mass)
    (contained : L.carriedAtomProbeChart x.selected.representative DL.root *
        (L.carriedAtomProbeChart x.selected.representative DL.root)ᴴ *
          fieldRangeInclusion D.presentation.field.complexEmbedding (rightRequestedRows DR.control.conjugate
            (D.presentation.rightFields.get mark) u.val (nativeSourceOne (phasePeriod := phasePeriod) C.large).val)
            mass =
        fieldRangeInclusion D.presentation.field.complexEmbedding (rightRequestedRows DR.control.conjugate
          (D.presentation.rightFields.get mark) u.val (nativeSourceOne (phasePeriod := phasePeriod) C.large).val)
          mass) :
    RangeMap D.residuePalette E.ι (tableRailFine (I.replayTable FD typing).L E.fine)
      (tableRailEmbed (I.replayTable FD typing).L E.embed)
      (tableRailCurrent D.residuePalette (I.replayTable FD typing).L E.current) (I.replayTable FD typing).alphabet.dim
      (E.columnDatum r u h fl chart positive contained).word [((I.replayTable FD typing).L.strand true, false)]
      (fun o i => (E.columnDatum r u h fl chart positive contained).entry (i.reverse ++ o)) := by
  classical
  set one := nativeSourceOne (phasePeriod := phasePeriod) C.large with hone
  set f := D.presentation.rightFields.get mark with hf
  set conj := DR.control.conjugate with hconj
  have cc : ∀ z, conj (conj z) = z := conj_conj_of_compatible conj DR.control.compatible
  set a' := negatedExponent one.val with ha'
  set b' := negatedExponent u.val with hb'
  have hpa : ∀ i j, D.presentation.block i j ^ a'.val = conj (D.presentation.block i j ^ one.val.val) :=
    block_pow_negate conj DR.control.compatible C.torsion one.val
  have hpb : ∀ i j, D.presentation.block i j ^ b'.val = conj (D.presentation.block i j ^ u.val.val) :=
    block_pow_negate conj DR.control.compatible C.torsion u.val
  have hrows : transposedRows (rightRequestedRows conj f u.val one.val) = rightRequestedRows conj f a' b' :=
    transposedRows_rightRequestedRows conj cc f u.val one.val a' b' hpa hpb
  have hread : transposedRows (rightRequestedRows conj f a' b') = rightRequestedRows conj f u.val one.val := by
    rw [← hrows, transposedRows_transposedRows]
  have difference : a'.val + 2 * (columnCarry C.large r u h).power.val ≡ b'.val [MOD period] :=
    negatedExponent_difference r one.val u.val h
  have grade' : fieldDegree a' b' % period ≡ D.residuePalette.right_grade mark [MOD D.residuePalette.rightOrder] := by
    rw [ha', hb', fieldDegree_negatedExponent]
    exact grade
  have : CharZero D.presentation.field.K := Algebra.charZero_of_charZero ℚ _
  have chart' : FieldReaderClassChart conj (rightRequestedRows conj f a' b') mass := by
    rw [← hrows]
    exact chart.reindex positive (Equiv.prodComm _ _)
  have : Fintype (FieldReaderClass (rightRequestedRows conj f a' b')) := Fintype.ofFinite _
  obtain ⟨B, c, hc, hB⟩ := exists_columnReaderGadget DL C (columnCarry C.large r u h) a' b' difference mark grade'
    chart' positive
  have hw : Fin.append (fun _ : Fin 1 => true) leftOutputs = (E.columnPacket r u h fl).word := by
    funext i
    fin_cases i <;> rfl
  have hp : Fin.append (fun _ : Fin 1 =>
      -((2 * (columnCarry C.large r u h).power.val : ℕ) : D.residuePalette.PortCurrent)) 0 =
      (E.columnPacket r u h fl).currents := by
    funext i
    fin_cases i <;> rfl
  have hplace : ∀ x y, columnReaderPlaced DL C (columnCarry C.large r u h) (rightRequestedRows conj f a' b') x y =
      columnPlaced DL C (columnCarry C.large r u h) (rightRequestedRows conj f u.val one.val) x y := by
    intro x y
    rw [columnReaderPlaced_eq_columnPlaced]
    exact congrArg (fun V => columnPlaced DL C (columnCarry C.large r u h) V x y) hread
  exact I.placedRange_of_gadget FD typing _ _ (E.columnPacket r u h fl) _ _ _ true (B.recastInputs hw hp) c hc
    fun x y => (congrFun (congrFun (table_recastInputs B hw hp) (fun _ => strandColour true x)) y).trans
      ((hB x y).trans (congrArg (c * ·) (hplace x y)))

end EvenTableInputs

end SymPlGH.Record.Direct
