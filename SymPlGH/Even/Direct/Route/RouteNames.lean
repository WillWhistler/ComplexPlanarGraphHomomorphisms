module

public import SymPlGH.Even.Direct.VariantNames
public import SymPlGH.Even.Direct.EntrancePointedExchanges
public import SymPlGH.Even.Direct.BankOwnCodeProbe
public import SymPlGH.Even.Direct.Even.EvenTableLetters

/-!
# The roots of the pointed codes of the route datum

Corollary 13.8 and Lemma 13.23 (Section 13: the
vacuum point is passed literally), Section 14.

The names of the route datum are read by the pointed codes at their roots. A point of a code whose column passes every
exchange onto the exchanged column is passed literally by every exchange (`pointFlips_of_column`): the exchanges are
unitary, so the row of the exchanged column is the exchanged row. With the pointed entrance exchanges the roots of
`Q_R` and `Q_L` are passed literally in the entrance family (`entranceFlipsR`, `entranceFlipsL`) and in the local
family (`localFlipsR`, `localFlipsL`). The probes of the pointed codes through their own strands are their own
rectangles, whose vacuum rows read the atoms (`localProbeL_vacuum`, `localProbeR_vacuum`).

The carrier of a letter is read in the chart of the packet of its key; the change from that chart to the coordinates of
the letter (`letterChange`) is unitary (`letterChange_iso`, `letterChange_coiso`): the coordinates of the letter are an
isometry onto the range of the packet.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator FieldReaderCycle
open scoped Matrix

/-- **A point whose column passes every exchange onto the exchanged column is passed literally** (Lemma 13.19): the
exchanges being unitary, the row of the exchanged column is the exchanged row. -/
theorem pointFlips_of_column {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (p : F.X s)
    (col : ∀ t (a : F.X t), F.cross t s *ᵥ (Pi.single (a, p) 1 : F.X t × F.X s → ℂ) = Pi.single (p, a) 1) :
    F.PointFlips s p := by
  intro t a i
  have h : (F.cross t s)ᴴ *ᵥ (Pi.single (p, a) 1 : F.X s × F.X t → ℂ) = Pi.single (a, p) 1 := by
    rw [← col t a, Matrix.mulVec_mulVec, (F.unitary t s).1, Matrix.one_mulVec]
  have hi : (F.cross t s)ᴴ i (p, a) = (Pi.single (a, p) 1 : F.X t × F.X s → ℂ) i := by
    have := congrFun h i
    rwa [Matrix.mulVec_single_one] at this
  rw [Matrix.conjTranspose_apply] at hi
  have e := congrArg star hi
  rw [star_star] at e
  rw [e]
  by_cases hia : i = (a, p)
  · subst hia
    simp
  · simp [hia]

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (ex : ∀ s t : EntranceCode, NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
      (entranceCodeWord s) (entranceCodeWord t) (entranceCodeChart D DL DR C s) (entranceCodeChart D DL DR C t))
  (opposite : ∀ s t, (ex t s).exchange = (ex s t).exchangeᴴ)
  (fixes : ∀ s, (ex s s).exchange * copyMatrix (EntranceCodeType D (L := L) (T := T) DR s) =
    copyMatrix (EntranceCodeType D (L := L) (T := T) DR s))
  (probes : ∀ c, Nonempty (NativeProbePlacement D.residuePalette (FieldReaderCycle.rightCarryColour q q)
    D.presentation.field.complexEmbedding true (entranceCodeWord c) (entranceCodeChart D DL DR C c)))
  (M : MarkedMirrorPlacement D.residuePalette)
  (edge : ∀ i j, D.presentation.field.complexEmbedding (D.presentation.block i j ^ (M.period - 1)) =
    star (D.presentation.field.complexEmbedding (D.presentation.block i j)))
  (left : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.leftFields.get (M.leftLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get i a)))
  (right : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.rightFields.get (M.rightLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get i a)))
  (conjK : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ z, D.presentation.field.complexEmbedding (conjK z) = star (D.presentation.field.complexEmbedding z))
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)

/-- **The root of `Q_R` is passed literally by every entrance exchange** (for Lemma 14.32). -/
theorem entranceFlipsR
    (colR : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .right).exchange *ᵥ (Pi.single (a, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .right → ℂ) =
      Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), a) 1) :
    (exchangeCodes D (entranceExchangeFamily D DL DR C ex opposite fixes probes) M edge left right conjK keep
      finite).PointFlips .right DR.root :=
  pointFlips_of_column _ _ _ colR

/-- **The root of `Q_L` is passed literally by every entrance exchange** (for Lemma 14.32). -/
theorem entranceFlipsL
    (colL : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .left).exchange *ᵥ (Pi.single (a, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .left → ℂ) =
      Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), a) 1) :
    (exchangeCodes D (entranceExchangeFamily D DL DR C ex opposite fixes probes) M edge left right conjK keep
      finite).PointFlips .left DL.root :=
  pointFlips_of_column _ _ _ colL

variable [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The root of `Q_R` is passed literally in the local family** (for Lemma 14.32): the local exchanges are the
entrance exchanges of the underlying codes. -/
theorem localFlipsR
    (colR : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .right).exchange *ᵥ (Pi.single (a, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .right → ℂ) =
      Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), a) 1) :
    (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).PointFlips (.inr true)
      DR.root :=
  pointFlips_comapExchange D (entranceExchangeFamily D DL DR C ex opposite fixes probes) LocalCode.forget M edge left
    right conjK keep finite (entranceFlipsR D DL DR C ex opposite fixes probes M edge left right conjK keep finite colR)

/-- **The root of `Q_L` is passed literally in the local family** (for Lemma 14.32). -/
theorem localFlipsL
    (colL : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .left).exchange *ᵥ (Pi.single (a, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .left → ℂ) =
      Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), a) 1) :
    (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).PointFlips (.inr false)
      DL.root :=
  pointFlips_comapExchange D (entranceExchangeFamily D DL DR C ex opposite fixes probes) LocalCode.forget M edge left
    right conjK keep finite (entranceFlipsL D DL DR C ex opposite fixes probes M edge left right conjK keep finite colL)

variable (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root =
  balancedCopyScale n)

/-- **The vacuum row of `Q_L` through `A_L` reads the atoms** (for Lemma 14.32): the probe of `Q_L` is its
own rectangle. -/
theorem localProbeL_vacuum (a : Fin L.split.blockCount) :
    passageBlock (localProbeL D DL DR C ex opposite fixes probes fixed (.inr false)).passage DL.root a =
      L.split.codeAtom a := by
  obtain ⟨V, hV, hrow⟩ := D.exists_ownCodeProbe_left DL DR C fixed
  have hp : (localProbeL D DL DR C ex opposite fixes probes fixed (.inr false)).passage = V.passage := by
    rw [hV]
    exact tableProbeL_passage D DL DR C fixed _ .left
  rw [hp]
  exact hrow a

/-- **The vacuum row of `Q_R` through `A_R` reads the atoms** (for Lemma 14.32). -/
theorem localProbeR_vacuum (a : Fin T.split.blockCount) :
    passageBlock (localProbeR D DL DR C ex opposite fixes probes fixed (.inr true)).passage DR.root a =
      T.split.codeAtom a := by
  obtain ⟨V, hV, hrow⟩ := D.exists_ownCodeProbe_right DL DR C fixed
  have hp : (localProbeR D DL DR C ex opposite fixes probes fixed (.inr true)).passage = V.passage := by
    rw [hV]
    exact localProbeR_passage D DL DR C ex opposite fixes probes fixed (.inr true)
  rw [hp]
  exact hrow a

/-! ## The coordinates of the letters -/

section Letters

variable {D DL DR C} (E : EvenTableLetters D DL DR C)

/-- The numbering of the coordinates of the letter of a key. -/
def letterCoordEquiv (k : EntranceTableKey D period phasePeriod DL DR) :
    Fin (E.dim (tableLetterIndex D DL DR k)) ≃ E.S k :=
  (finCongr (E.dim_index k)).trans (E.eX k).symm

/-- **The change of coordinates of a letter** (Theorem 14.1 and Lemma 13.23): from the chart of the
packet of its key to the
coordinates of the letter, numbered by the letter. -/
def letterChange (k : EntranceTableKey D period phasePeriod DL DR) :
    Matrix (Fin (E.dim (tableLetterIndex D DL DR k))) (entranceTableSegment D DL DR C k).Index ℂ :=
  ((E.J k)ᴴ * (entranceTableSegment D DL DR C k).packet.cut.chart).submatrix (letterCoordEquiv E k) id

/-- The letter change of a key is unitary. -/
theorem letterChange_unitary (k : EntranceTableKey D period phasePeriod DL DR) :
    ((E.J k)ᴴ * (entranceTableSegment D DL DR C k).packet.cut.chart)ᴴ *
        ((E.J k)ᴴ * (entranceTableSegment D DL DR C k).packet.cut.chart) = 1 ∧
      ((E.J k)ᴴ * (entranceTableSegment D DL DR C k).packet.cut.chart) *
        ((E.J k)ᴴ * (entranceTableSegment D DL DR C k).packet.cut.chart)ᴴ = 1 := by
  have hJ : (E.J k)ᴴ * E.J k = 1 := E.iso k
  have hX : (entranceTableSegment D DL DR C k).packet.cut.chartᴴ *
      (entranceTableSegment D DL DR C k).packet.cut.chart = 1 :=
    (entranceTableSegment D DL DR C k).packet.cut.isometry
  have hR := E.range k
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (E.J k),
      hR, Matrix.mul_assoc, hX, Matrix.mul_one, hX]
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (entranceTableSegment D DL DR C k).packet.cut.chart, ← hR, Matrix.mul_assoc, hJ,
      Matrix.mul_one, hJ]

/-- The change of coordinates of a letter is an isometry. -/
theorem letterChange_iso (k : EntranceTableKey D period phasePeriod DL DR) :
    (letterChange E k)ᴴ * letterChange E k = 1 := by
  rw [letterChange, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv _ _ id (letterCoordEquiv E k) id, Matrix.submatrix_id_id,
    (letterChange_unitary E k).1]

/-- The change of coordinates of a letter is a coisometry. -/
theorem letterChange_coiso (k : EntranceTableKey D period phasePeriod DL DR) :
    letterChange E k * (letterChange E k)ᴴ = 1 := by
  rw [letterChange, Matrix.conjTranspose_submatrix,
    show ((E.J k)ᴴ * (entranceTableSegment D DL DR C k).packet.cut.chart).submatrix (letterCoordEquiv E k) id *
        ((E.J k)ᴴ * (entranceTableSegment D DL DR C k).packet.cut.chart)ᴴ.submatrix id (letterCoordEquiv E k) =
      (((E.J k)ᴴ * (entranceTableSegment D DL DR C k).packet.cut.chart) *
        ((E.J k)ᴴ * (entranceTableSegment D DL DR C k).packet.cut.chart)ᴴ).submatrix (letterCoordEquiv E k)
          (letterCoordEquiv E k) from
      Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _) _,
    (letterChange_unitary E k).2, Matrix.submatrix_one_equiv]

end Letters

/-! ## The carriers of the names -/

section Names

variable {D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed}

include opposite in
/-- **The exchanges out of a pointed root move its row** (for Lemma 14.32): the exchanges into the
root moving its column,
the opposite exchanges, which are their adjoints, move the row back. -/
theorem anchor_of_column {s : EntranceCode} {p : EntranceCodeType D (L := L) (T := T) DR s}
    (col : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t s).exchange *ᵥ (Pi.single (a, p) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR s → ℂ) =
      Pi.single (p, a) 1) :
    ∀ (t : EntranceCode) (d : EntranceCodeType D (L := L) (T := T) DR t),
      (ex s t).exchange *ᵥ (Pi.single (p, d) 1 :
        EntranceCodeType D (L := L) (T := T) DR s × EntranceCodeType D (L := L) (T := T) DR t → ℂ) =
      Pi.single (d, p) 1 := by
  intro t d
  rw [opposite t s, ← col t d, Matrix.mulVec_mulVec, (ex t s).iso, Matrix.one_mulVec]

variable (E : EvenTableLetters D DL DR C)
  (colR : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .right).exchange *ᵥ (Pi.single (a, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .right → ℂ) =
      Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), a) 1)
  (colL : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .left).exchange *ᵥ (Pi.single (a, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .left → ℂ) =
      Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), a) 1)

variable (D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed) in
/-- **The carriers of the letter of a current of `Bank_L`** (for Lemma 14.32): the current read by the left
action of the atoms of `Q_L` at its root, moved to the coordinates of the letter of the key. -/
def bankLNameCarriers (x : DL.Label) (k : EntranceTableKey D period phasePeriod DL DR)
    (V : Matrix (Fin (E.dim (tableLetterIndex D DL DR k))) (Fin L.split.blockCount) ℂ) (iso : Vᴴ * V = 1)
    (coiso : V * Vᴴ = 1) :
    NameCarriers (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite)
      (E.dim (tableLetterIndex D DL DR k)) :=
  bankNameCarriers D (variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)) M edge left
    right conjK keep finite DL (localProbeL D DL DR C ex opposite fixes probes fixed) x (.inr false) (Equiv.refl _)
    DL.root (localProbeL_vacuum D DL DR C ex opposite fixes probes fixed)
    (localFlipsL D DL DR C ex opposite fixes probes M edge left right conjK keep finite colL) V iso coiso

variable (D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed) in
/-- **The carriers of the letter of a current of `Bank_R`** (for Lemma 14.32): read by the left action of
the atoms of `Q_R` at its root. -/
def bankRNameCarriers (y : DR.Label) (k : EntranceTableKey D period phasePeriod DL DR)
    (V : Matrix (Fin (E.dim (tableLetterIndex D DL DR k))) (Fin T.split.blockCount) ℂ) (iso : Vᴴ * V = 1)
    (coiso : V * Vᴴ = 1) :
    NameCarriers (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite)
      (E.dim (tableLetterIndex D DL DR k)) :=
  bankNameCarriers D (variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)) M edge left
    right conjK keep finite DR (localProbeR D DL DR C ex opposite fixes probes fixed) y (.inr true) (Equiv.refl _)
    DR.root (localProbeR_vacuum D DL DR C ex opposite fixes probes fixed)
    (localFlipsR D DL DR C ex opposite fixes probes M edge left right conjK keep finite colR) V iso coiso

variable (D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed) in
/-- **The carriers of the letter of a key** (Lemmas 13.23 and 14.24): a carry `W` read by the
class reader at the variant of the start of its tag; a current, an identity pad and a field current read by the left
action of the atoms of the pointed code of their bank at its root, a pad as the identity current of its bank (the code
cable does not see the path); each moved to the coordinates of its letter. -/
def keyNameCarriers : (k : EntranceTableKey D period phasePeriod DL DR) →
    NameCarriers (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite)
      (E.dim (tableLetterIndex D DL DR k))
  | .inl (.inl tag) =>
      localCarrierNameCarriers D DL DR C ex opposite fixes probes M edge left right conjK keep finite tag
        (anchor_of_column (opposite := opposite) colR) (anchor_of_column (opposite := opposite) colL)
        (tableProbeR D DL DR C fixed (nativeSourceOne C.large)) colR colL (sourceVariant D DL DR C tag.start)
        (letterChange E (.inl (.inl tag))) (letterChange_iso E _) (letterChange_coiso E _)
  | .inl (.inr (.inl x)) =>
      bankLNameCarriers D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed E colL x _
        (letterChange E _) (letterChange_iso E _) (letterChange_coiso E _)
  | .inl (.inr (.inr y)) =>
      bankRNameCarriers D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed E colR y _
        (letterChange E _) (letterChange_iso E _) (letterChange_coiso E _)
  | .inr (.inl (false, a, b)) =>
      bankLNameCarriers D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed E colL
        DL.identityBankLabel (.inr (.inl (false, a, b))) (letterChange E _) (letterChange_iso E _)
        (letterChange_coiso E _)
  | .inr (.inl (true, a, b)) =>
      bankRNameCarriers D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed E colR
        DR.identityBankLabel (.inr (.inl (true, a, b))) (letterChange E _) (letterChange_iso E _)
        (letterChange_coiso E _)
  | .inr (.inr (.inl (x, u))) =>
      bankLNameCarriers D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed E colL x
        (.inr (.inr (.inl (x, u)))) (letterChange E _) (letterChange_iso E _) (letterChange_coiso E _)
  | .inr (.inr (.inr (y, u))) =>
      bankRNameCarriers D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed E colR y
        (.inr (.inr (.inr (y, u)))) (letterChange E _) (letterChange_iso E _) (letterChange_coiso E _)

/-- The identity coordinates of a physical letter of dimension `q`. -/
def physicalChange {n : ℕ} (h : n = q) : Matrix (Fin n) (Fin q) ℂ :=
  (1 : Matrix (Fin q) (Fin q) ℂ).submatrix (finCongr h) id

/-- The physical change is an isometry. -/
theorem physicalChange_iso {n : ℕ} (h : n = q) : (physicalChange h)ᴴ * physicalChange h = 1 := by
  subst h
  ext i j
  simp [physicalChange, Matrix.one_apply]

/-- The physical change is a coisometry. -/
theorem physicalChange_coiso {n : ℕ} (h : n = q) : physicalChange h * (physicalChange h)ᴴ = 1 := by
  subst h
  ext i j
  simp [physicalChange, Matrix.one_apply]

variable (D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed) in
/-- **The rail `A_L` as a name** (for Lemma 14.32): read by `Q_L` at its root, in its own coordinates. The physical
host is read in the chart of `A_L`, as every code passage through a host may be. -/
def railLNameCarriers {n : ℕ} (h : n = q) :
    NameCarriers (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite) n :=
  railNameCarriers D (variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)) M edge left
    right conjK keep finite DL.control (localProbeL D DL DR C ex opposite fixes probes fixed) (.inr false) DL.root
    (localFlipsL D DL DR C ex opposite fixes probes M edge left right conjK keep finite colL) (physicalChange h)
    (physicalChange_iso h) (physicalChange_coiso h)

variable (D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed) in
/-- **The rail `A_R` as a name** (for Lemma 14.32): read by `Q_R` at its root, in its own coordinates. -/
def railRNameCarriers {n : ℕ} (h : n = q) :
    NameCarriers (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite) n :=
  railNameCarriers D (variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)) M edge left
    right conjK keep finite DR.control (localProbeR D DL DR C ex opposite fixes probes fixed) (.inr true) DR.root
    (localFlipsR D DL DR C ex opposite fixes probes M edge left right conjK keep finite colR) (physicalChange h)
    (physicalChange_iso h) (physicalChange_coiso h)

end Names

end SymPlGH.Record.Direct
