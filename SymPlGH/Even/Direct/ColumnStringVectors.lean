module

public import SymPlGH.Even.Direct.JunctionState
public import SymPlGH.Even.Direct.DualWordPath
public import SymPlGH.Even.Direct.CarryStrings
public import SymPlGH.Problem.NativeRight.NativeRightEntranceClassCoupons

/-!
# The matched vectors of the column strings

Lemma 14.13 (the class basis `v_C` of a carry, the matched column
`h(e_i ⊗ v_(C(i))) = v_(C(i)) ⊗ e_i`), Lemmas 14.20 and 14.21 (the encoding
`E_X(x) = ω ⊗ x ⊗ ω`). The column string of degree `k` is the dual of the padded carry of power `k` ending at the source
one. Its vector at the colour `i` is the encoded class vector `ω ⊗ v_(C(i)) ⊗ ω`: placed on the pins of the padded word
by the placed vacua of the two pads and the phases of the class on the pin of the carry, and compressed by the
coordinates of the table. The strand `A_R` crosses the pads transparently and the carry by its own passage, which fixes
the class vector of the colour, so the vector is matched for the passage of `A_R` through the column string.

* `successiveCarrierPassage_diag_mulVec`: the diagonal block of a successive passage on a product vector.
* `EvenTableLetters.carryClassPlaced`, `padVacuumPlaced`, `paddedClassPlaced`, with their reads.
* `EvenTableLetters.columnVec`, `columnVec_read`: the vector of a column string, a constant times the encoded class
  coordinates.
* `EvenTableLetters.paddedChain_classMatched`, `columnVec_matched`: the matched identity of the column strings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.Envelope MarkedRectangularOperator
open scoped BigOperators Matrix Kronecker

section Generic

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]

/-- **The diagonal block of a successive passage on a product vector** (Lemma 14.13): if the first passage at the input
colour `i` keeps `a` at the output colour `i` and kills it at the others, and the diagonal block of the second keeps
`b`,
the diagonal block of the successive passage keeps `a ⊗ b`. -/
theorem successiveCarrierPassage_diag_mulVec (P : Matrix (X × I) (I × X) ℂ) (Q : Matrix (Y × I) (I × Y) ℂ)
    (a : X → ℂ) (b : Y → ℂ) (i : I) (hP : ∀ h, passageBlock P h i *ᵥ a = if h = i then a else 0)
    (hQ : passageBlock Q i i *ᵥ b = b) :
    passageBlock (successiveCarrierPassage P Q) i i *ᵥ (fun p => a p.1 * b p.2) = fun p => a p.1 * b p.2 := by
  rw [passageBlock_successiveCarrierPassage, Matrix.sum_mulVec]
  funext p
  obtain ⟨x, y⟩ := p
  rw [Finset.sum_apply]
  have term : ∀ h, ((passageBlock P h i ⊗ₖ passageBlock Q i h) *ᵥ fun p => a p.1 * b p.2) (x, y) =
      (passageBlock P h i *ᵥ a) x * (passageBlock Q i h *ᵥ b) y := by
    intro h
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
    ring
  simp only [term, hP]
  rw [Finset.sum_eq_single i]
  · simp [hQ]
  · intro h _ hh
    simp [hh]
  · simp

end Generic

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

local notation "embed" => D.presentation.field.complexEmbedding
local notation "fineRows" => rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2
local notation "Fine" => FieldReaderClass fineRows
local notation "phase" => fieldReaderPhase DR.control.conjugate fineRows q
local notation "pin" => singleHostNumbering (rightCarryColour q q)

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The placed class vector of a carry** (Lemma 14.13): on the pin of a carry of power `k`, the phase of power `k` of
every colour of the class `c`. -/
def carryClassPlaced (k : ℕ) (c : Fine) (y : Fin 1 → Fin q ⊕ Fin q) : D.presentation.field.K :=
  ∑ x : Fin q, if y = pin x ∧ fieldReaderClass fineRows x = c then phase x ^ k else 0

omit [Nonempty (Fin q)] in
/-- The placed class vector reads `balancedCopyScale` times the class column of the chart of the carry. -/
theorem carryClassPlaced_read (tag : RightCarryLabel period phasePeriod) (c : Fine) (y : Fin 1 → Fin q ⊕ Fin q) :
    embed (carryClassPlaced (DR := DR) tag.power.val c y) =
      balancedCopyScale C.fine.width * (C.packetAt DL.control tag).val.cut.chart y c := by
  have live : balancedCopyScale C.fine.width ≠ 0 := balancedCopyScale_ne_zero _ C.fine.width_pos
  rw [(C.packetAt DL.control tag).property, C.cut_chart]
  simp only [carryClassPlaced, map_sum, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [physicalPinChart, phasedClassChart, Matrix.of_apply]
  by_cases hy : y = pin x <;> by_cases hc : fieldReaderClass fineRows x = c <;> simp [hy, hc, live, map_pow]

variable (DL) in
/-- **The placed vacuum of a pad of `Bank_L`** (Lemma 14.20): the state of the vacuum of the identity current. -/
def padVacuumPlaced (y : Fin 2 → Fin q ⊕ Fin q) : D.presentation.field.K :=
  DL.identityCutVacuum.state.table y Fin.elim0

/-- The scale of the placed vacuum of a pad: its field scale times the gauge of the identity cut. -/
def padVacuumScale : ℂ :=
  embed (DL.identityCutVacuum.stateScale : D.presentation.field.K) *
    ((DL.labelPacketCut DL.identityBankLabel).gauge : ℂ)

/-- The placed vacuum of a pad reads its scale times the chart of the identity cut applied to the vacuum. -/
theorem padVacuumPlaced_read (y : Fin 2 → Fin q ⊕ Fin q) :
    embed (padVacuumPlaced DL y) =
      padVacuumScale (DL := DL) * ((DL.labelPacketCut DL.identityBankLabel).chart *ᵥ
        fun a => DL.identityCutVacuum.vacuum a ()) y := by
  have h := congrFun (congrFun DL.identityCutVacuum.stateRead y) Fin.elim0
  rw [Matrix.map_apply] at h
  rw [padVacuumPlaced, h, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, emptyPacketChart, Matrix.of_apply, Fintype.sum_unique,
    star_one, mul_one, Matrix.mulVec, dotProduct, padVacuumScale]

/-- A triple sum of products with a unit matrix in the middle factor is the product of the outer sums and the middle
entry. -/
theorem triple_sum_one {A B Z : Type} [Fintype A] [Fintype B] [DecidableEq B] [Fintype Z] (f₁ v₁ : A → ℂ)
    (f₂ : B → ℂ) (c : B) (f₃ v₃ : Z → ℂ) :
    ∑ a : A, ∑ b : B, ∑ z : Z, f₁ a * (f₂ b * f₃ z) * (v₁ a * ((1 : Matrix B B ℂ) b c * v₃ z)) =
      (∑ a, f₁ a * v₁ a) * (f₂ c * ∑ z, f₃ z * v₃ z) := by
  have collapse : ∀ a : A, ∑ b : B, ∑ z : Z, f₁ a * (f₂ b * f₃ z) * (v₁ a * ((1 : Matrix B B ℂ) b c * v₃ z)) =
      ∑ z : Z, f₁ a * v₁ a * (f₂ c * (f₃ z * v₃ z)) := by
    intro a
    rw [Finset.sum_eq_single c]
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [Matrix.one_apply_eq]
      ring
    · intro b _ hb
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [Matrix.one_apply_ne hb]
      ring
    · simp
  rw [Finset.sum_congr rfl fun a _ => collapse a, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.mul_sum]

/-- **The placed encoded class vector** (Lemmas 14.13 and 14.20): `ω ⊗ v_c ⊗ ω` on the pins of the padded carry, the
placed vacua of the two pads beside the placed class vector of the carry. -/
def paddedClassPlaced (tag : RightCarryLabel period phasePeriod) (c : Fine)
    (y : Fin (E.paddedChain tag).arity → Fin q ⊕ Fin q) : D.presentation.field.K :=
  padVacuumPlaced DL (fun i => y (Fin.castAdd _ i)) *
    (carryClassPlaced (DR := DR) tag.power.val c (fun i => y (Fin.natAdd _ (Fin.castAdd _ i))) *
      padVacuumPlaced DL (fun i => y (Fin.natAdd _ (Fin.natAdd _ i))))

/-- **The placed encoded class vector reads the encoded class vector** (Lemma 14.20): a constant times the chart of the
padded carry applied to the insertion of the two vacua beside the class `c`. -/
theorem paddedClassPlaced_read (tag : RightCarryLabel period phasePeriod) (c : Fine)
    (y : Fin (E.paddedChain tag).arity → Fin q ⊕ Fin q) :
    embed (E.paddedClassPlaced tag c y) =
      padVacuumScale (DL := DL) ^ 2 * balancedCopyScale C.fine.width *
        ((E.paddedChain tag).packet.cut.chart *ᵥ fun z => padInsert D DL DR z c) y := by
  have hpI : ∀ (a₁ : Fin L.split.blockCount) (a₂ : Fine) (a₃ : Fin L.split.blockCount),
      padInsert D DL DR (a₁, (a₂, a₃)) c =
        DL.identityCutVacuum.vacuum a₁ () * ((1 : Matrix Fine Fine ℂ) a₂ c * DL.identityCutVacuum.vacuum a₃ ()) :=
    fun _ _ _ => rfl
  have hch : ∀ (a₁ : Fin L.split.blockCount) (a₂ : Fine) (a₃ : Fin L.split.blockCount),
      (E.paddedChain tag).packet.cut.chart y (a₁, (a₂, a₃)) =
        (DL.labelPacketCut DL.identityBankLabel).chart (fun i => y (Fin.castAdd _ i)) a₁ *
          ((C.packetAt DL.control tag).val.cut.chart (fun i => y (Fin.natAdd _ (Fin.castAdd _ i))) a₂ *
            (DL.labelPacketCut DL.identityBankLabel).chart (fun i => y (Fin.natAdd _ (Fin.natAdd _ i))) a₃) :=
    fun _ _ _ => rfl
  rw [paddedClassPlaced, map_mul, map_mul, padVacuumPlaced_read, carryClassPlaced_read (C := C) (DL := DL),
    padVacuumPlaced_read]
  change _ = _ * ∑ a : Fin L.split.blockCount × (Fine × Fin L.split.blockCount),
    (E.paddedChain tag).packet.cut.chart y a * padInsert D DL DR a c
  simp only [Fintype.sum_prod_type, hpI, hch]
  rw [triple_sum_one]
  simp only [Matrix.mulVec, dotProduct]
  ring

/-- **The vector of a column string in the coordinates of the table** (Lemmas 14.13 and 14.21): at the colour `x`,
on an assignment of the dual of the padded carry of degree `k`, the placed encoded class vector of the class of `x`
compressed by the conjugate coordinates of the reversed assignment. -/
def columnVec (k x : ℕ) (l : List ℕ) : E.K.K :=
  if h : x < q then
    ∑ y : Fin (E.paddedChain (stringLabel C divides twoPower k)).arity → Fin q ⊕ Fin q,
      star (wordEmbed E.fine E.embed (paddedWord D DL DR C (stringLabel C divides twoPower k)) l.reverse
          (List.ofFn y)) *
        E.ι (E.paddedClassPlaced (stringLabel C divides twoPower k) (fieldReaderClass fineRows ⟨x, h⟩) y)
  else 0

/-- The constant of the vectors of the column strings: the square of the scale of the placed vacuum times the
normalization of the class vectors. -/
def columnVecScale : ℂ := padVacuumScale (DL := DL) ^ 2 * balancedCopyScale C.fine.width

/-- **The vector of a column string reads the encoded class coordinates** (Section 14): at the reversed assignment
`t` of the padded carry, a constant times the coordinates of the encoded class vector of the class of the colour. -/
theorem columnVec_read (k : ℕ) (x : Fin q)
    (t : WordAssign E.dim (paddedWord D DL DR C (stringLabel C divides twoPower k))) :
    E.K.complexEmbedding (E.columnVec divides twoPower k x.val (WordAssign.toList _ t).reverse) =
      columnVecScale (DL := DL) (C := C) *
        E.classCoord divides twoPower k (fieldReaderClass fineRows x) t := by
  have iso := (E.paddedChain (stringLabel C divides twoPower k)).packet.cut.isometry
  rw [columnVec, dite_eq_left x.isLt, List.reverse_reverse, map_sum]
  simp only [map_mul, E.star_emb, E.ι_emb, (E.paddedChain (stringLabel C divides twoPower k)).embedRead, Fin.eta,
    E.paddedClassPlaced_read]
  set ch := (E.paddedChain (stringLabel C divides twoPower k)).packet.cut.chart with hch
  set co := (E.paddedChain (stringLabel C divides twoPower k)).coord with hco
  set pI : (E.paddedChain (stringLabel C divides twoPower k)).Index → ℂ :=
    fun z => padInsert D DL DR z (fieldReaderClass fineRows x) with hpI
  calc ∑ y, star ((ch * coᴴ) y t) * (padVacuumScale (DL := DL) ^ 2 * balancedCopyScale C.fine.width * (ch *ᵥ pI) y)
      = columnVecScale (DL := DL) (C := C) * ((ch * coᴴ)ᴴ *ᵥ (ch *ᵥ pI)) t := by
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Matrix.conjTranspose_apply, columnVecScale]
        ring
    _ = columnVecScale (DL := DL) (C := C) * (co *ᵥ pI) t := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec, Matrix.mul_assoc, iso,
          Matrix.mul_one]

/-- The blocks of a word read in `ℂ` are the transported blocks of the passages of a packet of the word. -/
theorem wordChain_wordBlock_read {V : Word} {src : NativeSourceUnit period phasePeriod} (Y : E.WordChain V src)
    (s : Bool) (j i : Fin q) (t' t : WordAssign E.dim V) :
    E.K.complexEmbedding (wordBlock q (E.pass s) V j.val i.val (WordAssign.toList _ t') (WordAssign.toList _ t)) =
      (Y.coord * passageBlock (packetPassage Y.packet s).operator j i * Y.coordᴴ) t' t := by
  rw [← (Y.transport s).block j i, passageBlock_letterWordPassage, map_wordBlock E.K.complexEmbedding]
  refine wordBlock_congr_blocks V (fun x _ j' i' hj' hi' a b ha hb => ?_) j.val i.val i.isLt _ _
    (WordAssign.valid_toList _ t') (WordAssign.valid_toList _ t)
  exact (natBlock_passMatrix E s x j' i' a b hj' hi' ha hb).symm

/-- **The strand `A_R` crosses a pad of `Bank_L` transparently** (Section 14): the block of its passage
at the input colour `i` keeps the vacuum of the identity current at the output colour `i` and kills it at the others. -/
theorem padKeyL_vacuum_own (a b : NativeSourceUnit period phasePeriod) (h i : Fin q) :
    passageBlock (packetPassage (orientedSegment D DL DR C (padKeyL D DL DR a b) false).packet true).operator h i *ᵥ
        (fun z => DL.identityCutVacuum.vacuum z ()) =
      if h = i then (fun z => DL.identityCutVacuum.vacuum z ()) else 0 := by
  have e := DL.identityPath_vacuum_transparent DR.control (C.source DL.control a) (C.source DL.control b) h i
  change passageBlock (DL.selectedBankPathPacket DR.control DL.identityBankLabel (C.source DL.control a)
    (C.source DL.control b)).opposite.operator h i *ᵥ (fun z => DL.identityCutVacuum.vacuum z ()) = _
  rw [(DL.selectedBankPathPacket DR.control DL.identityBankLabel (C.source DL.control a)
    (C.source DL.control b)).oppositeRead]
  funext z
  have ez := congrFun (congrFun e z) ()
  simp only [Matrix.mul_apply] at ez
  simp only [Matrix.mulVec, dotProduct]
  refine ez.trans ?_
  by_cases hh : h = i <;> simp [hh, DL.identityCutVacuum_vacuum]

/-- **The strand `A_R` crosses a carry by its own passage** (Lemma 14.13): the block at the input colour `i` keeps the
class vector of the class of `i` at the output colour `i` and kills it at the others. -/
theorem carryKey_class_own (tag : RightCarryLabel period phasePeriod) (h i : Fin q) :
    passageBlock (packetPassage (orientedSegment D DL DR C (carryKey D DL DR tag) false).packet true).operator h i *ᵥ
        (fun a => (1 : Matrix Fine Fine ℂ) a (fieldReaderClass fineRows i)) =
      if h = i then (fun a => (1 : Matrix Fine Fine ℂ) a (fieldReaderClass fineRows i)) else 0 := by
  have he : (fun a => (1 : Matrix Fine Fine ℂ) a (fieldReaderClass fineRows i)) =
      Pi.single (fieldReaderClass fineRows i) 1 := by
    funext a
    simp only [Matrix.one_apply, Pi.single_apply]
  have e := passageBlock_matched_of_point (C.packetAt DL.control tag).val.right.operator (fieldReaderClass fineRows)
    (C.packetAt_rightPoint DL.control tag) h i
  rw [← he] at e
  exact e

/-- The passage of `A_R` through a padded carry is the successive passage through its pad, its carry and its pad. -/
theorem paddedChain_passage (tag : RightCarryLabel period phasePeriod) :
    (packetPassage (E.paddedChain tag).packet true).operator =
      successiveCarrierPassage
        (packetPassage (orientedSegment D DL DR C (padKeyL D DL DR (nativeSourceOne C.large) tag.start) false).packet
          true).operator
        (successiveCarrierPassage
          (packetPassage (orientedSegment D DL DR C (carryKey D DL DR tag) false).packet true).operator
          (packetPassage (orientedSegment D DL DR C (padKeyL D DL DR tag.finish (nativeSourceOne C.large))
            false).packet true).operator) := rfl

/-- **The encoded class vector is matched for the strand `A_R`** (Lemmas 14.13, 14.20 and 14.21): the block at the
output colour `i` and the input colour `k` of the passage of `A_R` through the padded carry fixes the encoded class
vector of the class of `i` when `k = i` and kills it otherwise. The strand crosses the pads transparently
(`padKeyL_vacuum_own`) and the carry by its own passage, which fixes the class vector of the colour
(`carryKey_class_own`); the blocks of the passage are orthogonal projections. -/
theorem paddedChain_classMatched (tag : RightCarryLabel period phasePeriod) (i k : Fin q) :
    passageBlock (packetPassage (E.paddedChain tag).packet true).operator i k *ᵥ
        (fun z => padInsert D DL DR z (fieldReaderClass fineRows i)) =
      if k = i then (fun z => padInsert D DL DR z (fieldReaderClass fineRows i)) else 0 := by
  have diag : passageBlock (packetPassage (E.paddedChain tag).packet true).operator i i *ᵥ
      (fun z => padInsert D DL DR z (fieldReaderClass fineRows i)) =
        fun z => padInsert D DL DR z (fieldReaderClass fineRows i) := by
    have e := padKeyL_vacuum_own (C := C) (DL := DL) tag.finish (nativeSourceOne C.large) i i
    rw [ite_eq_left (rfl : i = i)] at e
    rw [E.paddedChain_passage tag]
    change _ *ᵥ (fun p : Fin L.split.blockCount × (Fine × Fin L.split.blockCount) =>
        DL.identityCutVacuum.vacuum p.1 () *
          ((1 : Matrix Fine Fine ℂ) p.2.1 (fieldReaderClass fineRows i) * DL.identityCutVacuum.vacuum p.2.2 ())) =
      fun p : Fin L.split.blockCount × (Fine × Fin L.split.blockCount) =>
        DL.identityCutVacuum.vacuum p.1 () *
          ((1 : Matrix Fine Fine ℂ) p.2.1 (fieldReaderClass fineRows i) * DL.identityCutVacuum.vacuum p.2.2 ())
    exact successiveCarrierPassage_diag_mulVec _ _ (fun z => DL.identityCutVacuum.vacuum z ())
      (fun p : Fine × Fin L.split.blockCount =>
        (1 : Matrix Fine Fine ℂ) p.1 (fieldReaderClass fineRows i) * DL.identityCutVacuum.vacuum p.2 ()) i
      (fun h => padKeyL_vacuum_own (C := C) (DL := DL) (nativeSourceOne C.large) tag.start h i)
      (successiveCarrierPassage_diag_mulVec _ _ (fun a => (1 : Matrix Fine Fine ℂ) a (fieldReaderClass fineRows i))
        (fun z => DL.identityCutVacuum.vacuum z ()) i (fun h => carryKey_class_own (C := C) (DL := DL) tag h i) e)
  have blocks := (packetPassage (E.paddedChain tag).packet true).blocks
  calc passageBlock (packetPassage (E.paddedChain tag).packet true).operator i k *ᵥ
        (fun z => padInsert D DL DR z (fieldReaderClass fineRows i))
      = passageBlock (packetPassage (E.paddedChain tag).packet true).operator i k *ᵥ
          (passageBlock (packetPassage (E.paddedChain tag).packet true).operator i i *ᵥ
            (fun z => padInsert D DL DR z (fieldReaderClass fineRows i))) :=
        (congrArg (fun v => passageBlock (packetPassage (E.paddedChain tag).packet true).operator i k *ᵥ v) diag).symm
    _ = (passageBlock (packetPassage (E.paddedChain tag).packet true).operator i k *
          passageBlock (packetPassage (E.paddedChain tag).packet true).operator i i) *ᵥ
            (fun z => padInsert D DL DR z (fieldReaderClass fineRows i)) := Matrix.mulVec_mulVec _ _ _
    _ = (if k = i then passageBlock (packetPassage (E.paddedChain tag).packet true).operator i k else 0) *ᵥ
            (fun z => padInsert D DL DR z (fieldReaderClass fineRows i)) := by rw [blocks.rowProduct i k i]
    _ = if k = i then (fun z => padInsert D DL DR z (fieldReaderClass fineRows i)) else 0 := by
        by_cases hk : k = i
        · subst hk
          rw [ite_eq_left (rfl : k = k), ite_eq_left (rfl : k = k)]
          exact diag
        · rw [ite_eq_right hk, ite_eq_right hk, Matrix.zero_mulVec]

/-- **The matched identity of a column string in the table** (Lemmas 14.13 and 14.21), in the costate form of the
entrance: the vector of the column string at the colour `i`, read on the output index of the block `(k, i)` of the
strand `A_R`, is fixed when `k = i` and killed otherwise. -/
theorem columnVec_matched (deg : ℕ) (i k : Fin q) (y' : List ℕ)
    (valid : Valid E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower deg))) y') :
    sumOver E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower deg))) (fun y =>
        E.columnVec divides twoPower deg i.val y *
          wordBlock q (E.pass true) (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower deg)))
            k.val i.val y y') =
      if k = i then E.columnVec divides twoPower deg i.val y' else 0 := by
  obtain ⟨b, hb⟩ := exists_wordAssign_of_valid (valid_reverse_of_dualWord valid)
  have hy' : y' = (WordAssign.toList _ b).reverse := by rw [hb, List.reverse_reverse]
  subst hy'
  set Y := E.paddedChain (stringLabel C divides twoPower deg) with hY
  set B := passageBlock (packetPassage Y.packet true).operator i k with hB
  set pI : Y.Index → ℂ := fun z => padInsert D DL DR z (fieldReaderClass fineRows i) with hpI
  set κ := columnVecScale (DL := DL) (C := C) with hκ
  apply E.K.complexEmbedding_injective
  rw [map_sumOver E.K.complexEmbedding, sumOver_dualWord, sumOver_eq_sum_wordAssign]
  have term : ∀ a : WordAssign E.dim (paddedWord D DL DR C (stringLabel C divides twoPower deg)),
      E.K.complexEmbedding (E.columnVec divides twoPower deg i.val (WordAssign.toList _ a).reverse *
        wordBlock q (E.pass true) (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower deg)))
          k.val i.val (WordAssign.toList _ a).reverse (WordAssign.toList _ b).reverse) =
      κ * (Y.coord *ᵥ pI) a * (Y.coord * B * Y.coordᴴ) b a := by
    intro a
    rw [map_mul, E.columnVec_read, wordBlock_dualWord q (E.pass true) _
      (fun x hx j' i' a' b' => E.mate true x (E.paddedWord_old _ x hx) j' i' a' b') k.val i.val _ _ k.isLt i.isLt
      (WordAssign.length_toList _ a) (WordAssign.length_toList _ b), E.wordChain_wordBlock_read Y true i k b a]
    rfl
  rw [Finset.sum_congr rfl fun a _ => term a]
  have iso : Y.coordᴴ * Y.coord = 1 := (Y.transport true).iso
  have hsum : ∑ a, κ * (Y.coord *ᵥ pI) a * (Y.coord * B * Y.coordᴴ) b a = κ * (Y.coord *ᵥ (B *ᵥ pI)) b := by
    have e1 : ∑ a, κ * (Y.coord *ᵥ pI) a * (Y.coord * B * Y.coordᴴ) b a =
        κ * ((Y.coord * B * Y.coordᴴ) *ᵥ (Y.coord *ᵥ pI)) b := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [e1, Matrix.mulVec_mulVec, Matrix.mul_assoc (Y.coord * B), iso, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  rw [hsum, E.paddedChain_classMatched]
  by_cases hk : k = i
  · rw [ite_eq_left hk, ite_eq_left hk, E.columnVec_read]
    rfl
  · rw [ite_eq_right hk, ite_eq_right hk, Matrix.mulVec_zero, Pi.zero_apply, mul_zero, map_zero]

/-- The vectors of the column strings of degrees with the same carry agree. -/
theorem columnVec_congr {a b : ℕ} (h : stringLabel C divides twoPower a = stringLabel C divides twoPower b) :
    E.columnVec divides twoPower a = E.columnVec divides twoPower b := by
  funext x l
  unfold columnVec
  rw [h]

/-- The constant of the vectors of the column strings is not zero. -/
theorem columnVecScale_ne_zero : columnVecScale (DL := DL) (C := C) ≠ 0 := by
  unfold columnVecScale padVacuumScale
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero ((map_ne_zero _).mpr (Units.ne_zero _)) (Units.ne_zero _)))
    (balancedCopyScale_ne_zero _ C.fine.width_pos)

/-- The vacuum of the identity cut has norm one. -/
theorem identityVacuum_norm :
    ∑ p, star (DL.identityCutVacuum.vacuum p ()) * DL.identityCutVacuum.vacuum p () = 1 := by
  have h := congrFun (congrFun DL.identityCutVacuum.norm ()) ()
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] using h

/-- **The encoded class vectors are orthonormal** (Lemmas 14.13 and 14.20): the insertions of the two vacua beside two
classes are orthogonal, and of norm one. -/
theorem padInsert_orthonormal (c c' : Fine) :
    ∑ a : Fin L.split.blockCount × (Fine × Fin L.split.blockCount),
      star (padInsert D DL DR a c) * padInsert D DL DR a c' = if c = c' then 1 else 0 := by
  have hpI : ∀ (a₁ : Fin L.split.blockCount) (a₂ : Fine) (a₃ : Fin L.split.blockCount) (d : Fine),
      padInsert D DL DR (a₁, (a₂, a₃)) d =
        DL.identityCutVacuum.vacuum a₁ () * ((1 : Matrix Fine Fine ℂ) a₂ d * DL.identityCutVacuum.vacuum a₃ ()) :=
    fun _ _ _ _ => rfl
  simp only [Fintype.sum_prod_type, hpI]
  have step : ∀ a₁ : Fin L.split.blockCount, ∑ a₂ : Fine, ∑ a₃ : Fin L.split.blockCount,
      star (DL.identityCutVacuum.vacuum a₁ () *
          ((1 : Matrix Fine Fine ℂ) a₂ c * DL.identityCutVacuum.vacuum a₃ ())) *
        (DL.identityCutVacuum.vacuum a₁ () *
          ((1 : Matrix Fine Fine ℂ) a₂ c' * DL.identityCutVacuum.vacuum a₃ ())) =
      (if c = c' then 1 else 0) * (star (DL.identityCutVacuum.vacuum a₁ ()) * DL.identityCutVacuum.vacuum a₁ ()) *
        ∑ a₃, star (DL.identityCutVacuum.vacuum a₃ ()) * DL.identityCutVacuum.vacuum a₃ () := by
    intro a₁
    rw [Finset.sum_eq_single c]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₃ _ => ?_
      by_cases h : c = c'
      · subst h
        simp only [Matrix.one_apply_eq, ite_true, one_mul, star_mul']
        ring
      · simp only [Matrix.one_apply_eq, Matrix.one_apply_ne h, h, ite_false, zero_mul, mul_zero]
    · intro b _ hb
      refine Finset.sum_eq_zero fun a₃ _ => ?_
      simp only [Matrix.one_apply_ne hb, zero_mul, mul_zero, star_zero, zero_mul]
    · simp
  rw [Finset.sum_congr rfl fun a₁ _ => step a₁, ← Finset.sum_mul, ← Finset.mul_sum, identityVacuum_norm, mul_one,
    mul_one]

/-- **The coordinates of the encoded class vectors are orthonormal** (Lemmas 14.13 and 14.20). -/
theorem classCoord_orthonormal (k : ℕ) (c c' : Fine) :
    ∑ t, star (E.classCoord divides twoPower k c t) * E.classCoord divides twoPower k c' t =
      if c = c' then 1 else 0 := by
  have iso : (E.paddedChain (stringLabel C divides twoPower k)).coordᴴ *
      (E.paddedChain (stringLabel C divides twoPower k)).coord = 1 :=
    ((E.paddedChain (stringLabel C divides twoPower k)).transport true).iso
  have e : ∑ t, star (E.classCoord divides twoPower k c t) * E.classCoord divides twoPower k c' t =
      star (E.classCoord divides twoPower k c) ⬝ᵥ E.classCoord divides twoPower k c' := rfl
  rw [e]
  unfold classCoord
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, iso, Matrix.one_mulVec]
  exact padInsert_orthonormal c c'

end EvenTableLetters

end SymPlGH.Record.Direct
