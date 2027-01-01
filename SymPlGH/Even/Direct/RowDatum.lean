module

public import SymPlGH.Even.Direct.RowDecoderCarry
public import SymPlGH.Even.Direct.RowFieldFactor

/-!
# The decoder datum of a row vertex

See Lemmas 14.7, 14.13 and 14.20. The input word of the decoder of a row vertex of grade `g` is the
string of `g` letters
`W` of power one from the source one, followed by the field current `y` of `Bank_R` at the reached source. Its decoder
is the product reading `μ_L(Λ ⊗ … ⊗ Λ ⊗ κ)`, `κ` the reading of the field through the envelope of its current. The
placed matrix of the decoder has its entries in the field of the datum, so it is a decoder datum of the table, with the
own root square for `A_L` and the opposite square for `A_R`.

* `checkerboardSourceCrossing_eq_rightRatioBlock`: the crossing is the mirror rectangle of a source with itself.
* `EvenTableLetters.rowChainPlaced`, `rowChainPlaced_read`: the placed matrix of the product reading.
* `EvenTableLetters.rowDatum`, `rowDatum_own`, `rowDatum_oppositeL`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Envelope
open scoped BigOperators Matrix Kronecker

/-- **The crossing is the mirror rectangle of a source with itself** (Theorem 14.1): `s(f, c; y, x)`
is the entry `(f, x)` of
the block from `y` to `c` of the right ratio rectangle of `(M, M)`. -/
theorem checkerboardSourceCrossing_eq_rightRatioBlock {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I ℂ)
    (f c y x : I) :
    checkerboardSourceCrossing M (f, c) (y, x) = rightRatioBlock M M c y f x := by
  simp only [checkerboardSourceCrossing, checkerboardEncoderPhase_apply, Matrix.of_apply, rightRatioBlock,
    Matrix.smul_apply, Matrix.vecMulVec_apply, poweredRightRatio, Pi.star_apply, star_mul, star_star, smul_eq_mul]
  ring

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

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The placed matrix of a row decoder input** (Theorem 14.1): the product, over the letters `W`, of their placed
readings and, at the field current, the placed field reading `ρ`. -/
def rowChainPlaced (y : DR.Label) (ρ : Fin q → (Fin 2 → Fin q ⊕ Fin q) → D.presentation.field.K) :
    (g : ℕ) → (s : NativeSourceUnit period phasePeriod) → Fin q →
      (Fin (E.rowDecoderChain divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) g s).arity →
        Fin q ⊕ Fin q) → D.presentation.field.K
  | 0, _ => ρ
  | g + 1, s => fun x z =>
      rowLetterPlaced (DL := DL) (C := C) (carryFrom divides twoPower s 1) x (fun i => z (Fin.castAdd _ i)) *
        rowChainPlaced y ρ g (carryFrom divides twoPower s 1).finish x (fun i => z (Fin.natAdd _ i))

/-- **The placed matrix reads the product reading** (Section 14): if the placed field reading `ρ` reads
`κ` against the chart of the current, the placed matrix of the input reads the product reading against the chart of
the packet of the input. -/
theorem rowChainPlaced_read (y : DR.Label) (ρ : Fin q → (Fin 2 → Fin q ⊕ Fin q) → D.presentation.field.K)
    (κ : Matrix (Fin q) (Fin T.split.blockCount) ℂ)
    (hρ : ∀ u x z, embed (ρ x z) = (κ * (E.rowFieldLetter y u).packet.cut.chartᴴ) x z) :
    ∀ (g : ℕ) (s : NativeSourceUnit period phasePeriod) (x : Fin q)
      (z : Fin (E.rowDecoderChain divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) g s).arity →
        Fin q ⊕ Fin q),
      embed (E.rowChainPlaced divides twoPower y ρ g s x z) =
        (E.rowDecoderRows divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) (fun _ => κ) g s *
          (E.rowDecoderChain divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) g s).packet.cut.chartᴴ) x z
  | 0, s, x, z => hρ s x z
  | g + 1, s, x, z => by
      change embed (rowLetterPlaced (DL := DL) (C := C) (carryFrom divides twoPower s 1) x
          (fun i => z (Fin.castAdd _ i)) * E.rowChainPlaced divides twoPower y ρ g
            (carryFrom divides twoPower s 1).finish x (fun i => z (Fin.natAdd _ i))) =
        (productReading (rowReading C) (E.rowDecoderRows divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y)
          (fun _ => κ) g (carryFrom divides twoPower s 1).finish) *
          (orderedProductChart (C.packetAt DL.control (carryFrom divides twoPower s 1)).val.cut.chart
            (E.rowDecoderChain divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) g
              (carryFrom divides twoPower s 1).finish).packet.cut.chart)ᴴ) x z
      rw [productReading_mul_orderedProductChart, map_mul, rowLetterPlaced_read divides twoPower,
        rowChainPlaced_read y ρ κ hρ g]
      rfl

/-- The letters of the input word of a row decoder are old letters. -/
theorem rowDecoderWord_old (y : DR.Label) :
    ∀ (g : ℕ) (s : NativeSourceUnit period phasePeriod),
      ∀ a ∈ rowDecoderWord D DL DR divides twoPower (E.rowFieldIndex y) g s, a.1 ∈ E.oldLetters
  | 0, s, a, ha => by
      simp only [rowDecoderWord, List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha
      exact (E.mem_oldLetters _).mpr ⟨_, rfl⟩
  | g + 1, s, a, ha => by
      simp only [rowDecoderWord, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact (E.mem_oldLetters _).mpr ⟨_, rfl⟩
      · exact rowDecoderWord_old y g _ a ha

/-- **The decoder datum of a row vertex** (Lemmas 14.13 and 14.20): the input word of `g` letters `W` from the
source one and the field current `y`, its packet, the product reading with the field reading `κ`, and the table entry
read from the placed matrix. -/
def rowDatum (y : DR.Label) (g : ℕ) (κ : Matrix (Fin q) (Fin T.split.blockCount) ℂ)
    (ρ : Fin q → (Fin 2 → Fin q ⊕ Fin q) → D.presentation.field.K)
    (hρ : ∀ u x z, embed (ρ x z) = (κ * (E.rowFieldLetter y u).packet.cut.chartᴴ) x z) : E.FieldDecoderDatum :=
  FieldDecoderDatum.ofPlaced E _ (E.rowDecoderWord_old divides twoPower y g (nativeSourceOne C.large))
    (E.rowDecoderChain divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) g (nativeSourceOne C.large))
    (E.rowDecoderRows divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) (fun _ => κ) g
      (nativeSourceOne C.large))
    (E.rowChainPlaced divides twoPower y ρ g (nativeSourceOne C.large))
    (E.rowChainPlaced_read divides twoPower y ρ κ hρ g (nativeSourceOne C.large))

/-- **The own root square of the row datum** (Section 14), the packet identity of
`fieldDecoderSquares_of_data` at the shore `L`. -/
theorem rowDatum_own (y : DR.Label) (g : ℕ) (κ : Matrix (Fin q) (Fin T.split.blockCount) ℂ)
    (ρ : Fin q → (Fin 2 → Fin q ⊕ Fin q) → D.presentation.field.K)
    (hρ : ∀ u x z, embed (ρ x z) = (κ * (E.rowFieldLetter y u).packet.cut.chartᴴ) x z)
    (κOwn : ∀ j i : Fin q, κ j ᵥ* passageBlock (packetPassage (E.rowFieldLetter y
        (rowFinalUnit divides twoPower g (nativeSourceOne C.large))).packet false).operator j i =
      if i = j then κ i else 0)
    (j i : Fin q) :
    (E.rowDatum divides twoPower y g κ ρ hρ).decoder j ᵥ*
        passageBlock (packetPassage (E.rowDatum divides twoPower y g κ ρ hρ).packet.packet false).operator j i =
      if i = j then (E.rowDatum divides twoPower y g κ ρ hρ).decoder i else 0 :=
  E.rowDecoderRows_own divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) (fun _ => κ) g
    (nativeSourceOne C.large) κOwn j i

/-- The crossing entries of the table read the mirror rectangle of the source one with itself. -/
theorem crossingEntry_read_rightRatio (f c y x : Fin q) :
    E.K.complexEmbedding (crossingEntry E.H f.val c.val y.val x.val) =
      rightRatioBlock (leftPowerSourceMatrix embed (nativeSourceOne (phasePeriod := phasePeriod) C.large).val.val)
        (leftPowerSourceMatrix embed (nativeSourceOne (phasePeriod := phasePeriod) C.large).val.val) c y f x := by
  rw [show crossingEntry E.H f.val c.val y.val x.val =
      unitCrossing D E.ι (nativeSourceOne (phasePeriod := phasePeriod) C.large).val.val f.val c.val y.val x.val from rfl,
    unitCrossing_map D DL DR C E.ι E.star_emb E.ι_emb (nativeSourceOne C.large)]
  exact checkerboardSourceCrossing_eq_rightRatioBlock _ f c y x

/-- **The opposite square of the row datum** (Lemmas 14.7, 14.13 and 14.20), the packet identity of
`fieldDecoderSquares_of_data` at the shore `L`: `Σ_x s_1(f, c; y, x) e_x^* k' = e_f^* k' q^Z_(c y)`. -/
theorem rowDatum_oppositeL (y : DR.Label) (g : ℕ) (κ : Matrix (Fin q) (Fin T.split.blockCount) ℂ)
    (ρ : Fin q → (Fin 2 → Fin q ⊕ Fin q) → D.presentation.field.K)
    (hρ : ∀ u x z, embed (ρ x z) = (κ * (E.rowFieldLetter y u).packet.cut.chartᴴ) x z)
    (κSlide : ∀ v w : Fin q, rightRatioBlock (leftPowerSourceMatrix embed
        (rowFinalUnit divides twoPower g (nativeSourceOne C.large)).val.val)
        (leftPowerSourceMatrix embed (nativeSourceOne (phasePeriod := phasePeriod) C.large).val.val) v w * κ =
      κ * passageBlock (packetPassage (E.rowFieldLetter y
        (rowFinalUnit divides twoPower g (nativeSourceOne C.large))).packet true).operator v w)
    (y₀ f c : Fin q) :
    ∑ x : Fin q, E.K.complexEmbedding (crossingEntry E.H f.val c.val y₀.val x.val) •
        (E.rowDatum divides twoPower y g κ ρ hρ).decoder x =
      (E.rowDatum divides twoPower y g κ ρ hρ).decoder f ᵥ*
        passageBlock (packetPassage (E.rowDatum divides twoPower y g κ ρ hρ).packet.packet true).operator c y₀ := by
  have slide := E.rowDecoderRows_slide divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) (fun _ => κ) g
    (nativeSourceOne C.large) κSlide c y₀
  have row := congrArg (fun M => M f) slide
  change ∑ x : Fin q, _ • E.rowDecoderRows divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) (fun _ => κ) g
      (nativeSourceOne C.large) x = E.rowDecoderRows divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y)
        (fun _ => κ) g (nativeSourceOne C.large) f ᵥ* _
  simp only [E.crossingEntry_read_rightRatio]
  funext z
  have e := congrFun row z
  simp only [Matrix.mul_apply] at e
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct]
  rw [e]
  rfl

end EvenTableLetters

end SymPlGH.Record.Direct
