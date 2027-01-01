module

public import SymPlGH.Paper.Section14LeafF8DecoderKey

/-!
# The passages of the copies `D_{c₁}`, `D_{c₃}` through the letters of the readout of `F₈`: the statements

The readout `k_f` of the constant weight at the half-degree one reads the word `M̂_f^∨ W^{(3)} A_R` of the coupon of
its decoder: the dual field current of a label `x` of `Bank_L`, the dual of the mate of the carrier `W^{(3)}`, and the
strand `A_R`. In the coordinates of these letters the decoder is the sum over the colours `y` of
`λ_y ⊗ (t_keep + t_shift) ⊗ e_y`: the image `λ_y` of the range projector of the carrier read at `y`, the images
`t_s` of the two pieces of `T`, and the colour `y`.

This file names these vectors (`carrierVec`, `pieceVec`) and states, as propositions, how the copies `D_{c₁}`,
`D_{c₃}` pass the three letters in the coordinates of the letters (the labelled names of the route):

* `CarrierReflects`: a label `K` passing the dual carrier on `λ_y` returns as `2J - K`, `J` the class of `y`;
* `PieceMoves`: a label `K` passing the dual field current on `t_s` is kept (`s` false) or displaced by `2`;
* `StrandExchanges`: a label passes the strand `A_R` at a colour unchanged;
* `VectorsLive`: some `λ_y` is nonzero, and both `t_s` are nonzero at a label whose chart contains `T`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.LeafF8.Permit

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.Decision.Even.Exist
open scoped Matrix

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {period phasePeriod : ℕ}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin 8 ↪ Fin 8 ⊕ Fin 8) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour 8 8) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- The tag of the dual carrier: the mate of the carrier `W^{(3)}` of the string of grade one. -/
abbrev mateTag : RightCarryLabel period phasePeriod := (stringLabel C X.divides X.twoPower 1).mate

/-- The letter of the dual carrier in the table of the route. -/
abbrev mateLetter : ℕ := tableLetterIndex D DL DR (.inl (.inl (mateTag X)))

/-- The letter of the field current of a label `x` of `Bank_L` on the path `3 → 1`. -/
abbrev currentLetter (x : DL.Label) : ℕ :=
  tableLetterIndex D DL DR (fieldCurrentKey D DL DR false x (stringLabel C X.divides X.twoPower 1).start)

theorem letter_mem_names (k : EntranceTableKey D period phasePeriod DL DR) :
    tableLetterIndex D DL DR k ∈ (routeKeyData X (routeTyping X)).names :=
  List.mem_append_left _ (((routeLetters X).mem_oldLetters _).mpr ⟨k, rfl⟩)

theorem strandR_mem_names :
    (routeTable X (routeTyping X)).L.strandR ∈ (routeKeyData X (routeTyping X)).names :=
  List.mem_append_right _ (by simp)

/-- The labelled name of the dual carrier. -/
abbrev mateName := routeLabelledName X (routeTyping X) (mateLetter X) (letter_mem_names X _)

/-- The labelled name of the field current of `x`. -/
abbrev currentName (x : DL.Label) := routeLabelledName X (routeTyping X) (currentLetter X x) (letter_mem_names X _)

/-- The labelled name of the strand `A_R`. -/
abbrev strandName := routeLabelledName X (routeTyping X) (routeTable X (routeTyping X)).L.strandR (strandR_mem_names X)

/-- **The image of the range projector of the carrier read at a colour** `y`, in the coordinates of the letter of the
dual carrier: the vector `λ_y`. -/
def carrierVec (y : Fin 8) (b : Fin ((routeTable X (routeTyping X)).alphabet.dim (mateLetter X))) : ℂ :=
  ∑ c : Fin 1 → Fin 8 ⊕ Fin 8,
    ((D.rightCarryChartForControl (half := (mateTag X).power.val) DR.control C.positive C.hadamard C.fine
        (C.coarse (mateTag X).power)).carryChart * (C.packetAt DL.control (mateTag X)).val.cut.chartᴴ) y c *
      (routeLetters X).K.complexEmbedding (orEmbed (routeLetters X).embed (mateLetter X, false) b.val (List.ofFn c))

/-- **The image of a piece of `T`** in the coordinates of the letter of the field current of `x`: the vector `t_s`. -/
def pieceVec (x : DL.Label) (s : Bool) (b : Fin ((routeTable X (routeTyping X)).alphabet.dim (currentLetter X x))) : ℂ :=
  ∑ p : Fin 8 × Fin 8, piece s p.1 p.2 *
    (routeLetters X).K.complexEmbedding (orEmbed (routeLetters X).embed (currentLetter X x, false) b.val
      (List.ofFn (leftPins p)))

/-- The dimension of the strand `A_R` is the number of colours. -/
theorem dim_strandR : (routeTable X (routeTyping X)).alphabet.dim (routeTable X (routeTyping X)).L.strandR = 8 :=
  ReplayTable.dim_strand _ true

/-- **A label passing the dual carrier on `λ_y` returns as `2J - K`** (`J` the class of `y`), for the copies of the
variants of the sources `t₁`, `t₃`. -/
def CarrierReflects (t₁ t₃ : NativeSourceUnit period phasePeriod) : Prop :=
  ∀ v, (v = sourceVariant D DL DR C t₁ ∨ v = sourceVariant D DL DR C t₃) →
    ∀ (y : Fin 8) (K K' : FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)),
      passageBlock (((mateName X).carrier true).pass (.inl v)) K K' *ᵥ carrierVec X y =
        if classNum DR.control.conjugate K' = 2 * (y.val : ZMod 4) - classNum DR.control.conjugate K then
          carrierVec X y else 0

/-- **A label passing the dual field current on `t_s` is kept or displaced by `2`**, for the copies of the variants of
the sources `t₁`, `t₃`, at a label `x` whose carried chart contains the range of `T`. -/
def PieceMoves (t₁ t₃ : NativeSourceUnit period phasePeriod) (x : DL.Label) : Prop :=
  ∀ v, (v = sourceVariant D DL DR C t₁ ∨ v = sourceVariant D DL DR C t₃) →
    ∀ (s : Bool) (K K' : FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)),
      passageBlock (((currentName X x).carrier true).pass (.inl v)) K K' *ᵥ pieceVec X x s =
        if classNum DR.control.conjugate K' = classNum DR.control.conjugate K + (if s then 2 else 0) then
          pieceVec X x s else 0

/-- **A label passes the strand `A_R` at a colour unchanged**, for the copies of the variants of the sources `t₁`,
`t₃`. -/
def StrandExchanges (t₁ t₃ : NativeSourceUnit period phasePeriod) : Prop :=
  ∀ v, (v = sourceVariant D DL DR C t₁ ∨ v = sourceVariant D DL DR C t₃) →
    ∀ (y : Fin 8) (K K' : FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)),
      passageBlock (((strandName X).carrier false).pass (.inl v)) K K' *ᵥ
          Pi.single (Fin.cast (dim_strandR X).symm y) 1 =
        if K = K' then Pi.single (Fin.cast (dim_strandR X).symm y) 1 else 0

/-- **The vectors of the readout are live**: some `λ_y` is nonzero, and, at a label `x` whose carried atom chart
contains `T`, so are both images `t_s` of the pieces of `T`. (Both pieces are then reached: `T` is the orthogonal sum of
its two pieces of equal norm, so the projection onto the chart of neither piece vanishes.) -/
def VectorsLive (x : DL.Label) : Prop :=
  (L.carriedAtomProbeChart x.selected.representative DL.root *
      (L.carriedAtomProbeChart x.selected.representative DL.root)ᴴ) *ᵥ (fun p => matT p.1 p.2) =
      (fun p => matT p.1 p.2) →
    (∃ y, carrierVec X y ≠ 0) ∧ ∀ s, pieceVec X x s ≠ 0

end SymPlGH.Paper.LeafF8.Permit
