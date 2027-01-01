module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPlaceImageLifts
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The products of the lifted place images at the moved frame points are the twisted pins (Lemma 15.17)

Lemma 15.17.

At the cell, let `y_L`, `y_R` be lifts in the record field of the images of the points of the two shores at places
`j_L`, `j_R`. When these places are the frame points of the last two slots moved by the slot twist `g`
(`RNatCell.cellPlace g 0`, `RNatCell.cellPlace g 1`), the product `R(1 y_L(s₁)) R(1 y_R(s₂))` read in `ℂ` is the twisted
pin `R'(α_g K p_s)` at every outer point pair `s` (`RNatCell.placeLifts_mul_eq_twistedPin`): each factor is the place
image of the twisted pins at its point (`RNatCell.rightMul_lift_eq_cellPlaceImage`), and the twisted pin is the product
of the two place images (`RNatCell.cellTwistedPins_placeFactors`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix

namespace RNatCell

open SymPlGH.Even.Record

open scoped Notation.Rj

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

/-- **The products of the lifted place images at the moved frame points are the twisted pins** (Lemma 15.17): for lifts
`y_L`, `y_R` of the images of the points of the two shores at the places `j_L`, `j_R`, when `j_L`, `j_R` are the frame
points of the last two slots moved by `g`, the product `R(1 y_L(s₁)) R(1 y_R(s₂))` read in `ℂ` is the twisted pin
`R'(α_g K p_s)` at every outer point pair `s`. -/
theorem placeLifts_mul_eq_twistedPin (g : (Rj).Perms) (jL jR : Cd.PlaceQ)
    (hjL : jL = cellPlace Y N R' X E g 0) (hjR : jR = cellPlace Y N R' X E g 1)
    (yL : (N.family.code (Sum.inl false)).H → (Rj).Reg → X.L.K)
    (hyL : ∀ h t, X.L.complexEmbedding (yL h t) = R'.image ⟨Sum.inl false, h⟩ jL t ())
    (yR : (N.family.code (Sum.inl true)).H → (Rj).Reg → X.L.K)
    (hyR : ∀ h t, X.L.complexEmbedding (yR h t) = R'.image ⟨Sum.inl true, h⟩ jR t ()) (s : oneSlotPt S) :
    ((Rj).rightMul ((Rj).prod (Rj).unit (yL s.1))).map X.L.complexEmbedding *
        ((Rj).rightMul ((Rj).prod (Rj).unit (yR s.2))).map X.L.complexEmbedding =
      rightMulM (Cd.compMul R'.ι) (((Rj).slotAction g).map X.L.complexEmbedding *ᵥ
        fun t => ((FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K *
          pairPinCol Y.O.res (cellPairEquiv Y s)) t ()) := by
  subst hjL hjR
  have hb0 : false = Fine.lastTwo Y.O.sort 0 := (congrFun (cell_last_two Y) 0).symm
  have hb1 : true = Fine.lastTwo Y.O.sort 1 := (congrFun (cell_last_two Y) 1).symm
  have a := rightMul_lift_eq_cellPlaceImage Y N R' X E g 0 hb0 yL hyL s.1
  have b := rightMul_lift_eq_cellPlaceImage Y N R' X E g 1 hb1 yR hyR s.2
  rw [a, b, (cellTwistedPins_placeFactors Y N R' X E g).1 s, cellPinsEquiv_apply]
  rfl

/-- **The twisted pins of the cell are orthogonal idempotents** (Lemma 15.17):
`R'(α_g K p_s) R'(α_g K p_s′) = [s = s′] R'(α_g K p_s)`, since each is the product of commuting orthogonal place
idempotents at the two slots and the outer point pairs are the pairs of points of the two slots. -/
theorem twistedPin_mul_twistedPin (g : (Rj).Perms) (s s' : oneSlotPt S) :
    rightMulM (Cd.compMul R'.ι) (((Rj).slotAction g).map X.L.complexEmbedding *ᵥ
        fun t => ((FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K *
          pairPinCol Y.O.res (cellPairEquiv Y s)) t ()) *
      rightMulM (Cd.compMul R'.ι) (((Rj).slotAction g).map X.L.complexEmbedding *ᵥ
        fun t => ((FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K *
          pairPinCol Y.O.res (cellPairEquiv Y s')) t ()) =
      if s = s' then rightMulM (Cd.compMul R'.ι) (((Rj).slotAction g).map X.L.complexEmbedding *ᵥ
        fun t => ((FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K *
          pairPinCol Y.O.res (cellPairEquiv Y s)) t ()) else 0 := by
  obtain ⟨hF, ha, hb, hab⟩ := cellTwistedPins_placeFactors Y N R' X E g
  rw [hF s, hF s']
  have e : ∀ x y x' y', cellPlaceImage Y N R' X E g 0 x * cellPlaceImage Y N R' X E g 1 y *
      (cellPlaceImage Y N R' X E g 0 x' * cellPlaceImage Y N R' X E g 1 y') =
      (cellPlaceImage Y N R' X E g 0 x * cellPlaceImage Y N R' X E g 0 x') *
        (cellPlaceImage Y N R' X E g 1 y * cellPlaceImage Y N R' X E g 1 y') := by
    intro x y x' y'
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (cellPlaceImage Y N R' X E g 1 y), ← hab x' y, Matrix.mul_assoc,
      ← Matrix.mul_assoc (cellPlaceImage Y N R' X E g 0 x)]
  rw [e, ha, hb]
  by_cases h : s = s'
  · subst h
    simp
  · have hne : (cellPinsEquiv Y s).1 ≠ (cellPinsEquiv Y s').1 ∨ (cellPinsEquiv Y s).2 ≠ (cellPinsEquiv Y s').2 := by
      by_cases h1 : (cellPinsEquiv Y s).1 = (cellPinsEquiv Y s').1
      · exact Or.inr fun h2 => h ((cellPinsEquiv Y).injective (Prod.ext h1 h2))
      · exact Or.inl h1
    rcases hne with hne | hne <;> simp only [h, hne, ↓reduceIte, Matrix.zero_mul, Matrix.mul_zero]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
