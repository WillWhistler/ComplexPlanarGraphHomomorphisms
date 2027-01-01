module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTwistedPins
public import SymPlGH.Evaluation.Odd.Record.PlaceImageLifts
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The lifted images at the moved frame points are the place images of the twisted pins (Lemma 15.17)

Lemma 15.17.

At the cell, a lift `y` in the record field of the images of the points of the shore `b` at the frame point of the last
two slots of sort `b`, moved by the slot twist `g` (`RNatCell.cellPlace`), gives the right multiplications
`R(1 y_h)` read in `ℂ` equal to the place images of the twisted pins at the point `h` read at that slot
(`RNatCell.rightMul_lift_eq_cellPlaceImage`); the points of the outer pairs are the points of the last two slots along
the casts `RNatCell.cellShoreEquiv` (`RNatCell.cellPinsEquiv_apply`).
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

theorem sigma_inl_cast_mk {σ τ : Type} {β : σ ⊕ τ → Type} {s s' : σ} (hs : s' = s) (h : β (Sum.inl s')) :
    (⟨Sum.inl s', h⟩ : Σ x, β x) = ⟨Sum.inl s, cast (congrArg (fun z => β (Sum.inl z)) hs) h⟩ := by
  subst hs
  rfl

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The points of a shore as the points of its slot among the last two.** -/
abbrev cellShoreEquiv (j : Fin 2) : S.outer.X (![false, true] j) ≃ S.outer.X (Fine.lastTwo Y.O.sort j) :=
  Equiv.cast (congrArg S.outer.X (congrFun (cell_last_two Y) j).symm)

theorem pairTupEquivAt_apply {t : Fin 2 → Bool} (ht : t = ![false, true]) (a : oneSlotPt S) :
    (pairTupEquivAt ht a 0, pairTupEquivAt ht a 1) =
      (cast (congrArg S.outer.X (congrFun ht 0).symm) a.1, cast (congrArg S.outer.X (congrFun ht 1).symm) a.2) := by
  subst ht
  rfl

/-- **The outer point pairs are the pairs of points of the last two slots along the casts of the shores.** -/
theorem cellPinsEquiv_apply (a : oneSlotPt S) :
    cellPinsEquiv Y a = (cellShoreEquiv Y 0 a.1, cellShoreEquiv Y 1 a.2) :=
  pairTupEquivAt_apply (cell_last_two Y) a

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

open scoped Notation.Rj Notation.lawsJ

/-- **The frame point of one of the last two slots of the cell moved by the slot twist `g`**, as a place. -/
abbrev cellPlace (g : (Rj).Perms) (j : Fin 2) : Cd.PlaceQ :=
  ⟨Sum.inl (Y.O.sort (Fin.natAdd Y.O.n j)),
    (Fintype.equivFin _).symm (g _ (FrameChain.lastTwoPlace S.outer N.G N.mixed Cd Y.O j))⟩

/-- **A lift of the images at the moved frame point gives the place image of the twisted pins**
(Lemma 15.17): `R(1 y_h)` read in `ℂ` is `cellPlaceImage g j h`, the point `h` read at the slot `j`. -/
theorem rightMul_lift_eq_cellPlaceImage (g : (Rj).Perms) (j : Fin 2) {b : Bool}
    (hb : b = Fine.lastTwo Y.O.sort j) (y : (N.family.code (Sum.inl b)).H → (Rj).Reg → X.L.K)
    (hy : ∀ h t, X.L.complexEmbedding (y h t) = R'.image ⟨Sum.inl b, h⟩ (cellPlace Y N R' X E g j) t ())
    (h : (N.family.code (Sum.inl b)).H) :
    ((Rj).rightMul ((Rj).prod (Rj).unit (y h))).map X.L.complexEmbedding =
      cellPlaceImage Y N R' X E g j (cast (congrArg S.outer.X hb) h) := by
  subst hb
  refine (RecordDatum.rightMul_unit_map_eq_rightMulM (lawsJ) (fun i a b => X.emb_mul_eq i a b) (y h) _
    (hy h)).trans ?_
  have e := sigma_inl_cast_mk (β := fun z => (N.family.code z).H) (FrameChain.lastTwo_eq_natAdd S.outer Y.O j) h
  show rightMulM (Cd.compMul R'.ι) (fun t => R'.image ⟨Sum.inl (Fine.lastTwo Y.O.sort j), h⟩
    (cellPlace Y N R' X E g j) t ()) = _
  rw [e]
  rfl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
