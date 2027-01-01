module

public import SymPlGH.Even.Direct.CodeUnits
public import SymPlGH.Even.Direct.Route.RouteFrame
public import SymPlGH.Evaluation.Odd.Record.FrameRoot

/-!
# The frame of the route datum and its root

For Lemma 14.24: the two pointed codes `Q_L, Q_R` and one copy `D_v` of the class code for each distinct passage in
the finite orbit of the source passages, the projection of the regular frame imposed once at the exterior; with
Lemma 13.27 (the slot resolution of the regular frame and its realisable elements) and Lemma 14.34 (at the regular
reference a minimal nonzero projection `h` is chosen).

The entrance data of the route (`RouteEntrance`) are the exchanges of the three codes with their mates, copy laws and
anchors, the probe placements, the mirror placement with its conjugation laws, the finiteness of the rays and the
roots of the copy scales. The frame of the route datum is fixed with them, before the letters of the table: the local
code family (`routeFamily`), its full sort (`routeSort`), a slot resolution of its regular frame with algebraic
coordinates (`routeResolution`), the actual elements of the code placements (`routeActualsAt`, on the local palette
at the period of the entrance carriers, with the coefficients of the datum), and the root of the regular reference
(`routeRoot`, `routeReading`: a choice of `exists_frameRootAt`, so a datum on this frame is rooted there).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted
  FieldReaderCycle
open scoped Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

/-- **The entrance data of the route** (Section 13): the exchanges of the three codes with their mates, the
copy laws and the anchors of the two pointed codes at their roots, the probe placements, the mirror placement with
its conjugation laws, the finiteness of the rays, the roots of the copy scales in the field of the datum, and the
period of the phases dividing the period, a power of two. -/
structure RouteEntrance where
  ex : ∀ s t : EntranceCode, NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
    (entranceCodeWord s) (entranceCodeWord t) (entranceCodeChart D DL DR C s) (entranceCodeChart D DL DR C t)
  opposite : ∀ s t, (ex t s).exchange = (ex s t).exchangeᴴ
  fixes : ∀ s, (ex s s).exchange * copyMatrix (EntranceCodeType D (L := L) (T := T) DR s) =
    copyMatrix (EntranceCodeType D (L := L) (T := T) DR s)
  probes : ∀ c, Nonempty (NativeProbePlacement D.residuePalette (FieldReaderCycle.rightCarryColour q q)
    D.presentation.field.complexEmbedding true (entranceCodeWord c) (entranceCodeChart D DL DR C c))
  M : MarkedMirrorPlacement D.residuePalette
  edge : ∀ i j, D.presentation.field.complexEmbedding (D.presentation.block i j ^ (M.period - 1)) =
    star (D.presentation.field.complexEmbedding (D.presentation.block i j))
  left : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.leftFields.get (M.leftLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get i a))
  right : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.rightFields.get (M.rightLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get i a))
  conjK : D.presentation.field.K →+* D.presentation.field.K
  keep : ∀ z, D.presentation.field.complexEmbedding (conjK z) = star (D.presentation.field.complexEmbedding z)
  finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite
  fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n
  colR : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
    (ex t .right).exchange *ᵥ (Pi.single (a, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1 :
      EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .right → ℂ) =
    Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), a) 1
  colL : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
    (ex t .left).exchange *ᵥ (Pi.single (a, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1 :
      EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .left → ℂ) =
    Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), a) 1
  divides : phasePeriod ∣ period
  twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a

variable {D DL DR C} (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
  [DecidableEq (ClassVariant D DL DR C)]

/-- **The code family of the route datum** (for Lemma 14.32): the local family of the copies of
`D_R` and of `Q_L`, `Q_R`. -/
abbrev routeFamily : CodeFamily (VariantCode D DL DR C) :=
  localCodes D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite

/-- The route family has at least two points. -/
theorem routeFamily_card : 2 ≤ Fintype.card (routeFamily X).Pt :=
  localCodes_card_pt D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite

/-- The cross entries of the route family are algebraic. -/
theorem routeFamily_cross_algebraic : ∀ s t x y, IsAlgebraic ℚ ((routeFamily X).cross s t x y) :=
  localCross_algebraic D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite

/-- **The full sort of the route frame** (Lemma 13.27): every code repeated as often as it has points. -/
abbrev routeSort := fullSort (routeFamily X) (routeFamily_card X)

/-- The route sort is full. -/
theorem routeSort_full : ∀ s, (routeFamily X).slotCount (routeSort X) s = Fintype.card ((routeFamily X).X s) :=
  fullSort_full _ _

/-- The route family has an algebraic slot resolution. -/
theorem exists_routeResolution :
    ∃ (k : ℕ) (R : (routeFamily X).SlotResolution (routeSort X) k), ∀ x i, IsAlgebraic ℚ (R.ι x i) :=
  exists_routeFrame _ _ (routeFamily_cross_algebraic X)

/-- The rank of the regular range of the route frame. -/
def routeRank : ℕ := (exists_routeResolution X).choose

/-- **The slot resolution of the route frame** (Lemma 13.27), with algebraic coordinates. -/
def routeResolution : (routeFamily X).SlotResolution (routeSort X) (routeRank X) :=
  (exists_routeResolution X).choose_spec.choose

/-- The route resolution is algebraic. -/
theorem routeResolution_algebraic : ∀ x i, IsAlgebraic ℚ ((routeResolution X).ι x i) :=
  (exists_routeResolution X).choose_spec.choose_spec

/-- **The actual elements of the route frame** (for Lemma 14.32): those of the code placements on the local
palette at the period of the entrance carriers, with the coefficients of the datum. -/
def routeActualsAt : RangeActuals (routeResolution X) :=
  routeActuals D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite period
    C.torsion (Ex := D.presentation.field) (RingHom.id D.presentation.field.K) (fun _ => rfl) _ _
    (routeResolution_algebraic X) (localCodeUnit_mem D DL DR C X.ex X.opposite X.fixes X.probes X.fixed)

/-- **The root of the route frame exists** (for Lemma 14.32): a root of the regular reference for
the actual elements. -/
theorem exists_routeRoot : ∃ h e, FrameRootAt (routeResolution X) (routeActualsAt X).act h e :=
  exists_frameRootAt _ (routeSort_full X)
    (compMulOf_algebraic _ (routeFamily_cross_algebraic X) (routeResolution_algebraic X))
    (compressedUnit_algebraic _ (routeResolution_algebraic X)) _ (routeActualsAt X).act_unit
    (routeActualsAt X).act_algebraic

/-- **The root of the route frame** (for Lemma 14.32). -/
def routeRoot : Fin (routeRank X) → ℂ := (exists_routeRoot X).choose

/-- **The reading idempotent of the route frame** (for Lemma 14.32). -/
def routeReading : Fin (routeRank X) → ℂ := (exists_routeRoot X).choose_spec.choose

/-- The route root is a frame root of the route resolution. -/
theorem routeRoot_frameRootAt : FrameRootAt (routeResolution X) (routeActualsAt X).act (routeRoot X) (routeReading X) :=
  (exists_routeRoot X).choose_spec.choose_spec

end SymPlGH.Record.Direct
