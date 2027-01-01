module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedOuter
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedReaders
public import SymPlGH.Evaluation.Odd.Record.Wire.WireDatum
public import SymPlGH.Even.Record.SlotImageAlgebraic

/-!
# The frame parts of Lemma 15.19 and the scalar at the root at the fused datum over the extended family

See Lemmas 15.17, 15.19 and 17.24.

A placement of two code families with charged carriers, and the passages of the codes of the first through the codes of
the second as members, place their sum (`ChargedCodePlacement.sum`): the crossings of a code of the second through a
code of the first are the adjoint passages. The new codes of the verification component (`NewCodes`) are placed on the
local palette by `NewCodes.Placement`: a placement of the new codes with their half-passages through the charged
letters, and the passages of the outer codes through the new codes as members. With the outer codes on their class
charts this places the extended family with its charged carriers (`NewCodes.Placement.familyPlacement`). The fused
record of `NewCodes.exists_fusedRecord` exists with the root a minimal nonzero available projection for the actual
elements of the outer and the new codes (`NewCodes.Placement.exists_fusedRecord_available`). For charged input data
over the extended family with readers of the fused letters, the frame parts of Lemma 15.19 and the scalar at the root
hold at the fused inputs (`NewCodes.Placement.fusedInputs_frameParts`, `fusedInputs_rootScalarAt`) from three named
inputs: the coupons of the fused datum read on the flat words (Theorem 15.22), the readers of the fused letters actual
(Lemma 15.17) and the root a minimal nonzero available projection (Section 15). The record field splits the
centre of the fused datum when it splits that of the charged datum, for charged data on any resolved frame
(`ResolvedChargedData.fused_minimalCentral`, `fused_centralIdemsFromField`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces Word PhysicalFrame
open SymPlGH.Record.Direct (emptyChart unitColumn copyProduct)
open PlanarCounting.Statement (ExactFieldPresentation)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period]

/-! ## The placement of a sum of two code families -/

section Sum

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {F : CodeFamily σ} {G : CodeFamily τ}
  (mixed : MixedCrossing F G) {V W : ℕ → F.Carrier (Fin q)} {V₂ W₂ : ℕ → G.Carrier (Fin q)}
  (bVon : ∀ m s t, ProbeHalfBraid (mixed.mix s t) ((V m).pass s) ((V₂ m).pass t))
  (bVno : ∀ m s t, ProbeHalfBraid (mixed.mix s t)ᴴ ((V₂ m).pass t) ((V m).pass s))
  (bWon : ∀ m s t, ProbeHalfBraid (mixed.mix s t) ((W m).pass s) ((W₂ m).pass t))
  (bWno : ∀ m s t, ProbeHalfBraid (mixed.mix s t)ᴴ ((W₂ m).pass t) ((W m).pass s))

/-- The charged carrier of the summed carriers passes the old sorts as the charged carrier of the old carriers. -/
theorem chargedCarrier_sum_inl (a : Fin (2 * period)) (s : σ) :
    (chargedCarrier period (fun m => Carrier.sum mixed (V m) (V₂ m) (bVon m) (bVno m))
      (fun m => Carrier.sum mixed (W m) (W₂ m) (bWon m) (bWno m)) a).pass (Sum.inl s) =
      (chargedCarrier period V W a).pass s := by
  unfold chargedCarrier
  split <;> rfl

/-- The charged carrier of the summed carriers passes the new sorts as the charged carrier of the new carriers. -/
theorem chargedCarrier_sum_inr (a : Fin (2 * period)) (t : τ) :
    (chargedCarrier period (fun m => Carrier.sum mixed (V m) (V₂ m) (bVon m) (bVno m))
      (fun m => Carrier.sum mixed (W m) (W₂ m) (bWon m) (bWno m)) a).pass (Sum.inr t) =
      (chargedCarrier period V₂ W₂ a).pass t := by
  unfold chargedCarrier
  split <;> rfl

/-- The charts of the codes of both families. -/
def sumChart {cF : σ → Word (Letter (FramedCyclicPresentation.localPalette D period))}
    {cG : τ → Word (Letter (FramedCyclicPresentation.localPalette D period))}
    (AF : ∀ s, Matrix (Fin (len (cF s)) → Fin q ⊕ Fin q) (F.X s) ℂ)
    (AG : ∀ t, Matrix (Fin (len (cG t)) → Fin q ⊕ Fin q) (G.X t) ℂ) :
    ∀ x, Matrix (Fin (len (Sum.elim cF cG x)) → Fin q ⊕ Fin q) ((F.sum G mixed).X x) ℂ
  | .inl s => AF s
  | .inr t => AG t

/-- **The placement of the sum of two code families with charged carriers** (Lemmas 17.24 and 15.17): the codes of
each family on their words and charts; the crossings of a code of the first family through a code of the second are the
mixed passages, the reverse crossings their adjoints. -/
def ChargedCodePlacement.sum (Po : ChargedCodePlacement D period F V W) (Pn : ChargedCodePlacement D period G V₂ W₂)
    (hmix : ∀ s t, mixed.mix s t ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (Po.codeWord s)) (shores (Pn.codeWord t)))
      (Fin.append (shores (Pn.codeWord t)) (shores (Po.codeWord s)))
      (Fin.append (currents (Po.codeWord s)) (currents (Pn.codeWord t)))
      (Fin.append (currents (Pn.codeWord t)) (currents (Po.codeWord s)))
      (orderedProductChart (Po.codeChart s) (Pn.codeChart t)) (orderedProductChart (Pn.codeChart t) (Po.codeChart s)))
    (hmix' : ∀ s t, (mixed.mix s t)ᴴ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (Pn.codeWord t)) (shores (Po.codeWord s)))
      (Fin.append (shores (Po.codeWord s)) (shores (Pn.codeWord t)))
      (Fin.append (currents (Pn.codeWord t)) (currents (Po.codeWord s)))
      (Fin.append (currents (Po.codeWord s)) (currents (Pn.codeWord t)))
      (orderedProductChart (Pn.codeChart t) (Po.codeChart s)) (orderedProductChart (Po.codeChart s) (Pn.codeChart t))) :
    ChargedCodePlacement D period (F.sum G mixed) (fun m => Carrier.sum mixed (V m) (V₂ m) (bVon m) (bVno m))
      (fun m => Carrier.sum mixed (W m) (W₂ m) (bWon m) (bWno m)) where
  pts
    | .inl s => Po.pts s
    | .inr t => Pn.pts t
  codeWord := Sum.elim Po.codeWord Pn.codeWord
  codeChart := sumChart mixed Po.codeChart Pn.codeChart
  codeIso
    | .inl s => Po.codeIso s
    | .inr t => Pn.codeIso t
  codeTyped
    | .inl s => Po.codeTyped s
    | .inr t => Pn.codeTyped t
  codeAlgebraic
    | .inl s => Po.codeAlgebraic s
    | .inr t => Pn.codeAlgebraic t
  codeWire
    | .inl s => Po.codeWire s
    | .inr t => Pn.codeWire t
  unit
    | .inl s => Po.unit s
    | .inr t => Pn.unit t
  mul
    | .inl s => Po.mul s
    | .inr t => Pn.mul t
  cross
    | .inl s, .inl s' => Po.cross s s'
    | .inl s, .inr t => hmix s t
    | .inr t, .inl s => hmix' s t
    | .inr t, .inr t' => Pn.cross t t'
  pass := fun a x => match x with
    | .inl s => by
      unfold chargedDCarrier
      rw [chargedCarrier_sum_inl]
      exact Po.pass a s
    | .inr t => by
      unfold chargedDCarrier
      rw [chargedCarrier_sum_inr]
      exact Pn.pass a t

end Sum

/-! ## The pair words of the fused letters -/

section Pair

variable (D period) in
/-- **The pin chart of the pair word of a fused letter**, on the coordinates of the pair. -/
abbrev pairPinChart (j : Fin 2) :
    Matrix (Fin (len (chargeWord (FramedCyclicPresentation.localPalette D period) period
      (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period j))) →
        Fin q ⊕ Fin q) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) ℂ :=
  (wordPinChart (chargeWord (FramedCyclicPresentation.localPalette D period) period
    (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period j))).submatrix id
    (chargeWordIndex (FramedCyclicPresentation.localPalette D period) period (localPalette_leftOrder_dvd D period)
      (localPalette_rightOrder_dvd D period) (chargedPair period j)).symm

end Pair

/-! ## The new codes of the verification component -/

variable {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

namespace NewCodes

variable (N : NewCodes S)

/-- **The placement of the new codes on the local palette** (Lemmas 17.24 and 15.17): a
placement of the new codes with their half-passages through the charged letters (for every new code a point, a word
and an isometric chart vanishing off the typed tuples, with its identity, unit and COPY product, the crossings of the
new codes and the passages of the new codes through the charged letters as members), and the passages of the outer
codes through the new codes as members, at the class charts of the outer codes. -/
structure Placement extends ChargedCodePlacement D period N.G N.passV N.passW where
  /-- The passages of the outer codes through the new codes (Lemma 15.17). -/
  mix : ∀ s t, N.mixed.mix s t ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
    (Fin.append (shores (outerCodeWord D period s)) (shores (codeWord t)))
    (Fin.append (shores (codeWord t)) (shores (outerCodeWord D period s)))
    (Fin.append (currents (outerCodeWord D period s)) (currents (codeWord t)))
    (Fin.append (currents (codeWord t)) (currents (outerCodeWord D period s)))
    (orderedProductChart (outerCodeChart S.charts s) (codeChart t))
    (orderedProductChart (codeChart t) (outerCodeChart S.charts s))
  /-- **The source identification for the new codes** (Lemma 15.16: the bundles have realisable half-passages through
  `V` and `Vᵛ` with the source identification): the core `H` of the presentation intertwines the half-passages of the
  new codes through the charged carriers of grade one, `H : V_1 → W_1`. -/
  source : Carrier.Hom (N.passV 1) (N.passW 1) (core D.presentation)
  /-- **The comparison code `J` of each fused letter** (Lemma 15.17). -/
  jsrt : Fin 2 → N.τ
  /-- **The opened points of `J` act on the pair** (Lemma 15.17: the action of the point `λ` of the opened `J` at `(i,
  j)` is the orthogonal projection of `Y_(ij)`, and the projections of the distinct points sum to `I`): a reader of the
  pair carrier by `J`, natural for the passages of all codes through the pair. -/
  jreader : ∀ j, N.family.Reader (pairCarrier period N.V' N.W' j) (Sum.inr (jsrt j))
  /-- The projections of the points of `J` have algebraic entries (Section 15). -/
  jalgebraic : ∀ j x u v, IsAlgebraic ℚ ((jreader j).proj x u v)
  /-- **The reader is actual** (Lemma 15.17: the reader and its adjoint are realisable): the coaction
  `w ↦ Σ_x x ⊗ ρ_x w` of the points of `J` is a member from the pin chart of the pair to the chart of `J` and the pin
  chart. -/
  jactual : ∀ j, (fun (cy : N.G.X (jsrt j) × WordIdx (fun _ : Fin (Charged.dLetters period) => q)
      (chargedPair period j)) y => (jreader j).proj cy.1 cy.2 y) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
    (shores (chargeWord (FramedCyclicPresentation.localPalette D period) period (localPalette_leftOrder_dvd D period)
      (localPalette_rightOrder_dvd D period) (chargedPair period j)))
    (Fin.append (shores (codeWord (jsrt j))) (shores (chargeWord (FramedCyclicPresentation.localPalette D period)
      period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period j))))
    (currents (chargeWord (FramedCyclicPresentation.localPalette D period) period (localPalette_leftOrder_dvd D period)
      (localPalette_rightOrder_dvd D period) (chargedPair period j)))
    (Fin.append (currents (codeWord (jsrt j))) (currents (chargeWord (FramedCyclicPresentation.localPalette D period)
      period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period j))))
    (pairPinChart D period j) (orderedProductChart (codeChart (jsrt j)) (pairPinChart D period j))

namespace Placement

variable {N} (Np : N.Placement)

/-- The words of the codes of the extended family. -/
abbrev familyWord : Bool ⊕ N.τ → Word (Letter (FramedCyclicPresentation.localPalette D period)) :=
  Sum.elim (outerCodeWord D period) Np.codeWord

/-- The charts of the codes of the extended family. -/
abbrev familyChart : ∀ x, Matrix (Fin (len (Np.familyWord x)) → Fin q ⊕ Fin q) (N.family.X x) ℂ :=
  sumChart N.mixed (cF := outerCodeWord D period) (cG := Np.codeWord) (outerCodeChart S.charts) Np.codeChart

variable {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder}
  (xfer : FineToLocal D period X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (C : FramedCyclicPresentation D period) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
/-- **The placement of the extended family with its charged carriers** (Lemma 15.17): the outer codes on
their class charts and the new codes on their placement; the passages of the outer codes through the new codes are
members, and the reverse crossings are their adjoints (`local_adjoint`). -/
def familyPlacement : ChargedCodePlacement D period N.family N.V' N.W' :=
  ChargedCodePlacement.sum N.mixed N.braidV_on N.braidV_no N.braidW_on N.braidW_no (S.outerCodePlacement xfer roots)
    Np.toChargedCodePlacement Np.mix (fun s t => local_adjoint C conj keep (Np.mix s t))


end Placement

end NewCodes

section ResolvedSplit

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k}
  {Lt : ResolvedLetters Fr (2 * period) (fun _ => q)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}

end ResolvedSplit

section Split

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {V W : ℕ → F.Carrier (Fin q)} {letterSort : Fin (2 * period) → σ}
  {rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a)}

end Split

namespace NewCodes.Placement

variable {N : NewCodes S} (Np : N.Placement)

/-- **The fused record over the extended family rooted at a minimal nonzero available projection for the actual
elements of the outer and the new codes** (Section 15): the data of `NewCodes.exists_fusedRecord`
at the opening `O` of the old codes, with the input `AvailableRoot` of the extended family. -/
theorem exists_fusedRecord_available (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (roots : D.ConjugationRoots) (O : OuterOpening S.outer) (hO : ∀ x i, IsAlgebraic ℚ (O.res.ι x i)) :
    ∃ (k' : ℕ) (R' : N.family.SlotResolution (extSort (Sum.inl ∘ O.sort) (Fintype.card (Σ t, N.G.X t)) N.newSort) k')
      (X : ChargedInputData D period R' N.V' N.W' (fun a => Sum.inl (chargedShore period a)) N.rd'),
      (∀ x, N.family.slotCount (extSort (Sum.inl ∘ O.sort) (Fintype.card (Σ t, N.G.X t)) N.newSort) x =
        Fintype.card (N.family.X x)) ∧
      (∀ x i, R'.ι x i ∈ X.L.complexEmbedding.range) ∧ (∀ x i, O.res.ι x i ∈ X.L.complexEmbedding.range) ∧
      X.seed = supportSeed D period pair ∧ X.L.complexEmbedding X.root = 1 ∧ X.fields = recordFields D X.ι ∧
      X.block = recordBlock D ∧ X.invRoot = (1 : ℂ)⁻¹ ∧ X.AvailableRoot Np.familyWord Np.familyChart ∧
      (∀ a, X.base.IsAtomIdem a → X.base.MinimalCentral a) ∧ X.base.CentralIdemsFromField X.base_laws := by
  obtain ⟨⟨conj, keep⟩, sqrts⟩ := roots.lower
  obtain ⟨Y, hl, hr, xfer⟩ := exists_fineBank_exact C finite pair conj keep sqrts
  have fullExt := N.slotCount_extSort_family O.sort O.full
  obtain ⟨k', R', ιAlg'⟩ := N.family.slotResolution_exists_algebraic _ fullExt N.family_cross_algebraic
  obtain ⟨hV, hW⟩ := N.mates C finite
  obtain ⟨m, e, he, hsum⟩ := exists_compAtomFamily R' (Charged.dLetters period) (fun _ => q)
    (chargedDCarrier period N.V' N.W') (Charged.ddual period) N.family_cross_algebraic ιAlg'
    (chargedInputs period D.presentation (FramedCyclicPresentation.localPalette D period) R' N.V' N.W'
      (recordFields₀ D) (recordBlock D) (1 : ℂ)⁻¹ (supportSeed D period pair)
      (fun a => Sum.inl (chargedShore period a)))
  let T : Finset ℂ := (Finset.univ.image (fun p : N.family.Tup (extSort (Sum.inl ∘ O.sort) _ N.newSort) × Fin k' =>
      R'.ι p.1 p.2) ∪ Finset.univ.image (fun p : S.outer.Tup O.sort × Fin O.k => O.res.ι p.1 p.2)) ∪
    Finset.univ.image (fun p : Fin m × Fin k' => e p.1 p.2)
  have hT : ∀ z ∈ T, IsAlgebraic ℚ z := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz; exact ιAlg' p.1 p.2
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz; exact hO p.1 p.2
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz; exact (he p.1).1 p.2
  obtain ⟨X, h1, h2, h3, h4, h5, h6, hav⟩ :=
    (Np.familyPlacement xfer sqrts C conj keep).exists_chargedInputData_available R' N.rd' fullExt
      N.family_cross_algebraic ιAlg' hV hW N.carrier_algebraic N.reader_algebraic 1 one_ne_zero isAlgebraic_one
      (supportSeed D period pair) (supportSeed_norm D period pair) (supportSeed_algebraic D period pair) T hT
  have hrange : ∀ j i, e j i ∈ X.L.complexEmbedding.range := fun j i =>
    h6 _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j, i), Finset.mem_univ _, rfl⟩))
  refine ⟨k', R', X, fullExt, fun x i => h6 _ ?_, fun x i => h6 _ ?_, h1, h2, h3, h4, h5, hav,
    X.minimalCentral_of_atoms e (fun j => (he j).2) hsum hrange,
    X.centralIdemsFromField_of_atoms e (fun j => (he j).2) hsum hrange⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, i), Finset.mem_univ _, rfl⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, i), Finset.mem_univ _, rfl⟩))

/-- **The fused record over the extended family with the readers of the comparison code** (Section 15): the
data of `NewCodes.exists_fusedRecord` at the opening `O` of the old codes, the root a minimal nonzero available
projection for the actual elements of the outer and the new codes, and the readers of the fused letters from the opened
points of `J`, actual. The record field contains the values of the opened readers of `J` and the square roots `√n`,
`n ≤ q`, of the conjugation roots (Section 15). -/
theorem exists_fusedRecord_readers (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (roots : D.ConjugationRoots) (O : OuterOpening S.outer) (hO : ∀ x i, IsAlgebraic ℚ (O.res.ι x i)) :
    ∃ (k' : ℕ) (R' : N.family.SlotResolution (extSort (Sum.inl ∘ O.sort) (Fintype.card (Σ t, N.G.X t)) N.newSort) k')
      (X : ChargedInputData D period R' N.V' N.W' (fun a => Sum.inl (chargedShore period a)) N.rd')
      (E : X.ExtendedReaders),
      (∀ x, N.family.slotCount (extSort (Sum.inl ∘ O.sort) (Fintype.card (Σ t, N.G.X t)) N.newSort) x =
        Fintype.card (N.family.X x)) ∧
      (∀ x i, R'.ι x i ∈ X.L.complexEmbedding.range) ∧ (∀ x i, O.res.ι x i ∈ X.L.complexEmbedding.range) ∧
      X.seed = supportSeed D period pair ∧ X.L.complexEmbedding X.root = 1 ∧ X.fields = recordFields D X.ι ∧
      X.block = recordBlock D ∧ X.invRoot = (1 : ℂ)⁻¹ ∧ X.AvailableRoot Np.familyWord Np.familyChart ∧
      E.srt = (fun j => Sum.inr (Np.jsrt j)) ∧ X.ReadersActual E Np.familyWord Np.familyChart ∧
      (∀ a, X.base.IsAtomIdem a → X.base.MinimalCentral a) ∧ X.base.CentralIdemsFromField X.base_laws ∧
      (∀ n ≤ q, ∃ root : X.L.K, X.L.complexEmbedding root = balancedCopyScale n) := by
  obtain ⟨⟨conj, keep⟩, sqrts⟩ := roots.lower
  obtain ⟨Y, hl, hr, xfer⟩ := exists_fineBank_exact C finite pair conj keep sqrts
  have fullExt := N.slotCount_extSort_family O.sort O.full
  obtain ⟨k', R', ιAlg'⟩ := N.family.slotResolution_exists_algebraic _ fullExt N.family_cross_algebraic
  obtain ⟨hV, hW⟩ := N.mates C finite
  have hmulAlg : ∀ t xz, IsAlgebraic ℚ
      (N.family.compMulOf (extSort (Sum.inl ∘ O.sort) (Fintype.card (Σ t, N.G.X t)) N.newSort) R'.ι t xz) :=
    fun t xz => (R'.resolvedFrame_algebraic N.family_cross_algebraic ιAlg').mul t xz
  let TJ : Finset ℂ := Finset.univ.biUnion fun j : Fin 2 => Finset.univ.image fun
      t : Fin (N.family.slotCount (extSort (Sum.inl ∘ O.sort) (Fintype.card (Σ t, N.G.X t)) N.newSort)
          (Sum.inr (Np.jsrt j))) ×
        (Fin k' × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) ×
        (Fin k' × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) =>
      SymPlGH.Even.Record.actionReader
        (N.family.compMulOf (extSort (Sum.inl ∘ O.sort) (Fintype.card (Σ t, N.G.X t)) N.newSort) R'.ι)
        (SymPlGH.Even.Record.slotIdem R' (Sum.inr (Np.jsrt j)) t.1) (Np.jreader j).proj t.2.1 t.2.2
  have hTJ : ∀ z ∈ TJ, IsAlgebraic ℚ z := by
    intro z hz
    obtain ⟨j, -, hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hz
    rw [SymPlGH.Even.Record.actionReader_apply]
    exact SymPlGH.AlgEntries.sum _ _ fun x _ => (SymPlGH.AlgEntries.sum _ _ fun s _ =>
      (hmulAlg _ _).mul (SymPlGH.Even.Record.slotIdem_algebraic R' N.family_cross_algebraic ιAlg' _ _ _ s)).mul
        (Np.jalgebraic j x _ _)
  obtain ⟨m, e, he, hsum⟩ := exists_compAtomFamily R' (Charged.dLetters period) (fun _ => q)
    (chargedDCarrier period N.V' N.W') (Charged.ddual period) N.family_cross_algebraic ιAlg'
    (chargedInputs period D.presentation (FramedCyclicPresentation.localPalette D period) R' N.V' N.W'
      (recordFields₀ D) (recordBlock D) (1 : ℂ)⁻¹ (supportSeed D period pair)
      (fun a => Sum.inl (chargedShore period a)))
  let T : Finset ℂ := (((Finset.univ.image (fun p : N.family.Tup (extSort (Sum.inl ∘ O.sort) _ N.newSort) × Fin k' =>
      R'.ι p.1 p.2) ∪ Finset.univ.image (fun p : S.outer.Tup O.sort × Fin O.k => O.res.ι p.1 p.2)) ∪ TJ) ∪
    Finset.univ.image (fun p : Fin m × Fin k' => e p.1 p.2)) ∪ (Finset.range (q + 1)).image balancedCopyScale
  have hT : ∀ z ∈ T, IsAlgebraic ℚ z := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_union.mp hz with hz | hz
      · rcases Finset.mem_union.mp hz with hz | hz
        · rcases Finset.mem_union.mp hz with hz | hz
          · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz; exact ιAlg' p.1 p.2
          · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz; exact hO p.1 p.2
        · exact hTJ z hz
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz; exact (he p.1).1 p.2
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨root, hroot⟩ := sqrts n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
      rw [← hroot]
      have : FiniteDimensional ℚ D.presentation.field.K :=
        LinearEquiv.finiteDimensional D.presentation.field.coordinates.symm
      exact (Algebra.IsAlgebraic.isAlgebraic root).algHom D.presentation.field.complexEmbedding.toRatAlgHom
  obtain ⟨X, h1, h2, h3, h4, h5, h6, hav⟩ :=
    (Np.familyPlacement xfer sqrts C conj keep).exists_chargedInputData_available R' N.rd' fullExt
      N.family_cross_algebraic ιAlg' hV hW N.carrier_algebraic N.reader_algebraic 1 one_ne_zero isAlgebraic_one
      (supportSeed D period pair) (supportSeed_norm D period pair) (supportSeed_algebraic D period pair) T hT
  have hmem : ∀ j (i : Fin (X.base.slots (Sum.inr (Np.jsrt j)))) p q,
      X.pairActionReader (fun j => Sum.inr (Np.jsrt j)) (fun j => (Np.jreader j).proj) j i p q ∈
        X.L.complexEmbedding.range := fun j i p q =>
    h6 _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨(i, p, q), Finset.mem_univ _, rfl⟩⟩))))
  have hrange : ∀ j i, e j i ∈ X.L.complexEmbedding.range := fun j i =>
    h6 _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j, i), Finset.mem_univ _, rfl⟩)))
  have hroots : ∀ n ≤ q, ∃ root : X.L.K, X.L.complexEmbedding root = balancedCopyScale n := fun n hn =>
    h6 _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩))
  refine ⟨k', R', X, X.extendedReadersOf (fun j => Sum.inr (Np.jsrt j)) Np.jreader hmem fullExt,
    fullExt, fun x i => h6 _ ?_, fun x i => h6 _ ?_, h1, h2, h3, h4, h5, hav, rfl, fun j => Np.jactual j,
    X.minimalCentral_of_atoms e (fun j => (he j).2) hsum hrange,
    X.centralIdemsFromField_of_atoms e (fun j => (he j).2) hsum hrange, hroots⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, i), Finset.mem_univ _, rfl⟩))))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, i), Finset.mem_univ _, rfl⟩))))

variable {n : ℕ} {sort : Fin (n + 2) → Bool ⊕ N.τ} {k : ℕ} {R : N.family.SlotResolution sort k}
  (X : ChargedInputData D period R N.V' N.W' (fun a => Sum.inl (chargedShore period a)) N.rd')
  (E : X.ExtendedReaders)

/-- **The coupons of the fused datum of charged inputs at the support pair are read on the flat words** (Theorem 15.22):
`LegsX.flatRead_sig` at charged inputs with the seeds, fields, block and inverse root of the pair. -/
theorem couponsFlat_of_supportRecord {n : ℕ} {sort : Fin (n + 2) → Bool ⊕ N.τ} {k : ℕ}
    {R : N.family.SlotResolution sort k}
    (X : ChargedInputData D period R N.V' N.W' (fun a => Sum.inl (chargedShore period a)) N.rd')
    (E : X.ExtendedReaders) (hX : X.SupportRecord pair) (C : FramedCyclicPresentation D period) :
    X.CouponsFlat E :=
  X.toResolved.couponsFlat_of_supportRecord E.toResolved hX C

end NewCodes.Placement

end SymPlGH.Evaluation.Odd.Record
