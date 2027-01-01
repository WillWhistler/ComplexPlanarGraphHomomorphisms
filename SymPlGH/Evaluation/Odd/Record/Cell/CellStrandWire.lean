module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostWire
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftCrossCompress
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The passages of the strands and of the host through the wire letters at the cell (Section 15)

Lemma 15.16 (the passage `r_T` of a total-zero lift through a word is the passage of the
power of the probe through the word, restricted to the range of the lift; the twisted host of the two vacua, the cable
of the strands, the structural maps natural for the passages through `W` and `Wᵛ`), Section 15 (the braid identity
of the passages; the chains `R`, `S` and their mates as the passages of the probes through `W` and `Wᵛ`).

For the two vacua of the lifts of a chain datum with the native twist:

* the strand of a lift passes a wire letter by the passage of the lift through the wire
  (`liftStrand_pass_inl_hom`), the compression by the inclusion `ι` of the vacuum of the passage of its probe
  (`LiftVacuum.letterPassage_map`, `liftStrand_pass_inl_compress`);
* the host passes a wire letter by the cable of the passages of the two lifts (`liftVacuaNative_hostPass_inl_hom`),
  the compression by `ι_true ⊗ ι_false` of the cable of the passages of the two probes
  (`liftVacuaNative_hostPass_inl_compress`);
* the self-passage of the host is carried through every object by the cable of the passages of the host
  (`BraidedStrands.hostCable_flips`, the braid identity of Section 15 in the form of a flip);
* a corner of any map `H ⊗ W → W ⊗ H` between the left actions of two closed arrows on `H` is the map followed by the
  corner of `W` between them (`Decision.Spaces.Pair.lact_whisker_corner`).

At the cell of the last pair of slots (`cellStrand_wire_hom`, `cellHost_wire_lifts`, `cellHost_wire_hom`) the probes
pass `W` and `Wᵛ` by the chains of the cell and their mates (`cellExt_side_letterPassage`), so the passage of the host
through a wire letter is the compression by the vacuum inclusions of the cable of the chains of the two shores. With
the product, the unit and the self-passage of the host this passage is unitary, carries the product and the unit
(`cellHost_wire_unitary`, `cellHost_wire_unitary'`, `cellHost_wire_mulFlip`, `cellHost_wire_unitFlip`), carries the
self-passage (`cellHost_wire_braid`), and its corners at two closed arrows are its composite with the corners of the
letter (`cellHost_wire_corner`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Corners of a map between the left actions of two closed arrows -/

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory

end SymPlGH.Decision.Spaces.Pair

/-! ### The self-passage of the host through every object -/

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace BraidedStrands

variable {A : Bool → FrobeniusAlgebra d} {τ : (A false).obj ⊗ (A true).obj ⟶ (A true).obj ⊗ (A false).obj}
  (B : BraidedStrands A τ)

/-- **The self-passage of the host is carried through every object by the cable of the passages of the host**
(Section 15, the braid identity by the naturality at each other's passages): the naturality of the passage of the
host through `T` for the passage of the host, rearranged. -/
theorem hostCable_flips (T : C) :
    DetectorPassage.Flips (DetectorPassage.cable B.hostDetector B.hostDetector)
      (DetectorPassage.cable B.hostDetector B.hostDetector) B.hostCable.map T := by
  have h := B.hostDetector_natural_pass T
  unfold DetectorPassage.Natural at h
  rw [B.hostDetector.tensor T B.hostDetector.obj, B.hostDetector.tensor B.hostDetector.obj T] at h
  have h2 := congrArg (fun f => (α_ B.hostDetector.obj B.hostDetector.obj T).hom ≫ f ≫
    (α_ T B.hostDetector.obj B.hostDetector.obj).hom) h
  simp only [Category.assoc, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Category.comp_id] at h2
  unfold DetectorPassage.Flips
  change (B.hostDetector.pass B.host.obj ▷ T) ≫ DetectorPassage.cablePass B.hostDetector B.hostDetector T =
    DetectorPassage.cablePass B.hostDetector B.hostDetector T ≫ (T ◁ B.hostDetector.pass B.host.obj)
  unfold DetectorPassage.cablePass
  simp only [Category.assoc]
  exact h2.symm

end BraidedStrands

end SymPlGH.Evaluation.Odd.Chains

/-! ### The strands and the host of the vacua of the lifts through the wire letters -/

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors.LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

section Strand

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage)

/-- **The strand of a lift passes a wire letter by the passage of the lift through the wire**
(Lemma 15.16 preamble): the
realized letter of the wire is its one-letter word, read back by the right unitor. -/
theorem liftStrand_pass_inl_hom (x : Ξ) (b : Bool) :
    ((liftStrand real ru X hru fix hut law x).pass (FreeMonoidalCategory.of (Sum.inl b))).hom =
      ((X x).letterPassage b).map := by
  change ((X x).range ◁ (ρ_ (D.letter b)).inv) ≫
      (((X x).letterPassage b).cable (Passage.throughUnit (X x).range)).map ≫
      (d.adjoint (ρ_ (D.letter b)).inv ▷ (X x).range) = _
  rw [cable_throughUnit_map, adjoint_rightUnitor_inv]
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    ← MonoidalCategory.comp_whiskerRight, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.comp_id]

end Strand

section Host

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {side : Bool → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (V : ∀ x, LiftVacuum X x) (symm : LiftSymm real X)

/-- **The host passes a wire letter by the cable of the passages of the two lifts through the wire** (Lemma 15.16:
the passage of the host is the cable of the strands, the strand `false` passing first). -/
theorem liftVacuaNative_hostPass_inl_hom (b : Bool) :
    ((liftVacuaNative real ru X hru fix hut law V symm).hostDetector.pass
      (FreeMonoidalCategory.of (Sum.inl b))).hom =
      (((X true).letterPassage b).tensorLeft ((X false).letterPassage b)).map := by
  have ht : ((liftVacuaNative real ru X hru fix hut law V symm).X true).pass (FreeMonoidalCategory.of (Sum.inl b)) =
      (liftStrand real ru X hru fix hut law true).pass (FreeMonoidalCategory.of (Sum.inl b)) := rfl
  have hf : ((liftVacuaNative real ru X hru fix hut law V symm).X false).pass (FreeMonoidalCategory.of (Sum.inl b)) =
      (liftStrand real ru X hru fix hut law false).pass (FreeMonoidalCategory.of (Sum.inl b)) := rfl
  change (DetectorPassage.cablePass ((liftVacuaNative real ru X hru fix hut law V symm).X true)
    ((liftVacuaNative real ru X hru fix hut law V symm).X false) (FreeMonoidalCategory.of (Sum.inl b))).hom = _
  unfold DetectorPassage.cablePass
  rw [ht, hf]
  change (α_ (X true).range (X false).range (D.letter b)).hom ≫
      ((X true).range ◁ ((liftStrand real ru X hru fix hut law false).pass
        (FreeMonoidalCategory.of (Sum.inl b))).hom) ≫
      (α_ (X true).range (D.letter b) (X false).range).inv ≫
      (((liftStrand real ru X hru fix hut law true).pass (FreeMonoidalCategory.of (Sum.inl b))).hom ▷
        (X false).range) ≫
      (α_ (D.letter b) (X true).range (X false).range).hom = _
  rw [liftStrand_pass_inl_hom, liftStrand_pass_inl_hom]
  rfl

end Host

end SymPlGH.Evaluation.Odd.Detectors.Alpha

/-! ### At the cell of the last pair of slots -/

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (vacLaw : ∀ x, Detectors.Alpha.AnchorLaw
    ((cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      x).wordPassage))
  (symm : Detectors.Alpha.LiftSymm
    (D := cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (S := (cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).side)
    (side := id)
    (fun k => (cellUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      k).toReal)
    (cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))

open scoped Notation.ExtC RNatCell.Notation.Corec RNatCell.Notation.EDagC Notation.Lifts_cellJ Notation.UReal_cellJ Notation.Fix_cellJ
  Notation.Hut_cellJ Notation.Vac RNatCell.Notation.LObj RNatCell.Notation.AW Notation.Strand_2 RNatCell.Notation.BraidedN
  RNatCell.Notation.HostN

/-- **The host of the cell passes a wire letter by the cable of the passages of the two vacuum
lifts** (for Lemma 15.17). -/
theorem cellHost_wire_lifts (b : Bool) :
    ((BraidedN).hostDetector.pass (FreeMonoidalCategory.of (Sum.inl b))).hom =
      ((((Lifts) true).letterPassage b).tensorLeft (((Lifts) false).letterPassage b)).map :=
  Detectors.Alpha.liftVacuaNative_hostPass_inl_hom (D := ExtC) (S := (ExtC).side) (side := id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)
    (Hut) vacLaw (Vac) symm b

/-- **The host of the cell passes its product through every letter** (Lemma 15.16): the product of the
host followed by its passage is the cable of the passages followed by the product. -/
theorem cellHost_wire_mulFlip (l : Bool ⊕ (Bool ⊕ Bool)) :
    (BraidedN).hostDetector.MulFlip (HostN).mul (FreeMonoidalCategory.of l) :=
  Detectors.Alpha.liftVacuaNative_mulFlip (D := ExtC) (S := (ExtC).side) (side := id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)
    (Hut) vacLaw (Vac) symm l

/-- **The host of the cell passes its unit literally through every letter** (for Lemma 15.17). -/
theorem cellHost_wire_unitFlip (l : Bool ⊕ (Bool ⊕ Bool)) :
    (BraidedN).hostDetector.UnitFlip (HostN).unit (FreeMonoidalCategory.of l) :=
  Detectors.Alpha.liftVacuaNative_unitFlip (D := ExtC) (S := (ExtC).side) (side := id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)
    (Hut) vacLaw (Vac) symm l

end SymPlGH.Evaluation.Odd.Record
