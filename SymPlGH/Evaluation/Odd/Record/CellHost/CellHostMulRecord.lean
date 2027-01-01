module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostUnitRecord
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostMulRealize
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The realized unscaled product of the host of the cell at the record (Lemma 15.17)

Section 15 (the probe realized in `Wᵛ W Wᵛ W`), Lemma 15.17 (the vacuum
with its product; the cups and caps of the wire), Lemma 15.17.

* `evWire`, `capWire`: the evaluation `Wᵛ W → 𝟙` and the cap `W Wᵛ → 𝟙` of the wire of the cell, the adjoints of its
  cup and of its adjoint cap; `realWire_adjoint`: the realization at the record takes adjoints to adjoints, so they are
  realized as the adjoints of the opened cups of `Wᵛ` and `W` (`realWire_evWire`, `realWire_capWire`);
* `midCapsWire`, `midCapsRec`: **the middle caps of two blocks `Wᵛ W Wᵛ W`**: the cap of the fourth letter of the first
  block with the first letter of the second, inside the evaluation of the third letter of the first block with the
  second letter of the second; it is realized as the opened middle caps (`realWire_midCaps`);
* `cellMidK`, `wordPadMul_cellMidK`: the middle caps as a product of two words, unchanged by the padding;
* `realize_cellSideMul₀`, `realWire_cellBlockMul`: **the realized product of a vacuum** is `μ⁻¹` times the middle
  caps between the realized vacuum projections, when the middle caps realize the product of its probe at the scale
  `μ`, and it is realized at the record as `m⁻¹` times the opened middle caps between the realizations of the
  identity of the lift letter (`cellBlockMulRec`); `cellNativeTwist_actual`: the native twist is actual.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

section Generic

universe u v

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
  [MonoidalPreadditive 𝒞] [MonoidalLinear ℂ 𝒞] {dg : MonoidalDagger 𝒞}

/-- **The twist of an actual exchange is actual.** -/
theorem twist_actual (act : ActualClass dg) (A B : 𝒞) {X₁ Y₁ X₂ Y₂ : 𝒞} (φ : X₁ ⊗ Y₁ ⟶ Y₂ ⊗ X₂)
    (hφ : φ ∈ act.actual) : SymPlGH.Evaluation.Odd.Fine.twist A B φ ∈ act.actual := by
  unfold SymPlGH.Evaluation.Odd.Fine.twist
  rw [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id]
  exact act.comp_mem (act.associator_mem _ _ _)
    (act.comp_mem (act.whiskerLeft_mem _ (act.comp_mem (Chains.ChainData.associator_inv_actual (act := act) _ _ _)
      (act.comp_mem (act.whiskerRight_mem _ hφ) (act.associator_mem _ _ _))))
      (Chains.ChainData.associator_inv_actual (act := act) _ _ _))

/-- A comparison followed by a multiple of a cut product of a product of two words. -/
theorem smul_block_assoc {Z W₁ W₂ : 𝒞} (a : Z ⟶ W₁ ⊗ W₁) (p : W₁ ⟶ W₁) (i : W₁ ⊗ W₁ ⟶ W₂) (m : W₂ ⟶ W₁) (μ : ℂ) :
    a ≫ (μ • ((p ⊗ₘ p) ≫ (i ≫ m) ≫ p)) = μ • ((a ≫ (p ⊗ₘ p) ≫ i) ≫ m ≫ p) := by
  rw [Linear.comp_smul]
  simp only [Category.assoc]

end Generic

end SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Detectors.Alpha

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)


open scoped Notation.Rn Notation.RLaws Notation.cw Notation.YB Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY
  Notation.ExtCY_2 Notation.EDagY Notation.crWord Notation.RY Notation.Cfc Notation.EWY Notation.UReal Notation.LiftsY_2
  Notation.FixY_2 Notation.HutY_2 Notation.VacY Notation.Unit₀Y Notation.Mul₀Y

/-! ### The evaluation and the cap of the wire -/

/-- **The evaluation `Wᵛ W → 𝟙` of the wire of the cell**: the adjoint of its cup. -/
abbrev evWire : (ExtCY).wordObj [true, false] ⟶ (ExtCY).wordObj [] := (EDagY).adjoint (cupWire Y)

/-- **The cap `W Wᵛ → 𝟙` of the wire of the cell**: the adjoint of its adjoint cap. -/
abbrev capWire : (ExtCY).wordObj [false, true] ⟶ (ExtCY).wordObj [] := (EDagY).adjoint (capAdjWire Y)

/-- The evaluation on the wire is actual. -/
theorem evWire_actual : evWire Y ∈ (EActY).actual := (EActY).adjoint_mem (cupWire_actual Y)

/-- The cap on the wire is actual. -/
theorem capWire_actual : capWire Y ∈ (EActY).actual := (EActY).adjoint_mem (capAdjWire_actual Y)

/-- **The realization at the record takes adjoints to opened adjoints.** -/
theorem realWire_adjoint {l l' : List Bool} {A : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l'} (hA : A ∈ (EActY).actual)
    (hA' : (EDagY).adjoint A ∈ (EActY).actual) :
    realWire Y N R' X E hK hO ((EDagY).adjoint A) hA' = RecordDatum.oadj (RLaws) (realWire Y N R' X E hK hO A hA) := by
  have e := cellTransportE_adjoint' (Y := Y) A
  have hfa : MatOverL X.L (cellTransportE Y A)ᴴ := e ▸ wire_overL Y N R' X hO hA'
  exact (realMat_congr Y N R' X E hK hO e _ hfa).trans
    (oadj_realMat Y N R' X E hK hO (wire_leftLin Y hA) (wire_overL Y N R' X hO hA) hfa).symm

/-- The evaluation of the wire is realized as the adjoint of the opened cup of `Wᵛ`. -/
theorem realWire_evWire :
    realWire Y N R' X E hK hO (evWire Y) (evWire_actual Y) =
      RecordDatum.oadj (RLaws) (RecordDatum.ocup (RLaws) (cw true)) :=
  (realWire_adjoint Y N R' X E hK hO (cupWire_actual Y) _).trans
    (congrArg (RecordDatum.oadj (RLaws)) (realWire_cup Y N R' X E hK hO _))

/-- The cap of the wire is realized as the adjoint of the opened cup of `W`. -/
theorem realWire_capWire :
    realWire Y N R' X E hK hO (capWire Y) (capWire_actual Y) =
      RecordDatum.oadj (RLaws) (RecordDatum.ocup (RLaws) (cw false)) :=
  (realWire_adjoint Y N R' X E hK hO (capAdjWire_actual Y) _).trans
    (congrArg (RecordDatum.oadj (RLaws)) (realWire_capAdj Y N R' X E hK hO _))

/-! ### The middle caps of two blocks -/

/-- The inner cap: the cap of the fourth letter of the first block with the first letter of the second. -/
abbrev innerCapWire : (ExtCY).wordObj ([true, false, true] ++ ([false, true] ++ [false, true, false])) ⟶
    (ExtCY).wordObj ([true, false, true] ++ ([] ++ [false, true, false])) :=
  ((ExtCY).appendIso [true, false, true] ([false, true] ++ [false, true, false])).hom ≫
    (𝟙 ((ExtCY).wordObj [true, false, true]) ⊗ₘ
      (((ExtCY).appendIso [false, true] [false, true, false]).hom ≫
        (capWire Y ⊗ₘ 𝟙 ((ExtCY).wordObj [false, true, false])) ≫
        ((ExtCY).appendIso [] [false, true, false]).inv)) ≫
    ((ExtCY).appendIso [true, false, true] ([] ++ [false, true, false])).inv

/-- The outer evaluation: the third letter of the first block with the second letter of the second. -/
abbrev outerEvWire : (ExtCY).wordObj ([true, false] ++ ([true, false] ++ [true, false])) ⟶
    (ExtCY).wordObj ([true, false] ++ ([] ++ [true, false])) :=
  ((ExtCY).appendIso [true, false] ([true, false] ++ [true, false])).hom ≫
    (𝟙 ((ExtCY).wordObj [true, false]) ⊗ₘ
      (((ExtCY).appendIso [true, false] [true, false]).hom ≫ (evWire Y ⊗ₘ 𝟙 ((ExtCY).wordObj [true, false])) ≫
        ((ExtCY).appendIso [] [true, false]).inv)) ≫
    ((ExtCY).appendIso [true, false] ([] ++ [true, false])).inv

/-- **The middle caps of two blocks `Wᵛ W Wᵛ W`** as a map of words of the wire. -/
abbrev midCapsWire : (ExtCY).wordObj [true, false, true, false, true, false, true, false] ⟶
    (ExtCY).wordObj [true, false, true, false] :=
  innerCapWire Y ≫ outerEvWire Y

/-- **The opened middle caps of two blocks** `Wᵛ W Wᵛ W`. -/
abbrev midCapsRec : (Rn).OMap [cw true, cw false, cw true, cw false, cw true, cw false, cw true, cw false]
    [cw true, cw false, cw true, cw false] :=
  RecordDatum.ocomp (RLaws)
    (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw true, cw false])
      (RecordDatum.otensor (RLaws) (RecordDatum.oadj (RLaws) (RecordDatum.ocup (RLaws) (cw true)))
        (RecordDatum.oid (RLaws) [cw true, cw false])))
    (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw true, cw false, cw true])
      (RecordDatum.otensor (RLaws) (RecordDatum.oadj (RLaws) (RecordDatum.ocup (RLaws) (cw false)))
        (RecordDatum.oid (RLaws) [cw false, cw true, cw false])))

/-- The inner cap on the wire is actual. -/
theorem innerCapWire_actual : innerCapWire Y ∈ (EActY).actual :=
  appendConj_actual Y (l := [true, false, true]) (m := [false, true] ++ [false, true, false])
    (l' := [true, false, true]) (m' := [] ++ [false, true, false]) ((EActY).id_mem _)
    (appendConj_actual Y (l := [false, true]) (m := [false, true, false]) (l' := []) (m' := [false, true, false])
      (capWire_actual Y) ((EActY).id_mem _))

/-- The outer evaluation on the wire is actual. -/
theorem outerEvWire_actual : outerEvWire Y ∈ (EActY).actual :=
  appendConj_actual Y (l := [true, false]) (m := [true, false] ++ [true, false]) (l' := [true, false])
    (m' := [] ++ [true, false]) ((EActY).id_mem _)
    (appendConj_actual Y (l := [true, false]) (m := [true, false]) (l' := []) (m' := [true, false])
      (evWire_actual Y) ((EActY).id_mem _))

/-- The middle caps on the wire are actual. -/
theorem midCapsWire_actual : midCapsWire Y ∈ (EActY).actual :=
  (EActY).comp_mem (innerCapWire_actual Y) (outerEvWire_actual Y)

/-- The realization of the inner cap on the wire. -/
theorem realWire_innerCapWire :
    realWire Y N R' X E hK hO (innerCapWire Y) (innerCapWire_actual Y) =
      RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw true, cw false, cw true])
        (RecordDatum.otensor (RLaws) (RecordDatum.oadj (RLaws) (RecordDatum.ocup (RLaws) (cw false)))
          (RecordDatum.oid (RLaws) [cw false, cw true, cw false])) :=
  (realWire_tensor Y N R' X E hK hO ((EActY).id_mem _)
    (appendConj_actual Y (capWire_actual Y) ((EActY).id_mem _)) _).trans
    (congrArg₂ (RecordDatum.otensor (RLaws)) (realWire_id Y N R' X E hK hO [true, false, true] _)
      ((realWire_tensor Y N R' X E hK hO (capWire_actual Y) ((EActY).id_mem _) _).trans
        (congrArg₂ (RecordDatum.otensor (RLaws)) (realWire_capWire Y N R' X E hK hO)
          (realWire_id Y N R' X E hK hO [false, true, false] _))))

/-- The realization of the outer evaluation on the wire. -/
theorem realWire_outerEvWire :
    realWire Y N R' X E hK hO (outerEvWire Y) (outerEvWire_actual Y) =
      RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw true, cw false])
        (RecordDatum.otensor (RLaws) (RecordDatum.oadj (RLaws) (RecordDatum.ocup (RLaws) (cw true)))
          (RecordDatum.oid (RLaws) [cw true, cw false])) :=
  (realWire_tensor Y N R' X E hK hO ((EActY).id_mem _)
    (appendConj_actual Y (evWire_actual Y) ((EActY).id_mem _)) _).trans
    (congrArg₂ (RecordDatum.otensor (RLaws)) (realWire_id Y N R' X E hK hO [true, false] _)
      ((realWire_tensor Y N R' X E hK hO (evWire_actual Y) ((EActY).id_mem _) _).trans
        (congrArg₂ (RecordDatum.otensor (RLaws)) (realWire_evWire Y N R' X E hK hO)
          (realWire_id Y N R' X E hK hO [true, false] _))))

/-- **The middle caps are realized as the opened middle caps** (Lemma 15.17). -/
theorem realWire_midCaps :
    realWire Y N R' X E hK hO (midCapsWire Y) (midCapsWire_actual Y) = midCapsRec N R' X E :=
  (realWire_comp Y N R' X E hK hO (innerCapWire_actual Y) (outerEvWire_actual Y) _).trans
    (congrArg₂ (RecordDatum.ocomp (RLaws)) (realWire_outerEvWire Y N R' X E hK hO)
      (realWire_innerCapWire Y N R' X E hK hO))

/-- **The middle caps as a product of two words `Wᵛ W Wᵛ W`.** -/
abbrev cellMidK : (ExtCY).wordObj [true, false, true, false] ⊗ (ExtCY).wordObj [true, false, true, false] ⟶
    (ExtCY).wordObj [true, false, true, false] :=
  ((ExtCY).appendIso [true, false, true, false] [true, false, true, false]).inv ≫ midCapsWire Y

/-- The padding of the word `Wᵛ W Wᵛ W` by the empty word is the identity. -/
theorem wordPadIso_hom_cell : (Detectors.Alpha.wordPadIso (ExtCY) [true, false, true, false]).hom = 𝟙 _ := by
  simp only [Detectors.Alpha.wordPadIso, Iso.trans_hom, Iso.symm_hom, ChainData.appendIso, ChainData.appendHom,
    ChainData.appendInv, List.cons_append, List.nil_append]
  monoidal

/-- **The middle caps are unchanged by the padding.** -/
theorem wordPadMul_cellMidK : Detectors.Alpha.wordPadMul (ExtCY) (cellMidK Y) = cellMidK Y := by
  have h := wordPadIso_hom_cell Y
  have hi : (Detectors.Alpha.wordPadIso (ExtCY) [true, false, true, false]).inv = 𝟙 _ := by
    rw [← Category.comp_id (Detectors.Alpha.wordPadIso (ExtCY) [true, false, true, false]).inv, ← h, Iso.inv_hom_id]
  simp only [Detectors.Alpha.wordPadMul, h, hi, MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]

/-! ### The realized unscaled product of the host at the record -/

/-- **The realized vacuum projection of a lift at the cell.** -/
abbrev cellVacProj (x : Bool) :
    (ExtCY).wordObj [true, false, true, false] ⟶ (ExtCY).wordObj [true, false, true, false] :=
  Detectors.Alpha.liftRealProj (fun k => ((UReal) k).toReal) (LiftsY) x

/-- **The realized product of a block**: `μ⁻¹` times the middle caps between the realized vacuum projections. -/
abbrev cellBlockMul (μ : ℂ) (x : Bool) :
    (ExtCY).wordObj ([true, false, true, false] ++ [true, false, true, false]) ⟶
      (ExtCY).wordObj [true, false, true, false] :=
  μ⁻¹ • ((((ExtCY).appendIso [true, false, true, false] [true, false, true, false]).hom ≫
    (cellVacProj Y x ⊗ₘ cellVacProj Y x) ≫
      ((ExtCY).appendIso [true, false, true, false] [true, false, true, false]).inv) ≫
    midCapsWire Y ≫ cellVacProj Y x)

/-- The vacuum projections of the cell are actual. -/
theorem cellVacProj_actual (x : Bool) : cellVacProj Y x ∈ (EActY).actual :=
  (EActY).comp_mem ((EActY).adjoint_mem ((AlphY).ι_actual (.inr (.inr x)))) ((AlphY).ι_actual (.inr (.inr x)))

/-- **The realized vacuum projection is the realization of the identity of the lift letter.** -/
theorem realize_id_lift (x : Bool) :
    (AlphY).realize (U := .of (Sum.inr (Sum.inr x))) (V := .of (Sum.inr (Sum.inr x))) (𝟙 _) = cellVacProj Y x :=
  congrArg (_ ≫ ·) (Category.id_comp _)

/-- **The realized unscaled product of a vacuum at the cell** is `μ⁻¹` times the middle caps between the realized
vacuum projections, when the middle caps realize the product of its probe at the scale `μ`. -/
theorem realize_cellSideMul₀ (x : Bool) (μ : ℂ) (hμ : μ ≠ 0)
    (hmul : (((UReal) x).incl ⊗ₘ ((UReal) x).incl) ≫ cellMidK Y =
      μ • (((ExtCY).side x).probe.mul ≫ ((UReal) x).incl)) :
    (AlphY).realize (U := FreeMonoidalCategory.tensor (.of (Sum.inr (Sum.inr x))) (.of (Sum.inr (Sum.inr x))))
        (V := .of (Sum.inr (Sum.inr x))) (Detectors.Alpha.liftSideMul₀ (LiftsY) (VacY) x).hom =
      cellBlockMul Y μ x := by
  have h := Detectors.Alpha.realize_liftSideMul₀ (D := ExtCY) (S := (ExtCY).side) (side := id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (LiftsY) (fun k => ((UReal) k).unit_retract)
    (FixY) (VacY) x (((UReal) x).incl ≫ (Detectors.Alpha.wordPadIso (ExtCY) [true, false, true, false]).hom)
    (Detectors.Alpha.wordPad_iso _ ((UReal) x).incl_iso) (Detectors.Alpha.wordPadMul (ExtCY) (cellMidK Y)) μ hμ
    (Detectors.Alpha.wordPadMul_realized _ _ (cellMidK Y) μ hmul) (cellLincl_eq Y x)
  have hk := congrArg (fun K => ((ExtCY).appendIso [true, false, true, false] [true, false, true, false]).hom ≫
    (μ⁻¹ • ((cellVacProj Y x ⊗ₘ cellVacProj Y x) ≫ K ≫ cellVacProj Y x))) (wordPadMul_cellMidK Y)
  exact h.trans (hk.trans (Detectors.Alpha.smul_block_assoc _ _ _ _ _))

/-- **The realized vacuum projection of a lift at the record**: the realization of the identity of the lift
letter. -/
abbrev cellVacRec (x : Bool) :
    (Rn).OMap [cw true, cw false, cw true, cw false] [cw true, cw false, cw true, cw false] :=
  realNat Y N R' X E hK hO
    (𝟙 (show Detectors.Alpha.AWords (LObjY) from FreeMonoidalCategory.of (Sum.inr (Sum.inr x))))
    (by exact (EActY).id_mem _)

/-- **The opened product of a block at the record**: `m⁻¹` times the opened middle caps between the realized vacuum
projections. -/
abbrev cellBlockMulRec (m : X.L.K) (x : Bool) :
    (Rn).OMap [cw true, cw false, cw true, cw false, cw true, cw false, cw true, cw false]
      [cw true, cw false, cw true, cw false] :=
  m⁻¹ • RecordDatum.ocomp (RLaws) (cellVacRec Y N R' X E hK hO x)
    (RecordDatum.ocomp (RLaws) (midCapsRec N R' X E)
      (RecordDatum.otensor (RLaws) (cellVacRec Y N R' X E hK hO x) (cellVacRec Y N R' X E hK hO x)))

/-- The realized vacuum projection of the words of the wire is realized at the record as the realization of the
identity of the lift letter. -/
theorem realWire_cellVacProj (x : Bool) :
    realWire Y N R' X E hK hO (cellVacProj Y x) (cellVacProj_actual Y x) = cellVacRec Y N R' X E hK hO x :=
  (realNat_eq_realWire Y N R' X E hK hO _ (by exact (EActY).id_mem _) _ (cellVacProj_actual Y x)
    (realize_id_lift Y x)).symm

/-- **The realized product of a block at the record.** -/
theorem realWire_cellBlockMul (μ : ℂ) (m : X.L.K) (hm : X.L.complexEmbedding m = μ) (x : Bool)
    (hB : cellBlockMul Y μ x ∈ (EActY).actual) :
    realWire Y N R' X E hK hO (cellBlockMul Y μ x) hB = cellBlockMulRec Y N R' X E hK hO m x := by
  have hP := cellVacProj_actual Y x
  have hPair := appendConj_actual Y hP hP
  have hin := (EActY).comp_mem hPair ((EActY).comp_mem (midCapsWire_actual Y) hP)
  have e1 := realWire_smul' Y N R' X E hK hO hin m⁻¹ (by rw [map_inv₀, hm]) hB
  have e2 := (realWire_comp Y N R' X E hK hO hPair ((EActY).comp_mem (midCapsWire_actual Y) hP) hin).trans
    (congrArg₂ (RecordDatum.ocomp (RLaws))
      ((realWire_comp Y N R' X E hK hO (midCapsWire_actual Y) hP _).trans
        (congrArg₂ (RecordDatum.ocomp (RLaws)) (realWire_cellVacProj Y N R' X E hK hO x)
          (realWire_midCaps Y N R' X E hK hO)))
      ((realWire_tensor Y N R' X E hK hO hP hP hPair).trans
        (congrArg₂ (RecordDatum.otensor (RLaws)) (realWire_cellVacProj Y N R' X E hK hO x)
          (realWire_cellVacProj Y N R' X E hK hO x))))
  refine e1.trans ((congrArg (m⁻¹ • ·) e2).trans ?_)
  simp only [cellBlockMulRec, RecordDatum.ocomp_assoc]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
