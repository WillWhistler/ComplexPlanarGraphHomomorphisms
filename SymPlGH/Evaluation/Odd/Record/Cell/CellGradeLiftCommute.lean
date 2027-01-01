module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeLiftComm
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeSymm
public import SymPlGH.Evaluation.Odd.Codes.TwistSelfCross
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The crossings of the total-zero lifts of the two probes pass the code projections (Lemmas 15.16 and 15.17)

Lemma 15.16 (the projection rule), Lemma 15.17 (the crossings are natural for
the structural arrows on a common slot).

* `compress_objNatural`, `compress_wordNatural`: a compressed crossing keeps a map natural for the uncompressed one on
  the passing side, and the compression of a map of the passed side natural for it;
* `codeLiftE_natural`, `codeLiftE_wordNatural`: the code projection carried to the total-zero lift of each probe is
  natural for the passages of the lift through the letters and through every word;
* `codeCross_projL`, `codeCross_projR`, `codeCross_proj`: **every crossing of the total-zero lifts of the two probes
  passes the code projections**, on the passing side by the naturality of the lift and on the passed side by the
  projection rule over the whole bank (`codeLifts_projRule_full`);
* `gradeLiftProj_eq`: the grade projection on the lift word is the tensor of the two carried code projections;
* `gradeLift_comm_of`: **the crossing of the lift word through itself fixes the carried product of the grade code on
  the range** (`Codes.selfCross_mul_of_twist`), given the absorption of the self-crossing of each lift by the product
  of its code (`CodeSelfAbsorb`), the carried product as the twisted product on the range, and the self-crossing on the
  range as the cable of the four crossings of the lifts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors

section Compress

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalPreadditive 𝒞]
  [MonoidalLinear ℂ 𝒞] {dg : MonoidalDagger 𝒞}

/-- **A compressed crossing keeps a map of the passing object natural for the crossing.** -/
theorem compress_objNatural {A Z Y : 𝒞} {p : Passage dg A Z} {g : A ⟶ A} (h : ObjNatural p p g) (ι : Y ⟶ Z)
    (ι' : Z ⟶ Y) :
    (g ▷ Y) ≫ ((A ◁ ι) ≫ p.map ≫ (ι' ▷ A)) = ((A ◁ ι) ≫ p.map ≫ (ι' ▷ A)) ≫ (Y ◁ g) := by
  have h' : (g ▷ Z) ≫ p.map = p.map ≫ (Z ◁ g) := h
  rw [← whisker_exchange_assoc, reassoc_of% h', whisker_exchange]
  simp only [Category.assoc]

/-- **The compression of a map of the passed object natural for a crossing is natural for the compressed crossing.** -/
theorem compress_wordNatural {A Z Y : 𝒞} {m : A ⊗ Z ⟶ Z ⊗ A} {ι : Y ⟶ Z} (hι : ι ≫ dg.adjoint ι = 𝟙 Y)
    (e : Y ⟶ Y) (h : (A ◁ (dg.adjoint ι ≫ e ≫ ι)) ≫ m = m ≫ ((dg.adjoint ι ≫ e ≫ ι) ▷ A)) :
    (A ◁ e) ≫ ((A ◁ ι) ≫ m ≫ (dg.adjoint ι ▷ A)) = ((A ◁ ι) ≫ m ≫ (dg.adjoint ι ▷ A)) ≫ (e ▷ A) := by
  have e1 : e ≫ ι = ι ≫ (dg.adjoint ι ≫ e ≫ ι) := by rw [reassoc_of% hι]
  have e2 : (dg.adjoint ι ≫ e ≫ ι) ≫ dg.adjoint ι = dg.adjoint ι ≫ e := by
    simp only [Category.assoc, hι, Category.comp_id]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, e1, MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% h,
    ← comp_whiskerRight, e2, comp_whiskerRight]
  simp only [Category.assoc]

/-- A crossing passing a map of each side passes their tensor product. -/
theorem cross_tensor_of {X Y : 𝒞} {c : X ⊗ Y ⟶ Y ⊗ X} {eX : X ⟶ X} {eY : Y ⟶ Y}
    (hX : (eX ▷ Y) ≫ c = c ≫ (Y ◁ eX)) (hY : (X ◁ eY) ≫ c = c ≫ (eY ▷ X)) :
    (eX ⊗ₘ eY) ≫ c = c ≫ (eY ⊗ₘ eX) := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, hY, reassoc_of% hX, ← MonoidalCategory.tensorHom_def']

/-- The conjugate of an idempotent by an isometry is idempotent. -/
theorem conj_idem {Y Z : 𝒞} {ι : Y ⟶ Z} (hι : ι ≫ dg.adjoint ι = 𝟙 Y) {e : Y ⟶ Y} (he : e ≫ e = e) :
    (dg.adjoint ι ≫ e ≫ ι) ≫ (dg.adjoint ι ≫ e ≫ ι) = dg.adjoint ι ≫ e ≫ ι := by
  simp only [Category.assoc]
  rw [reassoc_of% hι, reassoc_of% he]

/-- The compression of a tensor of projections by a tensor of isometries is the tensor of the compressions. -/
theorem compress_tensor {X X' Y Y' : 𝒞} (u : X ⟶ Y) (v : X' ⟶ Y') (E : Y ⟶ Y) (F : Y' ⟶ Y') :
    (u ⊗ₘ v) ≫ (E ⊗ₘ F) ≫ dg.adjoint (u ⊗ₘ v) = (u ≫ E ≫ dg.adjoint u) ⊗ₘ (v ≫ F ≫ dg.adjoint v) := by
  rw [bridge_adjoint_tensorHom dg, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]

/-- A tensor of idempotents is idempotent. -/
theorem tensor_idem {X Y : 𝒞} {e : X ⟶ X} {f : Y ⟶ Y} (he : e ≫ e = e) (hf : f ≫ f = f) :
    (e ⊗ₘ f) ≫ (e ⊗ₘ f) = e ⊗ₘ f := by
  rw [tensorHom_comp_tensorHom, he, hf]

/-- A map agreeing with another after a projection inherits its absorption by a product. -/
theorem comm_of_cut {X Y : 𝒞} {E s c : X ⟶ X} {m : X ⟶ Y} (hs : E ≫ s = E ≫ c) (h : E ≫ c ≫ m = E ≫ m) :
    E ≫ s ≫ m = E ≫ m := by
  rw [← Category.assoc, hs, Category.assoc, h]

end Compress

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.EDagY Notation.EActY Notation.FullCY Notation.UReal Notation.GEY_2
  Notation.CrossY_2

set_option hygiene false in
local notation "LinclY " y:max => Detectors.Alpha.lincl (D := ExtCY) (S := (ExtCY).side) (side := Sum.elim id id)
  (fun k => ((UReal) k).toReal) Y.codeLifts (.inr (.inr y))

set_option hygiene false in
local notation "LwordY " y:max => Detectors.Alpha.lword (D := ExtCY) (S := (ExtCY).side) (side := Sum.elim id id)
  (fun k => ((UReal) k).toReal) Y.codeLifts (.inr (.inr y))

/-- **The code projection carried to the total-zero lift of a probe is natural for the passages of the lift through
the letters.** -/
theorem codeLiftE_natural (k b : Bool) :
    ObjNatural ((Y.codeLifts (.inr k)).letterPassage b) ((Y.codeLifts (.inr k)).letterPassage b) (Y.codeLiftE k) := by
  have h := (Y.codeLift_objNatural k b).comp ((cellGradeE_letterNatural Y.M Y.xfer Y.O (corner_one Y.O.res)
      (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw k b).comp (Y.codeLift_objNatural k b).adjoint)
  exact h.congr (Y.codeLetters_inl_map (.inr k) b) (Y.codeLetters_inl_map (.inr k) b)

/-- **The code projection carried to the total-zero lift of a probe is natural for its passages through every word.**
-/
theorem codeLiftE_wordNatural (k : Bool) : ∀ T : List Bool,
    ObjNatural ((Y.codeLifts (.inr k)).wordPassage T) ((Y.codeLifts (.inr k)).wordPassage T) (Y.codeLiftE k)
  | [] => by
    unfold ObjNatural
    simp [Detectors.TotalZeroLift.wordPassage, ChainData.cablePassage, Passage.throughUnit]
  | b :: T => ObjNatural.cable (Y.codeLiftE_natural k b) (codeLiftE_wordNatural k T)

/-- The code projection carried to a total-zero lift is actual. -/
theorem codeLiftE_actual (k : Bool) : Y.codeLiftE k ∈ (EActY).actual :=
  (EActY).comp_mem (Y.codeLiftIncl_actual k) ((EActY).comp_mem
    (cellGradeE_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw k)
    ((EActY).adjoint_mem (Y.codeLiftIncl_actual k)))

/-- The code projection carried to a total-zero lift is idempotent. -/
theorem codeLiftE_idem (k : Bool) : Y.codeLiftE k ≫ Y.codeLiftE k = Y.codeLiftE k :=
  compressProj_idem _ _ (Y.codeE_idem k) (Y.pdd_codeE k)

/-- **Every crossing of a lift through the total-zero lift of a probe passes its code projection on the passing side.**
-/
theorem codeCross_projL (k : Bool) (y : Bool ⊕ Bool) :
    (Y.codeLiftE k ▷ (Y.codeLifts y).range) ≫ (CrossY) (.inr k) y =
      (CrossY) (.inr k) y ≫ ((Y.codeLifts y).range ◁ Y.codeLiftE k) :=
  compress_objNatural (Y.codeLiftE_wordNatural k _) _ _

/-- The realized code projection of a total-zero lift, `ιᴴ e ι` on its realization word. -/
abbrev codeLiftEReal (k : Bool) := (EDagY).adjoint (LinclY (.inr k)) ≫ Y.codeLiftE k ≫ (LinclY (.inr k))

/-- The realized code projection of a total-zero lift is idempotent. -/
theorem codeLiftEReal_idem (k : Bool) : Y.codeLiftEReal k ≫ Y.codeLiftEReal k = Y.codeLiftEReal k :=
  conj_idem (Detectors.Alpha.lincl_lift_iso (D := ExtCY) (S := (ExtCY).side) (side := Sum.elim id id)
    (fun k => ((UReal) k).toReal) Y.codeLifts (.inr k)) (Y.codeLiftE_idem k)

/-- The realized code projection of a total-zero lift is supported over the whole bank. -/
theorem codeLiftEReal_full (k : Bool) : Y.codeLiftEReal k ∈ (FullCY).actual :=
  rangeLetterAct_mono (fun hf => Fine.pairOpenedAct_le _ hf) _ _
    ((EActY).comp_mem ((EActY).adjoint_mem ((Y.cellCodeAlphabet).ι_actual (.inr (.inr (.inr k)))))
      ((EActY).comp_mem (Y.codeLiftE_actual k) ((Y.cellCodeAlphabet).ι_actual (.inr (.inr (.inr k))))))

/-- **Every crossing of a lift through the total-zero lift of a probe passes its code projection on the passed side**
(the projection rule over the whole bank at the realized code projection). -/
theorem codeCross_projR (x : Bool ⊕ Bool) (k : Bool) :
    ((Y.codeLifts x).range ◁ Y.codeLiftE k) ≫ (CrossY) x (.inr k) =
      (CrossY) x (.inr k) ≫ (Y.codeLiftE k ▷ (Y.codeLifts x).range) :=
  compress_wordNatural (Detectors.Alpha.lincl_lift_iso (D := ExtCY) (S := (ExtCY).side) (side := Sum.elim id id)
    (fun k => ((UReal) k).toReal) Y.codeLifts (.inr k)) _
    (Y.codeLifts_projRule_full x _ _ (Y.codeLiftEReal_full k) (Y.codeLiftEReal_idem k))

/-- **Every crossing of the total-zero lifts of the two probes passes the code projections.** -/
theorem codeCross_proj (k k' : Bool) :
    (Y.codeLiftE k ⊗ₘ Y.codeLiftE k') ≫ (CrossY) (.inr k) (.inr k') =
      (CrossY) (.inr k) (.inr k') ≫ (Y.codeLiftE k' ⊗ₘ Y.codeLiftE k) :=
  cross_tensor_of (Y.codeCross_projL k (.inr k')) (Y.codeCross_projR (.inr k) k')

/-- The grade projection carried to the lift word is the tensor of the code projections carried to the two lifts. -/
theorem gradeLiftProj_eq : Y.gradeLiftProj = Y.codeLiftE true ⊗ₘ Y.codeLiftE false :=
  compress_tensor _ _ _ _

variable (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)

set_option maxHeartbeats 2870000 in
/-- **The crossing of the lift word through itself fixes the carried product of the grade code on the range**
(Lemma 15.17): the self-crossing on the range is the cable of the four crossings of the two lifts, the carried product
on the range is the twisted product of the carried codes of the two probes by the crossing of the left lift through
the mirror lift, the mixed crossings are mutually inverse (`codeLiftSymm`), every crossing passes the code
projections, and the product of the code of each probe absorbs the self-crossing of its lift (`CodeSelfAbsorb`). -/
theorem gradeLift_comm_of (hR : Y.CodeSelfAbsorb true) (hL : Y.CodeSelfAbsorb false)
    (hμ : ((Y.codeLiftE true ⊗ₘ Y.codeLiftE false) ⊗ₘ (Y.codeLiftE true ⊗ₘ Y.codeLiftE false)) ≫
        Y.gradeLiftMul Hd =
      ((Y.codeLiftE true ⊗ₘ Y.codeLiftE false) ⊗ₘ (Y.codeLiftE true ⊗ₘ Y.codeLiftE false)) ≫
        Codes.twistMul ((CrossY) (.inr false) (.inr true)) (Y.codeLiftMul true) (Y.codeLiftMul false))
    (hself : ((Y.codeLiftE true ⊗ₘ Y.codeLiftE false) ⊗ₘ (Y.codeLiftE true ⊗ₘ Y.codeLiftE false)) ≫
        Y.gradeLiftSelf Hd =
      ((Y.codeLiftE true ⊗ₘ Y.codeLiftE false) ⊗ₘ (Y.codeLiftE true ⊗ₘ Y.codeLiftE false)) ≫
        Codes.pairSelfCross ((CrossY) (.inr true) (.inr true)) ((CrossY) (.inr false) (.inr true))
          ((CrossY) (.inr true) (.inr false)) ((CrossY) (.inr false) (.inr false))) :
    (Y.gradeLiftProj ⊗ₘ Y.gradeLiftProj) ≫ Y.gradeLiftSelf Hd ≫ Y.gradeLiftMul Hd =
      (Y.gradeLiftProj ⊗ₘ Y.gradeLiftProj) ≫ Y.gradeLiftMul Hd := by
  have he := tensor_idem (tensor_idem (Y.codeLiftE_idem true) (Y.codeLiftE_idem false))
    (tensor_idem (Y.codeLiftE_idem true) (Y.codeLiftE_idem false))
  have hkeep := Codes.keep_of_proj he (Codes.pairSelfCross_proj (Y.codeCross_proj true true)
    (Y.codeCross_proj false true) (Y.codeCross_proj true false) (Y.codeCross_proj false false))
  exact Y.gradeLiftProj_eq ▸ comm_of_cut hself (Codes.selfCross_mul_of_twist (Y.codeLiftSymm (.inr true) (.inr false))
    (Y.codeCross_proj false true) hR hL hμ hkeep)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
