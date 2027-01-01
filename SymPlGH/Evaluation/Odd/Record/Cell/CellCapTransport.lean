module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCupCore
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireSeed
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The transport of the cap of the wire of the cell (Section 15)

Lemma 15.17 (the coordinate copairing and the reader bends), Section 15 (the genuine
dual `Wᵛ = F(Vᵛ)`, its cap the adjoint of the opened cup read through the unitary comparison), Lemma 15.17 (the
transport to the openings of the base words).

* `Fine.transport_wireCap_unitor`: in a monoidal dagger category, the realization of a cap `W Wᵛ → 𝟙` in the one-letter
  words, transported along a coisometry `u : Wᵛ → Vᵛ`, is the right unitor on `Vᵛ` followed by the adjoint of a cup
  `co : 𝟙 → W Vᵛ`, when the cap is `(W ◁ u) co^*`;
* `Fine.pairRead_rightUnitor_cupAdj`: the right unitor on a letter followed by the adjoint of an opened cup reads at
  the last two slots as the identity of the frame tensored with the adjoint of the cup after the right unitor;
* at the cell (`RNatCell`): the cap `W Wᵛ → 𝟙` of the wire (`cellCapW`) is the adjoint of the opened cup read through
  `u` (`cellCapW_hom`); its realization transported to the base words (`cell_extHom_capW`); its reading at the cell
  (`cellLastRead_cellCapW`); and its transport, the identity of the reference tensored with the pairing
  (`cellTransport_cellCapW`), with entries `δ_(y,y')` (`cellCapMat_apply`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

universe u v

/-- **The realization of a cap in the one-letter words, transported along a coisometry on the second letter**
(Lemma 15.17, the reader bends): if the cap `W Wᵛ → 𝟙` is the adjoint of a cup `co : 𝟙 → W Vᵛ` read through a
coisometry `u : Wᵛ → Vᵛ`, then its realization in the words `W 𝟙` and `Wᵛ 𝟙`, transported along `u` on `Wᵛ` and the
identities on `W` and `𝟙`, is the right unitor on `Vᵛ` followed by the adjoint of `co`. -/
theorem transport_wireCap_unitor {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    (d : MonoidalDagger C) {W Wd Vd : C} (cap : W ⊗ Wd ⟶ 𝟙_ C) (co : 𝟙_ C ⟶ W ⊗ Vd) (u : Wd ⟶ Vd)
    (hcap : cap = (W ◁ u) ≫ d.adjoint co) (hu : d.adjoint u ≫ u = 𝟙 Vd) :
    d.adjoint (𝟙 W ⊗ₘ ((u ≫ 𝟙 Vd) ⊗ₘ 𝟙 (𝟙_ C))) ≫ (d.adjoint (((ρ_ W).inv ⊗ₘ (ρ_ Wd).inv) ≫
        ((α_ W (𝟙_ C) (Wd ⊗ 𝟙_ C)).hom ≫ W ◁ (λ_ (Wd ⊗ 𝟙_ C)).hom)) ≫ cap ≫ 𝟙 (𝟙_ C)) ≫ 𝟙 (𝟙_ C) =
      (W ◁ (ρ_ Vd).hom) ≫ d.adjoint co := by
  have e1 : ((ρ_ W).inv ⊗ₘ (ρ_ Wd).inv) ≫ ((α_ W (𝟙_ C) (Wd ⊗ 𝟙_ C)).hom ≫ W ◁ (λ_ (Wd ⊗ 𝟙_ C)).hom) =
      W ◁ (ρ_ Wd).inv := by
    monoidal
  have e2 : d.adjoint (ρ_ Wd).inv = (ρ_ Wd).hom := by
    rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]
  rw [e1, d.adjoint_whiskerLeft, e2, Category.comp_id, Category.comp_id, Category.comp_id, tensorHom_id,
    id_tensorHom, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, hcap]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc]
  rw [rightUnitor_naturality_assoc, hu, Category.comp_id]

section CupRead


variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ)}

/-- **The right unitor on a letter followed by the adjoint of an opened cup reads at the last two slots** as the
identity of the frame of the two slots tensored with the adjoint of the cup after the right unitor (Lemma 15.17: the
base change and the reader bends): for a map `g : 𝟙 → b a` of word carriers natural for the passages of the
codes whose opening on the frame is a member, a map `co` of the readings equal to the opening of `g`, at least as many
points of every code as slots of its sort, the last two slots of different sorts and a unitary corner. -/
theorem pairRead_rightUnitor_cupAdj (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s))
    (hA : lastTwo sort 0 ≠ lastTwo sort 1) (h_vv : V * Vᴴ = 1) {B : FrameBank (sort := sort) (Y := Y) P}
    {a b : L} {g : Matrix (wordTy Y (Word.tensor (.letter b) (.letter a))) (wordTy Y (Word.empty : Word L)) ℂ}
    (hg : CodeFamily.Carrier.Hom (wordCar P .empty) (wordCar P (.tensor (.letter b) (.letter a))) g)
    (mem : ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ g) ∈ B.mem .empty (.tensor (.letter b) (.letter a)))
    (co : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ letterRead R hV hp P pass b ⊗ letterRead R hV hp P pass a)
    (hco : co = (wordIso R hV hp P pass .empty).hom ≫ wordHom R hV hp P pass hg ≫
      (wordIso R hV hp P pass (.tensor (.letter b) (.letter a))).inv) :
    pairRead R hV hp P pass B
        (InducedCategory.homMk ((letterRead R hV hp P pass b ◁ (ρ_ (letterRead R hV hp P pass a)).hom) ≫
          BimCat.bimMonoidalDagger.adjoint co) :
          @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _
            (.tensor (.letter b) (.tensor (.letter a) .empty)) .empty) =
      (1 : Matrix (F.Tup (lastTwo sort)) (F.Tup (lastTwo sort)) ℂ) ⊗ₖ
        ((gᴴ : Matrix (wordTy Y (Word.empty : Word L)) (wordTy Y (.letter b) × wordTy Y (.letter a)) ℂ) *
          ((1 : Matrix (wordTy Y (.letter b)) (wordTy Y (.letter b)) ℂ) ⊗ₖ
            (CodeFamily.Carrier.rightUnitorMat (wordTy Y (.letter a)) :
              Matrix (wordTy Y (.letter a)) (wordTy Y (.tensor (.letter a) .empty)) ℂ))) := by
  subst hco
  have hco' := frameAct_wordHom R hV hp P pass B.pairOpened hg ⟨mem, _, pairOpened_one_kron g sort⟩
  have hρ := (pairOpenedAct R hV hp P pass B).rightUnitor_mem
    (Word.letter a : ReadWords.Words (letterRead R hV hp P pass))
  have e : (InducedCategory.homMk ((letterRead R hV hp P pass b ◁ (ρ_ (letterRead R hV hp P pass a)).hom) ≫
        BimCat.bimMonoidalDagger.adjoint ((wordIso R hV hp P pass .empty).hom ≫ wordHom R hV hp P pass hg ≫
          (wordIso R hV hp P pass (.tensor (.letter b) (.letter a))).inv)) :
        @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _
          (.tensor (.letter b) (.tensor (.letter a) .empty)) .empty) =
      @MonoidalCategoryStruct.whiskerLeft (ReadWords.Words (letterRead R hV hp P pass)) _ _ (Word.letter b) _ _
          (@MonoidalCategoryStruct.rightUnitor (ReadWords.Words (letterRead R hV hp P pass)) _ _
            (Word.letter a)).hom ≫
        (ReadWords.dagger (letterRead R hV hp P pass) BimCat.bimMonoidalDagger).adjoint
          (InducedCategory.homMk ((wordIso R hV hp P pass .empty).hom ≫ wordHom R hV hp P pass hg ≫
            (wordIso R hV hp P pass (.tensor (.letter b) (.letter a))).inv) :
            @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ .empty (.tensor (.letter b) (.letter a))) :=
    rfl
  have hc : (F.framePassage (wordCar P (.letter b)) (lastTwo sort))ᴴ *
      F.framePassage (wordCar P (.letter b)) (lastTwo sort) = 1 :=
    (CodeFamily.cablePass_unitary _ fun i => (wordCar P (.letter b)).magic (lastTwo sort i)).2
  have hr : pairRead R hV hp P pass B (@MonoidalCategoryStruct.rightUnitor
      (ReadWords.Words (letterRead R hV hp P pass)) _ _ (Word.letter a)).hom =
      (1 : Matrix (F.Tup (lastTwo sort)) (F.Tup (lastTwo sort)) ℂ) ⊗ₖ
        (CodeFamily.Carrier.rightUnitorMat (wordTy Y (.letter a)) :
          Matrix (wordTy Y (.letter a)) (wordTy Y (.tensor (.letter a) .empty)) ℂ) :=
    pairRead_rightUnitor hcard hA h_vv _
  rw [e, pairRead_comp hcard hA h_vv ((pairOpenedAct R hV hp P pass B).whiskerLeft_mem _ hρ)
      ((pairOpenedAct R hV hp P pass B).adjoint_mem hco'),
    pairRead_adjoint hcard hA h_vv hco', pairRead_wordHom hcard hA h_vv hg mem,
    pairRead_whiskerLeft hcard hA h_vv hρ, hr]
  erw [ltensorMat_one_kron _ hc]
  rw [conjTranspose_one_kron]
  erw [← mul_kronecker_mul, Matrix.mul_one]
  rfl

end CupRead

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.CRY Notation.ExtCY_2 Notation.RngY Notation.AlphY Notation.BBY Notation.FVY_UY
  Notation.FVdY_EvY Notation.JRY


/-- The cap `W Wᵛ → 𝟙` of the wire of the cell as a map of words over the alphabet of the two vacuum lifts. -/
def cellCapW : @Quiver.Hom (Detectors.Alpha.AWords (LObjY)) _
    ((FreeMonoidalCategory.of (Sum.inl false) : Detectors.Alpha.AWords (LObjY)) ⊗
      (FreeMonoidalCategory.of (Sum.inl true) : Detectors.Alpha.AWords (LObjY)))
    (𝟙_ (Detectors.Alpha.AWords (LObjY))) :=
  InducedCategory.homMk (ExtCY).cap

set_option hygiene false in
local notation "CoY" => carrierCoev Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) Y.M.L1 Y.M.Lv Y.M.cup_hom
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
  (passesCarrier_unitC Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res))
  (passesCarrier_tensor Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) _ _ (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv))

open scoped Notation.EActY Notation.CTY

/-- **The cap of the wire of the cell is the adjoint of the opened cup read through the unitary comparison**
(Section 15). -/
theorem cellCapW_hom : (cellCapW Y).hom.hom =
    ((FVY) ◁ (UY)) ≫ BimCat.bimMonoidalDagger.adjoint (CoY) := by
  have ecap : (ExtCY).cap.hom = BimCat.adj (FVY).dualCoev := by
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ _ ≫ 𝟙 _ = _
    rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]
    rfl
  exact ecap.trans (sideWire_cap_eq Y.M.leftSide Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv))

/-- **The cap of the wire of the cell transported to the base words** (Lemma 15.17, the reader bends): the
realization of the cap in the words `W` and `Wᵛ`, transported to the base words `V` and `Vᵛ`, is the right unitor on
`F(Vᵛ)` followed by the adjoint of the opened cup `𝟙 → F(V) F(Vᵛ)`: the isometry of the letter `Wᵛ` into its base word
is the unitary comparison `u`, which cancels by `u u^* = 1`. -/
theorem cell_extHom_capW :
    ReadWords.extHom (fun a => ((RngY) a).j) ((AlphY).realize (cellCapW Y).hom) =
      (InducedCategory.homMk (((FVY) ◁ (ρ_ (FVdY)).hom) ≫ BimCat.bimMonoidalDagger.adjoint (CoY)) :
        @Quiver.Hom (ReadWords.Words (JRY)) _
          (Word.tensor (.letter (Sum.inl ShoreCharged.V)) (.tensor (.letter (Sum.inl ShoreCharged.Vd)) .empty))
          Word.empty) := by
  have hu : BimCat.bimMonoidalDagger.adjoint (UY) ≫ (UY) = 𝟙 _ :=
    dualCarrierHom_coiso _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  apply InducedCategory.hom_ext
  exact Fine.transport_wireCap_unitor BimCat.bimMonoidalDagger _ (CoY) (UY) (cellCapW_hom Y) hu

/-- **The reading at the cell of the cap of the wire** (Lemma 15.17, the reader bends): the identity of the frame of the
last two slots tensored with the adjoint of the coordinate copairing of `V` and `Vᵛ`, after the right unitor on `Vᵛ`. -/
theorem cellLastRead_cellCapW :
    (CRY) (cellCapW Y) =
      (1 : Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort)) (S.outer.Tup (Fine.lastTwo Y.O.sort)) ℂ) ⊗ₖ
        ((coordinateCopy (C := Fin q) * (CodeFamily.Carrier.onesRow (Fin q))ᴴ)ᴴ *
          ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat (Fin q))) := by
  unfold cellLastRead
  rw [cell_extHom_capW Y]
  exact Fine.pairRead_rightUnitor_cupAdj (fun s => (Y.O.full s).le) (cellLastTwo_ne Y)
    (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) (B := BBY) (a := Sum.inl ShoreCharged.Vd)
    (b := Sum.inl ShoreCharged.V) Y.M.cup_hom
    ((jointFrameData Y.M Y.xfer (mirrorR1 Y.M) (mirrorRv Y.M) (rightFine Y.M Y.xfer) Y.positive Y.conj Y.keep
      Y.roots).bank_opening Y.O.sort (leftCup_mem D period C Y.positive)) (CoY)
    (jointMap_empty_letters Y.M Y.xfer (mirrorR1 Y.M) (mirrorRv Y.M) (rightFine Y.M Y.xfer) Y.O (corner_one Y.O.res)
      (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
      (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
      (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR)
      (a := Sum.inl ShoreCharged.V) (b := Sum.inl ShoreCharged.Vd) Y.M.cup_hom).symm

/-- **The pairing of `V` and `Vᵛ`** with the empty word on `Vᵛ`: the adjoint of the cup of the wire after the right
unitor on `Vᵛ`. -/
abbrev cellCapMat : Matrix Unit (Fin q × (Fin q × Unit)) ℂ :=
  (coordinateCopy (C := Fin q) * (CodeFamily.Carrier.onesRow (Fin q))ᴴ)ᴴ *
    ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat (Fin q))

/-- The entries of the pairing are `δ_(y,y')`. -/
theorem cellCapMat_apply (y y' : Fin q) : (cellCapMat (q := q)) () (y, (y', ())) = if y = y' then 1 else 0 := by
  have h : (coordinateCopy (C := Fin q) * (CodeFamily.Carrier.onesRow (Fin q))ᴴ)ᴴ =
      (Matrix.of fun (yy : Fin q × Fin q) (_ : Unit) => if yy.1 = yy.2 then (1 : ℂ) else 0)ᴴ := by
    rw [← capMat_conjTranspose_eq, conjTranspose_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  have h' := congrArg (fun A => (A * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ
    CodeFamily.Carrier.rightUnitorMat (Fin q))) () (y, (y', ()))) h
  refine h'.trans ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, conjTranspose_apply, CodeFamily.Carrier.rightUnitorMat,
    Matrix.of_apply]
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single y' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  by_cases hyy : y = y' <;> simp [hyy]

/-- The realization of the cap of the wire of the cell is actual. -/
theorem realize_cellCapW_actual : (AlphY).realize (cellCapW Y).hom ∈ (EActY).actual :=
  Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) (ExtCY).cap_actual

/-- **The cap of the wire of the cell transports to the identity of the reference tensored with the pairing**
(Lemma 15.17): its reading at the cell is the identity of the frame of the last two slots tensored with the
pairing, and its realization is actual. -/
theorem cellTransport_cellCapW :
    (CTY) (cellCapW Y) = (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ cellCapMat (q := q) :=
  cellTransport_of_read Y rfl (realize_cellCapW_actual Y) (by exact cellLastRead_cellCapW Y)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
