module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellConjFix
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The transports of the cup and the adjoint cap of the wire at the cell are fixed (Section 15)

Lemma 15.17 (the reader bends), Lemma 15.17 (the base change:
`F_B(f) = 1_B ⊗ f`).

* `cellTransportE_cup`, `tfix_cup`: the cup of the wire reads, so transports, as an opening;
* `cellCapAdj_hom`, `cell_extHom_capAdj`, `cellTransportE_capAdj`, `tfix_capAdj`: the adjoint of the cap of the wire
  is the opened cup read through the unitary comparison of the genuine dual, so its transport to the base words is the
  opening of the cup of the palette.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

section CoevAdjoint

universe u v

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
  [MonoidalPreadditive 𝒞] [MonoidalLinear ℂ 𝒞]

/-- A state whose adjoint is a whiskered map followed by the adjoint of a second state is that state followed by the
adjoint of the whiskered map. -/
theorem coev_of_adjoint_eq (d : MonoidalDagger 𝒞) {W Wd Vd : 𝒞} {x : 𝟙_ 𝒞 ⟶ W ⊗ Wd} {z : 𝟙_ 𝒞 ⟶ W ⊗ Vd}
    {w : Wd ⟶ Vd} (h : d.adjoint x = (W ◁ w) ≫ d.adjoint z) : x = z ≫ (W ◁ d.adjoint w) := by
  have h2 := congrArg d.adjoint h
  rw [d.adjoint_adjoint, d.adjoint_comp, d.adjoint_adjoint, d.adjoint_whiskerLeft] at h2
  exact h2

/-- The adjoint of a cap read with identities, from the adjoint of its coevaluation. -/
theorem capAdj_of_adjoint_eq (d : MonoidalDagger 𝒞) {W Wd Vd : 𝒞} {cap : W ⊗ Wd ⟶ 𝟙_ 𝒞} {x : 𝟙_ 𝒞 ⟶ W ⊗ Wd}
    (hc : cap = (𝟙 W ⊗ₘ 𝟙 Wd) ≫ d.adjoint x ≫ 𝟙 _) {z : 𝟙_ 𝒞 ⟶ W ⊗ Vd} {w : Wd ⟶ Vd}
    (h : d.adjoint x = (W ◁ w) ≫ d.adjoint z) : d.adjoint cap = z ≫ (W ◁ d.adjoint w) := by
  rw [hc, d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, d.adjoint_id, MonoidalCategory.id_tensorHom_id,
    d.adjoint_id, Category.id_comp, Category.comp_id]
  exact coev_of_adjoint_eq d h

/-- **The realization of a cap adjoint transported along a coisometry on its second letter is the opened cup.** -/
theorem transport_wireCap (d : MonoidalDagger 𝒞) {W Wd Vd : 𝒞} (capA : 𝟙_ 𝒞 ⟶ W ⊗ Wd) (coev : 𝟙_ 𝒞 ⟶ W ⊗ Vd)
    (w : Wd ⟶ Vd) (h : capA = coev ≫ (W ◁ d.adjoint w)) (hw : d.adjoint w ≫ w = 𝟙 Vd) :
    d.adjoint (𝟙 (𝟙_ 𝒞)) ≫ capA ≫ (𝟙 W ⊗ₘ (w ≫ 𝟙 Vd)) = coev := by
  rw [h, d.adjoint_id, Category.id_comp, Category.comp_id, id_tensorHom, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, hw, MonoidalCategory.whiskerLeft_id, Category.comp_id]

end CoevAdjoint

section CoevTransport

open SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (P : ∀ a, F.Carrier (Yl a))
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Fine.wordCar P w) sort R.ι) (V * Vᴴ))

/-- **A map read through the comparisons of the readings of two words with their openings transports to itself.** -/
theorem wordTransport_wordIso_conj {u v : Word L}
    (h : Fine.wordOpen R hV hp P pass u ⟶ Fine.wordOpen R hV hp P pass v) :
    Fine.wordTransport R hV hp P pass
      ((Fine.wordIso R hV hp P pass u).hom ≫ h ≫ (Fine.wordIso R hV hp P pass v).inv) = h := by
  unfold Fine.wordTransport
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

end CoevTransport

namespace RNatCell

open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Codes
  SymPlGH.CopyPartition SymPlGH.Decision.Spaces

open scoped Notation.LObjY Notation.EActY Notation.EDagY Notation.ExtCY_2 Notation.AlphY Notation.CRY_2 Notation.RngY
  Notation.JCY_2 Notation.BWY Notation.YB Notation.PBY Notation.TUPY Notation.EWY Notation.FRY Notation.WTY
  Notation.CRcomp Notation.CRadj Notation.CRtens_CRid_etc Notation.CRwl Notation.CPmagic Notation.CLcoiso
  Notation.CWcoiso Notation.CTY Notation.CBaseY Notation.BBY Notation.JRY Notation.PUY Notation.CRluw
set_option hygiene false in
local notation "passcY" => Fine.passesCarrier_word Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PBY)
  (jointPass Y.M Y.xfer (mirrorR1 Y.M) (mirrorRv Y.M) (rightFine Y.M Y.xfer) Y.O (cpass_whole Y.O.res Y.M.DL)
  (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
  (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR))
open scoped Notation.FVY_UY Notation.CoevY Notation.TEY
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
















/-! The readings at the cell used below, with the data of the cell. -/
































variable {Y}

/-- **The cup of the wire is fixed**: it is actual and reads as an opening. -/
theorem tfix_cup : TFix Y ((TEY) (ExtCY).cup) :=
  tfix_of_read (ExtCY).cup_actual (cellRead_cup Y)

/-- **The adjoint of the cap of the wire is the opened cup read through the unitary comparison of the dual.** -/
theorem cellCapAdj_hom : ((EDagY).adjoint (ExtCY).cap).hom =
    (CoevY) ≫ ((FVY) ◁ BimCat.bimMonoidalDagger.adjoint (UY)) :=
  capAdj_of_adjoint_eq BimCat.bimMonoidalDagger rfl (sideWire_cap_eq Y.M.leftSide Y.O (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv))

/-- **The adjoint of the cap of the wire transported to the base words is the opened cup** (Section 15). -/
theorem cell_extHom_capAdj : ReadWords.extHom (fun a => ((RngY) a).j) ((EDagY).adjoint (ExtCY).cap) =
    (InducedCategory.homMk (CoevY) : @Quiver.Hom (ReadWords.Words (JRY)) _ Word.empty
      (Word.tensor (.letter (Sum.inl ShoreCharged.V)) (.letter (Sum.inl ShoreCharged.Vd)))) := by
  have hu : BimCat.bimMonoidalDagger.adjoint (UY) ≫ (UY) = 𝟙 _ :=
    dualCarrierHom_coiso _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  apply InducedCategory.hom_ext
  exact transport_wireCap BimCat.bimMonoidalDagger _ (CoevY) (UY) (cellCapAdj_hom (Y := Y)) hu

set_option maxHeartbeats 2230000 in
/-- **The adjoint of the cap of the wire is fixed**: it transports to the opening of the cup of the palette. -/
theorem tfix_capAdj : TFix Y ((TEY) ((EDagY).adjoint (ExtCY).cap)) := by
  have hev : (CoevY) = jointMap Y.M Y.xfer (mirrorR1 Y.M) (mirrorRv Y.M) (rightFine Y.M Y.xfer) Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
      (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
      (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR)
      (u := .empty) (v := .tensor (.letter (Sum.inl ShoreCharged.V)) (.letter (Sum.inl ShoreCharged.Vd))) Y.M.cup_hom :=
    (jointMap_empty_letters Y.M Y.xfer (mirrorR1 Y.M) (mirrorRv Y.M) (rightFine Y.M Y.xfer) Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
      (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
      (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR)
      (a := Sum.inl ShoreCharged.V) (b := Sum.inl ShoreCharged.Vd) Y.M.cup_hom).symm
  unfold cellTransportE
  rw [cell_extHom_capAdj, hev]
  unfold jointMap
  erw [wordTransport_wordIso_conj]
  exact TFix.opening _

end RNatCell

end SymPlGH.Evaluation.Odd.Record
