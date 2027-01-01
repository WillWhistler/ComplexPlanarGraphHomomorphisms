module

public import SymPlGH.Paper.Section15CentreCopyMaps
public import SymPlGH.Paper.Section15OpenedStatePass
public import SymPlGH.Paper.Section15CentreHostSelf

@[expose] public section

attribute [local simp] Function.swap

/-!
# The summand states are passed by the strands and by the host (Lemma 15.17(b), step 15.p.4)

At a corner `K` of the numbered centre-refined reference of the fine cut `c`:

* `FineCut.CentreCorner.bridge_word_mat`: the realization of a map of words of the fine strands opening a native
  matrix `g` is, through the openings of the words, the opening `1 ⊗ g`;
* `FineCut.CentreCorner.summandCol_pass`: a summand column passed literally by a letter through the tower and a
  native matrix stays passed literally in numbered coordinates under the corner;
* `FineCut.CentreCorner.summand_hnat`: **the summand states are natural for both strands** (15.summandpass for the
  strands);
* `FineCut.CentreCorner.summand_hpass`: **the host passes each summand state literally** (15.summandpass for
  `X = C`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Chains.BimCat
open scoped Kronecker

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} {c : SymPlGH.Evaluation.Odd.Fine.FineCut d}

section Native

variable {Xr : Type} [Fintype Xr] [DecidableEq Xr] {k' : ℕ} {Y Hh : Type} [Fintype Y] [DecidableEq Y]
  [Fintype Hh] [DecidableEq Hh]

/-- **A column passed literally by a letter through the reference and a native matrix stays passed literally in
numbered coordinates under a passing projection.** -/
theorem pass_numbered_corner (ι : Matrix Xr (Fin k') ℂ) (hι : ι * ιᴴ = 1) (P : Matrix (Fin k') (Fin k') ℂ)
    (cc : Matrix (Y × Xr) (Xr × Y) ℂ) (G : Matrix (Y × Hh) (Hh × Y) ℂ) (σ : Matrix (Xr × Hh) Unit ℂ)
    (hN : MatrixPassNatural unitCarrierPassage (successiveCablePassage cc G) σ)
    (hP : MatrixPassNatural (numberedPass ι cc) (numberedPass ι cc) P) :
    MatrixPassNatural unitCarrierPassage (successiveCablePassage (numberedPass ι cc) G)
      ((P ⊗ₖ (1 : Matrix Hh Hh ℂ)) * ((ιᴴ ⊗ₖ (1 : Matrix Hh Hh ℂ)) * σ)) :=
  (hP.kronecker (MatrixPassNatural.one G)).mul
    (((numberedPass_natural hι cc).kronecker (MatrixPassNatural.one G)).mul hN)

end Native

section Categorical

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- **A state carried by a passage, through comparisons**: a state `u ≫ φ⁻¹` of `H` with `φ : H ≅ D` is carried by
`Pm = (1 ⊗ φ) Φ R' Φ'⁻¹ (φ⁻¹ ⊗ 1)` from the left of `T` to its right when `u` is carried by `R'`. -/
theorem carried_through_iso {T Hb Dh Q Q' : C} (hI : Hb ≅ Dh) (u : 𝟙_ C ⟶ Dh) (Φ : T ⊗ Dh ≅ Q) (Φ' : Dh ⊗ T ≅ Q')
    (R' : Q ⟶ Q') (Pm : T ⊗ Hb ⟶ Hb ⊗ T)
    (hPm : Pm = ((𝟙 T ⊗ₘ hI.hom) ≫ Φ.hom) ≫ R' ≫ (Φ'.inv ≫ (hI.inv ⊗ₘ 𝟙 T)))
    (SC : (ρ_ T).inv ≫ (T ◁ u) ≫ Φ.hom ≫ R' = (λ_ T).inv ≫ (u ▷ T) ≫ Φ'.hom) :
    (T ◁ (u ≫ hI.inv)) ≫ Pm = ((ρ_ T).hom ≫ (λ_ T).inv) ≫ ((u ≫ hI.inv) ▷ T) := by
  have SC' : (T ◁ u) ≫ Φ.hom ≫ R' = (ρ_ T).hom ≫ (λ_ T).inv ≫ (u ▷ T) ≫ Φ'.hom := (Iso.inv_comp_eq _).mp SC
  rw [hPm]
  simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_inv_hom_assoc]
  rw [reassoc_of% SC']
  simp

/-- **A state passed literally by a cable, through comparisons.** -/
theorem passed_through_iso {Hb Dh Q : C} (hI : Hb ≅ Dh) (u : 𝟙_ C ⟶ Dh) (Φ : Dh ⊗ Dh ≅ Q) (R' : Q ⟶ Q)
    (Pm : Hb ⊗ Hb ⟶ Hb ⊗ Hb)
    (hPm : Pm = ((hI.hom ⊗ₘ hI.hom) ≫ Φ.hom) ≫ R' ≫ (Φ.inv ≫ (hI.inv ⊗ₘ hI.inv)))
    (SC : (λ_ Dh).inv ≫ (u ▷ Dh) ≫ Φ.hom ≫ R' = (ρ_ Dh).inv ≫ (Dh ◁ u) ≫ Φ.hom) :
    (λ_ Hb).inv ≫ ((u ≫ hI.inv) ▷ Hb) ≫ Pm = (ρ_ Hb).inv ≫ (Hb ◁ (u ≫ hI.inv)) := by
  have A1 : (λ_ Hb).inv ≫ ((u ≫ hI.inv) ▷ Hb) ≫ (hI.hom ⊗ₘ hI.hom) = hI.hom ≫ (λ_ Dh).inv ≫ (u ▷ Dh) := by
    rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Category.id_comp, MonoidalCategory.tensorHom_def', ← Category.assoc,
      ← MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
  have A2 : (ρ_ Hb).inv ≫ (Hb ◁ (u ≫ hI.inv)) = hI.hom ≫ (ρ_ Dh).inv ≫ (Dh ◁ u) ≫ (hI.inv ⊗ₘ hI.inv) := by
    rw [← Category.assoc, MonoidalCategory.rightUnitor_inv_naturality, Category.assoc,
      ← MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.tensorHom_id,
      MonoidalCategory.tensorHom_comp_tensorHom, Iso.hom_inv_id, Category.id_comp, MonoidalCategory.id_tensorHom,
      MonoidalCategory.whiskerLeft_comp]
  rw [hPm, A2]
  calc (λ_ Hb).inv ≫ ((u ≫ hI.inv) ▷ Hb) ≫ ((hI.hom ⊗ₘ hI.hom) ≫ Φ.hom) ≫ R' ≫ Φ.inv ≫ (hI.inv ⊗ₘ hI.inv)
      = ((λ_ Hb).inv ≫ ((u ≫ hI.inv) ▷ Hb) ≫ (hI.hom ⊗ₘ hI.hom)) ≫ Φ.hom ≫ R' ≫ Φ.inv ≫ (hI.inv ⊗ₘ hI.inv) := by
        simp only [Category.assoc]
    _ = hI.hom ≫ ((λ_ Dh).inv ≫ (u ▷ Dh) ≫ Φ.hom ≫ R') ≫ Φ.inv ≫ (hI.inv ⊗ₘ hI.inv) := by
        rw [A1]; simp only [Category.assoc]
    _ = hI.hom ≫ ((ρ_ Dh).inv ≫ (Dh ◁ u) ≫ Φ.hom) ≫ Φ.inv ≫ (hI.inv ⊗ₘ hI.inv) := by rw [SC]
    _ = hI.hom ≫ (ρ_ Dh).inv ≫ (Dh ◁ u) ≫ (hI.inv ⊗ₘ hI.inv) := by simp

end Categorical

namespace FineCut.CentreCorner

variable (K : FineCut.CentreCorner c)

set_option hygiene false in
local notation "eT" => extWordIso c.R c.hV c.hp K.bridgeLetters d.strandCarrier c.pass

set_option hygiene false in
local notation "wD" => extWordData c.R c.hV c.hp K.bridgeLetters d.strandCarrier c.pass

/-- **The realization of a map of words opening a native matrix `g`** is, through the openings of the words, a map
of matrix `1 ⊗ g`. -/
theorem bridge_word_mat {Xw Zw : BalObj (carrierLetters c.R c.hV c.hp d.strandCarrier c.pass)} (f : Xw ⟶ Zw)
    (h : K.bridge.Nat f) {g : c.cw Xw.word ⟶ c.cw Zw.word} (hg : c.Op f g) :
    ∃ Rm : (wD Xw.word).letter ⟶ (wD Zw.word).letter,
      BalObj.hom (K.bridge.map f h) = (eT Xw.word).hom ≫ Rm ≫ (eT Zw.word).inv ∧
      BimCat.mat Rm = (show Matrix (wD Zw.word).letter.bim.ι (wD Xw.word).letter.bim.ι ℂ from
        (1 : Matrix (Fin K.r') (Fin K.r') ℂ) ⊗ₖ PassedCarrier.mat g) := by
  refine ⟨extRefineBim (FineCut.centreWire c).centreChain c.hV c.hp K.hV K.hp
      (D₁ := wD Xw.word) (D₂ := wD Zw.word) (openHom f) h.2, K.bridge_map f h, ?_⟩
  refine (K.bridge_map_mat f h).trans ?_
  rw [openHom_of_opens hg]
  exact extRefineMat_one_kron (FineCut.centreWire c).centreChain c.hV K.hV K.hp K.hU (PassedCarrier.mat g)

/-- The value of the summand state of the copy `i` on the opened host. -/
abbrev summandValue (hbal : FineCut.SummandBalanced c) (i : Fin (FineCut.centreWire c).z) :
    𝟙_ (BimCat (cornerRefFrobenius K.hV)) ⟶ K.host.letter :=
  BimCat.balancedState K.host.letter
    (fun j => FineCentreWire.cornerColumn (FineCut.numberedSummand K.hV K.hp K.passing.pass i) j ())
    (FineCentreWire.cornerColumn_balanced (FineCut.numberedSummand_balanced K.hV K.hp K.passing.pass hbal i))

theorem summandState_hom (hbal : FineCut.SummandBalanced c) (i : Fin (FineCut.centreWire c).z) :
    BalObj.hom (FineCut.summandState K.hV K.hp K.passing.pass hbal i) =
      K.summandValue hbal i ≫ (FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).inv :=
  rfl

/-- The summand column of the copy `i` in numbered coordinates under the corner. -/
abbrev cornerSummand (i : Fin (FineCut.centreWire c).z) : Matrix (Fin (FineCut.centreWire c).refDim × K.host.Y) Unit ℂ :=
  ((K.V' * K.V'ᴴ) ⊗ₖ (1 : Matrix K.host.Y K.host.Y ℂ)) * FineCut.numberedSummand K.hV K.hp K.passing.pass i

theorem cornerSummand_proj (i : Fin (FineCut.centreWire c).z) :
    ((K.V' * K.V'ᴴ) ⊗ₖ (1 : Matrix K.host.Y K.host.Y ℂ)) * K.cornerSummand i = K.cornerSummand i := by
  unfold cornerSummand
  rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc K.V', ← Matrix.mul_assoc K.V'ᴴ,
    K.hV.iso, Matrix.one_mul]

theorem openedCol_summandValue (hbal : FineCut.SummandBalanced c) (i : Fin (FineCut.centreWire c).z) :
    OpenedCarrierData.openedCol K.host (K.summandValue hbal i) = K.host.Wᴴ * K.cornerSummand i := by
  have h := BimCat.mat_balancedState_unitVec K.host.letter
    (fun j => FineCentreWire.cornerColumn (FineCut.numberedSummand K.hV K.hp K.passing.pass i) j ())
    (FineCentreWire.cornerColumn_balanced (FineCut.numberedSummand_balanced K.hV K.hp K.passing.pass hbal i))
  have e : K.host.Wᴴ * K.cornerSummand i =
      FineCentreWire.cornerColumn (FineCut.numberedSummand K.hV K.hp K.passing.pass i) := by
    unfold cornerSummand FineCentreWire.cornerColumn
    rw [OpenedCarrierData.W_adj, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc,
      K.hV.iso, Matrix.one_mul]
  rw [e]
  ext j u
  exact congrFun h j

variable (hR : K.ReadersRealizable) (hbal : FineCut.SummandBalanced c)

/-! ### The strands -/

/-- The passage of a numbered strand letter passes the unit of the numbered reference literally. -/
theorem bridgeLetters_unit (p : Bool) :
    MatrixPassNatural unitCarrierPassage (K.bridgeLetters p).c (FineCut.centreWire c).refUnit :=
  (numberedPass_natural finNumbering_iso' ((FineCut.centreWire c).centreRef.c (some p))).mul
    ((FineCut.centreWire c).centreRef.unitRef (some p))

/-- **The summand column is passed literally by a strand** in numbered coordinates under the corner. -/
theorem cornerSummand_strand (i : Fin (FineCut.centreWire c).z) (p : Bool) :
    MatrixPassNatural unitCarrierPassage
      (successiveCablePassage (K.bridgeLetters p).c (FineCut.strandMat c p)ᴴ) (K.cornerSummand i) :=
  pass_numbered_corner (FineCut.centreWire c).refNumbering finNumbering_iso' (K.V' * K.V'ᴴ)
    ((FineCut.centreWire c).centreRef.c (some p)) (FineCut.strandMat c p)ᴴ
    ((FineCut.centreWire c).summandCol i) (FineCut.hnat_native c i p)
    (OpenedCarrierData.c_corner (K.bridgeLetters p))

/-- **A summand state carried by the realized passage of a strand.** -/
theorem summand_natural_of (i : Fin (FineCut.centreWire c).z) (p : Bool)
    (Pm : (K.bridgeLetters p).letter ⊗ BimCat.tensorObj (K.letters true).letter (K.letters false).letter ⟶
      BimCat.tensorObj (K.letters true).letter (K.letters false).letter ⊗ (K.bridgeLetters p).letter)
    (R' : (wD (.tensor (.letter p) FineCut.hw)).letter ⟶ (wD (.tensor FineCut.hw (.letter p))).letter)
    (hR' : Pm = (eT (.tensor (.letter p) FineCut.hw)).hom ≫ R' ≫ (eT (.tensor FineCut.hw (.letter p))).inv)
    (hmat : BimCat.mat R' = (show Matrix (wD (.tensor FineCut.hw (.letter p))).letter.bim.ι
        (wD (.tensor (.letter p) FineCut.hw)).letter.bim.ι ℂ from
      (1 : Matrix (Fin K.r') (Fin K.r') ℂ) ⊗ₖ FineCut.strandMat c p)) :
    ((K.bridgeLetters p).letter ◁ BalObj.hom (FineCut.summandState K.hV K.hp K.passing.pass hbal i)) ≫ Pm =
      ((ρ_ (K.bridgeLetters p).letter).hom ≫ (λ_ (K.bridgeLetters p).letter).inv) ≫
        (BalObj.hom (FineCut.summandState K.hV K.hp K.passing.pass hbal i) ▷ (K.bridgeLetters p).letter) := by
  have hRg : BimCat.mat R' = (1 : Matrix (Fin K.r') (Fin K.r') ℂ) ⊗ₖ ((FineCut.strandMat c p)ᴴ)ᴴ := by
    rw [hmat, conjTranspose_conjTranspose]
    rfl
  have hG0 : ((FineCut.strandMat c p)ᴴ)ᴴ * (FineCut.strandMat c p)ᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    exact (FineCut.strandMat_unitary c p).2
  have SC := OpenedCarrierData.state_carried_right (K.bridgeLetters p) K.host (K.bridgeLetters_unit p)
    (K.summandValue hbal i) (K.cornerSummand i) (K.cornerSummand_proj i) (K.openedCol_summandValue hbal i)
    (FineCut.strandMat c p)ᴴ hG0
    (K.cornerSummand_strand i p) R' hRg
  have e1 : (eT (.tensor (.letter p) FineCut.hw)).hom =
      (𝟙 (K.bridgeLetters p).letter ⊗ₘ (FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).hom) ≫
        (succTensorIso (K.bridgeLetters p) K.host).hom := by
    change (𝟙 _ ⊗ₘ (eT FineCut.hw).hom) ≫ (succTensorIso (K.bridgeLetters p) K.host).hom = _
    rw [K.eT_host]
    rfl
  have e2 : (eT (.tensor FineCut.hw (.letter p))).inv = (succTensorIso K.host (K.bridgeLetters p)).inv ≫
      ((FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).inv ⊗ₘ 𝟙 (K.bridgeLetters p).letter) := by
    change (succTensorIso K.host (K.bridgeLetters p)).inv ≫ ((eT FineCut.hw).inv ⊗ₘ 𝟙 _) = _
    rw [congrArg Iso.inv (Iso.ext K.eT_host)]
    rfl
  have hPm := hR'.trans (congrArg₂ (fun a b => a ≫ R' ≫ b) e1 e2)
  exact carried_through_iso (FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass)
    (K.summandValue hbal i) (succTensorIso (K.bridgeLetters p) K.host) (succTensorIso K.host (K.bridgeLetters p))
    R' Pm hPm SC

/-- **The summand states are natural for the strand `p`.** -/
theorem summand_hnat (i : Fin (FineCut.centreWire c).z) (p : Bool) :
    ((K.centreRefinedCut (K.realizable hR) hbal).Cr.Xs p).Natural ((K.centreRefinedCut (K.realizable hR) hbal).copy i) := by
  unfold DetectorPassage.Natural
  rw [((K.centreRefinedCut (K.realizable hR) hbal).Cr.Xs p).unit]
  cases p
  · obtain ⟨R', hR', hmat⟩ := K.bridge_word_mat ((c.crossings.toCutCrossingsCore.Xs false).pass c.strands.hostObj)
      (nat_pass K.bridge c.crossings (K.realizable hR).pass false c.strands.hostObj) (c.opens_pass false FineCut.hw)
    have hP := carried_pass_false K.bridge c.crossings (K.realizable hR).mulR (K.realizable hR).unitR
      (K.realizable hR).projR (K.realizable hR).mulL (K.realizable hR).unitL (K.realizable hR).projL
      (K.realizable hR).tau (K.realizable hR).pass (FineCut.carried_scalar (K.realizable hR) K.hmin) c.strands.hostObj
    exact K.summand_natural_of hbal i false _ R' ((congrArg BalObj.hom hP).trans hR') hmat
  · obtain ⟨R', hR', hmat⟩ := K.bridge_word_mat ((c.crossings.toCutCrossingsCore.Xs true).pass c.strands.hostObj)
      (nat_pass K.bridge c.crossings (K.realizable hR).pass true c.strands.hostObj) (c.opens_pass true FineCut.hw)
    have hP := carried_pass_true K.bridge c.crossings (K.realizable hR).mulR (K.realizable hR).unitR
      (K.realizable hR).projR (K.realizable hR).mulL (K.realizable hR).unitL (K.realizable hR).projL
      (K.realizable hR).tau (K.realizable hR).pass (FineCut.carried_scalar (K.realizable hR) K.hmin) c.strands.hostObj
    exact K.summand_natural_of hbal i true _ R' ((congrArg BalObj.hom hP).trans hR') hmat

/-! ### The host -/

/-- The passage of the opened host passes the unit of the numbered reference literally. -/
theorem host_unit : MatrixPassNatural unitCarrierPassage K.host.c (FineCut.centreWire c).refUnit := by
  rw [FineCentreWire.hostOpened_c]
  exact (numberedPass_natural finNumbering_iso' ((FineCut.centreWire c).centreRef.c none)).mul
    ((FineCut.centreWire c).centreRef.unitRef none)

/-- **The summand column is passed literally by the host** in numbered coordinates under the corner. -/
theorem cornerSummand_host (i : Fin (FineCut.centreWire c).z) :
    MatrixPassNatural unitCarrierPassage (successiveCablePassage K.host.c (FineCut.cableMat c)) (K.cornerSummand i) := by
  have hP := OpenedCarrierData.c_corner K.host
  rw [FineCentreWire.hostOpened_c] at hP ⊢
  exact pass_numbered_corner (FineCut.centreWire c).refNumbering finNumbering_iso' (K.V' * K.V'ᴴ)
    ((FineCut.centreWire c).centreRef.c none) (FineCut.cableMat c)
    ((FineCut.centreWire c).summandCol i) (FineCut.centre_summandpass c i) hP

/-- **The host passes each summand state literally**, given the realized host cable read on the openings. -/
theorem summand_pass_of (i : Fin (FineCut.centreWire c).z)
    (Pm : BimCat.tensorObj (K.letters true).letter (K.letters false).letter ⊗
        BimCat.tensorObj (K.letters true).letter (K.letters false).letter ⟶
      BimCat.tensorObj (K.letters true).letter (K.letters false).letter ⊗
        BimCat.tensorObj (K.letters true).letter (K.letters false).letter)
    (R' : (wD (.tensor FineCut.hw FineCut.hw)).letter ⟶ (wD (.tensor FineCut.hw FineCut.hw)).letter)
    (hR' : Pm = (eT (.tensor FineCut.hw FineCut.hw)).hom ≫ R' ≫ (eT (.tensor FineCut.hw FineCut.hw)).inv)
    (hmat : BimCat.mat R' = (show Matrix (wD (.tensor FineCut.hw FineCut.hw)).letter.bim.ι
        (wD (.tensor FineCut.hw FineCut.hw)).letter.bim.ι ℂ from
      (1 : Matrix (Fin K.r') (Fin K.r') ℂ) ⊗ₖ FineCut.cableMat c)) :
    (λ_ (BimCat.tensorObj (K.letters true).letter (K.letters false).letter)).inv ≫
        (BalObj.hom (FineCut.summandState K.hV K.hp K.passing.pass hbal i) ▷
          BimCat.tensorObj (K.letters true).letter (K.letters false).letter) ≫ Pm =
      (ρ_ (BimCat.tensorObj (K.letters true).letter (K.letters false).letter)).inv ≫
        (BimCat.tensorObj (K.letters true).letter (K.letters false).letter ◁
          BalObj.hom (FineCut.summandState K.hV K.hp K.passing.pass hbal i)) := by
  have SC := OpenedCarrierData.state_carried K.host K.host K.host_unit
    (K.summandValue hbal i) (K.cornerSummand i) (K.cornerSummand_proj i) (K.openedCol_summandValue hbal i)
    (FineCut.cableMat c) (K.cornerSummand_host i) R' hmat
  have e1 : (eT (.tensor FineCut.hw FineCut.hw)).hom =
      ((FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).hom ⊗ₘ
        (FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).hom) ≫
        (succTensorIso K.host K.host).hom := K.eT_hostSq
  have e2 : (eT (.tensor FineCut.hw FineCut.hw)).inv = (succTensorIso K.host K.host).inv ≫
      ((FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).inv ⊗ₘ
        (FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).inv) := by
    change (succTensorIso K.host K.host).inv ≫ ((eT FineCut.hw).inv ⊗ₘ (eT FineCut.hw).inv) = _
    rw [congrArg Iso.inv (Iso.ext K.eT_host)]
    rfl
  have hPm := hR'.trans (congrArg₂ (fun a b => a ≫ R' ≫ b) e1 e2)
  rw [summandState_hom]
  exact passed_through_iso (FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass)
    (K.summandValue hbal i) (succTensorIso K.host K.host) R' Pm hPm SC

end FineCut.CentreCorner

end SymPlGH.Paper.Section15
