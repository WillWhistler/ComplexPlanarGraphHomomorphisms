module

public import SymPlGH.Evaluation.Odd.Fine.LiftOpenedBend
public import SymPlGH.Evaluation.Odd.Fine.FineStrandAssembly
public import SymPlGH.Decision.Spaces.Pair.GradedStrand
public import SymPlGH.Evaluation.Odd.Fine.FineBankComponent
public import SymPlGH.Evaluation.Structural.PointInsertion

@[expose] public section

attribute [local simp] Function.swap

/-!
# The opening of the total-zero projection of `D D` at a fine component (Lemma 15.16)

Lemma 15.16 (on every common unit component, the opening of a total-zero projection is the sum of the
products of the opened positions of total grade `0`, a dual letter carrying the negated position; the bent
reader: `F(B)` at the position `b`, bent from `Π_b`, is `Π_(j(b))`, and since the cup `F(Ω)`
lies in the sum of the `Π_a F(D) ⊗ Π_(-a) F(D)`, `j(a) = -a`).

At a passing component of a slot resolution of the fine code family, with `F` the opening, `Φ` the
tensor comparison, `F(K)` the opened line of the code of the strand and `G` the graded strand of the
opened fine strand at a component under the point image of the vacuum (`GradedStrand.ofStrandComponent`):

* `bendWith η ε R`: the bend of `R : K ⊗ V → V` by a cup `η` and a cap `ε` of `V` (the composite of
  `bentReaderOf`); it is natural in the code leg (`bendWith_natural`);
* `FineCodeData.mergeHom`: the merges of the code read from the copies to the opened line, unitary
  (`mergeHom_unitary`); after the merges the opened reader of the line is the opened whole reader of
  the copies (`mergeHom_readerRead`, from `merge_reader_eq`); the positions of the copies carried to the
  line (`linePos`) resolve the line (`linePos_complete`) and read `Π_a` (`readerF_linePos`);
* `FineCodeData.cupRead_eq`, `cupF_eq`: the opened COPY cup of the strand is the cup `m^* e` of the opened
  strand (`codeMul_eq`, `codeUnit_eq`);
* `FineCodeData.bentF_linePos`: the opened bent reader at the position `δ_a` of the line is `Π_(-a)`: after
  the merges it is the bend of the opened whole reader (`bentF_merge`), whose value at a point is the mate
  of the reader at that point (`bentReader_point`, from `pairMate_point`), and the mate of `Π_a` is
  `Π_(-a)` (`pairMate_proj`, from `GradedStrand.cup_transpose`);
* `FineCodeData.totalZeroPair_opening`: `Φ F(P_DD) Φ⁻¹ = ∑_a Π_(-a) ⊗ Π_a`, from
  `P_DD = (1 ⊗ ρ) a⁻¹ (Bᴴ ⊗ 1)` (`totalZeroPair_opened_eq`) and `F(B)ᴴ = ∑_a Π_(-a) ρ⁻¹ (1 ⊗ δ_a)`
  (`adj_bentF`); in the balanced word category of the strands the opening `pairOpening` of `P_DD` is
  `gradeZeroPairs` of the readers (`totalZeroPair_opening_gradeZeroPairs`), at the fine component of
  the opened bank in particular (`fineStrandComponent_pairOpening`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.TwoSorted
  SymPlGH.Evaluation.Symmetric SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record
open SymPlGH.Decision.Spaces.Pair.BimWordRealization (adj_comp adj_adj adj_tensorHom)
open scoped Kronecker

section Bend

variable {C : Type*} [Category C] [MonoidalCategory C] {V K K' : C}

/-- **The bend of a reader** `R : K ⊗ V → V` by a cup `η` and a cap `ε` of `V`: the map `V ⊗ K → V`
with the code leg on the right (Lemma 15.16); `bentReaderOf` is the bend by the pairing. -/
def bendWith (η : 𝟙_ C ⟶ V ⊗ V) (ε : V ⊗ V ⟶ 𝟙_ C) (R : K ⊗ V ⟶ V) : V ⊗ K ⟶ V :=
  (ρ_ (V ⊗ K)).inv ≫ (V ⊗ K) ◁ η ≫ (α_ V K (V ⊗ V)).hom ≫ V ◁ (α_ K V V).inv ≫ V ◁ (R ▷ V) ≫
    (α_ V V V).inv ≫ ε ▷ V ≫ (λ_ V).hom

/-- **The bend is natural in the code leg.** -/
theorem bendWith_natural (η : 𝟙_ C ⟶ V ⊗ V) (ε : V ⊗ V ⟶ 𝟙_ C) (R : K ⊗ V ⟶ V) (m : K' ⟶ K) :
    (V ◁ m) ≫ bendWith η ε R = bendWith η ε ((m ▷ V) ≫ R) := by
  unfold bendWith
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  monoidal

/-- A point inserted on the right of the first factor and read by a map on the second factor. -/
theorem whiskerRight_point_assoc {W X Y Z : C} (f : W ⟶ X) (δ : 𝟙_ C ⟶ K) (g : K ⊗ Y ⟶ Z) :
    ((f ≫ (ρ_ X).inv ≫ X ◁ δ) ▷ Y) ≫ (α_ X K Y).hom ≫ (X ◁ g) =
      f ⊗ₘ ((λ_ Y).inv ≫ δ ▷ Y ≫ g) := by
  rw [MonoidalCategory.tensorHom_def]
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

end Bend

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL) {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))
  (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s)) (p : Bool)

/-- The merges of the code of `p` are a bimodule matrix from the opened line to the copies. -/
theorem codeMerge_bim : OpenedCarrierData.IsBimMat
    (carrierData R (d.codeFamily.lineCarrier p) hV hp (line_passes R full p hV hp))
    (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
      (copies_passes R hV _)) (codeMergeMat R p) :=
  ⟨fun _ hA => codeMergeMat_left R p hA, fun T _ => codeMergeMat_right R p T⟩

/-- **The merges of the code**, read from the copies to the opened line (Lemma 15.16). -/
def mergeHom :
    (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
      (copies_passes R hV _)).letter ⟶
    (carrierData R (d.codeFamily.lineCarrier p) hV hp (line_passes R full p hV hp)).letter :=
  OpenedCarrierData.cmpHom _ (d.codeMerge_bim R hV hp full p).adjoint

/-- **The merges are unitary**: `mᴴ m = 1` on the opened line. -/
theorem mergeHom_unitary :
    BimCat.adj (d.mergeHom R hV hp full p) ≫ d.mergeHom R hV hp full p = 𝟙 _ := by
  obtain ⟨u, -⟩ := codeMergeMat_unitary R full p
  have e : (codeMergeMat R p)ᴴ * (codeMergeMat R p)ᴴᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    exact u
  unfold mergeHom
  rw [show BimCat.adj (OpenedCarrierData.cmpHom _ (d.codeMerge_bim R hV hp full p).adjoint) =
      OpenedCarrierData.cmpHom _ (d.codeMerge_bim R hV hp full p).adjoint.adjoint from
      OpenedCarrierData.adj_cmpHom _, OpenedCarrierData.cmpHom_comp]
  exact (OpenedCarrierData.cmpHom_congr e _ (OpenedCarrierData.isBimMat_one _)).trans
    (OpenedCarrierData.cmpHom_one _)

local notation "rdF" => Words.real (letterRead R hV hp d.lineCar (d.line_word_pass R hV hp pass full))

/-- The reading of the reader on the words is the tensor comparison followed by the opened reader. -/
theorem readerRead_eq :
    d.readerRead R hV hp pass full p =
      (carrierTensorIso R (d.codeFamily.lineCarrier p) (d.strandCarrier p) hV hp
          (line_passes R full p hV hp) (pass p)
          (passesCarrier_tensor R hV hp _ _ (line_passes R full p hV hp) (pass p))).hom ≫
        carrierHom R hV hp (hom_codeReaderMat (d.strandReader p))
          (passesCarrier_tensor R hV hp _ _ (line_passes R full p hV hp) (pass p)) (pass p) := by
  change ((𝟙 _ ⊗ₘ 𝟙 _) ≫ (carrierTensorIso R (d.codeFamily.lineCarrier p) (d.strandCarrier p) hV hp
      (line_passes R full p hV hp) (pass p)
      (passesCarrier_tensor R hV hp _ _ (line_passes R full p hV hp) (pass p))).hom) ≫
    carrierHom R hV hp (hom_codeReaderMat (d.strandReader p))
      (passesCarrier_tensor R hV hp _ _ (line_passes R full p hV hp) (pass p)) (pass p) ≫ 𝟙 _ = _
  rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]

/-- The merges followed by the tensor comparison and the opened reader of the line. -/
theorem mergeHom_reader :
    (d.mergeHom R hV hp full p ▷ (carrierData R (d.strandCarrier p) hV hp (pass p)).letter) ≫
        (carrierTensorIso R (d.codeFamily.lineCarrier p) (d.strandCarrier p) hV hp
          (line_passes R full p hV hp) (pass p)
          (passesCarrier_tensor R hV hp _ _ (line_passes R full p hV hp) (pass p))).hom ≫
        carrierHom R hV hp (hom_codeReaderMat (d.strandReader p))
          (passesCarrier_tensor R hV hp _ _ (line_passes R full p hV hp) (pass p)) (pass p) =
      d.codeReaderArrow R hV hp pass full p := by
  have pC := copies_passes R hV (Fin (d.codeFamily.slotCount sort p))
  have pK := line_passes R full p hV hp
  have pCD := passesCarrier_tensor R hV hp _ _ pC (pass p)
  have pKD := passesCarrier_tensor R hV hp _ _ pK (pass p)
  have hχ := OpenedCarrierData.isBimMat_rtensor
    (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp pC)
    (carrierData R (d.codeFamily.lineCarrier p) hV hp pK) (carrierData R (d.strandCarrier p) hV hp (pass p))
    (d.codeFamily.compPass ((d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))).tensor
      (d.strandCarrier p)) sort R.ι)
    (CodeFamily.compPass_tensor R _ _) (R.compPass_mul' _) pCD
    (d.codeFamily.compPass ((d.codeFamily.lineCarrier p).tensor (d.strandCarrier p)) sort R.ι)
    (CodeFamily.compPass_tensor R _ _) (R.compPass_mul' _) pKD (d.codeMerge_bim R hV hp full p).adjoint
  have hsq := carrierTensorIso_rtensor R hV hp (d.strandCarrier p) pC pK (pass p) pCD pKD
    (d.codeMerge_bim R hV hp full p).adjoint.1 (d.codeMerge_bim R hV hp full p).adjoint.2
    (d.mergeHom R hV hp full p) rfl (OpenedCarrierData.cmpHom _ hχ) (mat_cmpHom_V R hV hp _ hχ)
  have hρ := OpenedCarrierData.isBimMat_opening (passNatural_of_hom R hV hp
    (hom_codeReaderMat (d.strandReader p)) pKD (pass p))
  obtain ⟨u₁, u₂⟩ := codeMergeMat_unitary R full p
  have hmat : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ codeReaderMat (d.strandReader p)) *
      rtensorMat (codeMergeMat R p)ᴴ (FineProbeLabel S T p) = stackedReader R (d.strandReader p) := by
    rw [← merge_reader_eq R full (d.strandReader p), Matrix.mul_assoc, ← rtensorMat_mul, u₂, rtensorMat_one,
      Matrix.mul_one]
  calc _ = ((d.mergeHom R hV hp full p ▷ (carrierData R (d.strandCarrier p) hV hp (pass p)).letter) ≫
        (carrierTensorIso R (d.codeFamily.lineCarrier p) (d.strandCarrier p) hV hp pK (pass p) pKD).hom) ≫
        carrierHom R hV hp (hom_codeReaderMat (d.strandReader p)) pKD (pass p) := (Category.assoc _ _ _).symm
    _ = ((carrierTensorIso R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))
          (d.strandCarrier p) hV hp pC (pass p) pCD).hom ≫ OpenedCarrierData.cmpHom _ hχ) ≫
        OpenedCarrierData.cmpHom _ hρ := by
        rw [← hsq]
        congr 1
        exact (OpenedCarrierData.cmpHom_opening _).symm
    _ = (carrierTensorIso R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))
          (d.strandCarrier p) hV hp pC (pass p) pCD).hom ≫ OpenedCarrierData.cmpHom _ (hχ.comp hρ) := by
        rw [Category.assoc]
        congr 1
        exact OpenedCarrierData.cmpHom_comp hχ hρ
    _ = _ := by
        unfold codeReaderArrow
        congr 1
        exact OpenedCarrierData.cmpHom_congr hmat _ _

/-- **The opened reader on the line after the merges is the opened whole reader on the copies**
(Lemma 15.16, `merge_reader_eq`). -/
theorem mergeHom_readerRead :
    (d.mergeHom R hV hp full p ▷ (carrierData R (d.strandCarrier p) hV hp (pass p)).letter) ≫
        d.readerRead R hV hp pass full p =
      d.codeReaderArrow R hV hp pass full p := by
  rw [readerRead_eq]
  exact d.mergeHom_reader R hV hp pass full p

/-- The reading of the COPY cup on the words is the unit comparison, the opened cup and the inverse
tensor comparison. -/
theorem cupRead_eq' :
    d.cupRead R hV hp pass full p =
      (unitCarrierIso R hV hp (d.passes_unitC R hV)).hom ≫
        carrierHom R hV hp (hom_copyCupMat (P := d.strandCarrier p) (d.strandCarrier_magic p)
          (d.strandCarrier_rowUnit p)) (d.passes_unitC R hV)
          (passesCarrier_tensor R hV hp _ _ (pass p) (pass p)) ≫
        (carrierTensorIso R (d.strandCarrier p) (d.strandCarrier p) hV hp (pass p) (pass p)
          (passesCarrier_tensor R hV hp _ _ (pass p) (pass p))).inv := by
  change (unitCarrierIso R hV hp (d.passes_unitC R hV)).hom ≫
      carrierHom R hV hp (hom_copyCupMat (P := d.strandCarrier p) (d.strandCarrier_magic p)
        (d.strandCarrier_rowUnit p)) (d.passes_unitC R hV)
        (passesCarrier_tensor R hV hp _ _ (pass p) (pass p)) ≫
      ((carrierTensorIso R (d.strandCarrier p) (d.strandCarrier p) hV hp (pass p) (pass p)
        (passesCarrier_tensor R hV hp _ _ (pass p) (pass p))).inv ≫ (𝟙 _ ⊗ₘ 𝟙 _)) = _
  rw [MonoidalCategory.id_tensorHom_id]
  erw [Category.comp_id]

/-- **The opened COPY cup of the strand is the cup `m^* e` of the opened strand** (Lemma 15.16,
`Ω = μ^* η`), with the product and unit of the opened strand in the form of `codeMul_eq` and
`codeUnit_eq`. -/
theorem cupRead_eq :
    d.cupRead R hV hp pass full p =
      ((unitCarrierIso R hV hp (d.passes_unitC R hV)).hom ≫
          carrierHom R hV hp (d.strand_hom_unit p) (d.passes_unitC R hV) (pass p)) ≫
        BimCat.adj ((carrierTensorIso R (d.strandCarrier p) (d.strandCarrier p) hV hp (pass p) (pass p)
            (passesCarrier_tensor R hV hp _ _ (pass p) (pass p))).hom ≫
          carrierHom R hV hp (d.strand_hom_copy p) (passesCarrier_tensor R hV hp _ _ (pass p) (pass p))
            (pass p)) := by
  have pDD := passesCarrier_tensor R hV hp _ _ (pass p) (pass p)
  have hc : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
      (carrierHom R hV hp (d.strand_hom_copy p) pDD (pass p)) =
      carrierHom R hV hp (d.strand_hom_copy p).adjoint (pass p) pDD := adj_carrierHom R hV hp _ _ _
  rw [cupRead_eq', adj_comp, Category.assoc]
  congr 1
  calc carrierHom R hV hp (hom_copyCupMat (P := d.strandCarrier p) (d.strandCarrier_magic p)
          (d.strandCarrier_rowUnit p)) (d.passes_unitC R hV) pDD ≫
        (carrierTensorIso R (d.strandCarrier p) (d.strandCarrier p) hV hp (pass p) (pass p) pDD).inv
      = (carrierHom R hV hp (d.strand_hom_unit p) (d.passes_unitC R hV) (pass p) ≫
          carrierHom R hV hp (d.strand_hom_copy p).adjoint (pass p) pDD) ≫
        (carrierTensorIso R (d.strandCarrier p) (d.strandCarrier p) hV hp (pass p) (pass p) pDD).inv := by
        rw [carrierHom_comp]
        congr 1
        exact carrierHom_congr R hV hp _ _ (by rw [conjTranspose_conjTranspose]; rfl) _ _
    _ = _ := by
        rw [Category.assoc, ← hc]
        rfl

set_option quotPrecheck false in
local notation "FD" => (carrierData R (d.strandCarrier p) hV hp (pass p)).letter
set_option quotPrecheck false in
local notation "FK" => (carrierData R (d.codeFamily.lineCarrier p) hV hp (line_passes R full p hV hp)).letter
set_option quotPrecheck false in
local notation "FC" => (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
  (copies_passes R hV _)).letter

/-- The opened reader of the line, on the openings of the carriers. -/
def readerF : FK ⊗ FD ⟶ FD := d.readerRead R hV hp pass full p

/-- The opened bent reader of the line, on the openings of the carriers. -/
def bentF : FD ⊗ FK ⟶ FD := d.bentRead R hV hp pass full p

/-- The opened COPY cup of the strand, on the openings of the carriers. -/
def cupF : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ FD ⊗ FD := d.cupRead R hV hp pass full p

/-- The positions of the copies, on the opening of the copies carrier. -/
def posF (a : Fin (d.codeFamily.slotCount sort p)) : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ FC :=
  position R hV hp (Fin (d.codeFamily.slotCount sort p)) a

/-- **The positions of the opened line**: the positions of the copies carried by the merges. -/
def linePos (a : Fin (d.codeFamily.slotCount sort p)) : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ FK :=
  d.posF R hV hp p a ≫ d.mergeHom R hV hp full p

/-- The bent code reader is the bend of the code reader by the code cup and its adjoint. -/
theorem bentF_eq : d.bentF R hV hp pass full p =
    bendWith (d.cupF R hV hp pass full p) (BimCat.adj (d.cupF R hV hp pass full p)) (d.readerF R hV hp pass full p) :=
  d.bentRead_eq R hV hp pass full p

/-- The merge morphism followed by the code reader is the code reader arrow. -/
theorem mergeHom_readerF :
    (d.mergeHom R hV hp full p ▷ FD) ≫ d.readerF R hV hp pass full p = d.codeReaderArrow R hV hp pass full p :=
  d.mergeHom_readerRead R hV hp pass full p

/-- **The opened bent reader after the merges is the bend of the opened whole reader** by the opened
COPY cup (Lemma 15.16; `bentRead_eq`, `bendWith_natural`, `mergeHom_readerRead`). -/
theorem bentF_merge :
    (FD ◁ d.mergeHom R hV hp full p) ≫ d.bentF R hV hp pass full p =
      bendWith (d.cupF R hV hp pass full p) (BimCat.adj (d.cupF R hV hp pass full p))
        (d.codeReaderArrow R hV hp pass full p) := by
  rw [bentF_eq, bendWith_natural, mergeHom_readerF]

/-- **The positions of the opened line resolve it**: `∑_a δ_aᴴ δ_a = 1` (Lemma 15.16, the merges unitary). -/
theorem linePos_complete :
    ∑ a, BimCat.adj (d.linePos R hV hp full p a) ≫ d.linePos R hV hp full p a = 𝟙 FK := by
  have hc : ∑ a, BimCat.adj (d.posF R hV hp p a) ≫ d.posF R hV hp p a = 𝟙 FC :=
    position_complete R hV hp (Fin (d.codeFamily.slotCount sort p))
  have e : ∀ a, BimCat.adj (d.linePos R hV hp full p a) ≫ d.linePos R hV hp full p a =
      BimCat.adj (d.mergeHom R hV hp full p) ≫
        (BimCat.adj (d.posF R hV hp p a) ≫ d.posF R hV hp p a) ≫ d.mergeHom R hV hp full p := by
    intro a
    simp only [linePos, adj_comp, Category.assoc]
  rw [Finset.sum_congr rfl fun a _ => e a, ← Preadditive.comp_sum, ← Preadditive.sum_comp, hc,
    Category.id_comp]
  exact d.mergeHom_unitary R hV hp full p

/-- **The opened reader at a position of the line is the opened reader at that slot** (Lemma 15.16;
`mergeHom_readerRead`, `codeReaderArrow_point`). -/
theorem readerF_linePos (a : Fin (d.codeFamily.slotCount sort p)) :
    (λ_ FD).inv ≫ (d.linePos R hV hp full p a ▷ FD) ≫ d.readerF R hV hp pass full p =
      (show FD ⟶ FD from d.codeProj R hV hp pass p a) := by
  have h : (λ_ FD).inv ≫ (d.posF R hV hp p a ▷ FD) ≫ d.codeReaderArrow R hV hp pass full p =
      (show FD ⟶ FD from d.codeProj R hV hp pass p a) := d.codeReaderArrow_point R hV hp pass full p a
  rw [linePos, MonoidalCategory.comp_whiskerRight, Category.assoc, mergeHom_readerF]
  exact h

/-- The opened COPY cup is the cup of the opened strand in the code category, read as a map of
bimodules. -/
theorem cupF_eq :
    d.cupF R hV hp pass full p =
      BalObj.hom (d.codeAlgebra R hV hp pass p).unit ≫
        BimCat.adj (BalObj.hom (d.codeAlgebra R hV hp pass p).mul) := by
  have h := d.cupRead_eq R hV hp pass full p
  rw [d.codeUnit_eq R hV hp pass p, d.codeMul_eq R hV hp pass p]
  exact h

/-- The adjoint of the code cup is the code algebra multiplication followed by the adjoint unit. -/
theorem adj_cupF :
    BimCat.adj (d.cupF R hV hp pass full p) =
      BalObj.hom (d.codeAlgebra R hV hp pass p).mul ≫
        BimCat.adj (BalObj.hom (d.codeAlgebra R hV hp pass p).unit) := by
  rw [cupF_eq]
  erw [adj_comp, adj_adj]
  rfl

/-- **The opened bent reader of the copies at a position is the mate of the reader there** (Lemma 15.16,
`pairMate_point`, `codeReaderArrow_point`), in the code category with the pairing of the opened strand. -/
theorem bentReader_point (a : Fin (d.codeFamily.slotCount sort p)) :
    (letI := frobeniusPairing (d.codeAlgebra R hV hp pass p);
      insertRight (d.codePos R hV hp pass p a) (d.codeAlgebra R hV hp pass p).obj ≫
        bentReaderOf (show d.codeLine R hV hp pass p ⊗ (d.codeAlgebra R hV hp pass p).obj ⟶
          (d.codeAlgebra R hV hp pass p).obj from d.codeReaderArrow R hV hp pass full p)) =
      (letI := frobeniusPairing (d.codeAlgebra R hV hp pass p);
        pairMate (d.codeProj R hV hp pass p a)) := by
  let _ : ExactPairing (d.codeAlgebra R hV hp pass p).obj (d.codeAlgebra R hV hp pass p).obj :=
    frobeniusPairing (d.codeAlgebra R hV hp pass p)
  rw [← pairMate_point]
  congr 1
  exact d.codeReaderArrow_point R hV hp pass full p a

variable (hk : 0 < (cornerRefFrobenius hV).k) (vac : Fin (d.codeFamily.slotCount sort p))
  (hz : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R p vac (d.root p)) = Vᴴ)
  (powersU powersG powersZ)

/-- **The mate of an opened reader is the opened reader at the negated position** (Lemma 15.16: the bent
reader reads the negated position; `GradedStrand.cup_transpose`). -/
theorem pairMate_proj
    (a : (GradedStrand.ofStrandComponent
      (d.strandComponentAt R hV hp pass hk p full vac hz powersU powersG powersZ)).ι) :
    (letI := frobeniusPairing (d.codeAlgebra R hV hp pass p);
      pairMate (show (d.codeAlgebra R hV hp pass p).obj ⟶ (d.codeAlgebra R hV hp pass p).obj from
        (GradedStrand.ofStrandComponent
          (d.strandComponentAt R hV hp pass hk p full vac hz powersU powersG powersZ)).proj a)) =
      (show (d.codeAlgebra R hV hp pass p).obj ⟶ (d.codeAlgebra R hV hp pass p).obj from
        (GradedStrand.ofStrandComponent
          (d.strandComponentAt R hV hp pass hk p full vac hz powersU powersG powersZ)).proj (-a)) := by
  let _ : ExactPairing (d.codeAlgebra R hV hp pass p).obj (d.codeAlgebra R hV hp pass p).obj :=
    frobeniusPairing (d.codeAlgebra R hV hp pass p)
  symm
  apply eq_pairMate_of_cup
  exact (GradedStrand.ofStrandComponent
    (d.strandComponentAt R hV hp pass hk p full vac hz powersU powersG powersZ)).cup_transpose a

set_option quotPrecheck false in
local notation "GG" => GradedStrand.ofStrandComponent
  (d.strandComponentAt R hV hp pass hk p full vac hz powersU powersG powersZ)

/-- The opened readers of the graded strand of the component, on the opening of the strand. -/
def projF (a : (GG).ι) : FD ⟶ FD := (GG).proj a

/-- Each code projection is self-adjoint. -/
theorem projF_adjoint (a : (GG).ι) :
    BimCat.adj (d.projF R hV hp pass full p hk vac hz powersU powersG powersZ a) =
      d.projF R hV hp pass full p hk vac hz powersU powersG powersZ a :=
  (GG).adj a

/-- The opened reader at a position of the line, at the positions of the graded strand. -/
theorem readerF_linePos' (a : (GG).ι) :
    (λ_ FD).inv ≫ (d.linePos R hV hp full p a ▷ FD) ≫ d.readerF R hV hp pass full p =
      d.projF R hV hp pass full p hk vac hz powersU powersG powersZ a :=
  d.readerF_linePos R hV hp pass full p a

/-- **The opened bent reader at a position of the line is the opened reader at the negated position**
(Lemma 15.16: `F(B)` at the position `b`, bent from `Π_b`, is `Π_(j(b))` with `j(a) = -a`). -/
theorem bentF_linePos (a : (GG).ι) :
    (ρ_ FD).inv ≫ (FD ◁ d.linePos R hV hp full p a) ≫ d.bentF R hV hp pass full p =
      d.projF R hV hp pass full p hk vac hz powersU powersG powersZ (-a) := by
  have hb := d.bentReader_point R hV hp pass full p a
  have hm := d.pairMate_proj R hV hp pass full p hk vac hz powersU powersG powersZ a
  change (ρ_ FD).inv ≫ (FD ◁ (d.posF R hV hp p a ≫ d.mergeHom R hV hp full p)) ≫
    d.bentF R hV hp pass full p = _
  simp only [insertRight, Category.assoc] at hb
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, bentF_merge, adj_cupF, cupF_eq]
  exact hb.trans hm

/-- **The adjoint of the opened bent reader through the positions of the line**:
`F(B)ᴴ = ∑_a Π_(-a) ρ⁻¹ (1 ⊗ δ_a)`. -/
theorem adj_bentF :
    BimCat.adj (d.bentF R hV hp pass full p) =
      ∑ a : (GG).ι, d.projF R hV hp pass full p hk vac hz powersU powersG powersZ (-a) ≫
        (ρ_ FD).inv ≫ (FD ◁ d.linePos R hV hp full p a) := by
  have hc : ∑ a : (GG).ι, BimCat.adj (d.linePos R hV hp full p a) ≫ d.linePos R hV hp full p a = 𝟙 FK :=
    d.linePos_complete R hV hp full p
  have key : ∀ a : (GG).ι, BimCat.adj (d.bentF R hV hp pass full p) ≫
      (FD ◁ BimCat.adj (d.linePos R hV hp full p a)) =
        d.projF R hV hp pass full p hk vac hz powersU powersG powersZ (-a) ≫ (ρ_ FD).inv := by
    intro a
    have h := d.bentF_linePos R hV hp pass full p hk vac hz powersU powersG powersZ a
    have h' : (FD ◁ d.linePos R hV hp full p a) ≫ d.bentF R hV hp pass full p =
        (ρ_ FD).hom ≫ d.projF R hV hp pass full p hk vac hz powersU powersG powersZ (-a) := by
      rw [← h, Iso.hom_inv_id_assoc]
    calc BimCat.adj (d.bentF R hV hp pass full p) ≫ (FD ◁ BimCat.adj (d.linePos R hV hp full p a))
        = BimCat.adj ((FD ◁ d.linePos R hV hp full p a) ≫ d.bentF R hV hp pass full p) := by
          rw [adj_comp]
          congr 1
          exact (BimCat.bimMonoidalDagger.adjoint_whiskerLeft _ _).symm
      _ = BimCat.adj ((ρ_ FD).hom ≫ d.projF R hV hp pass full p hk vac hz powersU powersG powersZ (-a)) := by
          rw [h']
      _ = _ := by
          rw [adj_comp, projF_adjoint]
          rfl
  calc BimCat.adj (d.bentF R hV hp pass full p)
      = BimCat.adj (d.bentF R hV hp pass full p) ≫ (FD ◁ 𝟙 FK) := by
        rw [MonoidalCategory.whiskerLeft_id, Category.comp_id]
    _ = ∑ a : (GG).ι, BimCat.adj (d.bentF R hV hp pass full p) ≫
          (FD ◁ BimCat.adj (d.linePos R hV hp full p a)) ≫ (FD ◁ d.linePos R hV hp full p a) := by
        rw [← hc, CategoryTheory.whiskerLeft_sum, Preadditive.comp_sum]
        simp only [MonoidalCategory.whiskerLeft_comp]
    _ = _ := Finset.sum_congr rfl fun a _ => by rw [← Category.assoc, key a, Category.assoc]

/-- The opening of `P_DD` conjugated by the tensor comparison, through the opened bent reader and
reader. -/
theorem totalZeroPair_opened_eq :
    (carrierTensorIso R (d.strandCarrier p) (d.strandCarrier p) hV hp (pass p) (pass p)
        (passesCarrier_tensor R hV hp _ _ (pass p) (pass p))).hom ≫
      carrierHom R hV hp (d.totalZeroPair_hom p) (passesCarrier_tensor R hV hp _ _ (pass p) (pass p))
        (passesCarrier_tensor R hV hp _ _ (pass p) (pass p)) ≫
      (carrierTensorIso R (d.strandCarrier p) (d.strandCarrier p) hV hp (pass p) (pass p)
        (passesCarrier_tensor R hV hp _ _ (pass p) (pass p))).inv =
      (BimCat.adj (d.bentF R hV hp pass full p) ▷ FD) ≫ (α_ FD FK FD).hom ≫
        (FD ◁ d.readerF R hV hp pass full p) := by
  have h := d.totalZeroPairRead_eq R hV hp pass full p
  have h' : wordRead R hV hp d.lineCar (d.line_word_pass R hV hp pass full)
      (u := .tensor (strandWord p) (strandWord p)) (v := .tensor (strandWord p) (strandWord p))
      (d.totalZeroPair_hom p) =
      (carrierTensorIso R (d.strandCarrier p) (d.strandCarrier p) hV hp (pass p) (pass p)
          (passesCarrier_tensor R hV hp _ _ (pass p) (pass p))).hom ≫
        carrierHom R hV hp (d.totalZeroPair_hom p) (passesCarrier_tensor R hV hp _ _ (pass p) (pass p))
          (passesCarrier_tensor R hV hp _ _ (pass p) (pass p)) ≫
        (carrierTensorIso R (d.strandCarrier p) (d.strandCarrier p) hV hp (pass p) (pass p)
          (passesCarrier_tensor R hV hp _ _ (pass p) (pass p))).inv := by
    change ((𝟙 _ ⊗ₘ 𝟙 _) ≫ (carrierTensorIso R (d.strandCarrier p) (d.strandCarrier p) hV hp (pass p) (pass p)
        (passesCarrier_tensor R hV hp _ _ (pass p) (pass p))).hom) ≫
      carrierHom R hV hp (d.totalZeroPair_hom p) (passesCarrier_tensor R hV hp _ _ (pass p) (pass p))
        (passesCarrier_tensor R hV hp _ _ (pass p) (pass p)) ≫
      ((carrierTensorIso R (d.strandCarrier p) (d.strandCarrier p) hV hp (pass p) (pass p)
        (passesCarrier_tensor R hV hp _ _ (pass p) (pass p))).inv ≫ (𝟙 _ ⊗ₘ 𝟙 _)) = _
    simp only [MonoidalCategory.id_tensorHom_id, Category.id_comp]
    erw [Category.comp_id]
  rw [← h']
  exact h

/-- **Lemma 15.16 for `D D` at a fine component: the opening of the total-zero projection of `D D` is the
sum of the products of the opened positions of total grade zero**, `Φ F(P_DD) Φ⁻¹ = ∑_a Π_(-a) ⊗ Π_a`,
on a component under the point image of the vacuum, with the position group of the component
(Lemma 15.16); `projF a` is the opened reader `Π_a` of the graded strand of the component. -/
theorem totalZeroPair_opening :
    (carrierTensorIso R (d.strandCarrier p) (d.strandCarrier p) hV hp (pass p) (pass p)
        (passesCarrier_tensor R hV hp _ _ (pass p) (pass p))).hom ≫
      carrierHom R hV hp (d.totalZeroPair_hom p) (passesCarrier_tensor R hV hp _ _ (pass p) (pass p))
        (passesCarrier_tensor R hV hp _ _ (pass p) (pass p)) ≫
      (carrierTensorIso R (d.strandCarrier p) (d.strandCarrier p) hV hp (pass p) (pass p)
        (passesCarrier_tensor R hV hp _ _ (pass p) (pass p))).inv =
      ∑ a : (GG).ι, d.projF R hV hp pass full p hk vac hz powersU powersG powersZ (-a) ⊗ₘ
        d.projF R hV hp pass full p hk vac hz powersU powersG powersZ a := by
  rw [d.totalZeroPair_opened_eq R hV hp pass full p,
    d.adj_bentF R hV hp pass full p hk vac hz powersU powersG powersZ, CategoryTheory.sum_whiskerRight,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => (whiskerRight_point_assoc _ _ _).trans ?_
  rw [readerF_linePos']

/-- **The opening of `P_DD` read on the tensor product of the openings of the strand**, `Φ F(P_DD) Φ⁻¹`. -/
def pairOpeningF : FD ⊗ FD ⟶ FD ⊗ FD :=
  (carrierTensorIso R (d.strandCarrier p) (d.strandCarrier p) hV hp (pass p) (pass p)
      (passesCarrier_tensor R hV hp _ _ (pass p) (pass p))).hom ≫
    carrierHom R hV hp (d.totalZeroPair_hom p) (passesCarrier_tensor R hV hp _ _ (pass p) (pass p))
      (passesCarrier_tensor R hV hp _ _ (pass p) (pass p)) ≫
    (carrierTensorIso R (d.strandCarrier p) (d.strandCarrier p) hV hp (pass p) (pass p)
      (passesCarrier_tensor R hV hp _ _ (pass p) (pass p))).inv

/-- **The opening of `P_DD` in the balanced word category of the strands**, on the opened fine strand. -/
def pairOpening :
    (d.fineAlgebra R hV hp pass p).obj ⊗ (d.fineAlgebra R hV hp pass p).obj ⟶
      (d.fineAlgebra R hV hp pass p).obj ⊗ (d.fineAlgebra R hV hp pass p).obj :=
  d.pairOpeningF R hV hp pass p

/-- **Lemma 15.16 for `D D` in the balanced word category of the strands**: the opening of `P_DD` is the
projection `∑_a Π_a ⊗ Π_(-a)` onto the pairs of total grade zero (`gradeZeroPairs`). -/
theorem totalZeroPair_opening_gradeZeroPairs :
    d.pairOpening R hV hp pass p = Words.gradeZeroPairs (GG).proj := by
  refine (d.totalZeroPair_opening R hV hp pass full p hk vac hz powersU powersG powersZ).trans ?_
  unfold Words.gradeZeroPairs
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun a => by
    simp only [Equiv.neg_apply, neg_neg]
    rfl

/-- **Lemma 15.16 for `D D` at the fine component of the opened bank** (`fineStrandComponent`). -/
theorem fineStrandComponent_pairOpening
    (hmin : ∀ z, PassingProj (d.codeFamily.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
      (d.strandPassages R) z → z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0) :
    d.pairOpening R hV hp pass p =
      Words.gradeZeroPairs (GradedStrand.ofStrandComponent
        (d.fineStrandComponent R hV hp pass hk full p vac hz hmin)).proj :=
  d.totalZeroPair_opening_gradeZeroPairs R hV hp pass full p hk vac hz _ _ _

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
