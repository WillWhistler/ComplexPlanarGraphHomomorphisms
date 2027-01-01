module

public import SymPlGH.Evaluation.Odd.Record.PositionMapCupSum
public import SymPlGH.Evaluation.Odd.Record.GramLiftNatural

/-!
# The joint selector of the ordered word `J ⊗ O ⊗ L` passes the carriers (Lemma 15.17)

Lemma 15.17 (the first position map kept with the inclusion of the double unit),
Lemma 15.17 (A) (the raw matrix of a junction `ρ_J(x) B^R B^L`), Lemma 13.19.

The selector of the controlled marginal (1A) is the image of the nested copairing of the ordered word
`T = J ⊗ (O ⊗ L)` mapped by `M : T → Z`, read through the product of the frame:
`g = m((m(m(γ_L ⊗ γ_O) ⊗ γ_J) ⊗ γ_Z) w)`, where `w = (1 ⊗ M) coev_T` and `coev_T` nests the copairings of `L`, `O`, `J`
(`nestCup`). When `M` intertwines the cabled passage of `T` through a carrier with the passage of `Z`, `g` passes the
carrier as a unit and by left multiplication (`carrierPass_jointSelector`, `carrierPass_leftMulM_jointSelector`),
and the pair passage of the left shore at charged data (`ResolvedChargedData.pairPass_leftMulM_jointSelector`).

* `image_prod_natural`, `selector_unit_natural`, `mapCup_natural`, `nestCup_natural`: the generic squares for the
  product of images, a mapped copairing and a nested copairing;
* `swappedInverse_of_mate`: a passage whose mate (the entrywise conjugate with the passing indices exchanged) is a
  coisometry has the swapped inverse law.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Structure (leftMulM)
open scoped Kronecker Matrix

namespace JointSelector

section Generic

variable {Y K : Type} [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K]

/-- **The product of two images natural for passages is natural for their successive cable.** -/
theorem image_prod_natural {c : Matrix (Y × K) (K × Y) ℂ} {m : Matrix K (K × K) ℂ}
    (hm : MatrixPassNatural (successiveCablePassage c c) c m) {X₁ X₂ : Type} [Fintype X₁] [Fintype X₂]
    {P₁ : Matrix (Y × X₁) (X₁ × Y) ℂ} {P₂ : Matrix (Y × X₂) (X₂ × Y) ℂ} {A₁ : Matrix K X₁ ℂ} {A₂ : Matrix K X₂ ℂ}
    (h₁ : MatrixPassNatural P₁ c A₁) (h₂ : MatrixPassNatural P₂ c A₂) :
    MatrixPassNatural (successiveCablePassage P₁ P₂) c (m * (A₁ ⊗ₖ A₂)) :=
  hm.mul (h₁.kronecker h₂)

/-- **An image of a vector natural for the cable passes as a unit.** -/
theorem selector_unit_natural {c : Matrix (Y × K) (K × Y) ℂ} {m : Matrix K (K × K) ℂ}
    (hm : MatrixPassNatural (successiveCablePassage c c) c m) {X Z : Type} [Fintype X] [Fintype Z]
    {PX : Matrix (Y × X) (X × Y) ℂ} {PZ : Matrix (Y × Z) (Z × Y) ℂ} {A : Matrix K X ℂ} {B : Matrix K Z ℂ}
    (hA : MatrixPassNatural PX c A) (hB : MatrixPassNatural PZ c B) {w : Matrix (X × Z) Unit ℂ}
    (hw : MatrixPassNatural (unitCarrierPassage (H := Y)) (successiveCablePassage PX PZ) w) :
    MatrixPassNatural (unitCarrierPassage (H := Y)) c (m * ((A ⊗ₖ B) * w)) :=
  hm.mul ((hA.kronecker hB).mul hw)

/-- **A copairing mapped on its second leg by a natural map is natural.** -/
theorem mapCup_natural {X X' Z : Type} [Fintype X] [DecidableEq X] [Fintype X'] [Fintype Z]
    {PX : Matrix (Y × X) (X × Y) ℂ} {PX' : Matrix (Y × X') (X' × Y) ℂ} {PZ : Matrix (Y × Z) (Z × Y) ℂ}
    {cup : Matrix (X × X') Unit ℂ}
    (hc : MatrixPassNatural (unitCarrierPassage (H := Y)) (successiveCablePassage PX PX') cup)
    {M : Matrix Z X' ℂ} (hM : MatrixPassNatural PX' PZ M) :
    MatrixPassNatural (unitCarrierPassage (H := Y)) (successiveCablePassage PX PZ)
      (((1 : Matrix X X ℂ) ⊗ₖ M) * cup) :=
  ((MatrixPassNatural.one PX).kronecker hM).mul hc

/-- The block form of a vector passing as a unit. -/
theorem unit_natural_iff {X : Type} [Fintype X] (P : Matrix (Y × X) (X × Y) ℂ) (w : Matrix X Unit ℂ) :
    MatrixPassNatural (unitCarrierPassage (H := Y)) P w ↔ ∀ v, ∑ x, w x () • passageBlock P v x = w v () • 1 := by
  rw [matrixPassNatural_iff_block]
  have hu : passageBlock (unitCarrierPassage (H := Y)) () () = 1 := by
    ext a b
    simp [passageBlock, unitCarrierPassage, Matrix.submatrix_apply, Matrix.one_apply]
  have eU : ∀ f : Unit → Matrix Y Y ℂ, ∑ w : Unit, f w = f () := fun f => Fintype.sum_unique f
  constructor
  · intro h v
    have e := h v ()
    rwa [eU, hu] at e
  · intro h v u
    rw [eU, hu]
    exact h v

/-- **The nested copairing** of two copairings: legs `X₁, X₂` outside, `X₂', X₁'` inside. -/
def nestCup {X₁ X₁' X₂ X₂' : Type} (c₁ : Matrix (X₁ × X₁') Unit ℂ) (c₂ : Matrix (X₂ × X₂') Unit ℂ) :
    Matrix ((X₁ × X₂) × (X₂' × X₁')) Unit ℂ :=
  Matrix.of fun p _ => c₁ (p.1.1, p.2.2) () * c₂ (p.1.2, p.2.1) ()

/-- **The nested copairing passes as a unit** when the two copairings do. -/
theorem nestCup_natural {X₁ X₁' X₂ X₂' : Type} [Fintype X₁] [Fintype X₁'] [Fintype X₂] [Fintype X₂']
    {P₁ : Matrix (Y × X₁) (X₁ × Y) ℂ} {P₁' : Matrix (Y × X₁') (X₁' × Y) ℂ}
    {P₂ : Matrix (Y × X₂) (X₂ × Y) ℂ} {P₂' : Matrix (Y × X₂') (X₂' × Y) ℂ}
    {c₁ : Matrix (X₁ × X₁') Unit ℂ} {c₂ : Matrix (X₂ × X₂') Unit ℂ}
    (h₁ : MatrixPassNatural (unitCarrierPassage (H := Y)) (successiveCablePassage P₁ P₁') c₁)
    (h₂ : MatrixPassNatural (unitCarrierPassage (H := Y)) (successiveCablePassage P₂ P₂') c₂) :
    MatrixPassNatural (unitCarrierPassage (H := Y))
      (successiveCablePassage (successiveCablePassage P₁ P₂) (successiveCablePassage P₂' P₁')) (nestCup c₁ c₂) := by
  rw [unit_natural_iff] at h₁ h₂ ⊢
  rintro ⟨⟨v₁, v₂⟩, ⟨v₂', v₁'⟩⟩
  have b₁ : ∀ v₁ v₁', ∑ x₁, ∑ x₁', c₁ (x₁, x₁') () • (passageBlock P₁ v₁ x₁ * passageBlock P₁' v₁' x₁') =
      c₁ (v₁, v₁') () • 1 := fun v₁ v₁' => by
    rw [← h₁ (v₁, v₁'), Fintype.sum_prod_type]; rfl
  have b₂ : ∀ v₂ v₂', ∑ x₂, ∑ x₂', c₂ (x₂, x₂') () • (passageBlock P₂ v₂ x₂ * passageBlock P₂' v₂' x₂') =
      c₂ (v₂, v₂') () • 1 := fun v₂ v₂' => by
    rw [← h₂ (v₂, v₂'), Fintype.sum_prod_type]; rfl
  have expand : ∀ x : (X₁ × X₂) × (X₂' × X₁'),
      nestCup c₁ c₂ x () • passageBlock (successiveCablePassage (successiveCablePassage P₁ P₂)
        (successiveCablePassage P₂' P₁')) ((v₁, v₂), (v₂', v₁')) x =
      c₁ (x.1.1, x.2.2) () • (passageBlock P₁ v₁ x.1.1 *
        (c₂ (x.1.2, x.2.1) () • (passageBlock P₂ v₂ x.1.2 * passageBlock P₂' v₂' x.2.1)) *
        passageBlock P₁' v₁' x.2.2) := fun x => by
    rw [passageBlock_successiveCablePassage, passageBlock_successiveCablePassage, passageBlock_successiveCablePassage]
    simp only [nestCup, Matrix.of_apply, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  simp only [expand]
  have hP : ∀ x₁ x₁', ∑ x₂, ∑ x₂', c₁ (x₁, x₁') () • (passageBlock P₁ v₁ x₁ *
      (c₂ (x₂, x₂') () • (passageBlock P₂ v₂ x₂ * passageBlock P₂' v₂' x₂')) * passageBlock P₁' v₁' x₁') =
      (c₂ (v₂, v₂') () * c₁ (x₁, x₁') ()) • (passageBlock P₁ v₁ x₁ * passageBlock P₁' v₁' x₁') := by
    intro x₁ x₁'
    have e : ∑ x₂, ∑ x₂', c₁ (x₁, x₁') () • (passageBlock P₁ v₁ x₁ *
        (c₂ (x₂, x₂') () • (passageBlock P₂ v₂ x₂ * passageBlock P₂' v₂' x₂')) * passageBlock P₁' v₁' x₁') =
        c₁ (x₁, x₁') () • (passageBlock P₁ v₁ x₁ *
          (∑ x₂, ∑ x₂', c₂ (x₂, x₂') () • (passageBlock P₂ v₂ x₂ * passageBlock P₂' v₂' x₂')) *
          passageBlock P₁' v₁' x₁') := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
    rw [e, b₂, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, mul_comm]
  calc _ = ∑ x₁, ∑ x₂, ∑ x₂', ∑ x₁', c₁ (x₁, x₁') () • (passageBlock P₁ v₁ x₁ *
          (c₂ (x₂, x₂') () • (passageBlock P₂ v₂ x₂ * passageBlock P₂' v₂' x₂')) * passageBlock P₁' v₁' x₁') := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ x₁, ∑ x₁', ∑ x₂, ∑ x₂', c₁ (x₁, x₁') () • (passageBlock P₁ v₁ x₁ *
          (c₂ (x₂, x₂') () • (passageBlock P₂ v₂ x₂ * passageBlock P₂' v₂' x₂')) * passageBlock P₁' v₁' x₁') :=
        Finset.sum_congr rfl fun _ _ => (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
    _ = ∑ x₁, ∑ x₁', (c₂ (v₂, v₂') () * c₁ (x₁, x₁') ()) • (passageBlock P₁ v₁ x₁ * passageBlock P₁' v₁' x₁') :=
        Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₁' _ => hP x₁ x₁'
    _ = c₂ (v₂, v₂') () • ∑ x₁, ∑ x₁', c₁ (x₁, x₁') () • (passageBlock P₁ v₁ x₁ * passageBlock P₁' v₁' x₁') := by
        simp only [Finset.smul_sum, smul_smul]
    _ = _ := by
        rw [b₁ v₁ v₁', smul_smul]
        simp only [nestCup, Matrix.of_apply, mul_comm]

end Generic

section Mate

variable {Yc Y : Type} [Fintype Yc] [DecidableEq Yc] [Fintype Y] [DecidableEq Y]

end Mate

section Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The images of the coordinates of a code at a slot, as the columns of a matrix. -/
abbrev img (s : σ) (i : Fin (Fintype.card (C.X s))) : Matrix (Fin k) (F.code s).H ℂ :=
  Matrix.of fun t (x : (F.code s).H) => R.copyImage s i x t

/-- The copairing of a code. -/
abbrev cup (s : σ) : Matrix ((F.code s).H × (F.code s).H) Unit ℂ := (F.code s).mᴴ * (F.code s).η

/-- The unit passage of a carrier is natural for the cup of the carrier at each strand `s`. -/
theorem cup_natural (V : F.Carrier Y) (s : σ) :
    MatrixPassNatural (unitCarrierPassage (H := Y)) (successiveCablePassage (V.pass s) (V.pass s)) (cup s) := by
  have hJJ := successiveCablePassage_unitary (V.pass s) (V.pass s) (V.laws s).iso (V.laws s).coiso
    (V.laws s).iso (V.laws s).coiso
  have n4 : MatrixPassNatural (V.pass s) (successiveCablePassage (V.pass s) (V.pass s)) (F.code s).mᴴ :=
    MatrixPassNatural.adjoint (V.laws s).mul hJJ.2 (V.laws s).iso
  exact n4.mul (V.laws s).unit

/-- The product of the images of the outer legs `L, O, J` of the ordered word. -/
def wordImage (sL sO sJ : σ) (iL : Fin (Fintype.card (C.X sL))) (iO : Fin (Fintype.card (C.X sO)))
    (iJ : Fin (Fintype.card (C.X sJ))) : Matrix (Fin k) (((F.code sL).H × (F.code sO).H) × (F.code sJ).H) ℂ :=
  C.compMul R.ι * ((C.compMul R.ι * (img R sL iL ⊗ₖ img R sO iO)) ⊗ₖ img R sJ iJ)

/-- The nested copairing of the ordered word `J ⊗ (O ⊗ L)` mapped by `M` on its inside legs. -/
def wordCup (sL sO sJ sZ : σ) (M : Matrix (F.code sZ).H ((F.code sJ).H × ((F.code sO).H × (F.code sL).H)) ℂ) :
    Matrix ((((F.code sL).H × (F.code sO).H) × (F.code sJ).H) × (F.code sZ).H) Unit ℂ :=
  ((1 : Matrix (((F.code sL).H × (F.code sO).H) × (F.code sJ).H)
    (((F.code sL).H × (F.code sO).H) × (F.code sJ).H) ℂ) ⊗ₖ M) * nestCup (nestCup (cup sL) (cup sO)) (cup sJ)

/-- The joint selector as a column. -/
def jointSelectorCol (sL sO sJ sZ : σ)
    (M : Matrix (F.code sZ).H ((F.code sJ).H × ((F.code sO).H × (F.code sL).H)) ℂ)
    (iL : Fin (Fintype.card (C.X sL))) (iO : Fin (Fintype.card (C.X sO))) (iJ : Fin (Fintype.card (C.X sJ)))
    (iZ : Fin (Fintype.card (C.X sZ))) : Matrix (Fin k) Unit ℂ :=
  C.compMul R.ι * ((wordImage R sL sO sJ iL iO iJ ⊗ₖ img R sZ iZ) * wordCup sL sO sJ sZ M)

/-- **The joint selector** of the ordered word `J ⊗ (O ⊗ L)` mapped by `M` into `Z`: the product of the images at
the slots `iL, iO, iJ, iZ` of the nested copairing `(1 ⊗ M) coev_T`. -/
def jointSelector (sL sO sJ sZ : σ) (M : Matrix (F.code sZ).H ((F.code sJ).H × ((F.code sO).H × (F.code sL).H)) ℂ)
    (iL : Fin (Fintype.card (C.X sL))) (iO : Fin (Fintype.card (C.X sO))) (iJ : Fin (Fintype.card (C.X sJ)))
    (iZ : Fin (Fintype.card (C.X sZ))) : Fin k → ℂ :=
  fun t => jointSelectorCol R sL sO sJ sZ M iL iO iJ iZ t ()

/-- **The joint selector passes the carriers as a unit** when `M` intertwines the cabled passage of `J ⊗ (O ⊗ L)`
with that of `Z`. -/
theorem carrierPass_jointSelector (V : F.Carrier Y) (sL sO sJ sZ : σ)
    (M : Matrix (F.code sZ).H ((F.code sJ).H × ((F.code sO).H × (F.code sL).H)) ℂ)
    (hM : MatrixPassNatural (successiveCablePassage (V.pass sJ) (successiveCablePassage (V.pass sO) (V.pass sL)))
      (V.pass sZ) M)
    (iL : Fin (Fintype.card (C.X sL))) (iO : Fin (Fintype.card (C.X sO))) (iJ : Fin (Fintype.card (C.X sJ)))
    (iZ : Fin (Fintype.card (C.X sZ))) :
    MatrixPassNatural (unitCarrierPassage (H := Y)) (R.carrierPass V)
      (vecCol (jointSelector R sL sO sJ sZ M iL iO iJ iZ)) := by
  have hm := R.carrierPass_natural_mul V
  have hL : MatrixPassNatural (V.pass sL) (R.carrierPass V) (img R sL iL) := R.carrierPass_copyImage V sL iL
  have hO : MatrixPassNatural (V.pass sO) (R.carrierPass V) (img R sO iO) := R.carrierPass_copyImage V sO iO
  have hJ : MatrixPassNatural (V.pass sJ) (R.carrierPass V) (img R sJ iJ) := R.carrierPass_copyImage V sJ iJ
  have hZ : MatrixPassNatural (V.pass sZ) (R.carrierPass V) (img R sZ iZ) := R.carrierPass_copyImage V sZ iZ
  have hT := image_prod_natural hm (image_prod_natural hm hL hO) hJ
  have hc := nestCup_natural (nestCup_natural (cup_natural V sL) (cup_natural V sO)) (cup_natural V sJ)
  have hw := mapCup_natural hc hM
  have h : MatrixPassNatural (unitCarrierPassage (H := Y)) (R.carrierPass V)
      (jointSelectorCol R sL sO sJ sZ M iL iO iJ iZ) := selector_unit_natural hm hT hZ hw
  have e : vecCol (jointSelector R sL sO sJ sZ M iL iO iJ iZ) = jointSelectorCol R sL sO sJ sZ M iL iO iJ iZ := by
    ext t u
    rfl
  rw [e]
  exact h

/-- **The joint selector passes the carriers by left multiplication.** -/
theorem carrierPass_leftMulM_jointSelector (V : F.Carrier Y) (sL sO sJ sZ : σ)
    (M : Matrix (F.code sZ).H ((F.code sJ).H × ((F.code sO).H × (F.code sL).H)) ℂ)
    (hM : MatrixPassNatural (successiveCablePassage (V.pass sJ) (successiveCablePassage (V.pass sO) (V.pass sL)))
      (V.pass sZ) M)
    (iL : Fin (Fintype.card (C.X sL))) (iO : Fin (Fintype.card (C.X sO))) (iJ : Fin (Fintype.card (C.X sJ)))
    (iZ : Fin (Fintype.card (C.X sZ))) :
    MatrixPassNatural (R.carrierPass V) (R.carrierPass V)
      (leftMulM (C.compMul R.ι) (jointSelector R sL sO sJ sZ M iL iO iJ iZ)) :=
  leftMulM_passNatural_of_unit (R.carrierPass_natural_mul V)
    (carrierPass_jointSelector R V sL sO sJ sZ M hM iL iO iJ iZ)

end Frame

end JointSelector

section Pair

open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted JointSelector

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  {R : Cd.FrameResolution k} {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}

/-- **A block sum equal to a left multiplication passing the pair carrier passes the pair passage**: if
`L(g) = R(g) = Σ_β G_β E_β` and `L(g)` passes the carrier of the pair `a`, then
`c (G ⊗ 1) = (1 ⊗ G) c` for the pair passage `c` (the input `hpassG` of the selected counts). -/
theorem ResolvedChargedData.pairPassB_blockSum_of_leftMul
    (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort lrd)
    (a : Fin 2) (g : Fin k → ℂ)
    (hg : MatrixPassNatural (R.carrierPass (frobPairCarrier period V W a))
      (R.carrierPass (frobPairCarrier period V W a)) (leftMulM R.toSlotFrame.mul g))
    (hc : leftMulM R.toSlotFrame.mul g = SymPlGH.Evaluation.Odd.Structure.rightMulM R.toSlotFrame.mul g)
    (Gs : Fin X.refUnits.blocks → ℂ)
    (hG : SymPlGH.Evaluation.Odd.Structure.rightMulM R.toSlotFrame.mul g = ∑ β, Gs β • X.blockE β) :
    X.pairPassB a * ((∑ β, Gs β • X.blockE β) ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a))
        (WordIdx X.base.letterDim (X.pairOf a)) ℂ)) =
      ((1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ) ⊗ₖ
        ∑ β, Gs β • X.blockE β) * X.pairPassB a := by
  unfold ResolvedChargedData.pairPassB
  rw [ResolvedChargedData.pairPass_carrier (V := V) (W := W) X a, ← hG, ← hc]
  exact hg

end Pair

end SymPlGH.Evaluation.Odd.Record
