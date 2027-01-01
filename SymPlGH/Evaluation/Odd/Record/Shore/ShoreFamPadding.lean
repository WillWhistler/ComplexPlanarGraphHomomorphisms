module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamBridge
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLiftsActual
public import SymPlGH.Evaluation.Odd.Fine.PaddedFamReads
public import SymPlGH.Evaluation.Odd.Detectors.PowerReads
public import SymPlGH.Evaluation.Odd.Detectors.PaddedVacuum
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The padded presentations of the total-zero lifts of all the shores (Lemma 15.16)

Lemma 15.16 (an isometric inclusion `i` with projection `i i^*`, read on the
corresponding coordinate ranges on both sides, restricts each presentation by inserting `i` and then the adjoint
coordinate inclusion; the lift of `P_B B` is the range of the projection that `P_B`
induces on the corresponding word in `P`).

On the chain datum of a cell `c₀` with the projection letters (`famExt`), at every shore `k`:

* `rightUnitorConj`: a map of `X ⊗ X` read on `X ⊗ (X ⊗ 𝟙)` through the right unitor of the second factor, with its
  adjoint and its square (`rightUnitorConj_adjoint`, `rightUnitorConj_idem`);
* `Shores.inlProbe`, `Shores.inlHom_pairPower`, `famCoordinates_map_inl`, `famCoordinates_map_inr`: the coordinates
  of the square of the probe at a shore map a natural matrix to the descent of its map of the two letters, read
  through the right unitor of the second letter, on the words with the projection letters;
  `PaddingPresentations.readsL_of_eq`, `PaddingPresentations.readsR_of_eq`: readings as equal coordinate maps;
* `famPadding`: the padded presentations of the probe letter of the shore (`Shores.extPadding`, at the cut of the
  shore in its opened fine carrier, `famCutι`);
* `famPDDΦ`: the total-zero pair of the shore as a coordinate projection of the padded coordinates of `P²`;
* `famLift_readsL_inl`, `famLift_readsR_inl` and the same at the mirror shores: **the presentations of `P²` read the
  projection of the total-zero lift as the total-zero pair**: the projection is the descent of the cut of `P_DD` on
  the two letters, read by the two-fold presentations of the cut as `P_DD` (`pairCut_reads`, `pairCut_readsR`,
  `Shores.extPadding_tensor_readsL`, `readsL_tensor_tensor_unit`);
* `famU`, `famU_iso`, `famU_proj`, `famLift_hL_inl`, `famLift_hR_inl` and the same at the mirror shores: an isometry
  onto the range of the coordinate projection (`exists_isometry_of_projection`), and the hypotheses of the padded
  presentations of the lift (`PaddingPresentations.lift`): both presentations of `P²` read the projection of the
  lift as the range projection of `famU`.

The statements about the square of the probe are made shore by shore, at a left shore `inl j` and at a mirror shore
`inr l`, where the probe of the chain datum is the probe letter of the shore.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

local notation "CoordF" => SymPlGH.Evaluation.Frames.Coord

section UnitorConj

variable {X : CoordF}

/-- **A map of `X ⊗ X` read on `X ⊗ (X ⊗ 𝟙)`** through the right unitor of the second factor. -/
abbrev rightUnitorConj (Q : X ⊗ X ⟶ X ⊗ X) : X ⊗ (X ⊗ 𝟙_ CoordF) ⟶ X ⊗ (X ⊗ 𝟙_ CoordF) :=
  (X ◁ (ρ_ X).hom) ≫ Q ≫ (X ◁ (ρ_ X).inv)

/-- The right unitor conjugate of a self-adjoint map is self-adjoint. -/
theorem rightUnitorConj_adjoint {Q : X ⊗ X ⟶ X ⊗ X} (hQ : Coord.dagger.adjoint Q = Q) :
    Coord.dagger.adjoint (rightUnitorConj Q) = rightUnitorConj Q := by
  simp only [rightUnitorConj, LiftDagger.adjoint_comp', LiftDagger.adjoint_whiskerLeft',
    LiftDagger.adjoint_rightUnitor_hom, LiftDagger.adjoint_rightUnitor_inv, hQ, Category.assoc]

/-- The right unitor conjugate of an idempotent is idempotent. -/
theorem rightUnitorConj_idem {Q : X ⊗ X ⟶ X ⊗ X} (hQ : Q ≫ Q = Q) :
    rightUnitorConj Q ≫ rightUnitorConj Q = rightUnitorConj Q := by
  simp only [rightUnitorConj, Category.assoc]
  rw [← Category.assoc (X ◁ (ρ_ X).inv), ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, reassoc_of% hQ]

end UnitorConj

section PairPowerInl

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {dg : MonoidalDagger C} {act' : ActualClass dg} {τ : Type}
  (Sh : ReadWords.Shores act' τ) (s : τ) {Ξ : Type} {B' : Ξ → C}

variable (B') in
/-- **The probe letter of a shore, as a word in the letters with more letters.** -/
abbrev _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.inlProbe : ReadWords.Words (Sum.elim Sh.read B') :=
  .letter (Sum.inl (.P s))

/-- **The power map of a map of the two letters of a shore, on the words with more letters**: the image of the
descent read on `P (P 𝟙)` in the word category of the shores is the descent of the shore, read through the right
unitor of the second letter. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.inlHom_pairPower
    (g : (Sh.sh s).S.X.DF.obj ⊗ (Sh.sh s).S.X.DF.obj ⟶ (Sh.sh s).S.X.DF.obj ⊗ (Sh.sh s).S.X.DF.obj) :
    ReadWords.inlHom (B' := B') (FrobeniusPair.pairPower (Sh.liftProbe s)
        (ReadWords.hm (B := Sh.read) (X := .tensor (.letter (.D s)) (.letter (.D s)))
          (Y := .tensor (.letter (.D s)) (.letter (.D s))) g)) =
      (Sh.inlProbe s B' ◁ (ρ_ (Sh.inlProbe s B')).hom) ≫
        (InducedCategory.homMk ((Sh.sh s).S.X.descend₂ ((Sh.sh s).S.X.letters₂ g)) :
          Sh.inlProbe s B' ⊗ Sh.inlProbe s B' ⟶ Sh.inlProbe s B' ⊗ Sh.inlProbe s B') ≫
        (Sh.inlProbe s B' ◁ (ρ_ (Sh.inlProbe s B')).inv) := by
  have hD : ReadWords.inlHom (B' := B') ((Sh.liftProbe s).descend₂ ((Sh.liftProbe s).letters₂
      (ReadWords.hm (B := Sh.read) (X := .tensor (.letter (.D s)) (.letter (.D s)))
        (Y := .tensor (.letter (.D s)) (.letter (.D s))) g))) =
      (InducedCategory.homMk ((Sh.sh s).S.X.descend₂ ((Sh.sh s).S.X.letters₂ g)) :
        Sh.inlProbe s B' ⊗ Sh.inlProbe s B' ⟶ Sh.inlProbe s B' ⊗ Sh.inlProbe s B') := by
    ext
    rw [ReadWords.inlHom_hom]
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) = _
    rw [id_tensorHom_id, id_tensorHom_id, Category.id_comp, Category.comp_id]
    rfl
  unfold FrobeniusPair.pairPower
  rw [ReadWords.inlHom_comp, ReadWords.inlHom_comp, ReadWords.inlHom_whiskerLeft, ReadWords.inlHom_whiskerLeft,
    ReadWords.inlHom_rightUnitor_hom, ReadWords.inlHom_rightUnitor_inv, hD]
  rfl

variable {κ : PadCoordReading dg} {M₁ H₁ X₁ : C} {Pr : PaddingPresentations κ M₁ H₁ X₁} {φ : X₁ ⟶ X₁}
  {Φ Φ' : Pr.Xo ⟶ Pr.Xo}

/-- A left reading of `φ` as `Φ` is a left reading as any map equal to `Φ`. -/
theorem _root_.SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations.readsL_of_eq (h : Pr.ReadsL φ Φ)
    (e : Φ = Φ') : Pr.ReadsL φ Φ' :=
  e ▸ h

/-- A right reading of `φ` as `Φ` is a right reading as any map equal to `Φ`. -/
theorem _root_.SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations.readsR_of_eq (h : Pr.ReadsR φ Φ)
    (e : Φ = Φ') : Pr.ReadsR φ Φ' :=
  e ▸ h

end PairPowerInl

section CoordinatesMap

variable {Kr : Type} [Ring Kr] [Algebra ℂ Kr] [StarRing Kr] {Fr : RefFrobenius Kr}
  (F : ReadWords.SupportPairFamPre (BimCat.bimMonoidalDagger (F := Fr)) BimCat.allMaps)
  {L₀ : Type} {read₀ : L₀ → BimCat Fr}
  (act₀ : ActualClass (ReadWords.dagger read₀ (BimCat.bimMonoidalDagger (F := Fr))))
  (rl : ∀ a, ReadWords.RangeLetterData act₀ (F.toShores.read a))
  (cup_actual : F.toShores.liftWire.cup ∈ (F.toShores.rangeAct act₀ rl).actual)
  (cap_actual : F.toShores.liftWire.cap ∈ (F.toShores.rangeAct act₀ rl).actual)
  (seed_actual : F.toShores.liftWire.seed ∈ (F.toShores.rangeAct act₀ rl).actual)
  (zL_actual : ∀ i, F.toShores.hmU (F.zL i) ∈ (F.toShores.rangeAct act₀ rl).actual)
  (zR_actual : ∀ j, F.toShores.hmU (F.zR j) ∈ (F.toShores.rangeAct act₀ rl).actual)
  (ha : ∀ k, F.toShores.ShoreActual k (F.toShores.rangeAct act₀ rl)) (h₀ : ActualFiniteRays act₀)
  (c₀ : Fin F.hL × Fin F.hR) {Y : Fin F.hR ⊕ Fin F.hL → Type} [hY : ∀ k, Fintype (Y k)]
  [hY' : ∀ k, DecidableEq (Y k)] (K : ∀ k, PairCode (F.toShores.sh k).S.X BimCat.allMaps (Y k))

open Classical in
/-- **The coordinates of the square of the probe at a left shore of the family map a natural matrix to the descent
of its map of the two letters**, read through the right unitor of the second letter. -/
theorem _root_.SymPlGH.Evaluation.Odd.Detectors.famCoordinates_map_inl (j : Fin F.hR)
    {Q : Matrix (Y (.inl j) × Y (.inl j)) (Y (.inl j) × Y (.inl j)) ℂ} (h : (K (.inl j)).natural Q) :
    (famCoordinates F act₀ rl cup_actual cap_actual seed_actual zL_actual zR_actual ha h₀ c₀ K (.inl j)).map Q =
      (F.toShores.inlProbe (.inl j) (ReadWords.projRead (act₀ := act₀)) ◁
          (ρ_ (F.toShores.inlProbe (.inl j) (ReadWords.projRead (act₀ := act₀)))).hom) ≫
        (InducedCategory.homMk ((F.toShores.sh (.inl j)).S.X.descend₂
          ((F.toShores.sh (.inl j)).S.X.letters₂ ((K (.inl j)).map Q h))) :
          F.toShores.inlProbe (.inl j) (ReadWords.projRead (act₀ := act₀)) ⊗
              F.toShores.inlProbe (.inl j) (ReadWords.projRead (act₀ := act₀)) ⟶
            F.toShores.inlProbe (.inl j) (ReadWords.projRead (act₀ := act₀)) ⊗
              F.toShores.inlProbe (.inl j) (ReadWords.projRead (act₀ := act₀))) ≫
        (F.toShores.inlProbe (.inl j) (ReadWords.projRead (act₀ := act₀)) ◁
          (ρ_ (F.toShores.inlProbe (.inl j) (ReadWords.projRead (act₀ := act₀)))).inv) :=
  Eq.trans (dite_eq_left h) (F.toShores.inlHom_pairPower (.inl j) ((K (.inl j)).map Q h))

open Classical in
/-- **The coordinates of the square of the probe at a mirror shore of the family map a natural matrix to the descent
of its map of the two letters**, read through the right unitor of the second letter. -/
theorem _root_.SymPlGH.Evaluation.Odd.Detectors.famCoordinates_map_inr (l : Fin F.hL)
    {Q : Matrix (Y (.inr l) × Y (.inr l)) (Y (.inr l) × Y (.inr l)) ℂ} (h : (K (.inr l)).natural Q) :
    (famCoordinates F act₀ rl cup_actual cap_actual seed_actual zL_actual zR_actual ha h₀ c₀ K (.inr l)).map Q =
      (F.toShores.inlProbe (.inr l) (ReadWords.projRead (act₀ := act₀)) ◁
          (ρ_ (F.toShores.inlProbe (.inr l) (ReadWords.projRead (act₀ := act₀)))).hom) ≫
        (InducedCategory.homMk ((F.toShores.sh (.inr l)).S.X.descend₂
          ((F.toShores.sh (.inr l)).S.X.letters₂ ((K (.inr l)).map Q h))) :
          F.toShores.inlProbe (.inr l) (ReadWords.projRead (act₀ := act₀)) ⊗
              F.toShores.inlProbe (.inr l) (ReadWords.projRead (act₀ := act₀)) ⟶
            F.toShores.inlProbe (.inr l) (ReadWords.projRead (act₀ := act₀)) ⊗
              F.toShores.inlProbe (.inr l) (ReadWords.projRead (act₀ := act₀))) ≫
        (F.toShores.inlProbe (.inr l) (ReadWords.projRead (act₀ := act₀)) ◁
          (ρ_ (F.toShores.inlProbe (.inr l) (ReadWords.projRead (act₀ := act₀)))).inv) :=
  Eq.trans (dite_eq_left h) (F.toShores.inlHom_pairPower (.inr l) ((K (.inr l)).map Q h))

end CoordinatesMap

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr) (d : FineCodeData M.X S.charts.right S.charts.left)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

local notation "Cut" => famCut M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR

local notation "CutPass" => famCutPass M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR

local notation "Cutι" => famCutι M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR

/-- **The padded presentations of the probe letter of a shore** (Lemma 15.16), at the cut of the shore in its
opened fine carrier, in the words with the projection letters. -/
abbrev famPadding (k : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    PaddingPresentations (BimCat.wordCoordReading (ReadWords.extRead (Act) (Fm).toShores.read))
      (.letter (Sum.inl (.M k))) (.letter (Sum.inl (.Md k))) (.letter (Sum.inl (.P k))) :=
  (Fm).toShores.extPadding O.res hV hp (Act) ((Cut) k) ((CutPass) k) k ((Cutι) k)
    (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR k)
    (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR k)
    (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR k)
    (fam_snake_dual M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR k)

/-- **The total-zero pair of a shore as a coordinate projection of the padded coordinates of `P²`**: `P_DD` on the
two letters, through the right unitor of the second. -/
abbrev famPDDΦ (k : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    (⟨OddSupportPair.ShoreMatrices.famLetter pair k.isLeft⟩ : CoordF) ⊗
        ((⟨OddSupportPair.ShoreMatrices.famLetter pair k.isLeft⟩ : CoordF) ⊗ 𝟙_ CoordF) ⟶
      (⟨OddSupportPair.ShoreMatrices.famLetter pair k.isLeft⟩ : CoordF) ⊗
        ((⟨OddSupportPair.ShoreMatrices.famLetter pair k.isLeft⟩ : CoordF) ⊗ 𝟙_ CoordF) :=
  rightUnitorConj (Coord.ofMat (X := ⟨OddSupportPair.ShoreMatrices.famLetter pair k.isLeft⟩ ⊗
      ⟨OddSupportPair.ShoreMatrices.famLetter pair k.isLeft⟩)
    (Y := ⟨OddSupportPair.ShoreMatrices.famLetter pair k.isLeft⟩ ⊗
      ⟨OddSupportPair.ShoreMatrices.famLetter pair k.isLeft⟩) (M.famPDD d k.isLeft))

/-- The total-zero pair of a shore is a self-adjoint coordinate map. -/
theorem famPDDΦ_adjoint (k : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    Coord.dagger.adjoint (famPDDΦ M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR k) =
      famPDDΦ M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR k :=
  rightUnitorConj_adjoint (Coord.hom_ext (M.famPDD_conjTranspose d k.isLeft))

/-- The total-zero pair of a shore is an idempotent coordinate map. -/
theorem famPDDΦ_idem (k : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    famPDDΦ M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR k ≫ famPDDΦ M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR k =
      famPDDΦ M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR k :=
  rightUnitorConj_idem (Coord.hom_ext (M.famPDD_idem d k.isLeft))

/-- The padded projection of each family index is the range projection of some inclusion. -/
theorem famPDDΦ_range (k : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    ∃ (r : ℕ) (v : Matrix (OddSupportPair.ShoreMatrices.famLetter pair k.isLeft ×
      (OddSupportPair.ShoreMatrices.famLetter pair k.isLeft × PUnit)) (Fin r) ℂ),
      vᴴ * v = 1 ∧ v * vᴴ = Coord.mat (famPDDΦ M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR k) :=
  SymPlGH.Decision.Spaces.Pair.exists_isometry_of_projection _
    (congrArg Coord.mat (famPDDΦ_adjoint M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR k))
    (congrArg Coord.mat (famPDDΦ_idem M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR k))

/-- **The coordinate isometry onto the range of the total-zero pair** in the padded coordinates of `P²` (Lemma 15.16;
the adjoint coordinate inclusion of the lift). -/
def famU (k : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    (⟨Fin (famPDDΦ_range M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR k).choose⟩ : CoordF) ⟶
      (⟨OddSupportPair.ShoreMatrices.famLetter pair k.isLeft⟩ : CoordF) ⊗
        ((⟨OddSupportPair.ShoreMatrices.famLetter pair k.isLeft⟩ : CoordF) ⊗ 𝟙_ CoordF) :=
  Coord.ofMat (famPDDΦ_range M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR k).choose_spec.choose

/-- The family inclusion at each index is an isometry. -/
theorem famU_iso (k : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    famU M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR k ≫
      Coord.dagger.adjoint (famU M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR k) = 𝟙 _ :=
  Coord.hom_ext (famPDDΦ_range M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR k).choose_spec.choose_spec.1

/-- The family inclusion at each index has range projection the padded projection. -/
theorem famU_proj (k : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    Coord.dagger.adjoint (famU M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR k) ≫
      famU M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR k = famPDDΦ M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR k :=
  Coord.hom_ext (famPDDΦ_range M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR k).choose_spec.choose_spec.2

variable (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
  Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

open scoped Notation.Sides

local notation "Pad" => famPadding M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots

set_option hygiene false in
local notation "Lift" => M.famLift d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (Act)
  (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
  (famHb M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)

set_option hygiene false in
local notation "MapL" => famCoordinates_map_inl (Fm) (Act)
  (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
  (M.famPairCode d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv)

set_option hygiene false in
local notation "MapR" => famCoordinates_map_inr (Fm) (Act)
  (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
  (M.famPairCode d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv)

/-! ### The left shores -/

section Left

variable (j : Fin (M.outerFamily.slotCount O.sort true))

set_option maxHeartbeats 1600000 in
/-- **The left presentations of `P²` read the projection of the total-zero lift as the total-zero pair** at a left
shore (Lemma 15.16). -/
theorem famLift_readsL_inl :
    (PaddingPresentations.power ((Sides) (.inl j)) ((Pad) (.inl j)) 2).ReadsL ((Lift) (.inl j)).proj
      (famPDDΦ M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j)) := by
  have hproj : ((Lift) (.inl j)).proj = _ := ProbeCoordinates.lift_proj _ _ _ _ _ _
  rw [hproj, MapL j (M.famPDD_natural d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (.inl j))]
  exact PaddingPresentations.readsL_tensor_tensor_unit ((Pad) (.inl j)).left_cancel ((Pad) (.inl j)).right_cancel
    ((Fm).toShores.extPadding_tensor_readsL O.res hV hp (Act) ((Cut) (.inl j)) ((CutPass) (.inl j)) (.inl j)
      ((Cutι) (.inl j)) (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
      (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
      (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
      (fam_snake_dual M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
      (M.leftSide.hostComm₂_cutPair (M.leftPDD d) O hV hp _ pDL pAR pL1 pLv (M.outerFamily.sort_slotAt true j)
        (M.famPDD_natural d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (.inl j)))
      (pairCut_reads O.res hV hp M.DL pDL (passesCarrier_tensor O.res hV hp _ _ pDL pDL) _
        (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
        (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
        (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j)) _))

set_option maxHeartbeats 1600000 in
/-- **The right presentations of `P²` read the projection of the total-zero lift as the total-zero pair** at a left
shore. -/
theorem famLift_readsR_inl :
    (PaddingPresentations.power ((Sides) (.inl j)) ((Pad) (.inl j)) 2).ReadsR ((Lift) (.inl j)).proj
      (famPDDΦ M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j)) := by
  have hproj : ((Lift) (.inl j)).proj = _ := ProbeCoordinates.lift_proj _ _ _ _ _ _
  rw [hproj, MapL j (M.famPDD_natural d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (.inl j))]
  exact PaddingPresentations.readsR_tensor_tensor_unit ((Pad) (.inl j)).left_cancel ((Pad) (.inl j)).right_cancel
    ((Fm).toShores.extPadding_tensor_readsR O.res hV hp (Act) ((Cut) (.inl j)) ((CutPass) (.inl j)) (.inl j)
      ((Cutι) (.inl j)) (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
      (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
      (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
      (fam_snake_dual M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
      (M.leftSide.hostComm₂_cutPair (M.leftPDD d) O hV hp _ pDL pAR pL1 pLv (M.outerFamily.sort_slotAt true j)
        (M.famPDD_natural d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (.inl j)))
      (pairCut_readsR O.res hV hp M.DL pDL (passesCarrier_tensor O.res hV hp _ _ pDL pDL) _
        (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
        (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
        (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j)) _))

/-- **The left hypothesis of the padded presentations of the total-zero lift** at a left shore
(`PaddingPresentations.lift`): the left presentations of `P²` read its projection as the range projection of `famU`. -/
theorem famLift_hL_inl :
    (PaddingPresentations.power ((Sides) (.inl j)) ((Pad) (.inl j)) ((Lift) (.inl j)).n).ReadsL
      ((Lift) (.inl j)).proj (Coord.dagger.adjoint (famU M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j)) ≫
        famU M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j)) :=
  PaddingPresentations.readsL_of_eq
    (famLift_readsL_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ j)
    (famU_proj M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j)).symm

/-- **The right hypothesis of the padded presentations of the total-zero lift** at a left shore. -/
theorem famLift_hR_inl :
    (PaddingPresentations.power ((Sides) (.inl j)) ((Pad) (.inl j)) ((Lift) (.inl j)).n).ReadsR
      ((Lift) (.inl j)).proj (Coord.dagger.adjoint (famU M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j)) ≫
        famU M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j)) :=
  PaddingPresentations.readsR_of_eq
    (famLift_readsR_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ j)
    (famU_proj M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j)).symm

end Left

/-! ### The mirror shores -/

section Mirror

variable (l : Fin (M.outerFamily.slotCount O.sort false))

set_option maxHeartbeats 1600000 in
/-- **The left presentations of `P²` read the projection of the total-zero lift as the total-zero pair** at a mirror
shore. -/
theorem famLift_readsL_inr :
    (PaddingPresentations.power ((Sides) (.inr l)) ((Pad) (.inr l)) 2).ReadsL ((Lift) (.inr l)).proj
      (famPDDΦ M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l)) := by
  have hproj : ((Lift) (.inr l)).proj = _ := ProbeCoordinates.lift_proj _ _ _ _ _ _
  rw [hproj, MapR l (M.famPDD_natural d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (.inr l))]
  exact PaddingPresentations.readsL_tensor_tensor_unit ((Pad) (.inr l)).left_cancel ((Pad) (.inr l)).right_cancel
    ((Fm).toShores.extPadding_tensor_readsL O.res hV hp (Act) ((Cut) (.inr l)) ((CutPass) (.inr l)) (.inr l)
      ((Cutι) (.inr l)) (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
      (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
      (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
      (fam_snake_dual M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
      (M.rightSide.hostComm₂_cutPair (M.rightPDD d) O hV hp _ pDR pAL pR1 pRv (M.outerFamily.sort_slotAt false l)
        (M.famPDD_natural d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (.inr l)))
      (pairCut_reads O.res hV hp M.DR pDR (passesCarrier_tensor O.res hV hp _ _ pDR pDR) _
        (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
        (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
        (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l)) _))

set_option maxHeartbeats 1600000 in
/-- **The right presentations of `P²` read the projection of the total-zero lift as the total-zero pair** at a
mirror shore. -/
theorem famLift_readsR_inr :
    (PaddingPresentations.power ((Sides) (.inr l)) ((Pad) (.inr l)) 2).ReadsR ((Lift) (.inr l)).proj
      (famPDDΦ M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l)) := by
  have hproj : ((Lift) (.inr l)).proj = _ := ProbeCoordinates.lift_proj _ _ _ _ _ _
  rw [hproj, MapR l (M.famPDD_natural d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (.inr l))]
  exact PaddingPresentations.readsR_tensor_tensor_unit ((Pad) (.inr l)).left_cancel ((Pad) (.inr l)).right_cancel
    ((Fm).toShores.extPadding_tensor_readsR O.res hV hp (Act) ((Cut) (.inr l)) ((CutPass) (.inr l)) (.inr l)
      ((Cutι) (.inr l)) (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
      (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
      (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
      (fam_snake_dual M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
      (M.rightSide.hostComm₂_cutPair (M.rightPDD d) O hV hp _ pDR pAL pR1 pRv (M.outerFamily.sort_slotAt false l)
        (M.famPDD_natural d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (.inr l)))
      (pairCut_readsR O.res hV hp M.DR pDR (passesCarrier_tensor O.res hV hp _ _ pDR pDR) _
        (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
        (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
        (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l)) _))

/-- **The left hypothesis of the padded presentations of the total-zero lift** at a mirror shore. -/
theorem famLift_hL_inr :
    (PaddingPresentations.power ((Sides) (.inr l)) ((Pad) (.inr l)) ((Lift) (.inr l)).n).ReadsL
      ((Lift) (.inr l)).proj (Coord.dagger.adjoint (famU M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l)) ≫
        famU M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l)) :=
  PaddingPresentations.readsL_of_eq
    (famLift_readsL_inr M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ l)
    (famU_proj M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l)).symm

/-- **The right hypothesis of the padded presentations of the total-zero lift** at a mirror shore. -/
theorem famLift_hR_inr :
    (PaddingPresentations.power ((Sides) (.inr l)) ((Pad) (.inr l)) ((Lift) (.inr l)).n).ReadsR
      ((Lift) (.inr l)).proj (Coord.dagger.adjoint (famU M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l)) ≫
        famU M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l)) :=
  PaddingPresentations.readsR_of_eq
    (famLift_readsR_inr M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ l)
    (famU_proj M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l)).symm

end Mirror

end SymPlGH.Evaluation.Odd.Record
