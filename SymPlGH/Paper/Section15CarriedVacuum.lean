module

public import SymPlGH.Paper.Section15BridgeVacuum
public import SymPlGH.Evaluation.Odd.Fine.CarriedCutCrossings
public import SymPlGH.Evaluation.Odd.Fine.CutBlockLoops

/-!
# The vacuum of a cut carried along a realization of words

Let `B` be a realization of words between two balanced word categories, and carry a cut `K` with its
crossings `Cr` along it (`WordBridge.cutStrands`, `WordBridge.carriedCrossings`). Then:

* `carried_pass`: the passages of the carried strands through a word are the realizations of the old
  passages;
* `carried_hostMul`, `carried_hostCable`: the product of the carried host and its cable are the realizations
  of the old ones;
* `carriedVacuum`: **a vacuum of the cut on the range of its vacuum projection is carried to a vacuum of the
  carried cut**, with the realized projection, product, unit and self-passage and the same scales.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces

attribute [local instance] StrandComponent.positionGroup

variable {𝕂 𝕂' : Type} [Ring 𝕂] [Algebra ℂ 𝕂] [StarRing 𝕂] [Ring 𝕂'] [Algebra ℂ 𝕂'] [StarRing 𝕂']
  {F : RefFrobenius 𝕂} {F' : RefFrobenius 𝕂'} {L : Type} {A : L → BimCat F} {A' : L → BimCat F'}
  {R : PositiveRead (BalObj.monoidalDagger A)} {R' : PositiveRead (BalObj.monoidalDagger A')}
  (B : WordBridge A A' R R') {K : CutStrands R} (Cr : CutCrossings K)
  (hmR : B.Nat K.KR.A.mul) (huR : B.Nat K.KR.A.unit) (hpR : ∀ a, B.Nat (K.KR.proj a))
  (hmL : B.Nat K.KL.A.mul) (huL : B.Nat K.KL.A.unit) (hpL : ∀ a, B.Nat (K.KL.proj a)) (hτ : B.Nat K.τ)
  (hlp : ∀ p l, B.Nat (Cr.toCutCrossingsCore.toCutDetectors.pass p (letterObj A l)))
  (hscalar : ∀ z : 𝟙_ (BalObj A') ⟶ 𝟙_ (BalObj A'),
      (∀ p, ((B.letterPassages K hmR huR hpR hmL huL hpL hτ (SymPlGH.Evaluation.Odd.Fine.CutCrossings.letterPassages Cr) hlp).detector p).Natural z) →
        ∃ a : ℂ, z = a • 𝟙 _)

/-- The middle exchange of realizable maps is realizable. -/
theorem nat_twist {X Y X' Y' : BalObj A} (P Q : BalObj A) {φ : X ⊗ Y ⟶ Y' ⊗ X'} (hφ : B.Nat φ) :
    B.Nat (twist P Q φ) := by
  unfold twist
  exact B.nat_comp (B.nat_assoc _ _ _) (B.nat_comp (B.nat_tensorHom (B.nat_id _)
    (B.nat_comp (B.nat_assoc_inv _ _ _) (B.nat_comp (B.nat_tensorHom hφ (B.nat_id _)) (B.nat_assoc _ _ _))))
    (B.nat_assoc_inv _ _ _))

/-- **The middle exchange is carried to the middle exchange.** -/
theorem fold_twist {X Y X' Y' : BalObj A} (P Q : BalObj A) {φ : X ⊗ Y ⟶ Y' ⊗ X'} (hφ : B.Nat φ) :
    twist (X := wcast A' X) (Y := wcast A' Y) (X' := wcast A' X') (Y' := wcast A' Y') (wcast A' P) (wcast A' Q)
      (B.map φ hφ) = B.map (twist P Q φ) (nat_twist B P Q hφ) := by
  change (α_ (wcast A' P) (wcast A' X) (wcast A' (Y ⊗ Q))).hom ≫
      (𝟙 (wcast A' P) ⊗ₘ ((α_ (wcast A' X) (wcast A' Y) (wcast A' Q)).inv ≫ (B.map φ hφ ⊗ₘ 𝟙 (wcast A' Q)) ≫
        (α_ (wcast A' Y') (wcast A' X') (wcast A' Q)).hom)) ≫
      (α_ (wcast A' P) (wcast A' Y') (wcast A' (X' ⊗ Q))).inv = _
  simp only [B.fold_id, B.fold_tensorHom, B.fold_assoc, B.fold_assoc_inv, B.fold_comp]
  exact B.map_eq _ _ rfl

include hlp in
/-- The passage of a strand through a word is realizable. -/
theorem nat_pass (p : Bool) (T : BalObj A) : B.Nat (Cr.toCutCrossingsCore.toCutDetectors.pass p T) := by
  have h : B.Nat (((SymPlGH.Evaluation.Odd.Fine.CutCrossings.letterPassages Cr).detector p).pass T) :=
    B.nat_detPass (K.strand p).A.obj ((SymPlGH.Evaluation.Odd.Fine.CutCrossings.letterPassages Cr).lp p) (hlp p) ((SymPlGH.Evaluation.Odd.Fine.CutCrossings.letterPassages Cr).unitary p) ((SymPlGH.Evaluation.Odd.Fine.CutCrossings.letterPassages Cr).unitary' p) T
  rwa [SymPlGH.Evaluation.Odd.Fine.CutCrossings.letterPassages_pass Cr p T] at h

/-- **The passages of the carried first strand are the realizations of the old passages.** -/
theorem carried_pass_true (T : BalObj A) :
    (B.carriedCrossings Cr hmR huR hpR hmL huL hpL hτ hlp hscalar).toCutCrossingsCore.toCutDetectors.pass true
        (wcast A' T) = B.map (Cr.toCutCrossingsCore.toCutDetectors.pass true T) (nat_pass B Cr hlp true T) := by
  exact (B.mapDetector_pass K.KR.A.obj ((SymPlGH.Evaluation.Odd.Fine.CutCrossings.letterPassages Cr).lp true) (hlp true) ((SymPlGH.Evaluation.Odd.Fine.CutCrossings.letterPassages Cr).unitary true) ((SymPlGH.Evaluation.Odd.Fine.CutCrossings.letterPassages Cr).unitary' true) T).trans
    (B.map_eq _ _ (SymPlGH.Evaluation.Odd.Fine.CutCrossings.letterPassages_pass Cr true T))

/-- **The passages of the carried second strand are the realizations of the old passages.** -/
theorem carried_pass_false (T : BalObj A) :
    (B.carriedCrossings Cr hmR huR hpR hmL huL hpL hτ hlp hscalar).toCutCrossingsCore.toCutDetectors.pass false
        (wcast A' T) = B.map (Cr.toCutCrossingsCore.toCutDetectors.pass false T) (nat_pass B Cr hlp false T) := by
  exact (B.mapDetector_pass K.KL.A.obj ((SymPlGH.Evaluation.Odd.Fine.CutCrossings.letterPassages Cr).lp false) (hlp false) ((SymPlGH.Evaluation.Odd.Fine.CutCrossings.letterPassages Cr).unitary false) ((SymPlGH.Evaluation.Odd.Fine.CutCrossings.letterPassages Cr).unitary' false) T).trans
    (B.map_eq _ _ (SymPlGH.Evaluation.Odd.Fine.CutCrossings.letterPassages_pass Cr false T))

include hmR hmL hτ in
/-- The product of the host is realizable. -/
theorem nat_hostMul : B.Nat K.hostMul :=
  B.nat_comp (nat_twist B _ _ hτ) (B.nat_tensorHom hmR hmL)

/-- **The product of the carried host is the realization of the product of the host.** -/
theorem carried_hostMul :
    (B.cutStrands K hmR huR hpR hmL huL hpL hτ).hostMul = B.map K.hostMul (nat_hostMul B hmR hmL hτ) := by
  change twist (X := wcast A' K.KL.A.obj) (Y := wcast A' K.KR.A.obj) (X' := wcast A' K.KL.A.obj)
      (Y' := wcast A' K.KR.A.obj) (wcast A' K.KR.A.obj) (wcast A' K.KL.A.obj) (B.map K.τ hτ) ≫
    (B.map K.KR.A.mul hmR ⊗ₘ B.map K.KL.A.mul hmL) = _
  rw [fold_twist B _ _ hτ, B.fold_tensorHom, B.fold_comp]
  exact B.map_eq _ _ rfl

include hlp in
/-- The cable of the host is realizable. -/
theorem nat_hostCable : B.Nat Cr.toCutCrossingsCore.hostCable :=
  B.nat_comp (B.nat_assoc _ _ _) (B.nat_comp (B.nat_whiskerLeft _ (nat_pass B Cr hlp false _))
    (B.nat_comp (B.nat_assoc_inv _ _ _) (B.nat_comp (B.nat_whiskerRight _ (nat_pass B Cr hlp true _))
      (B.nat_assoc _ _ _))))

/-- **The cable of the carried host is the realization of the cable of the host.** -/
theorem carried_hostCable :
    (B.carriedCrossings Cr hmR huR hpR hmL huL hpL hτ hlp hscalar).toCutCrossingsCore.hostCable =
      B.map Cr.toCutCrossingsCore.hostCable (nat_hostCable B Cr hlp) := by
  change (α_ (wcast A' K.KR.A.obj) (wcast A' K.KL.A.obj) (wcast A' K.hostObj)).hom ≫
      wcast A' K.KR.A.obj ◁ (B.carriedCrossings Cr hmR huR hpR hmL huL hpL hτ hlp hscalar).toCutCrossingsCore.toCutDetectors.pass
        false (wcast A' K.hostObj) ≫ (α_ (wcast A' K.KR.A.obj) (wcast A' K.hostObj) (wcast A' K.KL.A.obj)).inv ≫
      (B.carriedCrossings Cr hmR huR hpR hmL huL hpL hτ hlp hscalar).toCutCrossingsCore.toCutDetectors.pass true
        (wcast A' K.hostObj) ▷ wcast A' K.KL.A.obj ≫
      (α_ (wcast A' K.hostObj) (wcast A' K.KR.A.obj) (wcast A' K.KL.A.obj)).hom = _
  rw [carried_pass_true, carried_pass_false]
  have na := B.nat_assoc K.KR.A.obj K.KL.A.obj K.hostObj
  have nl := B.nat_whiskerLeft K.KR.A.obj (nat_pass B Cr hlp false K.hostObj)
  have ni := B.nat_assoc_inv K.KR.A.obj K.hostObj K.KL.A.obj
  have nr := B.nat_whiskerRight K.KL.A.obj (nat_pass B Cr hlp true K.hostObj)
  have nb := B.nat_assoc K.hostObj K.KR.A.obj K.KL.A.obj
  have hpf := nat_pass B Cr hlp false K.hostObj
  have hpt := nat_pass B Cr hlp true K.hostObj
  exact ((B.map_eq (nat_hostCable B Cr hlp) (B.nat_comp na (B.nat_comp nl (B.nat_comp ni (B.nat_comp nr nb)))) rfl).trans
    ((B.map_comp na (B.nat_comp nl (B.nat_comp ni (B.nat_comp nr nb))) _).trans (congrArg₂ (· ≫ ·) (B.map_assoc _ _ _ na) ((B.map_comp nl (B.nat_comp ni (B.nat_comp nr nb)) _).trans
      (congrArg₂ (· ≫ ·) (B.map_whiskerLeft _ hpf nl) ((B.map_comp ni (B.nat_comp nr nb) _).trans
        (congrArg₂ (· ≫ ·) (B.map_assoc_inv _ _ _ ni) ((B.map_comp nr nb _).trans
          (congrArg₂ (· ≫ ·) (B.map_whiskerRight _ hpt nr) (B.map_assoc _ _ _ nb)))))))))).symm

variable {Cr} (W : CutVacuumCentre Cr.toCutCrossingsCore)

include hmR huR hpR hmL huL hpL hτ hlp in
/-- The structure maps of the vacuum of the cut are realizable. -/
theorem vacuum_bridgeNat : RangeCentre.BridgeNat B W.V where
  e := by rw [W.e_eq]; exact B.nat_tensorHom (hpR _) (hpL _)
  mul := by
    rw [W.mul_eq, W.e_eq]
    exact B.nat_smul _ (B.nat_comp (B.nat_tensorHom (B.nat_tensorHom (hpR _) (hpL _))
      (B.nat_tensorHom (hpR _) (hpL _))) (B.nat_comp (nat_hostMul B hmR hmL hτ) (B.nat_tensorHom (hpR _) (hpL _))))
  unit := by
    rw [W.unit_eq]
    exact B.nat_smul _ (B.nat_comp (B.nat_leftUnitor_inv _) (B.nat_tensorHom huR huL))
  self := by
    rw [W.self_eq, W.e_eq]
    exact B.nat_comp (B.nat_tensorHom (B.nat_tensorHom (hpR _) (hpL _)) (B.nat_tensorHom (hpR _) (hpL _)))
      (B.nat_comp (nat_hostCable B Cr hlp) (B.nat_tensorHom (B.nat_tensorHom (hpR _) (hpL _))
        (B.nat_tensorHom (hpR _) (hpL _))))

/-- **The vacuum of a cut carried along a realization of words**: the realized vacuum, with the same scales. -/
def carriedVacuum :
    CutVacuumCentre (B.carriedCrossings Cr hmR huR hpR hmL huL hpL hτ hlp hscalar).toCutCrossingsCore where
  V := RangeCentre.carried (vacuum_bridgeNat B hmR huR hpR hmL huL hpL hτ hlp W)
  k := W.k
  k' := W.k'
  k_mul := W.k_mul
  e_eq := by
    change B.map W.V.e _ = B.map (K.KR.proj K.KR.vac) (hpR _) ⊗ₘ B.map (K.KL.proj K.KL.vac) (hpL _)
    erw [B.fold_tensorHom]
    exact B.map_eq _ _ W.e_eq
  mul_eq := by
    change B.map W.V.mul _ = (W.k : ℂ) • ((B.map W.V.e _ ⊗ₘ B.map W.V.e _) ≫
      (B.cutStrands K hmR huR hpR hmL huL hpL hτ).hostMul ≫ B.map W.V.e _)
    rw [carried_hostMul]
    erw [B.fold_tensorHom, B.fold_comp, B.fold_comp, B.fold_smul]
    exact B.map_eq _ _ W.mul_eq
  unit_eq := by
    change B.map W.V.unit _ = W.k' • ((λ_ (wcast A' (𝟙_ (BalObj A)))).inv ≫
      (B.map K.KR.A.unit huR ⊗ₘ B.map K.KL.A.unit huL))
    erw [B.fold_tensorHom, B.fold_leftUnitor_inv, B.fold_comp, B.fold_smul]
    exact B.map_eq _ _ W.unit_eq
  self_eq := by
    change B.map W.V.self _ = (B.map W.V.e _ ⊗ₘ B.map W.V.e _) ≫
      (B.carriedCrossings Cr hmR huR hpR hmL huL hpL hτ hlp hscalar).toCutCrossingsCore.hostCable ≫
        (B.map W.V.e _ ⊗ₘ B.map W.V.e _)
    rw [carried_hostCable]
    erw [B.fold_tensorHom, B.fold_comp, B.fold_comp]
    exact B.map_eq _ _ W.self_eq

theorem carriedVacuum_V : (carriedVacuum B hmR huR hpR hmL huL hpL hτ hlp hscalar W).V =
    RangeCentre.carried (vacuum_bridgeNat B hmR huR hpR hmL huL hpL hτ hlp W) := rfl

end SymPlGH.Paper.Section15
