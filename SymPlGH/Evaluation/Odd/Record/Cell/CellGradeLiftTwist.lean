module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeLiftCommute
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeLiftCross
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The carried product of the grade code is the twisted product of the carried probe codes (Section 15)

Lemma 15.17 (the grade code is the twisted product of the codes of the two probes by the joint
crossing), Lemma 15.16 (the passage of a word of the grade code through the code is the cable of the fine passages).

* `twistMul_of_cut`: on the range, the compression by isometries `u` of the cut twisted product of the underlying
  algebras is the twisted product of the compressed products by the compressed twist;
* `jointPow_eq`, `cross_of_parts`: the passage of the square of a probe through the square of the other by a twist,
  factor after factor, is the cabled twist up to the unitors;
* `RNatCell.jointCross_eq`: **the joint crossing cabled over the squares of the two probes, compressed to the two
  total-zero lifts, is the crossing of the left lift through the mirror lift** (`codeCross_falseTrue`);
* `RNatCell.gradeLiftMul_twist`: **on the range, the carried product of the grade code is the twisted product of the
  carried codes of the two probes by the crossing of the two lifts** (`Fine.twistedMul_underlying`; the scale of the
  product of the grade code cancels the scales of the two probe codes).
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

section TwistCut

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞]

/-- A rearrangement of the left tail of the twisted cut. -/
theorem twistCut_tailL {A A' P P1 P2 X Y X' Y' G1 G2 : 𝒞} (a : A ⟶ A') (p1 : P ⟶ P1) (p2 : P1 ⟶ P2) (p3 : P2 ⟶ X ⊗ Y)
    (b1 : X ⟶ X') (b2 : Y ⟶ Y') (g1 : A' ⊗ X' ⟶ G1) (g2 : Y' ⟶ G2) :
    (a ⊗ₘ (p1 ≫ p2 ≫ p3 ≫ (b1 ⊗ₘ b2))) ≫ (α_ A' X' Y').inv ≫ (g1 ⊗ₘ g2) =
      (a ⊗ₘ (p1 ≫ p2 ≫ p3)) ≫ (α_ A' X Y).inv ≫ (((A' ◁ b1) ≫ g1) ⊗ₘ (b2 ≫ g2)) := by
  have e : a ⊗ₘ (p1 ≫ p2 ≫ p3 ≫ (b1 ⊗ₘ b2)) = (a ⊗ₘ (p1 ≫ p2 ≫ p3)) ≫ (𝟙 A' ⊗ₘ (b1 ⊗ₘ b2)) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id]; simp only [Category.assoc]
  rw [e, Category.assoc, associator_inv_naturality_assoc, tensorHom_comp_tensorHom, id_tensorHom]

/-- A rearrangement of the first right tail of the twisted cut. -/
theorem twistCut_tailR1 {P P1 Q Q1 X1 X2 X3 Y1 Y2 Y3 : 𝒞} (c1 : P ⟶ P1) (c2 : P1 ⟶ X1 ⊗ X2) (d1 : Q ⟶ Q1) (d2 : Q1 ⟶ X3)
    (v1 : X1 ⟶ Y1) (v2 : X2 ⟶ Y2) (v3 : X3 ⟶ Y3) :
    ((c1 ≫ c2 ≫ (v1 ⊗ₘ v2)) ⊗ₘ (d1 ≫ d2 ≫ v3)) ≫ (α_ Y1 Y2 Y3).hom =
      ((c1 ≫ c2) ⊗ₘ (d1 ≫ d2)) ≫ (α_ X1 X2 X3).hom ≫ (v1 ⊗ₘ (v2 ⊗ₘ v3)) := by
  have e : (c1 ≫ c2 ≫ (v1 ⊗ₘ v2)) ⊗ₘ (d1 ≫ d2 ≫ v3) = ((c1 ≫ c2) ⊗ₘ (d1 ≫ d2)) ≫ ((v1 ⊗ₘ v2) ⊗ₘ v3) := by
    rw [tensorHom_comp_tensorHom]; simp only [Category.assoc]
  rw [e, Category.assoc, associator_naturality]

/-- A rearrangement of the second right tail of the twisted cut. -/
theorem twistCut_tailR2 {A A1 A2 A3 P P1 P2 X1 Y1 Z Z' M1 M2 : 𝒞} (a1 : A ⟶ A1) (a2 : A1 ⟶ A2) (w : A2 ⟶ A3)
    (q1 : P ⟶ P1) (q2 : P1 ⟶ P2) (q3 : P2 ⟶ X1 ⊗ Z) (w1 : X1 ⟶ Y1)
    (wz : Z ⟶ Z') (m1 : A3 ⊗ Y1 ⟶ M1) (m2 : Z' ⟶ M2) :
    ((a1 ≫ a2 ≫ w) ⊗ₘ (q1 ≫ q2 ≫ q3 ≫ (w1 ⊗ₘ wz))) ≫ (α_ A3 Y1 Z').inv ≫ (m1 ⊗ₘ m2) =
      ((a1 ≫ a2) ⊗ₘ (q1 ≫ q2 ≫ q3)) ≫ (α_ A2 X1 Z).inv ≫ (((w ⊗ₘ w1) ≫ m1) ⊗ₘ (wz ≫ m2)) := by
  have e : (a1 ≫ a2 ≫ w) ⊗ₘ (q1 ≫ q2 ≫ q3 ≫ (w1 ⊗ₘ wz)) =
      ((a1 ≫ a2) ⊗ₘ (q1 ≫ q2 ≫ q3)) ≫ (w ⊗ₘ (w1 ⊗ₘ wz)) := by
    rw [tensorHom_comp_tensorHom]; simp only [Category.assoc]
  rw [e, Category.assoc, associator_inv_naturality_assoc, tensorHom_comp_tensorHom]

/-- **The product twisted by the compressed crossing agrees on the range with the compression of the twisted cut
product** (`Fine.twistedMul_underlying` shape): the projections lie under the isometries `u` and the products are cut.
-/
theorem twistMul_of_cut {R L HR HL : 𝒞} (uR : R ⟶ HR) (vR : HR ⟶ R) (uL : L ⟶ HL) (vL : HL ⟶ L)
    (ER : HR ⟶ HR) (EL : HL ⟶ HL) (x : HL ⊗ HR ⟶ HR ⊗ HL) (GmR : HR ⊗ HR ⟶ HR) (GmL : HL ⊗ HL ⟶ HL)
    (pR1 : ER ≫ vR ≫ uR = ER) (pR2 : vR ≫ uR ≫ ER = ER) (pL1 : EL ≫ vL ≫ uL = EL) (pL2 : vL ≫ uL ≫ EL = EL)
    (eRi : ER ≫ ER = ER) (eLi : EL ≫ EL = EL)
    (gR1 : (ER ⊗ₘ ER) ≫ GmR = GmR) (gmL1 : (EL ⊗ₘ EL) ≫ GmL = GmL) :
    (((uR ≫ ER ≫ vR) ⊗ₘ (uL ≫ EL ≫ vL)) ⊗ₘ ((uR ≫ ER ≫ vR) ⊗ₘ (uL ≫ EL ≫ vL))) ≫
      (((uR ⊗ₘ uL) ⊗ₘ (uR ⊗ₘ uL)) ≫
        ((((ER ⊗ₘ EL) ⊗ₘ (ER ⊗ₘ EL)) ≫ (α_ HR HL (HR ⊗ HL)).hom) ≫
          (ER ⊗ₘ (((EL ⊗ₘ (ER ⊗ₘ EL)) ≫ (α_ HL HR HL).inv) ≫ (((EL ⊗ₘ ER) ≫ x) ⊗ₘ EL) ≫
            (((ER ⊗ₘ EL) ⊗ₘ EL) ≫ (α_ HR HL HL).hom))) ≫
          ((ER ⊗ₘ (ER ⊗ₘ (EL ⊗ₘ EL))) ≫ (α_ HR HR (HL ⊗ HL)).inv) ≫ (GmR ⊗ₘ GmL)) ≫ (vR ⊗ₘ vL)) =
    (((uR ≫ ER ≫ vR) ⊗ₘ (uL ≫ EL ≫ vL)) ⊗ₘ ((uR ≫ ER ≫ vR) ⊗ₘ (uL ≫ EL ≫ vL))) ≫
      Codes.twistMul ((uL ⊗ₘ uR) ≫ x ≫ (vR ⊗ₘ vL)) ((uR ⊗ₘ uR) ≫ GmR ≫ vR) ((uL ⊗ₘ uL) ≫ GmL ≫ vL) := by
  have gR2 : ∀ {Z : 𝒞} (h : HR ⟶ Z), (ER ⊗ₘ ER) ≫ GmR ≫ h = GmR ≫ h := fun h => by rw [reassoc_of% gR1]
  have gmL2 : ∀ {Z : 𝒞} (h : HL ⟶ Z), (EL ⊗ₘ EL) ≫ GmL ≫ h = GmL ≫ h := fun h => by rw [reassoc_of% gmL1]
  have gR3 : (HR ◁ ER) ≫ GmR ≫ vR = GmR ≫ vR := by
    rw [← gR2 vR, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, eRi]
  have gRv : (vR ⊗ₘ vR) ≫ (uR ⊗ₘ uR) ≫ GmR ≫ vR = GmR ≫ vR := by
    rw [← gR2 vR, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
    simp only [Category.assoc, pR2]
  have gmLv : (vL ⊗ₘ vL) ≫ (uL ⊗ₘ uL) ≫ GmL ≫ vL = GmL ≫ vL := by
    rw [← gmL2 vL, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
    simp only [Category.assoc, pL2]
  unfold Codes.twistMul
  simp only [Category.assoc, ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom, associator_naturality_assoc, associator_naturality, associator_inv_naturality_assoc,
    associator_inv_naturality, Category.comp_id,
    eRi, eLi, pR1, pL1, pR2, pL2, gR1, gmL1]
  rw [twistCut_tailL, gR3, gmL2, twistCut_tailR1, twistCut_tailR2, gRv, gmLv]

/-- **The passage of the square of a probe through the square of another by a twist, factor after factor, is the
cabled twist up to the unitors.** -/
theorem jointPow_eq {P Q : 𝒞} (t : P ⊗ Q ⟶ Q ⊗ P) :
    ((P ◁ (ρ_ P).hom) ⊗ₘ (Q ◁ (ρ_ Q).hom)) ≫
        ((α_ P P (Q ⊗ Q)).hom ≫ (P ◁ ((α_ P Q Q).inv ≫ (t ▷ Q) ≫ (α_ Q P Q).hom ≫ (Q ◁ t) ≫ (α_ Q Q P).inv)) ≫
          (α_ P (Q ⊗ Q) P).inv ≫
          (((α_ P Q Q).inv ≫ (t ▷ Q) ≫ (α_ Q P Q).hom ≫ (Q ◁ t) ≫ (α_ Q Q P).inv) ▷ P) ≫ (α_ (Q ⊗ Q) P P).hom) ≫
        ((Q ◁ (ρ_ Q).inv) ⊗ₘ (P ◁ (ρ_ P).inv)) =
      (α_ P (P ⊗ 𝟙_ 𝒞) (Q ⊗ (Q ⊗ 𝟙_ 𝒞))).hom ≫
        (P ◁ ((α_ P (𝟙_ 𝒞) (Q ⊗ (Q ⊗ 𝟙_ 𝒞))).hom ≫ (P ◁ ((λ_ _).hom ≫ (ρ_ _).inv)) ≫
          (α_ P (Q ⊗ (Q ⊗ 𝟙_ 𝒞)) (𝟙_ 𝒞)).inv ≫
          (((α_ P Q (Q ⊗ 𝟙_ 𝒞)).inv ≫ (t ▷ (Q ⊗ 𝟙_ 𝒞)) ≫ (α_ Q P (Q ⊗ 𝟙_ 𝒞)).hom ≫
            (Q ◁ ((α_ P Q (𝟙_ 𝒞)).inv ≫ (t ▷ 𝟙_ 𝒞) ≫ (α_ Q P (𝟙_ 𝒞)).hom ≫ (Q ◁ ((ρ_ P).hom ≫ (λ_ P).inv)) ≫
              (α_ Q (𝟙_ 𝒞) P).inv)) ≫ (α_ Q (Q ⊗ 𝟙_ 𝒞) P).inv) ▷ 𝟙_ 𝒞) ≫
          (α_ (Q ⊗ (Q ⊗ 𝟙_ 𝒞)) P (𝟙_ 𝒞)).hom)) ≫
        (α_ P (Q ⊗ (Q ⊗ 𝟙_ 𝒞)) (P ⊗ 𝟙_ 𝒞)).inv ≫
        (((α_ P Q (Q ⊗ 𝟙_ 𝒞)).inv ≫ (t ▷ (Q ⊗ 𝟙_ 𝒞)) ≫ (α_ Q P (Q ⊗ 𝟙_ 𝒞)).hom ≫
          (Q ◁ ((α_ P Q (𝟙_ 𝒞)).inv ≫ (t ▷ 𝟙_ 𝒞) ≫ (α_ Q P (𝟙_ 𝒞)).hom ≫ (Q ◁ ((ρ_ P).hom ≫ (λ_ P).inv)) ≫
            (α_ Q (𝟙_ 𝒞) P).inv)) ≫ (α_ Q (Q ⊗ 𝟙_ 𝒞) P).inv) ▷ (P ⊗ 𝟙_ 𝒞)) ≫
        (α_ (Q ⊗ (Q ⊗ 𝟙_ 𝒞)) P (P ⊗ 𝟙_ 𝒞)).hom := by
  monoidal

/-- A crossing compressed by isometries factored through unitors, from its passage factor after factor. -/
theorem cross_of_parts {L R Pw Qw P2 Q2 : 𝒞} {a : L ⟶ Pw} {b : R ⟶ Qw} {aa : Pw ⟶ L} {bb : Qw ⟶ R}
    {A : Pw ⟶ P2} {B : Qw ⟶ Q2} {A' : Q2 ⟶ Qw} {B' : P2 ⟶ Pw} {X : P2 ⊗ Q2 ⟶ Q2 ⊗ P2} {M : Pw ⊗ Qw ⟶ Qw ⊗ Pw}
    {u1 : L ⟶ P2} {u2 : R ⟶ Q2} {v2 : Q2 ⟶ R} {v1 : P2 ⟶ L} {Cr : L ⊗ R ⟶ R ⊗ L}
    (hu1 : u1 = a ≫ A) (hu2 : u2 = b ≫ B) (hv2 : v2 = A' ≫ bb) (hv1 : v1 = B' ≫ aa)
    (hM : (A ⊗ₘ B) ≫ X ≫ (A' ⊗ₘ B') = M) (hC : Cr = (a ▷ R) ≫ ((Pw ◁ b) ≫ M ≫ (bb ▷ Pw)) ≫ (R ◁ aa)) :
    (u1 ⊗ₘ u2) ≫ X ≫ (v2 ⊗ₘ v1) = Cr := by
  subst hu1 hu2 hv2 hv1 hC hM
  rw [← tensorHom_comp_tensorHom a b A B, ← tensorHom_comp_tensorHom A' B' bb aa,
    MonoidalCategory.tensorHom_def a b, MonoidalCategory.tensorHom_def bb aa]
  monoidal

end TwistCut

section DaggerTwist

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalPreadditive 𝒞]
  [MonoidalLinear ℂ 𝒞] {dg : MonoidalDagger 𝒞}


/-- The adjoint of an inclusion into `P ⊗ (P ⊗ 𝟙)` followed by the unitor. -/
theorem adjoint_incl_rho {L P : 𝒞} (i : L ⟶ P ⊗ (P ⊗ 𝟙_ 𝒞)) :
    dg.adjoint (i ≫ (P ◁ (ρ_ P).hom)) = (P ◁ (ρ_ P).inv) ≫ dg.adjoint i := by
  simp

/-- A product rescaled back is the unscaled product. -/
theorem descale {X Y Z W : 𝒞} {M' : X ⟶ W} {J : X ⟶ Y} {G T : Y ⟶ Z} {aJ : Z ⟶ W} {s : ℂ} (hs : s ≠ 0)
    (hmul : M' = J ≫ (s⁻¹ • G) ≫ aJ) (hG : G = s • T) : M' = J ≫ T ≫ aJ := by
  rw [hmul, hG, inv_smul_smul₀ hs]

/-- A product cut by idempotents on both inputs absorbs the cut. -/
theorem cut_left {X Y : 𝒞} {E : X ⟶ X} (hE : E ≫ E = E) (μ : X ⊗ X ⟶ Y) :
    (E ⊗ₘ E) ≫ (E ⊗ₘ E) ≫ μ = (E ⊗ₘ E) ≫ μ := by
  rw [← Category.assoc, tensorHom_comp_tensorHom, hE]

/-- Scalars on the two products pass the cut twisted product. -/
theorem twistU_smul {HR HL Z1 Z2 : 𝒞} (ER : HR ⟶ HR) (EL : HL ⟶ HL) (x : HL ⊗ HR ⟶ HR ⊗ HL)
    (G1 : HR ⊗ HR ⟶ Z1) (G2 : HL ⊗ HL ⟶ Z2) (a b : ℂ) :
    (((ER ⊗ₘ EL) ⊗ₘ (ER ⊗ₘ EL)) ≫ (α_ HR HL (HR ⊗ HL)).hom) ≫
        (ER ⊗ₘ (((EL ⊗ₘ (ER ⊗ₘ EL)) ≫ (α_ HL HR HL).inv) ≫ (((EL ⊗ₘ ER) ≫ x) ⊗ₘ EL) ≫
          (((ER ⊗ₘ EL) ⊗ₘ EL) ≫ (α_ HR HL HL).hom))) ≫
        ((ER ⊗ₘ (ER ⊗ₘ (EL ⊗ₘ EL))) ≫ (α_ HR HR (HL ⊗ HL)).inv) ≫ ((a • G1) ⊗ₘ (b • G2)) =
      (a * b) • ((((ER ⊗ₘ EL) ⊗ₘ (ER ⊗ₘ EL)) ≫ (α_ HR HL (HR ⊗ HL)).hom) ≫
        (ER ⊗ₘ (((EL ⊗ₘ (ER ⊗ₘ EL)) ≫ (α_ HL HR HL).inv) ≫ (((EL ⊗ₘ ER) ≫ x) ⊗ₘ EL) ≫
          (((ER ⊗ₘ EL) ⊗ₘ EL) ≫ (α_ HR HL HL).hom))) ≫
        ((ER ⊗ₘ (ER ⊗ₘ (EL ⊗ₘ EL))) ≫ (α_ HR HR (HL ⊗ HL)).inv) ≫ (G1 ⊗ₘ G2)) := by
  rw [smul_tensorHom_smul]
  simp only [Linear.comp_smul]

/-- Assembly of the carried product on the range. -/
theorem carried_twist {X W V W' : 𝒞} {E : X ⟶ X} {M' : X ⟶ W} {J : X ⟶ V} {T : V ⟶ W'} {aJ v : W' ⟶ W}
    {t t' : X ⟶ W} (h1 : M' = J ≫ T ≫ aJ) (haJ : aJ = v) (hcut : E ≫ J ≫ T ≫ v = E ≫ t) (hc : t = t') :
    E ≫ M' = E ≫ t' := by
  rw [h1, haJ, hcut, hc]

end DaggerTwist

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.EDagY Notation.UReal Notation.CrossY_2

set_option hygiene false in
local notation "TWY" => cellLastCross_twist Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

set_option hygiene false in
local notation "JPY" => cellJointPow Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

set_option hygiene false in
local notation "JRY" => cellJointPow_rule Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

/-- **The joint crossing cabled over the squares of the two probes, compressed to the two total-zero lifts, is the
crossing of the left lift through the mirror lift.** -/
theorem jointCross_eq :
    (Y.codeLiftIncl false ⊗ₘ Y.codeLiftIncl true) ≫ ((TWY).passage₂.tensorLeft (TWY).passage₂).map ≫
        ((EDagY).adjoint (Y.codeLiftIncl true) ⊗ₘ (EDagY).adjoint (Y.codeLiftIncl false)) =
      (CrossY) (.inr false) (.inr true) :=
  cross_of_parts rfl rfl (adjoint_incl_rho _) (adjoint_incl_rho _) (jointPow_eq _)
    ((Y.codeCross_falseTrue).trans (congrArg (fun z => ((Y.codeLifts (.inr false)).incl ▷ _) ≫ z ≫
      (_ ◁ (EDagY).adjoint (Y.codeLifts (.inr false)).incl))
      (Detectors.Alpha.powerThrough_restrictCarrier_map ((ExtCY).side false) (JPY) (Y.codeLifts (.inr true)).incl
        (Y.codeLifts (.inr true)).incl_iso (JRY) 2).symm))

open scoped Notation.RFY

set_option hygiene false in
local notation "CCY" => cellGradeCable_comm Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

open scoped Notation.GEY_2 Notation.GMulY

variable (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)

/-- **On the range, the carried product of the grade code is the twisted product of the carried codes of the two
probes by the crossing of the left lift through the mirror lift** (for Lemma 15.17): the product of the grade code is
the scaled twisted product of the two probe codes by the joint crossing (`Fine.twistedMul_underlying`), whose scale
cancels against the scale of the grade code, and the compressed joint crossing is the crossing of the lifts
(`jointCross_eq`). -/
theorem gradeLiftMul_twist :
    ((Y.codeLiftE true ⊗ₘ Y.codeLiftE false) ⊗ₘ (Y.codeLiftE true ⊗ₘ Y.codeLiftE false)) ≫ Y.gradeLiftMul Hd =
      ((Y.codeLiftE true ⊗ₘ Y.codeLiftE false) ⊗ₘ (Y.codeLiftE true ⊗ₘ Y.codeLiftE false)) ≫
        Codes.twistMul ((CrossY) (.inr false) (.inr true)) (Y.codeLiftMul true) (Y.codeLiftMul false) :=
  carried_twist
    (descale Y.gradeScale_ne rfl
      ((RangeFrobenius.twistedMul_underlying (RFY true) (RFY false) (CCY)).trans (twistU_smul _ _ _ _ _ _ _)))
    (bridge_adjoint_tensorHom (EDagY) (Y.codeLiftIncl true) (Y.codeLiftIncl false))
    (twistMul_of_cut (Y.codeLiftIncl true) ((EDagY).adjoint (Y.codeLiftIncl true)) (Y.codeLiftIncl false)
      ((EDagY).adjoint (Y.codeLiftIncl false)) ((GEY) true) ((GEY) false)
      ((TWY).passage₂.tensorLeft (TWY).passage₂).map ((GMulY) true) ((GMulY) false) (Y.codeE_pdd true)
      (Y.pdd_codeE true) (Y.codeE_pdd false) (Y.pdd_codeE false) (Y.codeE_idem true) (Y.codeE_idem false)
      (cut_left (Y.codeE_idem true) _) (cut_left (Y.codeE_idem false) _))
    (congrArg (fun c => Codes.twistMul c (Y.codeLiftMul true) (Y.codeLiftMul false)) Y.jointCross_eq)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
