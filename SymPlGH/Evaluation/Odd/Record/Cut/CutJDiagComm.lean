module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJDiagPoint
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJClosure
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJGramSplit
public import SymPlGH.Evaluation.Odd.Fine.CutGradePassing
public import SymPlGH.Evaluation.Odd.Fine.CutLoopProducts

/-!
# The diagonal ideal of the comparison code is braided commutative (Lemma 15.17)

Lemma 15.17 (under the product two such vectors multiply to the vector at the sum of the grades, so the diagonal
components are even commutative ideals spanned by these even vectors, the group algebra of `H`; the product, the
grade projections being kept by the crossings; the loops equalize
the actions of the vacuum; on `L_g ⊗ L_h`, `m^* m` inserts the cup of `L_0`).

At a cut with crossings and a vacuum, with `J′ = ∑_g Λ_g ⊗ Λ_(-g)` the range before the end cuts, the product
before scaling, `L_q` the product with the diagonal `q` of the centre on the left (`insertMul μ q`), and `χ` the
passage of a pair of host letters through a pair:

* `CutVacuumCentre.jDiag_eq_cup`: `q = η m^* (Λ_0 ⊗ Λ_0)`;
* `CutVacuumCentre.jGrade_jDiagMul`: on `Λ_k ⊗ Λ_(-k)`, `L_q = m m^* (Λ_k ⊗ Λ_(-k))` (the cup of `L_0` inserted);
* `CutVacuumCentre.jGrade_pairMulRaw`: the product maps grades `g` and `h` to `g + h`;
* `CutVacuumCentre.jGrade_pairCross`: `χ` exchanges the grades of the two pairs (the grades pass the host in both
  slots when the monodromy is graded);
* `CutVacuumCentre.jGrade_pairMulRaw_mul`: the product of the four letters after the product of `J` is the product of
  the two products (the vacuum passing a loop is the plain product);
* `CutVacuumCentre.pairCross_hostMul`: `χ` followed by the two products is the host cable after them;
* `CutVacuumCentre.jUncutRange_pairCross_jDiagMul`: **`L_q` after the product is the same with and without `χ` on two
  elements of `J′`**: the diagonal ideal is braided commutative.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

/-- **Two maps passing a passage on their sides pass it as a tensor**, for a passage of a pair through a pair. -/
theorem tensor_pass_of_sides' {A B : C} (T : A ⊗ B ⟶ B ⊗ A) (X : A ⟶ A) (Y : B ⟶ B)
    (hX : (X ▷ B) ≫ T = T ≫ (B ◁ X)) (hY : (A ◁ Y) ≫ T = T ≫ (Y ▷ A)) :
    (X ⊗ₘ Y) ≫ T = T ≫ (Y ⊗ₘ X) := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, hY, reassoc_of% hX, ← MonoidalCategory.tensorHom_def']

namespace CutCrossingsCore

variable {K : CutStrands R} (Cr : CutCrossingsCore K)

/-- **The passage of a pair of host letters through a pair** (Lemma 15.17): the cable of the host detector with
itself passing two host letters. -/
abbrev pairCross : (K.hostObj ⊗ K.hostObj) ⊗ (K.hostObj ⊗ K.hostObj) ⟶
    (K.hostObj ⊗ K.hostObj) ⊗ (K.hostObj ⊗ K.hostObj) :=
  (DetectorPassage.cable Cr.hostDetector Cr.hostDetector).pass (K.hostObj ⊗ K.hostObj)

end CutCrossingsCore

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossings K} (W : CutVacuumCentre Cr.toCutCrossingsCore)

/-- The loop projections of a pair of opposite grades on two host letters. -/
abbrev jGrade (g : K.KR.ι × K.KL.ι) : K.hostObj ⊗ K.hostObj ⟶ K.hostObj ⊗ K.hostObj :=
  (W.piece g).loopProjH ⊗ₘ (W.piece (-g)).loopProjH

/-- The product with the diagonal of the centre on the left: the insertion of the diagonal. -/
abbrev jDiagMul : K.hostObj ⊗ K.hostObj ⟶ K.hostObj ⊗ K.hostObj :=
  RangeCentre.insertMul K.hostMul W.jDiag

/-- The loops of grade `g` pass the host in the passing slot. -/
theorem piece_flips (hM : Cr.MonodromyGraded) (g : K.KR.ι × K.KL.ι) :
    DetectorPassage.Flips Cr.hostDetector Cr.hostDetector (W.piece g).loopProjH K.hostObj := by
  rw [W.piece_loopProjH_eq']
  exact DetectorPassage.Flips.comp W.loopProjH_flips (Cr.hostProj_flips hM g)

/-- The loops of grade `g` are natural for both strands. -/
theorem piece_natural (g : K.KR.ι × K.KL.ι) (p : Bool) :
    (Cr.Xs p).Natural (W.piece g).loopProjH := by
  rw [W.piece_loopProjH_eq']
  exact DetectorPassage.natural_comp (W.loopProjH_natural p) (Cr.strand_natural_hostProj p g)

/-- A pair of opposite grades passes a host letter in the passing slot of the pair. -/
theorem jGrade_flips (hM : Cr.MonodromyGraded) (g : K.KR.ι × K.KL.ι) :
    DetectorPassage.Flips (DetectorPassage.cable Cr.hostDetector Cr.hostDetector)
      (DetectorPassage.cable Cr.hostDetector Cr.hostDetector) (W.jGrade g) K.hostObj :=
  DetectorPassage.Flips.cable (W.piece_flips hM g) (W.piece_flips hM (-g))

/-- A pair of opposite grades is natural for the pair detector. -/
theorem jGrade_natural (g : K.KR.ι × K.KL.ι) :
    (DetectorPassage.cable Cr.hostDetector Cr.hostDetector).Natural (W.jGrade g) :=
  DetectorPassage.cable_natural
    (DetectorPassage.natural_tensorHom (Cr.hostDetector_natural fun p => W.piece_natural g p)
      (Cr.hostDetector_natural fun p => W.piece_natural (-g) p))
    (DetectorPassage.natural_tensorHom (Cr.hostDetector_natural fun p => W.piece_natural g p)
      (Cr.hostDetector_natural fun p => W.piece_natural (-g) p))

/-- **The passage of a pair through a pair exchanges the grades of the two pairs.** -/
theorem jGrade_pairCross (hM : Cr.MonodromyGraded) (g h : K.KR.ι × K.KL.ι) :
    (W.jGrade g ⊗ₘ W.jGrade h) ≫ Cr.pairCross = Cr.pairCross ≫ (W.jGrade h ⊗ₘ W.jGrade g) := by
  have hX : DetectorPassage.EndoFlip (DetectorPassage.cable Cr.hostDetector Cr.hostDetector) (W.jGrade g)
      (K.hostObj ⊗ K.hostObj) :=
    DetectorPassage.EndoFlip.tensor (W.jGrade_flips hM g) (W.jGrade_flips hM g)
  exact tensor_pass_of_sides' _ _ _ hX (W.jGrade_natural h)

/-- **The passage of a pair through a pair followed by the two products is the host cable after them.** -/
theorem pairCross_hostMul : Cr.pairCross ≫ (K.hostMul ⊗ₘ K.hostMul) = (K.hostMul ⊗ₘ K.hostMul) ≫ Cr.hostCable := by
  have hN' : (DetectorPassage.cable Cr.hostDetector Cr.hostDetector).Natural K.hostMul :=
    DetectorPassage.cable_natural (Cr.hostDetector_natural fun p => Cr.strand_natural_hostMul p)
      (Cr.hostDetector_natural fun p => Cr.strand_natural_hostMul p)
  have hN : ((K.hostObj ⊗ K.hostObj) ◁ K.hostMul) ≫ Cr.hostCable3 =
      Cr.pairCross ≫ (K.hostMul ▷ (K.hostObj ⊗ K.hostObj)) := hN'
  have hF : (K.hostMul ▷ K.hostObj) ≫ Cr.hostCable =
      Cr.hostCable3 ≫ (K.hostObj ◁ K.hostMul) :=
    Cr.hostMul_mulFlip K.hostObj
  rw [MonoidalCategory.tensorHom_def, ← Category.assoc, ← hN, Category.assoc, ← hF, ← Category.assoc,
    ← MonoidalCategory.tensorHom_def', ← MonoidalCategory.tensorHom_def]

/-- **The product of a pair of opposite grades lies in the vacuum.** -/
theorem jGrade_mul_vac (g : K.KR.ι × K.KL.ι) :
    W.jGrade g ≫ K.hostMul ≫ W.V.e = W.jGrade g ≫ K.hostMul := by
  have k := W.loopProjH_mul_grade g (-g)
  rw [add_neg_cancel] at k
  simp only [jGrade]
  calc ((W.piece g).loopProjH ⊗ₘ (W.piece (-g)).loopProjH) ≫ K.hostMul ≫ W.V.e
      = (((W.piece g).loopProjH ⊗ₘ (W.piece (-g)).loopProjH) ≫ K.hostMul ≫ (W.piece 0).loopProjH) ≫ W.V.e := by
        rw [k, Category.assoc]
    _ = _ := by
        rw [Category.assoc, Category.assoc, W.e_proj_zero, W.piece_loopProjH_proj, k]

/-- **The product of a pair of opposite grades lies in the loops.** -/
theorem jGrade_mul_loop (g : K.KR.ι × K.KL.ι) :
    W.jGrade g ≫ K.hostMul ≫ W.whole.loopProjH = W.jGrade g ≫ K.hostMul := by
  simp only [jGrade]
  have hw : ((W.piece g).loopProjH ⊗ₘ (W.piece (-g)).loopProjH) =
      ((W.piece g).loopProjH ⊗ₘ (W.piece (-g)).loopProjH) ≫ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH) := by
    rw [tensorHom_comp_tensorHom, W.piece_loopProjH_whole, W.piece_loopProjH_whole]
  rw [hw, Category.assoc, Category.assoc, W.loopProjH_mul]

/-- **Two products of opposite grades multiply as through the host cable** (the loops equalize the vacuum). -/
theorem jGrade_hostMul_cable (g h : K.KR.ι × K.KL.ι) :
    (W.jGrade g ⊗ₘ W.jGrade h) ≫ (K.hostMul ⊗ₘ K.hostMul) ≫ Cr.hostCable ≫ K.hostMul =
      (W.jGrade g ⊗ₘ W.jGrade h) ≫ (K.hostMul ⊗ₘ K.hostMul) ≫ K.hostMul := by
  have e : (W.jGrade g ⊗ₘ W.jGrade h) ≫ (K.hostMul ⊗ₘ K.hostMul) =
      ((W.jGrade g ⊗ₘ W.jGrade h) ≫ (K.hostMul ⊗ₘ K.hostMul)) ≫ (W.whole.loopProjH ⊗ₘ W.V.e) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.assoc, Category.assoc, W.jGrade_mul_loop,
      W.jGrade_mul_vac]
  rw [← Category.assoc, e, Category.assoc, W.loop_vac_crossed, ← Category.assoc, ← e, Category.assoc]

/-- **The diagonal of the centre is the cup of the host with the loops of grade zero on both legs.** -/
theorem jDiag_eq_cup : W.jDiag = K.hostCup ≫ ((W.piece 0).loopProjH ⊗ₘ (W.piece 0).loopProjH) := by
  have h1 : W.jDiag ≫ (K.hostObj ◁ W.whole.loopProjH) = W.jDiag := by
    conv_rhs => rw [W.jDiag_symm]
    conv_lhs => rw [W.jDiag_symm]
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, W.whole.loopProjH_idem]
  have h0 : (W.piece 0).loopProjH = W.V.e ≫ W.whole.loopProjH := by
    rw [W.piece_loopProjH_eq, W.e_proj_zero]
  rw [← h1]
  unfold jDiag CutStrands.hostCup
  rw [W.vac_cup, Category.assoc, ← MonoidalCategory.tensorHom_def, h0]
  simp only [Category.assoc, tensorHom_comp_tensorHom]

/-- The insertion of a two-leg point is the cup inserted between the letters followed by the products. -/
theorem insertMul_eq_cupBetween {H : C} (m : H ⊗ H ⟶ H) (x : 𝟙_ C ⟶ H ⊗ H) :
    RangeCentre.insertMul m x = cupBetween x ≫ (m ⊗ₘ m) := by
  unfold RangeCentre.insertMul cupBetween
  monoidal

/-- **On a pair of opposite grades the product with the diagonal on the left is `m m^*`** (Lemma 15.17: on
`L_k ⊗ L_(-k)` the product is isometric on the product balanced over `L_0`). -/
theorem jGrade_jDiagMul (k : K.KR.ι × K.KL.ι) :
    W.jGrade k ≫ W.jDiagMul = W.jGrade k ≫ K.hostMul ≫ D.adjoint K.hostMul ≫ W.jGrade k := by
  rw [W.loopProjH_balanced k (-k), jDiagMul, insertMul_eq_cupBetween, W.jDiag_eq_cup]

/-- **The product maps the grades `g` and `h` to `g + h`.** -/
theorem jGrade_pairMulRaw (hM : Cr.MonodromyGraded) (g h : K.KR.ι × K.KL.ι) :
    (W.jGrade g ⊗ₘ W.jGrade h) ≫ Cr.pairMulRaw =
      (W.jGrade g ⊗ₘ W.jGrade h) ≫ Cr.pairMulRaw ≫ W.jGrade (g + h) := by
  have hY : (DetectorPassage.cable Cr.hostDetector Cr.hostDetector).Natural (W.piece h).loopProjH :=
    DetectorPassage.cable_natural (Cr.hostDetector_natural fun p => W.piece_natural h p)
      (Cr.hostDetector_natural fun p => W.piece_natural h p)
  have hpass : (W.jGrade g ⊗ₘ (W.piece h).loopProjH) ≫ Cr.hostCable3 =
      Cr.hostCable3 ≫ ((W.piece h).loopProjH ⊗ₘ W.jGrade g) :=
    tensor_pass_of_sides' _ _ _ (W.jGrade_flips hM g) hY
  have hr := Cr.pairRoute_natural (W.jGrade g) (W.jGrade g) (W.piece h).loopProjH (W.piece (-h)).loopProjH
    (W.piece h).loopProjH hpass
  rw [K.routeOut_tensor] at hr
  have k1 := W.loopProjH_mul_grade h g
  have k2 := W.loopProjH_mul_grade (-g) (-h)
  rw [add_comm h g] at k1
  rw [← neg_add] at k2
  have e : (W.jGrade g ⊗ₘ W.jGrade h) ≫ Cr.pairMulRaw = Cr.pairRoute ≫
      ((((W.piece h).loopProjH ⊗ₘ (W.piece g).loopProjH) ≫ K.hostMul) ⊗ₘ
        (((W.piece (-g)).loopProjH ⊗ₘ (W.piece (-h)).loopProjH) ≫ K.hostMul)) := by
    rw [Cr.pairMulRaw_eq, reassoc_of% hr, tensorHom_comp_tensorHom]
  conv_rhs => rw [← Category.assoc, e]
  rw [e]
  simp only [jGrade, Category.assoc, tensorHom_comp_tensorHom, k1, k2]

include Cr in
/-- The product of four host letters, bracketed on the left. -/
theorem hostMul_four : (K.hostMul ⊗ₘ K.hostMul) ≫ K.hostMul =
    (α_ (K.hostObj ⊗ K.hostObj) K.hostObj K.hostObj).inv ≫ (((K.hostMul ▷ K.hostObj) ≫ K.hostMul) ▷ K.hostObj) ≫
      K.hostMul := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, Cr.hostMul_assoc', associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc]

/-- **The product followed by the product of its two letters** is the first pair multiplied, passing the third
letter by the host cable and multiplied with it, and then the fourth letter. -/
theorem pairMulRaw_hostMul : Cr.pairMulRaw ≫ K.hostMul =
    (α_ (K.hostObj ⊗ K.hostObj) K.hostObj K.hostObj).inv ≫
      (((K.hostMul ▷ K.hostObj) ≫ Cr.hostCable ≫ K.hostMul) ▷ K.hostObj) ≫ K.hostMul := by
  have hF : Cr.hostCable3 ≫ (K.hostObj ◁ K.hostMul) = (K.hostMul ▷ K.hostObj) ≫ Cr.hostCable :=
    (Cr.hostMul_mulFlip K.hostObj).symm
  have hc : (α_ K.hostObj (K.hostObj ⊗ K.hostObj) K.hostObj).hom ≫
      (K.hostObj ◁ (α_ K.hostObj K.hostObj K.hostObj).hom) ≫ (α_ K.hostObj K.hostObj (K.hostObj ⊗ K.hostObj)).inv ≫
        (α_ (K.hostObj ⊗ K.hostObj) K.hostObj K.hostObj).inv ≫
        ((α_ K.hostObj K.hostObj K.hostObj).hom ▷ K.hostObj) = 𝟙 _ := by
    monoidal
  have h4 : (K.hostMul ⊗ₘ K.hostMul) ≫ K.hostMul =
      (α_ (K.hostObj ⊗ K.hostObj) K.hostObj K.hostObj).inv ≫ ((α_ K.hostObj K.hostObj K.hostObj).hom ▷ K.hostObj) ≫
        (((K.hostObj ◁ K.hostMul) ≫ K.hostMul) ▷ K.hostObj) ≫ K.hostMul := by
    rw [hostMul_four (Cr := Cr), Cr.hostMul_assoc, comp_whiskerRight_assoc]
  rw [Cr.pairMulRaw_eq, Category.assoc, h4]
  unfold CutCrossingsCore.pairRoute
  simp only [Category.assoc]
  rw [reassoc_of% hc, ← comp_whiskerRight_assoc, ← Category.assoc Cr.hostCable3, hF, Category.assoc]

/-- **The product of the four letters after the product of `J` is the product of the two products** when the first
pair multiplies into the vacuum and the third letter is a loop (the vacuum passing a loop is the plain product). -/
theorem pairMulRaw_mul_of (Xa Xb Ya Yb : K.hostObj ⟶ K.hostObj)
    (hX : (Xa ⊗ₘ Xb) ≫ K.hostMul ≫ W.V.e = (Xa ⊗ₘ Xb) ≫ K.hostMul) (hY : Ya ≫ W.whole.loopProjH = Ya) :
    ((Xa ⊗ₘ Xb) ⊗ₘ (Ya ⊗ₘ Yb)) ≫ Cr.pairMulRaw ≫ K.hostMul =
      ((Xa ⊗ₘ Xb) ⊗ₘ (Ya ⊗ₘ Yb)) ≫ (K.hostMul ⊗ₘ K.hostMul) ≫ K.hostMul := by
  have hs : ((Xa ⊗ₘ Xb) ≫ K.hostMul) ⊗ₘ Ya = (((Xa ⊗ₘ Xb) ≫ K.hostMul) ⊗ₘ Ya) ≫ (W.V.e ⊗ₘ W.whole.loopProjH) := by
    rw [tensorHom_comp_tensorHom, Category.assoc, hX, hY]
  have key : ((Xa ⊗ₘ Xb) ⊗ₘ Ya) ≫ (K.hostMul ▷ K.hostObj) ≫ Cr.hostCable ≫ K.hostMul =
      ((Xa ⊗ₘ Xb) ⊗ₘ Ya) ≫ (K.hostMul ▷ K.hostObj) ≫ K.hostMul := by
    rw [reassoc_of% (tensor_comp_whiskerRight (Xa ⊗ₘ Xb) Ya K.hostMul), hs, Category.assoc, ← W.whole_crossed,
      ← Category.assoc, ← hs, reassoc_of% (tensor_comp_whiskerRight (Xa ⊗ₘ Xb) Ya K.hostMul)]
  rw [pairMulRaw_hostMul, hostMul_four (Cr := Cr), associator_inv_naturality_assoc, associator_inv_naturality_assoc,
    reassoc_of% (tensor_comp_whiskerRight ((Xa ⊗ₘ Xb) ⊗ₘ Ya) Yb _),
    reassoc_of% (tensor_comp_whiskerRight ((Xa ⊗ₘ Xb) ⊗ₘ Ya) Yb _), key]

/-- **The product of the four letters after the product of `J` is the product of the two products**, on two pairs of
opposite grades. -/
theorem jGrade_pairMulRaw_mul (g h : K.KR.ι × K.KL.ι) :
    (W.jGrade g ⊗ₘ W.jGrade h) ≫ Cr.pairMulRaw ≫ K.hostMul =
      (W.jGrade g ⊗ₘ W.jGrade h) ≫ (K.hostMul ⊗ₘ K.hostMul) ≫ K.hostMul :=
  W.pairMulRaw_mul_of _ _ _ _ (W.jGrade_mul_vac g) (W.piece_loopProjH_whole h)

/-- **On two pairs of opposite grades, the product with the diagonal after the product is the same with and without
the passage of the first pair through the second.** -/
theorem jGrade_pairCross_jDiagMul (hM : Cr.MonodromyGraded) (g h : K.KR.ι × K.KL.ι) :
    (W.jGrade g ⊗ₘ W.jGrade h) ≫ Cr.pairCross ≫ Cr.pairMulRaw ≫ W.jDiagMul =
      (W.jGrade g ⊗ₘ W.jGrade h) ≫ Cr.pairMulRaw ≫ W.jDiagMul := by
  have hL : ∀ a b : K.KR.ι × K.KL.ι, (W.jGrade a ⊗ₘ W.jGrade b) ≫ Cr.pairMulRaw ≫ W.jDiagMul =
      (W.jGrade a ⊗ₘ W.jGrade b) ≫ (K.hostMul ⊗ₘ K.hostMul) ≫ K.hostMul ≫ D.adjoint K.hostMul ≫
        W.jGrade (a + b) := fun a b => by
    have e := W.jGrade_pairMulRaw hM a b
    rw [reassoc_of% e, W.jGrade_jDiagMul, ← reassoc_of% e, reassoc_of% (W.jGrade_pairMulRaw_mul a b)]
  rw [reassoc_of% (W.jGrade_pairCross hM g h), hL h g, add_comm h g, ← reassoc_of% (W.jGrade_pairCross hM g h),
    reassoc_of% (pairCross_hostMul (Cr := Cr)), reassoc_of% (W.jGrade_hostMul_cable g h), hL g h]

/-- **The diagonal ideal of the comparison code is braided commutative** (Lemma 15.17): on two elements of the
range `J′`, the product with the diagonal of the centre after the product is the same with and without the passage of
the first pair through the second. -/
theorem jUncutRange_pairCross_jDiagMul (hM : Cr.MonodromyGraded) :
    (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairCross ≫ Cr.pairMulRaw ≫ W.jDiagMul =
      (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ W.jDiagMul := by
  rw [W.jUncutRange_eq_sum, CategoryTheory.sum_tensor, Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [CategoryTheory.tensor_sum, Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun h _ => W.jGrade_pairCross_jDiagMul hM g h

end CutVacuumCentre

end SymPlGH.Evaluation.Odd.Fine
