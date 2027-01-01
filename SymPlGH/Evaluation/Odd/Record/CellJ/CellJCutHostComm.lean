module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutCornerPoint
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutDiagPass
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLiftSelfCross
public import SymPlGH.Evaluation.Odd.Structure.RangePointBraided
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The square of the host point is fixed by the self-crossing of the lift word on the cut range (Lemma 15.17)

Lemma 15.17 (the diagonal ideals give a block of dimension one; so every block has
dimension one: J is even and commutative in omega, hence braided commutative; the diagonal components are even
commutative ideals), Lemma 15.17 (`J = (D ⊗ D) J′`; the crossings keep the Z controls), Lemma 15.16 (the passage
of the lift word through itself is the compression of its passage through the host letters).

* `Structure.RangeFrobenius.carrierL_comm_of_passL`: for a central idempotent point, the square of its left product
  is fixed by a map `χ` of the square before the product when `χ` takes the square into the ideal on the first leg
  and fixes it after the product followed by the left product;
* `Structure.RangeFrobenius.carrierL_comm_of_cut`: the same for the product `σ (J ⊗ J) v J` on a range `J` and the
  point `ρ Δ`, from `J L J = L J` (`L` the product with `Δ` on the left), the passage of `J L J` and of `J` through
  `χ`, and the braided commutativity `(J′ ⊗ J′) χ v L = (J′ ⊗ J′) v L`;
* `Detectors.Alpha.liftPairCrossW_eq`: the self-crossing of the lift word read on the one-word object is the
  self-crossing of the four crossings of the lifts;
* `RNatCell.jCutCross_conj`: the crossing of the pair through the pair at the cell, on the lift word, is the
  self-crossing of the lift word read on the host letters;
* `RNatCell.jCutHostComm_of_reads`: **`JCutHostComm`**, from the readings of the vacuum, the cable and the end cut
  of a fine cut of the conjugate-mirror datum, the end cuts passing the strands.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory SymPlGH.ComplexDagger SymPlGH.CompactOpening

universe u v

namespace RangeFrobenius

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}
  {H : C} {B : RangeFrobenius D H} {q : 𝟙_ C ⟶ H}

/-- **The square of a central idempotent left product is fixed by a map of the square before the product** when the
map takes the square into the ideal on its first leg and fixes it after the product followed by the left product. -/
theorem carrierL_comm_of_passL (hxx : q ≫ carrierL B.mul q = q) (χ : H ⊗ H ⟶ H ⊗ H)
    (hnat : (carrierL B.mul q ⊗ₘ carrierL B.mul q) ≫ χ ≫ (carrierL B.mul q ▷ H) =
      (carrierL B.mul q ⊗ₘ carrierL B.mul q) ≫ χ)
    (hT : (carrierL B.mul q ⊗ₘ carrierL B.mul q) ≫ χ ≫ B.mul ≫ carrierL B.mul q =
      (carrierL B.mul q ⊗ₘ carrierL B.mul q) ≫ B.mul ≫ carrierL B.mul q) :
    (carrierL B.mul q ⊗ₘ carrierL B.mul q) ≫ χ ≫ B.mul = (carrierL B.mul q ⊗ₘ carrierL B.mul q) ≫ B.mul := by
  have hE := carrierL_idem hxx
  have hA : (carrierL B.mul q ⊗ₘ carrierL B.mul q) ≫ B.mul =
      (H ◁ carrierL B.mul q) ≫ B.mul ≫ carrierL B.mul q := by
    rw [MonoidalCategory.tensorHom_def', Category.assoc, carrierL_mul_left]
  have hX : (carrierL B.mul q ⊗ₘ carrierL B.mul q) ≫ B.mul =
      (carrierL B.mul q ⊗ₘ carrierL B.mul q) ≫ B.mul ≫ carrierL B.mul q := by
    rw [hA, ← Category.assoc (carrierL B.mul q ⊗ₘ carrierL B.mul q), hA]
    simp only [Category.assoc, hE]
  calc (carrierL B.mul q ⊗ₘ carrierL B.mul q) ≫ χ ≫ B.mul
      = (carrierL B.mul q ⊗ₘ carrierL B.mul q) ≫ χ ≫ (carrierL B.mul q ▷ H) ≫ B.mul := by
        rw [reassoc_of% hnat]
    _ = (carrierL B.mul q ⊗ₘ carrierL B.mul q) ≫ χ ≫ B.mul ≫ carrierL B.mul q := by
        rw [carrierL_mul_left]
    _ = (carrierL B.mul q ⊗ₘ carrierL B.mul q) ≫ B.mul ≫ carrierL B.mul q := hT
    _ = (carrierL B.mul q ⊗ₘ carrierL B.mul q) ≫ B.mul := hX.symm

/-- **The square of the left product of `ρ Δ` for the product `σ (J ⊗ J) v J` is fixed by `χ` before the product**
(Lemma 15.17), when `χ = (P ⊗ P) X` on the range, `X` passes `J L J` (`L` the product with `Δ` on the left) from the
passed slot to the passing slot on `R` and keeps `J` on the passing pair, `J L J = L J`, and on `R ⊗ R`, `X` fixes the
product followed by `L`. -/
theorem carrierL_comm_of_cut {J L R P : H ⟶ H} {X : H ⊗ H ⟶ H ⊗ H} {Raw : H ⊗ H ⟶ H} {Dg : 𝟙_ C ⟶ H}
    {ρ σ : ℂ} (χ : H ⊗ H ⟶ H ⊗ H)
    (hm : B.mul = σ • ((J ⊗ₘ J) ≫ Raw ≫ J)) (hq : q = ρ • Dg) (hL : L = (λ_ H).inv ≫ (Dg ▷ H) ≫ Raw)
    (hDJ : Dg ≫ J = Dg) (hJ : J ≫ J = J) (hxx : q ≫ carrierL B.mul q = q) (hK : J ≫ L ≫ J = L ≫ J)
    (hJR : J ≫ R = J) (hJP : J ≫ P = J) (hD : (P ⊗ₘ P) ≫ X = χ)
    (hN : (R ▷ H) ≫ (H ◁ (J ≫ L ≫ J)) ≫ X = (R ▷ H) ≫ X ≫ ((J ≫ L ≫ J) ▷ H))
    (hkeep : ((J ▷ H) ≫ X) ≫ (H ◁ J) = (J ▷ H) ≫ X)
    (hcomm : (R ⊗ₘ R) ≫ X ≫ Raw ≫ L = (R ⊗ₘ R) ≫ Raw ≫ L) :
    (carrierL B.mul q ⊗ₘ carrierL B.mul q) ≫ χ ≫ B.mul = (carrierL B.mul q ⊗ₘ carrierL B.mul q) ≫ B.mul := by
  have hEE := carrierL_idem hxx
  have hE : carrierL B.mul q = (ρ * σ) • (J ≫ L ≫ J) := by
    unfold carrierL
    rw [hm, hq, hL]
    simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul]
    first | (refine congrArg (HMul.hMul _) ?_; rfl) | (refine congrArg (HSMul.hSMul _) ?_; rfl) | (refine congrArg (fun t => t * _) ?_; rfl) | congr 1
    · exact mul_comm σ ρ
    rw [MonoidalCategory.tensorHom_def J J]
    simp only [Category.assoc]
    rw [← comp_whiskerRight_assoc, hDJ, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  set E := carrierL B.mul q
  have hEJ : E ≫ J = E := by
    rw [hE, Linear.smul_comp]
    simp only [Category.assoc, hJ]
  have hER : E ≫ R = E := by rw [← hEJ, Category.assoc, hJR]
  have hEP : E ≫ P = E := by rw [← hEJ, Category.assoc, hJP]
  have e1 : (E ⊗ₘ E) = (E ⊗ₘ E) ≫ (R ▷ H) ≫ (H ◁ E) := by
    rw [← MonoidalCategory.tensorHom_def, tensorHom_comp_tensorHom, hER, hEE]
  have hNE : (R ▷ H) ≫ (H ◁ E) ≫ X = (R ▷ H) ≫ X ≫ (E ▷ H) := by
    rw [hE]
    simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul]
    rw [hN]
  have hnX : (E ⊗ₘ E) ≫ X ≫ (E ▷ H) = (E ⊗ₘ E) ≫ X := by
    have a : (E ⊗ₘ E) ≫ X = (E ⊗ₘ E) ≫ X ≫ (E ▷ H) := by
      conv_lhs => rw [e1]
      rw [Category.assoc, Category.assoc, hNE]
      conv_rhs => rw [e1]
      rw [Category.assoc, Category.assoc, reassoc_of% hNE, ← comp_whiskerRight, hEE]
    exact a.symm
  have hχX : (E ⊗ₘ E) ≫ χ = (E ⊗ₘ E) ≫ X := by
    rw [← hD, ← Category.assoc, tensorHom_comp_tensorHom, hEP]
  have eJ : (E ⊗ₘ E) ≫ (J ▷ H) = E ⊗ₘ E := by
    rw [← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, hEJ, Category.comp_id]
  have hkeep' : (J ▷ H) ≫ X ≫ (H ◁ J) = (J ▷ H) ≫ X := by
    rw [← Category.assoc]
    exact hkeep
  have hJJ : (E ⊗ₘ E) ≫ X ≫ (J ⊗ₘ J) = (E ⊗ₘ E) ≫ X := by
    rw [MonoidalCategory.tensorHom_def J J, ← reassoc_of% hnX, ← comp_whiskerRight_assoc, hEJ, reassoc_of% hnX]
    conv_lhs => rw [← eJ]
    rw [Category.assoc, hkeep', ← Category.assoc, eJ]
  have hmE : B.mul ≫ E = (σ * (ρ * σ)) • ((J ⊗ₘ J) ≫ Raw ≫ L ≫ J) := by
    rw [hm, hE, Linear.smul_comp, Linear.comp_smul, smul_smul]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    simp only [Category.assoc]
    rw [reassoc_of% hJ, hK]
  have hT : (E ⊗ₘ E) ≫ χ ≫ B.mul ≫ E = (E ⊗ₘ E) ≫ B.mul ≫ E := by
    rw [reassoc_of% hχX, hmE]
    simp only [Linear.comp_smul]
    congr 1
    have eR : (E ⊗ₘ E) ≫ (R ⊗ₘ R) = E ⊗ₘ E := by rw [tensorHom_comp_tensorHom, hER]
    have eJ2 : (E ⊗ₘ E) ≫ (J ⊗ₘ J) = E ⊗ₘ E := by rw [tensorHom_comp_tensorHom, hEJ]
    rw [reassoc_of% hJJ, reassoc_of% eJ2, ← reassoc_of% eR, reassoc_of% hcomm, reassoc_of% eR]
  have hnat : (E ⊗ₘ E) ≫ χ ≫ (E ▷ H) = (E ⊗ₘ E) ≫ χ := by
    rw [reassoc_of% hχX, hχX, hnX]
  exact carrierL_comm_of_passL hxx χ hnat hT

end RangeFrobenius

end SymPlGH.Evaluation.Odd.Structure

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory Idempotents SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair SymPlGH.MatrixEnvelope SymPlGH.CompactOpening
  SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Evaluation.Symmetric SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open scoped Classical

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal IdempotentCompletion.symmetric
  Envelope.uniqueEntE Envelope.uniqueEntU Envelope.uniqueEntT

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}

variable {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b))
  (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C) {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent
    ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (symm : LiftSymm real X)

/-- **The self-crossing of the lift word read on the one-word object is the self-crossing of the four crossings of
the lifts** (Lemma 15.16 preamble). -/
theorem liftPairCrossW_eq (x₁ x₂ : Ξ) :
    liftPairCrossW real ru X hru fix hut law symm x₁ x₂ =
      Codes.pairSelfCross (liftCross real X x₁ x₁) (liftCross real X x₂ x₁) (liftCross real X x₁ x₂)
        (liftCross real X x₂ x₂) := by
  have e := ent_liftPairCross_hom real ru X hru fix hut law symm (x₁ := x₁) (x₂ := x₂)
  rw [← liftPairCmp_adjoint (d := d) X (x₁ := x₁) (x₂ := x₂)] at e
  exact e

end SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory

section ConjCross

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞]

/-- **A passage natural for a section, conjugated by it, is on the image of the section the passage of the source
through itself**: for `i : A → H` with retraction `j` and `(A ◁ i) W = G (i ▷ A)`, the compression
`(j ▷ H) W (H ◁ i)` on the image of `i` is `(j ⊗ j) G (i ⊗ i)` (for `W`, `G` given by equal maps). -/
theorem conj_cross_of_natural {A H : 𝒞} (i : A ⟶ H) (j : H ⟶ A) (hij : i ≫ j = 𝟙 A) {W W' : A ⊗ H ⟶ H ⊗ A}
    {G G' : A ⊗ A ⟶ A ⊗ A} {X : H ⊗ H ⟶ H ⊗ H} (hN' : (A ◁ i) ≫ W' = G' ≫ (i ▷ A)) (hW : W' = W) (hG : G' = G)
    (hX : (j ▷ H) ≫ W ≫ (H ◁ i) = X) :
    ((j ≫ i) ⊗ₘ (j ≫ i)) ≫ X = (j ⊗ₘ j) ≫ G ≫ (i ⊗ₘ i) := by
  have hN : (A ◁ i) ≫ W = G ≫ (i ▷ A) := by subst hW hG; exact hN'
  have e1 : ((j ≫ i) ⊗ₘ (j ≫ i)) ≫ (j ▷ H) = (j ⊗ₘ j) ≫ (A ◁ i) := by
    rw [← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, ← MonoidalCategory.id_tensorHom,
      tensorHom_comp_tensorHom]
    simp only [Category.comp_id, Category.assoc, hij]
  rw [← hX, reassoc_of% e1, reassoc_of% hN, ← MonoidalCategory.tensorHom_def]

end ConjCross

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal SymPlGH.IdempotentCompletion.symmetric

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)


open scoped Notation.ExtCY_2 Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.RngY Notation.QPY
  Notation.JRgY Notation.RawY Notation.InclY Notation.PLiftY Notation.UReal Notation.HutY_2 Notation.PFixY
  Notation.PLawY Notation.PSymmY Notation.PairW Notation.PLL Notation.CoY Notation.JCRY Notation.etaY Notation.InclActY
  Notation.HY Notation.DgY SymPlGH.Evaluation.Odd.Record.Notation.CrossY

set_option hygiene false in
local notation "LCY" => cellJDiagMul Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
  Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

open scoped Notation.JPassY Notation.InclIsoY

set_option maxHeartbeats 1000000 in
/-- **The crossing of the pair through the pair at the cell, on the lift word, is the self-crossing of the lift word
read on the host letters** (Lemma 15.16 preamble, Lemma 15.17): the inclusion of the lift word is
natural for the passages
of the lift word, and the crossing at the cell is the passage of the lift word through the host letters, compressed. -/
theorem jCutCross_conj :
    (((EDagY).adjoint (InclY) ≫ (InclY)) ⊗ₘ ((EDagY).adjoint (InclY) ≫ (InclY))) ≫ (CrossY) =
      ((EDagY).adjoint (InclY) ⊗ₘ (EDagY).adjoint (InclY)) ≫ Y.jLiftCrossW ≫ ((InclY) ⊗ₘ (InclY)) := by
  have hC := Detectors.Alpha.liftPairCrossW_eq (D := ExtCY) (S := (ExtCY).side) (side := id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (PLiftY) (fun k => ((UReal) k).unit_retract)
    (PFixY) (HutY) (PLawY) (PSymmY) true false
  have e : _ = Y.jLiftCrossW := Y.pairWord_map.trans hC.symm
  have k := conj_cross_of_natural (InclY) ((EDagY).adjoint (InclY)) (InclIsoY) Y.jLiftIncl_pairNatural
    Y.jWordPass_eq e Y.jWordPass_conj
  exact k

variable (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
  (c₀ : Fine.FineCut Y.d.conjMirror)
  (hv : CellJVacReads Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
    Y.h_vv Y.lxfer)
  (hcab : CellJCable Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
    Y.h_vv Y.lxfer c₀)

include hv hcab in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **The square of the left product of the host point is fixed by the self-crossing of the lift word read on the
host letters before the product of the code on the cut range** (`JCutHostComm`, Lemma 15.17), read from a fine cut of
the conjugate-mirror datum whose end cut has the maps of an end cut. -/
theorem jCutHostComm_of_reads {Dw : c₀.strands.hostObj ⟶ c₀.strands.hostObj} {Dc : c₀.cHost ⟶ c₀.cHost}
    (hrd : CellEndCutReadsOf Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
      c₀ Dm Dw Dc) (hm : c₀.vacuum.EndCutMaps Dw) :
    Y.JCutHostComm Dm n h c₀ := by
  have hcab' := hcab
  obtain ⟨T, hT, hTc⟩ := hcab'
  have hcomm := cellJDiag_comm_raw Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
    c₀ hv hT hTc
  have hK := cellJCutDiag_comm Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
    c₀ hrd hm hv hcab
  have hN := cellJCross_pass_cutDiag Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
    c₀ hrd hm hv hcab
  have hkeep := cellJCross_keep_cutRange Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
    c₀ hrd hm hv hcab
  have hDJ := cellJDiag_cutRange Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
    c₀ hv Dm h.2.2.2
  have hJR := cJCutRange_range Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
    c₀ hv Dm
  have hJP := Y.jCutRange_pdd Dm
  have hL0 := Y.jCutHostPoint_laws Dm n h c₀ hv hcab
  have hD := Y.jCutCross_conj
  have hBm : (Y.jCutFrob Dm n h).mul = Y.jScale n • (((JCRY Dm) ⊗ₘ (JCRY Dm)) ≫ (RawY) ≫ (JCRY Dm)) :=
    smul_smul _ _ _
  have a := Structure.RangeFrobenius.carrierL_comm_of_cut (B := Y.jCutFrob Dm n h) (q := Y.jHostPoint c₀ n)
    (J := JCRY Dm) (L := LCY) (R := JRgY) (P := (EDagY).adjoint (InclY) ≫ (InclY)) (X := CrossY) (Raw := RawY)
    (Dg := DgY) (ρ := Y.jHostR c₀ / Y.jScale n) (σ := Y.jScale n)
    (((EDagY).adjoint (InclY) ⊗ₘ (EDagY).adjoint (InclY)) ≫ Y.jLiftCrossW ≫ ((InclY) ⊗ₘ (InclY)))
    hBm rfl rfl hDJ h.2.1.idem hL0.2.2.1 hK hJR hJP hD hN hkeep hcomm
  exact a

end RNatCell

end SymPlGH.Evaluation.Odd.Record
