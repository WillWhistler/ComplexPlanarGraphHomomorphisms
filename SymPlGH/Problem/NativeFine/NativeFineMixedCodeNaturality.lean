module

public import SymPlGH.Core.Code.CodeProjectionHostProduct
public import SymPlGH.Core.JointTransparentCablePoint
public import SymPlGH.Core.SplitExpectationUniformAtom
public import SymPlGH.Problem.NativeFine.NativeFineMixedCodePassage
public import SymPlGH.Problem.NativeFine.NativeFineCodeProduct
public import SymPlGH.Problem.NativeFine.NativeFineCodeStates
public import SymPlGH.Problem.Ordinary.OrdinaryCodeHalfPassageUnitary

/-!
# COPY and the two states on the mixed fine code cable

The cap of the physical product is the mate of the cup that
passes the original other carrier. The same included code
reads the compressed product, unit, and adjacent reader. The
uniform state supplies the literal vacuum line.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeNeutralProbeFamily

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {Z : Type} {V : Z → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  [∀ j, Nonempty (V j)] (F : NativeNeutralProbeFamily R V) (probe carrier : Z)

local notation "emb" => P.field.complexEmbedding
local notation "Site" => V carrier
local notation "K" => orderedProductChart (F.chart carrier) (F.chart carrier)
local notation "word" => neutralChannelWord (F.shore carrier)

/-- The same paid return cable intertwines the code COPY and its
unit, and the original adjacent reader on both source types. -/
theorem fineMixedCode_natural
    {E : Matrix (Site × Site) (Site × Site) ℂ} (D : SplitExpectationModel Site E)
    (root : Fin D.blockCount) (rankOne : ∀ a, D.multiplicity a = 1)
    (uniform : ∀ a, D.size a = D.size root)
    (code : D.commutantChannel ∈ R.currentCodeMapBank word word 0 0 K K)
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (keep : ∀ t, emb (conj t) = star (emb t))
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ j a, emb (P.leftFields.get (M.leftLabel j) a) = star (emb (P.leftFields.get j a)))
    (right : ∀ j b, emb (P.rightFields.get (M.rightLabel j) b) = star (emb (P.rightFields.get j b)))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite) :
    let B := D.uniformAtomChart root
    let X := (F.exchange probe carrier).exchange
    let T := mixedProbePassage X X
    let C := (restrictBetweenCurrentCharts B B T)ᴴ
    let Δ := coordinateCopy (C := Fin D.blockCount)
    let η : Matrix (Fin D.blockCount) Unit ℂ := Matrix.of fun _ _ => 1
    MatrixPassNatural (successiveCablePassage C C) C Δᴴ ∧
      MatrixPassNatural C (successiveCablePassage C C) Δ ∧
      MatrixPassNatural unitCarrierPassage C η ∧
      MatrixPassNatural (successiveCablePassage C Xᴴ) Xᴴ (projectionCodeReader B) ∧
      ((∀ a, D.codeAtom a *ᵥ (1 : Site → ℂ) = if a = root then 1 else 0) →
        MatrixPassNatural unitCarrierPassage C (Matrix.single root () (1 : ℂ))) := by
  intro B X T C Δ η
  let A := F.exchange probe carrier
  let Y := Xᴴ
  let α := D.atomColumnLength root
  let I := (1 : Matrix Site Site ℂ)
  have nonzero := D.atomColumnLength_ne_zero root
  have bIso : Bᴴ * B = 1 := D.uniformAtomChart_isometry root rankOne uniform
  obtain ⟨_,_,cCoiso,cIso,_,inclusion⟩ := F.paid_fineMixedCodePassage probe carrier D root rankOne
    uniform code M conj keep edge left right finite
  have isoC : Cᴴ * C = 1 := by simpa only [C,Matrix.conjTranspose_conjTranspose] using cIso
  have coisoC : C * Cᴴ = 1 := by simpa only [C,Matrix.conjTranspose_conjTranspose] using cCoiso
  have yIso : Yᴴ * Y = 1 := by simpa only [Y,Matrix.conjTranspose_conjTranspose] using A.coiso
  have yCoiso : Y * Yᴴ = 1 := by simpa only [Y,Matrix.conjTranspose_conjTranspose] using A.iso
  have unitT := mixedProbePassage_unitary X X A.iso A.coiso A.iso A.coiso
  have reflected : oppositeProbePassage X = X := by
    ext p q
    exact (probeExchange_reflection X A.iso A.coiso A.copyLeft A.copyRight p q).symm
  have cable : Tᴴ = successiveCablePassage Y Y := by
    simp only [T,Y,mixedProbePassage,Matrix.conjTranspose_conjTranspose,reflected]
  have flips := (F.endomorphismPassage_flips probe carrier).1
  have cupFlip (v : V probe → ℂ) :
      Tᴴ *ᵥ (fun p => I p.1.1 p.1.2 * v p.2) = fun p => v p.1 * I p.2.1 p.2.2 := by
    have forward : T *ᵥ (fun p => v p.1 * I p.2.1 p.2.2) = fun p => I p.1.1 p.1.2 * v p.2 := flips v
    rw [← forward,Matrix.mulVec_mulVec,unitT.1,Matrix.one_mulVec]
  have cup := ordinaryHalfPassage_cup_natural_of_flip Tᴴ cupFlip
  change MatrixPassNatural C Tᴴ B at inclusion
  rw [cable] at inclusion cup
  have product := projectionCodeProduct_natural Y C B α yIso yCoiso coisoC cup inclusion
  let H : Matrix (Site × Site) ((Site × Site) × (Site × Site)) ℂ := staticHostCompositionMatrix
  have host : H * (B ⊗ₖ B) = α⁻¹ • (B * Δᴴ) := normalizedFineCodeMultiplication_read D root
  have productRead : α • (Bᴴ * (H * (B ⊗ₖ B))) = Δᴴ := by
    rw [host,Matrix.mul_smul,← Matrix.mul_assoc,bIso,Matrix.one_mul,smul_smul,
      mul_inv_cancel₀ nonzero,one_smul]
  change MatrixPassNatural (successiveCablePassage C C) C (α • (Bᴴ * (H * (B ⊗ₖ B)))) at product
  rw [productRead] at product
  have copy := product.adjoint (successiveCablePassage_unitary C C isoC coisoC isoC coisoC).2 isoC
  rw [Matrix.conjTranspose_conjTranspose] at copy
  have adjoint := inclusion.adjoint coisoC (successiveCablePassage_unitary Y Y yIso yCoiso yIso yCoiso).1
  have u := (adjoint.mul cup).smul α⁻¹
  let cupMatrix : Matrix (Site × Site) Unit ℂ := codeCarrierCup
  have cupRead : cupMatrix = α • (B * η) := normalizedFineCodeCup_read D root
  have unitRead : α⁻¹ • (Bᴴ * cupMatrix) = η := by
    rw [cupRead,Matrix.mul_smul,← Matrix.mul_assoc,bIso,Matrix.one_mul,smul_smul,
      inv_mul_cancel₀ nonzero,one_smul]
  change MatrixPassNatural unitCarrierPassage C (α⁻¹ • (Bᴴ * cupMatrix)) at u
  rw [unitRead] at u
  refine ⟨product,copy,u,projectionCodeReader_natural_of_passage Y C B yIso yCoiso cup inclusion,?_⟩
  intro line
  let p : Matrix Site Unit ℂ := Matrix.of fun _ _ => 1
  let U : Matrix (Site × Site) Unit ℂ := Matrix.of fun _ _ => 1
  have units := A.units.adjoint (probeExchange_reflection X A.iso A.coiso A.copyLeft A.copyRight)
  have pNatural : MatrixPassNatural unitCarrierPassage Y p := by
    rw [matrixPassNatural_unitPoint_iff]
    intro a
    ext x y
    simp only [p,Matrix.of_apply,one_smul,Matrix.sum_apply,passageBlock,Matrix.one_apply]
    exact units.first x a y
  have uPair := MatrixPassNatural.joint_transparent_point Y Y p p pNatural pNatural
  have pairRead : columnTensor p p = U := by
    ext x z
    change (1 : ℂ) * 1 = 1
    exact one_mul 1
  rw [pairRead] at uPair
  let W : Matrix (Site × Site) Unit ℂ := Matrix.of fun x _ => entries (D.codeAtom root) x
  let point : Matrix (Fin D.blockCount) Unit ℂ := Matrix.single root () 1
  let δ : ℂ := (Fintype.card Site : ℂ) / (D.size root : ℂ)
  have δLive : δ ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (Nat.cast_ne_zero.mpr (D.size_pos root).ne')
  have vacuumRead : W = α • (B * point) := by
    ext x z
    cases z
    have column : (B * point) x () = B x root := by
      simp only [point,Matrix.mul_apply,Matrix.single_apply,and_true,mul_ite,mul_one,mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    change entries (D.codeAtom root) x = α * (B * point) x ()
    rw [column]
    exact congrFun (D.uniformAtomChart_scaled root root) x
  have projected : (B * Bᴴ) * U = δ • W := by
    rw [D.uniformAtomChart_projection root rankOne uniform]
    ext x z
    change (D.commutantChannel *ᵥ (1 : Site × Site → ℂ)) x = δ * entries (D.codeAtom root) x
    exact congrFun (D.commutantChannel_mulVec_uniformAtom root rankOne line) x
  have normalize : Bᴴ * U = (δ * α) • point := by
    calc
      _ = Bᴴ * ((B * Bᴴ) * U) := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc Bᴴ,bIso,Matrix.one_mul]
      _ = _ := by rw [projected,vacuumRead,Matrix.mul_smul,Matrix.mul_smul,← Matrix.mul_assoc,
        bIso,Matrix.one_mul,smul_smul]
  have exactPoint := (adjoint.mul uPair).smul (δ * α)⁻¹
  rw [normalize,smul_smul,inv_mul_cancel₀ (mul_ne_zero δLive nonzero),one_smul] at exactPoint
  exact exactPoint

end SymPlGH.TwoSorted.NativeNeutralProbeFamily
