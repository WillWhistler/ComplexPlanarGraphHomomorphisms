module

public import SymPlGH.Problem.Native.NativePaidCoordinateCode
public import SymPlGH.Problem.Native.NativeCoordinateSelfInvolution
public import SymPlGH.Problem.Native.NativeRegularBundleProjection
public import SymPlGH.Problem.Native.NativeCodeShoreExchange
public import SymPlGH.Core.OwnCodeExchangeLaws
public import SymPlGH.Problem.Marked.MarkedSelfDualProbe

/-!
# A regular reference from one paid coordinate code

The original chart and all finite code words use the same native
alphabet. Its self passage fixes the copied columns and has the
physical braid and COPY laws. The finite reference projection
uses the normalized COPY tests in the same exact field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {D : Type} [Fintype D] [DecidableEq D] {side : Bool}

local notation "emb" => P.field.complexEmbedding
local notation "site" => (fun _ : Fin 1 => side)
local notation "two" => (fun _ : Fin 2 => side)
local notation "pair" => Fin.append site site
local notation "emptyWord" => (fun _ : Fin 0 => side)
local notation "Colour" => (Fin l ⊕ Fin r)
local notation "Z" => (emptyPacketChart : Matrix (Fin 0 → Colour) Unit ℂ)

/-- The paid singleton code and the laws of its original self exchange. -/
structure NativePaidRegularSite (R : ResiduePalette P) (side : Bool)
    (J : Matrix (Fin 1 → Colour) D ℂ) (p : D) (V : Matrix (D × D) (D × D) ℂ) where
  diagram : NativeCodeDiagramPlacement R side 1 emb (ordinaryCodeSeed p V)
  chart : (diagram.inclusion 1).submatrix id (oneCodeIndex D).symm = J
  square : (ordinaryCodeSeed p V).exchange * (ordinaryCodeSeed p V).exchange = 1
  braid : SatisfiesAdjacentBraid (ordinaryCodeSeed p V).exchange
  self : (ordinaryCodeSeed p V).exchangeᴴ = (ordinaryCodeSeed p V).exchange
  fixed : ∀ c x, (ordinaryCodeSeed p V).exchange x (fun _ => c) =
    if x = (fun _ => c) then 1 else 0
  natural : SatisfiesCopyNaturality (ordinaryCodeSeed p V).exchange

namespace NativePaidRegularSite

variable {J : Matrix (Fin 1 → Fin l ⊕ Fin r) D ℂ} {p : D} {V : Matrix (D × D) (D × D) ℂ}

/-- The native generators and self braid supply the regular-code laws
on the paid one-site chart, with the same copied point. -/
theorem nonempty_of_paid [Nonempty D]
    (X : NativeProbeExchange R emb site site J J)
    (iso : Jᴴ * J = 1) (real : ∀ x i, star (J x i) = J x i) (p : D)
    (wire : (1 : Matrix D D ℂ) ∈ R.currentCodeMapBank site site 0 0 J J)
    (product : (coordinateCopy (C := D))ᴴ ∈ R.currentCodeMapBank pair site 0 0 (orderedProductChart J J) J)
    (unit : (Matrix.of fun (_ : D) (_ : Unit) => (1 : ℂ)) ∈ R.currentCodeMapBank emptyWord site 0 0 Z J)
    (point : (Matrix.of fun (i : D) (_ : Unit) => if i = p then (1 : ℂ) else 0) ∈
      R.currentCodeMapBank emptyWord site 0 0 Z J)
    (fixed : X.exchange * coordinateCopy (C := D) = coordinateCopy)
    (half_braid : ProbeHalfBraid X.exchange X.exchange X.exchange)
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, emb (conj z) = star (emb z))
    (edge : ∀ i j, emb (P.block i j ^ (M.period-1)) = star (emb (P.block i j)))
    (left : ∀ i j, emb (P.leftFields.get (M.leftLabel i) j) = star (emb (P.leftFields.get i j)))
    (right : ∀ i j, emb (P.rightFields.get (M.rightLabel i) j) = star (emb (P.rightFields.get i j)))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour pair pair)).Finite) :
    Nonempty (NativePaidRegularSite R side J p X.exchange) := by
  have w : pair = two := by funext i; fin_cases i <;> rfl
  have raw : X.exchange ∈ R.currentCodeMapBank two two 0 0 (orderedProductChart J J) (orderedProductChart J J) := by
    let G := X.placement.castWordsAndCurrents w w rfl rfl
    exact ⟨G,X.scale,X.scaleLive,by rw [table_castWordsAndCurrents]; exact X.read⟩
  obtain ⟨A,chart⟩ := NativeCodeDiagramPlacement.exists_ofPaidCoordinateSite
    J iso p X.exchange wire (w ▸ product) unit point raw
  have copy : coordinateCopy (C := D) ∈ R.currentCodeMapBank site pair 0 0 J (orderedProductChart J J) := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      R.currentCodeMapBank_adjoint M edge left right conj compatible product
  have symm := X.self_of_paidCopiedDiagonal iso rfl (reverseDualProbeChart_oneSite J real)
    fixed copy M conj compatible edge left right finite
  let e := twoCodeIndex D
  let S := ordinaryCodeSeed p X.exchange
  have eqSeed : S.exchange = X.exchange.submatrix e e := rfl
  have involution : S.exchange * S.exchange = 1 := by
    rw [eqSeed,Matrix.submatrix_mul_equiv,symm.2,Matrix.submatrix_one_equiv]
  have adjoint : S.exchangeᴴ = S.exchange := by
    rw [eqSeed,Matrix.conjTranspose_submatrix,symm.1]
  have fixes (c : D) (x : Fin 2 → D) : S.exchange x (fun _ => c) =
      if x = (fun _ => c) then 1 else 0 := by
    have col := congrFun (congrFun fixed (e x)) c
    rw [Matrix.mul_apply] at col
    simp only [coordinateCopy,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at col
    have same : e x = (c,c) ↔ x = (fun _ => c) := by
      change e x = e (fun _ => c) ↔ _
      exact e.injective.eq_iff
    change X.exchange (e x) (c,c) = _
    simpa only [same] using col
  have cable := successiveCablePassage_unitary X.exchange X.exchange X.iso X.coiso X.iso X.coiso
  have copyNatural : MatrixPassNatural X.exchange (successiveCablePassage X.exchange X.exchange)
      (coordinateCopy (C := D)) := by
    simpa only [Matrix.conjTranspose_conjTranspose] using X.copyLeft.adjoint cable.2 X.iso
  exact ⟨⟨A,chart,involution,satisfiesAdjacentBraid_of_selfProbeHalfBraid _ half_braid,adjoint,
    fixes,satisfiesCopyNaturality_of_selfProbeCopy _ copyNatural⟩⟩

/-- Relabelling both shores carries the full regular-code site with
its original coefficient laws and unchanged logical cut. -/
def swapShores (A : NativePaidRegularSite R side J p V) :
    NativePaidRegularSite R.transpose (!side) (swapPacketChart J) p V where
  diagram := A.diagram.swapShores
  chart := congrArg swapPacketChart A.chart
  square := A.square
  braid := A.braid
  self := A.self
  fixed := A.fixed
  natural := A.natural

end NativePaidRegularSite
end SymPlGH.TwoSorted
