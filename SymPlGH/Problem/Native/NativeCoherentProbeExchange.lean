module

public import SymPlGH.Core.ProbeExchangeAdjointCopy
public import SymPlGH.Problem.Native.NativeCommonCodeProbe
public import SymPlGH.Problem.Native.NativeAtomReaderNaturality

/-!
# The coherent exchange with the common code

Restrict the original partner cable to the actual common
atom chart and turn its cut. The resulting exchange has both
COPY laws and passes both coordinate units.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical Kronecker

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {probe : Fin b → Bool} {J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "host" => neutralChannelWord side
local notation "B[" v "]" => C.codeAtomProbeChart v
local notation "Id[" X "]" => (1 : Matrix X X ℂ)

private theorem atomChart_unit (vacuum : Atom) :
    B[vacuum] *ᵥ (fun _ => 1) = (C.codeAtomLength vacuum)⁻¹ • entries (Id[I]) := by
  funext p
  simp only [Matrix.mulVec,dotProduct,mul_one,codeAtomProbeChart,Matrix.smul_apply,smul_eq_mul,
    codeAtomMatrix,Matrix.of_apply,← Finset.mul_sum,Pi.smul_apply,entries]
  exact congrArg ((C.codeAtomLength vacuum)⁻¹ * ·) (by
    simpa only [Matrix.sum_apply] using congrFun (congrFun C.split.codeAtom_sum p.1) p.2)

/-- Restricting the partner cable to the common code preserves
its uniform atom vector as the transparent host identity. -/
theorem commonCodeProbe_unit
    (vacuum : Atom) (V : NativeProbePlacement R colour embed side probe J)
    (S : Matrix (Atom×D) (D×Atom) ℂ)
    (slide : ∀ a b, passageBlock V.matrixPassage a b * B[vacuum] = B[vacuum] * passageBlock S a b)
    (probeUnit : ∀ a, ∑ b, passageBlock S a b = 1) :
    ProbeExchangeUnits S := by
  constructor
  · intro u v b
    simpa only [Matrix.sum_apply,passageBlock,Matrix.one_apply] using congrFun (congrFun (probeUnit v) u) b
  · intro u v a
    let B := B[vacuum]
    let eta : Atom → ℂ := fun _ => 1
    have bIso : Bᴴ*B=1 := C.codeAtomProbeChart_isometry vacuum
    have etaRead : B *ᵥ eta = (C.codeAtomLength vacuum)⁻¹ • entries (Id[I]) := C.atomChart_unit vacuum
    have transparent : passageBlock V.matrixPassage v a *ᵥ entries (Id[I]) =
        if v = a then entries (Id[I]) else 0 :=
      mixedProbePassage_transparentIdentity V.passage V.iso V.hermitian_block a v
    have same : B *ᵥ (passageBlock S v a *ᵥ eta) = B *ᵥ (if v = a then eta else 0) := by
      rw [Matrix.mulVec_mulVec,← slide v a,← Matrix.mulVec_mulVec,etaRead,Matrix.mulVec_smul,
        transparent]
      by_cases equal : v = a
      · rw [ite_eq_left equal,ite_eq_left equal,etaRead]
      · rw [ite_eq_right equal,ite_eq_right equal,smul_zero,Matrix.mulVec_zero]
    have action := congrArg (Bᴴ *ᵥ ·) same
    rw [Matrix.mulVec_mulVec (passageBlock S v a *ᵥ eta) Bᴴ B,
      Matrix.mulVec_mulVec (if v = a then eta else 0) Bᴴ B,bIso,Matrix.one_mulVec,Matrix.one_mulVec] at action
    have coeff := congrFun action u
    by_cases equal : v = a <;>
      simpa only [Matrix.mulVec,dotProduct,eta,mul_one,passageBlock,equal,ite_true,ite_false,Pi.zero_apply] using coeff

/-- The designated partner exchange is the adjoint of its
actual matrix cable on the common code, with the coefficient
field and both native cuts unchanged. -/
theorem exists_coherentProbeExchange_of_commonCodeProbe
    (vacuum : Atom) (V : NativeProbePlacement R colour embed side probe J)
    (s : P.field.K)
    (probeOnCode : NativeRestrictedProbe R embed host probe (C.physicalCodeAtomProbeChart vacuum) J s
      (restrictProbePassage B[vacuum] V.matrixPassage))
    (mirror : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (mirror.period-1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m y, embed (P.rightFields.get (mirror.rightLabel m) y) = star (embed (P.rightFields.get m y))) :
    ∃ X : NativeProbeExchange R embed host probe (C.physicalCodeAtomProbeChart vacuum) J,
      X.exchangeᴴ = restrictProbePassage B[vacuum] V.matrixPassage ∧
      ∀ a b, passageBlock V.matrixPassage a b * B[vacuum] = B[vacuum] * passageBlock X.exchangeᴴ a b := by
  let B := B[vacuum]
  let S := restrictProbePassage B V.matrixPassage
  have bIso := C.codeAtomProbeChart_isometry vacuum
  have originalIso := (mixedProbePassage_unitary V.passage V.passage V.iso V.coiso V.iso V.coiso).1
  have slide := restrictProbePassage_block_slide_of_isometry B bIso V.matrixPassage originalIso probeOnCode.iso
  have sameChart : C.carriedAtomProbeChart (Id[I]) vacuum = B := by
    simp only [carriedAtomProbeChart,leftHostMultiplier,Matrix.one_kronecker_one,Matrix.one_mul,B]
  have oneIso : (Id[I])ᴴ * Id[I] = 1 := by simp
  have oneCoiso : Id[I] * (Id[I])ᴴ = 1 := by simp
  have slideCurrent (a b : D) : passageBlock (mixedProbePassage V.passage V.passage) a b *
      C.carriedAtomProbeChart (Id[I]) vacuum = C.carriedAtomProbeChart (Id[I]) vacuum * passageBlock S a b := by
    rw [sameChart]
    exact slide a b
  have action := C.atomActions_natural_of_slides (Id[I]) oneIso oneCoiso vacuum (Equiv.refl Atom)
    (by intro a; simp) V.passage V.coiso V.hermitian_block S S slide slideCurrent
  have two := successiveCarrierPassage_unitary S S probeOnCode.iso probeOnCode.coiso
    probeOnCode.iso probeOnCode.coiso
  have copyCode : MatrixPassNatural (successiveCablePassage Sᴴ Sᴴ) Sᴴ (coordinateCopy (C := Atom))ᴴ := by
    simpa only [successiveCarrierPassage_adjoint] using matrixCarrierNaturality_inverse (successiveCarrierPassage S S) S
      (coordinateCopy (C := Atom))ᴴ action.1 two.2 probeOnCode.iso
  have copyProbe := secondProbeExchange_adjoint_copyNatural S probeOnCode.iso probeOnCode.coiso
    probeOnCode.copyNatural probeOnCode.probeUnit
  have xIso : (Sᴴ)ᴴ * Sᴴ = 1 := by simpa only [Matrix.conjTranspose_conjTranspose] using probeOnCode.coiso
  have xCoiso : Sᴴ * (Sᴴ)ᴴ = 1 := by simpa only [Matrix.conjTranspose_conjTranspose] using probeOnCode.iso
  have reflect (p : Atom×D) (q : D×Atom) : S p q = S q.swap p.swap := by
    have h := congrArg star (probeExchange_reflection Sᴴ xIso xCoiso copyCode copyProbe q p)
    simpa only [Matrix.conjTranspose_apply,star_star] using h
  have units := (C.commonCodeProbe_unit vacuum V S slide probeOnCode.probeUnit).adjoint reflect
  obtain ⟨G,read⟩ := probeOnCode.placement
  let X : NativeProbeExchange R embed host probe (C.physicalCodeAtomProbeChart vacuum) J := {
    exchange := Sᴴ
    iso := xIso
    coiso := xCoiso
    copyLeft := copyCode
    copyRight := copyProbe
    units := units
    placement := G.adjoint mirror
    scale := conj s
    scaleLive := (map_ne_zero conj).mpr probeOnCode.scaleLive
    read := by
      rw [G.table_map_adjoint mirror embed edge left right,read,Matrix.conjTranspose_smul,
        Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,compatible]
      simp only [Matrix.mul_assoc,S,B] }
  have meet : X.exchangeᴴ = S := Matrix.conjTranspose_conjTranspose _
  exact ⟨X,meet,by rw [meet]; exact slide⟩

variable [Nonempty I] [Nonempty D]

/-- The original probe and common code determine a native
exchange with the exact chart slide used by both reader actions. -/
theorem exists_nativeCoherentProbeExchange
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    (vacuum : Atom) (V : NativeProbePlacement R colour embed side probe J)
    (wire : MarkedRectangularOperator R (fun _ : Fin 1 => side) (fun _ : Fin 1 => side) 0 0)
    (t : P.field.K) (tLive : t ≠ 0)
    (identity : ∀ i j : I, wire.table (singleHostNumbering colour i) (singleHostNumbering colour j) =
      if i = j then t else 0)
    (mirror : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, P.block x y ^ (mirror.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (mirror.rightLabel m) y = conj (P.rightFields.get m y)) :
    ∃ X : NativeProbeExchange R embed host probe (C.physicalCodeAtomProbeChart vacuum) J,
      X.exchangeᴴ = restrictProbePassage B[vacuum] V.matrixPassage ∧
      ∀ a b, passageBlock V.matrixPassage a b * B[vacuum] = B[vacuum] * passageBlock X.exchangeᴴ a b := by
  obtain ⟨s,probeOnCode⟩ := C.exists_nativeCommonCodeProbe complete finite vacuum V wire t tLive identity
    mirror conj compatible edge left right
  have e (x y) := (congrArg embed (edge x y)).trans (compatible (P.block x y))
  have l (m x) := (congrArg embed (left m x)).trans (compatible (P.leftFields.get m x))
  have r (m y) := (congrArg embed (right m y)).trans (compatible (P.rightFields.get m y))
  exact C.exists_coherentProbeExchange_of_commonCodeProbe vacuum V s probeOnCode mirror conj compatible e l r

end SymPlGH.TwoSorted.NativeUniformCodeModel
