module

public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyHom
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCable
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStrandTie
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# (C2) at a copy from the frame form of the compressed passage

The transport of the adjoint of a passage is the adjoint of its transport, and for a unitary passage `p` with adjoint
`κ` the product `Kᴴ K` is an idempotent. From these, the range fix of the transported identity at
the cell follows from the
frame form of the compressed passage, and (C2) at the copy `c` follows from the frame form of the
compressed passage alone (Section 15).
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
open scoped Kronecker


namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.CTY Notation.FExtY Notation.FSidesY Notation.FVacY
  Notation.FObjY Notation.LObjY Notation.FAlphY Notation.FEWY

set_option maxHeartbeats 800000 in
/-- The transport of the dagger of a map of words is the conjugate transpose of the transport of the map. -/
theorem copyTransportE_adjoint {u v : FEWY} (φ : u ⟶ v) :
    copyTransportE Y ((ReadWords.dagger _ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one
        Y.O.res)))).adjoint
      φ) = (copyTransportE Y φ)ᴴ := by
  unfold copyTransportE
  rw [← ReadWords.extHom_adjoint]
  exact (congrArg BimCat.mat (Fine.wordTransport_adj _)).trans (BimCat.mat_adj _)

/-- **The transport of the adjoint of the passage of the strand is the adjoint of the transport of the passage.** -/
theorem copyTransport_strandAdj (x : Bool) (U : CopyWords Y) :
    copyTransport Y (copyStrandPassFAdj Y x U) = (copyTransport Y (copyStrandPassF Y x U))ᴴ := by
  have e := (Detectors.Alpha.Realized.realize_adjoint (FAlphY) (copyStrandPassF Y x U).hom).symm
  show copyTransportE Y ((FAlphY).realize (copyStrandPassFAdj Y x U).hom) =
    (copyTransportE Y ((FAlphY).realize (copyStrandPassF Y x U).hom))ᴴ
  exact (congrArg (copyTransportE Y) e).trans (copyTransportE_adjoint Y _)

section CableAlgebra

open scoped ComplexOrder

variable {R S T N : Type} [Fintype R] [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

/-- **A cable that is an isometry on `V` fixes `V` by `Kᴴ K`**: if `G V = Bc K V`, `G` is an isometry on the columns
of `V`, `Bc` is an isometry and `Kᴴ K` is idempotent, then `Kᴴ K V = V`. -/
theorem fix_of_cable_iso (G : Matrix R S ℂ) (Bc : Matrix R T ℂ) (K : Matrix T S ℂ) (V : Matrix S N ℂ)
    (hG : G * V = Bc * K * V) (hiso : (G * V)ᴴ * (G * V) = Vᴴ * V) (hB : Bcᴴ * Bc = 1)
    (hQ2 : Kᴴ * K * (Kᴴ * K) = Kᴴ * K) : Kᴴ * K * V = V := by
  have hQh : (Kᴴ * K)ᴴ = Kᴴ * K := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have h1 : Vᴴ * (Kᴴ * K) * V = Vᴴ * V := by
    rw [← hiso, hG]
    calc Vᴴ * (Kᴴ * K) * V = Vᴴ * Kᴴ * (Bcᴴ * Bc) * K * V := by
          rw [hB]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (Bc * K * V)ᴴ * (Bc * K * V) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
  have e2 : Vᴴ * (Kᴴ * K) * (Kᴴ * K * V) = Vᴴ * (Kᴴ * K) * V := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc Vᴴ (Kᴴ * K) (Kᴴ * K), hQ2]
  have h0 : (V - Kᴴ * K * V)ᴴ * (V - Kᴴ * K * V) = 0 := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, conjTranspose_mul, hQh, e2,
      ← Matrix.mul_assoc Vᴴ (Kᴴ * K) V, h1]
    abel
  have h3 := (Matrix.conjTranspose_mul_self_eq_zero (A := V - Kᴴ * K * V)).mp h0
  exact (sub_eq_zero.mp h3).symm

/-- If `Q = A B` fixes `V` and `A` is idempotent, then `A` fixes `V`. -/
theorem fix_of_factor (A B Q : Matrix S S ℂ) (V : Matrix S N ℂ) (hQ : Q = A * B) (hA : A * A = A)
    (hV : Q * V = V) : A * V = V := by
  rw [← hV, hQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA]

variable {Xc Kc P : Type} [Fintype Xc] [DecidableEq Xc] [Fintype Kc] [DecidableEq Kc] [Fintype P] [DecidableEq P]

/-- **A natural unitary passage preserves the Gram matrix of a map**: if `G (i ⊗ 1) = (1 ⊗ i) cP`, `iᴴ i = D`, `cP`
commutes with `D` beside the strand and `cP` is unitary, then `G (i ⊗ 1)` has the same Gram matrix as `i ⊗ 1`. -/
theorem iso_of_passNatural (G : Matrix (Xc × P) (P × Xc) ℂ) (cP : Matrix (Xc × Kc) (Kc × Xc) ℂ)
    (i : Matrix P Kc ℂ) (D : Matrix Kc Kc ℂ)
    (hA : G * (i ⊗ₖ (1 : Matrix Xc Xc ℂ)) = ((1 : Matrix Xc Xc ℂ) ⊗ₖ i) * cP) (hD : iᴴ * i = D)
    (hM : cP * (D ⊗ₖ (1 : Matrix Xc Xc ℂ)) = ((1 : Matrix Xc Xc ℂ) ⊗ₖ D) * cP) (hu : cPᴴ * cP = 1) :
    (G * (i ⊗ₖ (1 : Matrix Xc Xc ℂ)))ᴴ * (G * (i ⊗ₖ (1 : Matrix Xc Xc ℂ))) =
      (i ⊗ₖ (1 : Matrix Xc Xc ℂ))ᴴ * (i ⊗ₖ (1 : Matrix Xc Xc ℂ)) := by
  rw [hA, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, Matrix.one_mul, hD]
  calc cPᴴ * ((1 : Matrix Xc Xc ℂ) ⊗ₖ iᴴ) * (((1 : Matrix Xc Xc ℂ) ⊗ₖ i) * cP)
      = cPᴴ * (((1 : Matrix Xc Xc ℂ) ⊗ₖ D) * cP) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix Xc Xc ℂ) ⊗ₖ iᴴ), ← mul_kronecker_mul, Matrix.one_mul,
          hD]
    _ = D ⊗ₖ (1 : Matrix Xc Xc ℂ) := by rw [← hM, ← Matrix.mul_assoc, hu, Matrix.one_mul]

end CableAlgebra

section Strand

variable {Wt Xc : Type} [Fintype Wt] [DecidableEq Wt] [Fintype Xc] [DecidableEq Xc]

/-- Maps of words with equal maps of the opened category have equal transports. -/
theorem copyTransport_congr_hom {A B : Detectors.Alpha.AWords (FObjY)} {f g : A ⟶ B} (h : f.hom = g.hom) :
    copyTransport Y f = copyTransport Y g :=
  congrArg (fun k => copyTransportE Y ((Detectors.Alpha.Realized.realize _) k)) h

/-- **`Kᴴ K` for a unitary passage `p` with adjoint `κ`**: read through `copyRowsAt` and `copyColsAt`, the adjoint of
the transport of `κ`, then the transport of `κ`, is the transport of `κ ≫ p`. -/
theorem copyTransport_KadjK (L U : Detectors.Alpha.AWords (FObjY)) (lB : Fine.wordTy (YB) (copyBase Y L) ≃ Xc)
    (eU : Fine.wordTy (YB) (copyBase Y U) ≃ Wt) (p : L ⊗ U ⟶ U ⊗ L) (κ : U ⊗ L ⟶ L ⊗ U)
    (hadj : (copyTransport Y κ)ᴴ = copyTransport Y p) :
    ((copyTransport Y κ).submatrix (copyRowsAt Y L U lB eU) (copyColsAt Y L U lB eU))ᴴ *
      (copyTransport Y κ).submatrix (copyRowsAt Y L U lB eU) (copyColsAt Y L U lB eU) =
    (copyTransport Y (κ ≫ p)).submatrix (copyColsAt Y L U lB eU) (copyColsAt Y L U lB eU) := by
  have hs := Matrix.conjTranspose_submatrix (copyTransport Y κ) (copyRowsAt Y L U lB eU) (copyColsAt Y L U lB eU)
  have hm := copyTransport_mul_submatrix Y p κ (copyColsAt Y L U lB eU) (copyRowsAt Y L U lB eU)
  exact (congrArg (fun M => M * (copyTransport Y κ).submatrix (copyRowsAt Y L U lB eU) (copyColsAt Y L U lB eU))
    (hs.trans (congrArg (fun M => M.submatrix (copyColsAt Y L U lB eU) (copyRowsAt Y L U lB eU)) hadj))).trans hm

/-- **`Kᴴ K` is idempotent** when `κ ≫ p = 1_U ⊗ e` with `e` idempotent. -/
theorem copyTransport_KadjK_idem_of_cut (L U : Detectors.Alpha.AWords (FObjY))
    (lB : Fine.wordTy (YB) (copyBase Y L) ≃ Xc) (eU : Fine.wordTy (YB) (copyBase Y U) ≃ Wt) (p : L ⊗ U ⟶ U ⊗ L)
    (κ : U ⊗ L ⟶ L ⊗ U) (e : L ⟶ L) (hadj : (copyTransport Y κ)ᴴ = copyTransport Y p)
    (hκp : κ ≫ p = @CategoryStruct.id (CopyWords Y) _ U ⊗ₘ e) (he : e ≫ e = e) :
    ((copyTransport Y κ).submatrix (copyRowsAt Y L U lB eU) (copyColsAt Y L U lB eU))ᴴ *
      (copyTransport Y κ).submatrix (copyRowsAt Y L U lB eU) (copyColsAt Y L U lB eU) *
      (((copyTransport Y κ).submatrix (copyRowsAt Y L U lB eU) (copyColsAt Y L U lB eU))ᴴ *
      (copyTransport Y κ).submatrix (copyRowsAt Y L U lB eU) (copyColsAt Y L U lB eU)) =
    ((copyTransport Y κ).submatrix (copyRowsAt Y L U lB eU) (copyColsAt Y L U lB eU))ᴴ *
      (copyTransport Y κ).submatrix (copyRowsAt Y L U lB eU) (copyColsAt Y L U lB eU) := by
  have h1 := copyTransport_KadjK Y L U lB eU p κ hadj
  have hm := copyTransport_mul_submatrix Y (κ ≫ p) (κ ≫ p) (copyColsAt Y L U lB eU) (copyColsAt Y L U lB eU)
  have hh : (κ ≫ p) ≫ (κ ≫ p) = κ ≫ p := by
    rw [hκp, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, he]
  have c1 := copyTransport_congr_hom Y (f := (κ ≫ p) ≫ (κ ≫ p)) (g := κ ≫ p) (congrArg InducedCategory.Hom.hom hh)
  exact (congrArg₂ (· * ·) h1 h1).trans (hm.trans ((congrArg (fun M => M.submatrix
    (copyColsAt Y L U lB eU) (copyColsAt Y L U lB eU)) c1).trans h1.symm))

/-- **`Kᴴ K` is idempotent** when `p ≫ κ = 1`. -/
theorem copyTransport_KadjK_idem (L U : Detectors.Alpha.AWords (FObjY)) (lB : Fine.wordTy (YB) (copyBase Y L) ≃ Xc)
    (eU : Fine.wordTy (YB) (copyBase Y U) ≃ Wt) (p : L ⊗ U ⟶ U ⊗ L) (κ : U ⊗ L ⟶ L ⊗ U)
    (hadj : (copyTransport Y κ)ᴴ = copyTransport Y p) (hpκ : p.hom ≫ κ.hom = 𝟙 _) :
    ((copyTransport Y κ).submatrix (copyRowsAt Y L U lB eU) (copyColsAt Y L U lB eU))ᴴ *
      (copyTransport Y κ).submatrix (copyRowsAt Y L U lB eU) (copyColsAt Y L U lB eU) *
      (((copyTransport Y κ).submatrix (copyRowsAt Y L U lB eU) (copyColsAt Y L U lB eU))ᴴ *
      (copyTransport Y κ).submatrix (copyRowsAt Y L U lB eU) (copyColsAt Y L U lB eU)) =
    ((copyTransport Y κ).submatrix (copyRowsAt Y L U lB eU) (copyColsAt Y L U lB eU))ᴴ *
      (copyTransport Y κ).submatrix (copyRowsAt Y L U lB eU) (copyColsAt Y L U lB eU) := by
  have h1 := copyTransport_KadjK Y L U lB eU p κ hadj
  have hm := copyTransport_mul_submatrix Y (κ ≫ p) (κ ≫ p) (copyColsAt Y L U lB eU) (copyColsAt Y L U lB eU)
  have hh : ((κ ≫ p) ≫ (κ ≫ p)).hom = (κ ≫ p).hom :=
    (Category.assoc _ _ _).trans (congrArg (κ.hom ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ p.hom) hpκ).trans (Category.id_comp _))))
  have c1 := copyTransport_congr_hom Y (f := (κ ≫ p) ≫ (κ ≫ p)) (g := κ ≫ p) hh
  exact (congrArg₂ (· * ·) h1 h1).trans (hm.trans ((congrArg (fun M => M.submatrix
    (copyColsAt Y L U lB eU) (copyColsAt Y L U lB eU)) c1).trans h1.symm))

/-- **The transport of `1_U ⊗ e` on `copyColsAt` is the right rule of the transport of `1_U` after the left rule of
the transport of `e`**, both read on the coordinates of the left rule. -/
theorem copyTransport_tensorCut_cols (L U : Detectors.Alpha.AWords (FObjY)) (e : L ⟶ L) (lB : Fine.wordTy (YB) (copyBase Y L) ≃ Xc)
    (eU : Fine.wordTy (YB) (copyBase Y U) ≃ Wt) :
    (copyTransport Y (@CategoryStruct.id (CopyWords Y) _ U ⊗ₘ e)).submatrix
        (copyColsAt Y L U lB eU) (copyColsAt Y L U lB eU) =
      (Fine.rtensor (copyBase Y L) (copyTransport Y (@CategoryStruct.id (CopyWords Y) _ U))).submatrix (ltensorCoords
          eU lB) (ltensorCoords eU lB) *
        (Fine.ltensor Y.O.res (PcY) (copyBase Y U) (copyTransport Y (e))).submatrix
            (ltensorCoords eU lB)
          (ltensorCoords eU lB) := by
  have h1 := copyTransport_realize_tensorHom' Y (@CategoryStruct.id (CopyWords Y) _ U) (e)
  have hA := (congrArg (fun E' : (Fin Y.O.k × Wt) × Xc ≃ Fin Y.O.k × Fine.wordTy (YB) (copyBase Y (U ⊗ L)) =>
      (copyTransport Y (@CategoryStruct.id (CopyWords Y) _ U ⊗ₘ e)).submatrix E'
          E') (copyColsAt_eq Y L U lB eU)).trans
    (submatrix_trans_equiv (copyTransport Y (@CategoryStruct.id (CopyWords Y) _ U ⊗ₘ e)) (ltensorCoords eU lB)
      ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y U L).symm))
  have h4 := congrArg (fun M : Matrix (Fin Y.O.k × (Fine.wordTy (YB) (copyBase Y U) × Fine.wordTy (YB) (copyBase Y
      L))) (Fin Y.O.k × (Fine.wordTy (YB) (copyBase Y U) × Fine.wordTy (YB) (copyBase Y L))) ℂ => M.submatrix
      (ltensorCoords eU lB) (ltensorCoords eU lB)) h1
  have h5 := Matrix.submatrix_mul_equiv (Fine.rtensor (copyBase Y L) (copyTransport Y (@CategoryStruct.id (CopyWords
      Y) _ U)))
    (Fine.ltensor Y.O.res (PcY) (copyBase Y U) (copyTransport Y (e)))
        (ltensorCoords eU lB) (ltensorCoords eU lB)
    (ltensorCoords eU lB)
  exact hA.trans (h4.trans h5.symm)

/-- **The transport of `1_U ⊗ 1_L` on `copyColsAt` is the right rule of the transport of `1_U` after the left rule of
the transport of `1_L`**, both read on the coordinates of the left rule. -/
theorem copyTransport_idTensor_cols (L U : Detectors.Alpha.AWords (FObjY)) (lB : Fine.wordTy (YB) (copyBase Y L) ≃ Xc)
    (eU : Fine.wordTy (YB) (copyBase Y U) ≃ Wt) :
    (copyTransport Y (@CategoryStruct.id (CopyWords Y) _ U ⊗ₘ @CategoryStruct.id (CopyWords Y) _ L)).submatrix
        (copyColsAt Y L U lB eU) (copyColsAt Y L U lB eU) =
      (Fine.rtensor (copyBase Y L) (copyTransport Y (@CategoryStruct.id (CopyWords Y) _ U))).submatrix (ltensorCoords
          eU lB) (ltensorCoords eU lB) *
        (Fine.ltensor Y.O.res (PcY) (copyBase Y U) (copyTransport Y (@CategoryStruct.id (CopyWords Y) _ L))).submatrix
            (ltensorCoords eU lB)
          (ltensorCoords eU lB) :=
  copyTransport_tensorCut_cols Y L U (@CategoryStruct.id (CopyWords Y) _ L) lB eU

/-- The right rule of the transport of the identity, read on the coordinates of the left rule, is idempotent. -/
theorem copyRtensor_id_idem (L U : Detectors.Alpha.AWords (FObjY)) (lB : Fine.wordTy (YB) (copyBase Y L) ≃ Xc)
    (eU : Fine.wordTy (YB) (copyBase Y U) ≃ Wt) :
    (Fine.rtensor (copyBase Y L) (copyTransport Y (@CategoryStruct.id (CopyWords Y) _ U))).submatrix (ltensorCoords eU
        lB) (ltensorCoords eU lB) *
      (Fine.rtensor (copyBase Y L) (copyTransport Y (@CategoryStruct.id (CopyWords Y) _ U))).submatrix (ltensorCoords
          eU lB) (ltensorCoords eU lB) =
    (Fine.rtensor (copyBase Y L) (copyTransport Y (@CategoryStruct.id (CopyWords Y) _ U))).submatrix (ltensorCoords eU
        lB) (ltensorCoords eU lB) := by
  have h5 := Matrix.submatrix_mul_equiv (Fine.rtensor (copyBase Y L) (copyTransport Y (@CategoryStruct.id (CopyWords
      Y) _ U)))
    (Fine.rtensor (copyBase Y L) (copyTransport Y (@CategoryStruct.id (CopyWords Y) _ U))) (ltensorCoords eU lB)
        (ltensorCoords eU lB)
    (ltensorCoords eU lB)
  have e1 := Fine.rtensor_eq_rtensorMat (copyBase Y L) (copyTransport Y (@CategoryStruct.id (CopyWords Y) _ U))
  have hm := (congrArg₂ (· * ·) e1 e1).trans ((rtensorMat_mul (copyTransport Y (@CategoryStruct.id (CopyWords Y) _ U))
    (copyTransport Y (@CategoryStruct.id (CopyWords Y) _ U))).symm.trans
    ((congrArg (fun M => rtensorMat M (Fine.wordTy (YB) (copyBase Y L)))
      (copyTransport_id_mul Y (@CategoryStruct.id (CopyWords Y) _ U))).trans e1.symm))
  exact h5.trans (congrArg (fun M => M.submatrix (ltensorCoords eU lB) (ltensorCoords eU lB)) hm)

/-- **`κ ≫ p = 1_U ⊗ e` read on `copyColsAt`**: the right rule of the transport of `1_U` after the left rule of the
transport of `e`. -/
theorem copyTransport_comp_cols_cut (L U : Detectors.Alpha.AWords (FObjY)) (lB : Fine.wordTy (YB) (copyBase Y L) ≃ Xc)
    (eU : Fine.wordTy (YB) (copyBase Y U) ≃ Wt) (p : L ⊗ U ⟶ U ⊗ L) (κ : U ⊗ L ⟶ L ⊗ U) (e : L ⟶ L)
    (hκp : (κ ≫ p).hom = (@CategoryStruct.id (CopyWords Y) _ U ⊗ₘ e).hom) :
    (copyTransport Y (κ ≫ p)).submatrix (copyColsAt Y L U lB eU) (copyColsAt Y L U lB eU) =
      (Fine.rtensor (copyBase Y L) (copyTransport Y (@CategoryStruct.id (CopyWords Y) _ U))).submatrix
        (ltensorCoords eU lB) (ltensorCoords eU lB) *
      (Fine.ltensor Y.O.res (PcY) (copyBase Y U) (copyTransport Y (e))).submatrix
        (ltensorCoords eU lB) (ltensorCoords eU lB) := by
  have a : copyTransport Y (κ ≫ p) = copyTransportE Y ((FAlphY).realize (κ ≫ p).hom) := rfl
  have b : copyTransport Y (@CategoryStruct.id (CopyWords Y) _ U ⊗ₘ e) =
      copyTransportE Y ((FAlphY).realize
        (@CategoryStruct.id (CopyWords Y) _ U ⊗ₘ e).hom) := rfl
  have he := congrArg (fun k => copyTransportE Y ((FAlphY).realize k)) hκp
  have c := (a.trans he).trans b.symm
  exact (congrArg (fun M => M.submatrix (copyColsAt Y L U lB eU) (copyColsAt Y L U lB eU)) c).trans
      (copyTransport_tensorCut_cols Y L U e lB eU)

/-- **`κ ≫ p = 1_U ⊗ 1_L` read on `copyColsAt`**: the right rule of the transport of `1_U` after the left rule of the
transport of `1_L`. -/
theorem copyTransport_comp_cols_of (L U : Detectors.Alpha.AWords (FObjY)) (lB : Fine.wordTy (YB) (copyBase Y L) ≃ Xc)
    (eU : Fine.wordTy (YB) (copyBase Y U) ≃ Wt) (p : L ⊗ U ⟶ U ⊗ L) (κ : U ⊗ L ⟶ L ⊗ U)
    (hκp : (κ ≫ p).hom = (@CategoryStruct.id (CopyWords Y) _ U ⊗ₘ @CategoryStruct.id (CopyWords Y) _ L).hom) :
    (copyTransport Y (κ ≫ p)).submatrix (copyColsAt Y L U lB eU) (copyColsAt Y L U lB eU) =
      (Fine.rtensor (copyBase Y L) (copyTransport Y (@CategoryStruct.id (CopyWords Y) _ U))).submatrix
        (ltensorCoords eU lB) (ltensorCoords eU lB) *
      (Fine.ltensor Y.O.res (PcY) (copyBase Y U) (copyTransport Y (@CategoryStruct.id (CopyWords Y) _ L))).submatrix
        (ltensorCoords eU lB) (ltensorCoords eU lB) :=
  copyTransport_comp_cols_cut Y L U lB eU p κ (@CategoryStruct.id (CopyWords Y) _ L) hκp

end Strand

section CopyAlgebra

variable {P K Xc T W : Type} [Fintype P] [DecidableEq P] [Fintype K] [DecidableEq K] [Fintype Xc] [DecidableEq Xc]
  [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W]

/-- The Gram matrix of a merged copy: `((m ⊗ 1)ᴴ i)ᴴ ((m ⊗ 1)ᴴ i) = iᴴ ((m mᴴ) ⊗ 1) i`. -/
theorem copy_gram {A B Kp : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (m : Matrix A B ℂ)
    (i : Matrix (A × W) Kp ℂ) :
    ((m ⊗ₖ (1 : Matrix W W ℂ))ᴴ * i)ᴴ * ((m ⊗ₖ (1 : Matrix W W ℂ))ᴴ * i) =
      iᴴ * ((m * mᴴ) ⊗ₖ (1 : Matrix W W ℂ)) * i := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (m ⊗ₖ _),
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc]

end CopyAlgebra


section Frame

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

end Frame

section CopyLaws

/-! ### The laws of a cut strand at the position pair of the cell -/

/-- The transport of a map `e'` of the carried word of a cut strand, read through its coordinates, is the transport of
the cut of the strand. -/
def CopyCutReads (T : CellCutStrand Y) (e' : T.copyObj ⟶ T.copyObj) : Prop :=
  (copyTransport Y e').submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr (show Fine.wordTy (YB) (copyBase Y T.copyObj) ≃
      Fine.wordTy (YB) ((CBaseY) T.obj) from T.copyCoords).symm)
    ((Equiv.refl (Fin Y.O.k)).prodCongr (show Fine.wordTy (YB) (copyBase Y T.copyObj) ≃
      Fine.wordTy (YB) ((CBaseY) T.obj) from T.copyCoords).symm) = (CTY) T.cut

/-- The passages of the carried word of a cut strand absorb a map `e'` of the word before them. -/
def CopyCutAbsorbs (T : CellCutStrand Y) (e' : T.copyObj ⟶ T.copyObj) : Prop :=
  ∀ U : CopyWords Y, (e' ▷ U) ≫ T.copyPass U = T.copyPass U

/-- The adjoint passages of the carried word of a cut strand. -/
def CopyAdjPasses (T : CellCutStrand Y) : Type :=
  ∀ U : CopyWords Y, U ⊗ T.copyObj ⟶ T.copyObj ⊗ U

/-- The transports of the passages `κ` are the adjoints of the transports of the passages of the carried word. -/
def CopyAdjTransports (T : CellCutStrand Y) (κ : CopyAdjPasses Y T) : Prop :=
  ∀ U : CopyWords Y, copyTransport Y (κ U) = (copyTransport Y (T.copyPass U))ᴴ

/-- **`p p† = 1 ⊗ Ẽ`**: the adjoint passage, then the passage, is `1_U ⊗ e'`. -/
def CopyAdjPassCut (T : CellCutStrand Y) (κ : CopyAdjPasses Y T) (e' : T.copyObj ⟶ T.copyObj) : Prop :=
  ∀ U : CopyWords Y, κ U ≫ T.copyPass U = @CategoryStruct.id (CopyWords Y) _ U ⊗ₘ e'

/-- **`p† p = Ẽ ⊗ 1`**: the passage, then the adjoint passage, is `e' ⊗ 1_U`. -/
def CopyPassAdjCut (T : CellCutStrand Y) (κ : CopyAdjPasses Y T) (e' : T.copyObj ⟶ T.copyObj) : Prop :=
  ∀ U : CopyWords Y, T.copyPass U ≫ κ U = e' ⊗ₘ @CategoryStruct.id (CopyWords Y) _ U

/-- The frame passage through the base word of the carried word of a cut strand reads, through its coordinates, as
the frame passage through the base word of the strand. -/
def CopyFrameReads (T : CellCutStrand Y) : Prop :=
  S.outer.compPass (Fine.wordCar (PcY) (copyBase Y T.copyObj)) Y.O.sort Y.O.res.ι =
    (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) T.obj)) Y.O.sort Y.O.res.ι).submatrix
      ((show Fine.wordTy (YB) (copyBase Y T.copyObj) ≃ Fine.wordTy (YB) ((CBaseY) T.obj) from
        T.copyCoords).prodCongr (Equiv.refl _))
      ((Equiv.refl _).prodCongr (show Fine.wordTy (YB) (copyBase Y T.copyObj) ≃ Fine.wordTy (YB) ((CBaseY) T.obj)
        from T.copyCoords))

/-- **The laws of a cut strand at the position pair of the cell** (Lemmas 15.16 and 15.17), for a cut `e'` of the
carried word and adjoint passages `κ`: `e'` is idempotent, has the transport of the cut of the strand and is absorbed
by the passages; `p p† = 1 ⊗ e'` and `p† p = e' ⊗ 1`; the frame passage of the carried word reads as that of the
strand. -/
structure StrandCopyAdjLaws (T : CellCutStrand Y) (e' : T.copyObj ⟶ T.copyObj) (κ : CopyAdjPasses Y T) : Prop where
  copyCut_idem : e' ≫ e' = e'
  copyCut_reads : CopyCutReads Y T e'
  copyCut_absorbs : CopyCutAbsorbs Y T e'
  copyAdj_transport : CopyAdjTransports Y T κ
  copyAdj_pass : CopyAdjPassCut Y T κ e'
  copyPass_adj : CopyPassAdjCut Y T κ e'
  copyFrame : CopyFrameReads Y T

/-- **The laws of the cut strand of the vacuum lift `x` at the position pair of the cell**: the identity as the cut,
the adjoint passages of the strand of the lift (unitary). -/
theorem vacStrand_copyAdjLaws (x : Bool) :
    StrandCopyAdjLaws Y (vacStrand Y x) (𝟙 (copyLiftLetter Y x)) (copyStrandPassFAdj Y x) := by
  refine ⟨Category.id_comp _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · kernel_exact copyTransport_id_liftLetter Y x
  · intro U
    have he : (𝟙 (copyLiftLetter Y x) ▷ U) ≫ copyStrandPassF Y x U = copyStrandPassF Y x U := by
      rw [MonoidalCategory.id_whiskerRight, Category.id_comp]
    kernel_exact he
  · kernel_exact copyTransport_strandAdj Y x
  · intro U
    kernel_exact (copyStrandPassF_unitary Y x U).trans
      (MonoidalCategory.id_tensorHom_id U (copyLiftLetter Y x)).symm
  · intro U
    kernel_exact (copyStrandPassF_unitary' Y x U).trans
      (MonoidalCategory.id_tensorHom_id (copyLiftLetter Y x) U).symm
  · kernel_exact compPass_copyBase Y (cellPair₀ Y) (FreeMonoidalCategory.of (Sum.inr (Sum.inr x)))

end CopyLaws

end RNatCell

end SymPlGH.Evaluation.Odd.Record
