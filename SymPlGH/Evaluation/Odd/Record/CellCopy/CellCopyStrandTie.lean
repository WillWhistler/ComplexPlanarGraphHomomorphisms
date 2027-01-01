module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyTie
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The cell-level tie of the passage of the lift at a copy, after `V` (Section 15)

Section 15 (`c_(Y,X) c_(X,Y) = 1`), Lemmas 15.16 and 15.17.

* `copyTransport_tieOf`, `copyTransport_tie_bridge`: the transported tie from a tie of maps of words, the second
  with the tie given at an equal map of words and equal coordinates;
* `copyAgreeV_at`, `copyCut_tieV`, `strandCopy_tieV`: the same for `1_U ⊗ e`, for a passage `p` with `κ ≫ p = 1 ⊗ e`,
  and at the copy of a strand with the transported projection `strandCopyProj e`;
* `copyAgreeV_id_at`: the transport of `1_U ⊗ 1_L` read on `copyColsAt`, after a matrix `V` fixed by the right rule
  of the transport of `1_U`;
* `copyStrand_tieV`: the passage of the strand of the vacuum lift after its adjoint, after `V`;
* `cellCopy_tieV`: **the premise `hKV`**, `L K V = cellCopyProj x V` at the word of the new points at `c`.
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
  Notation.FObjY Notation.LObjY

/-- **The transported tie** (Section 15): if `κ ≫ p = φ` and the transport of `φ`, read through `eA`, agrees with `E`
after `M`, then so does the transport of `p` after that of `κ`. The objects are words over the alphabet of all the
shores. -/
theorem copyTransport_tieOf {A B : Detectors.Alpha.AWords (FObjY)} {I J Z : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (p : B ⟶ A) (κ : A ⟶ B) (φ : A ⟶ A)
    (eA : I ≃ Fin Y.O.k × Fine.wordTy (YB) (copyBase Y A)) (eB : J ≃ Fin Y.O.k × Fine.wordTy (YB) (copyBase Y B))
    (M : Matrix I Z ℂ) (E : Matrix I I ℂ) (hT : κ ≫ p = φ) (hP : (copyTransport Y φ).submatrix eA eA * M = E * M) :
    (copyTransport Y p).submatrix eA eB * (copyTransport Y κ).submatrix eB eA * M = E * M := by
  have h1 := copyTransport_mul_submatrix Y p κ eA eB
  have h2 : (copyTransport Y (κ ≫ p)).submatrix eA eA = (copyTransport Y φ).submatrix eA eA := by
    rw [hT]
  rw [h1, h2]
  exact hP


/-- **The transported tie, with the tie given at an equal map of words** (Section 15): as `copyTransport_tieOf`, with
`κ ≫ p` equal to `φ'` and the coordinates `eA` equal to `eA'`. -/
theorem copyTransport_tie_bridge {A A' B : Detectors.Alpha.AWords (FObjY)} {I J Z : Type} [Fintype I]
    [DecidableEq I] [Fintype J] [DecidableEq J] (p : B ⟶ A) (κ : A ⟶ B) (φ' : A' ⟶ A') (h : A = A')
    (hφ : HEq (κ ≫ p) φ') (eA : I ≃ Fin Y.O.k × Fine.wordTy (YB) (copyBase Y A))
    (eA' : I ≃ Fin Y.O.k × Fine.wordTy (YB) (copyBase Y A')) (he : HEq eA eA')
    (eB : J ≃ Fin Y.O.k × Fine.wordTy (YB) (copyBase Y B)) (M : Matrix I Z ℂ) (E : Matrix I I ℂ)
    (hP : (copyTransport Y φ').submatrix eA' eA' * M = E * M) :
    (copyTransport Y p).submatrix eA eB * (copyTransport Y κ).submatrix eB eA * M = E * M := by
  subst h
  cases eq_of_heq hφ
  cases eq_of_heq he
  exact copyTransport_tieOf Y p κ (κ ≫ p) eA eB M E rfl hP


section Generic

variable {Wt Xc Z : Type} [Fintype Wt] [DecidableEq Wt] [Fintype Xc] [DecidableEq Xc]

/-- **The transport of `1_U ⊗ e` on the coordinates `copyColsAt`, after `V`** (Section 15): it is
`(Π ⊗ 1)ᴴ (1 ⊗ G) (Π ⊗ 1)` after `V`, when the frame passage through the base word of `U` reads as `Π`, the
transport of the map `e` of `L` reads as `G`, and the right rule of the transport of the identity of `U` fixes
`V`. -/
theorem copyAgreeV_at (L U : CopyWords Y) (e : L ⟶ L) (lB : Fine.wordTy (YB) (copyBase Y L) ≃ Xc)
    (eU : Fine.wordTy (YB) (copyBase Y U) ≃ Wt) (Pi : Matrix (Wt × Fin Y.O.k) (Fin Y.O.k × Wt) ℂ)
    (G : Matrix (Fin Y.O.k × Xc) (Fin Y.O.k × Xc) ℂ) (V : Matrix ((Fin Y.O.k × Wt) × Xc) Z ℂ)
    (hPi : (S.outer.compPass (Fine.wordCar (PcY) (copyBase Y U)) Y.O.sort Y.O.res.ι).submatrix
      (eU.symm.prodCongr (Equiv.refl (Fin Y.O.k))) ((Equiv.refl (Fin Y.O.k)).prodCongr eU.symm) = Pi)
    (hX : (copyTransport Y e).submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr lB.symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr lB.symm) = G)
    (hRV : (Fine.rtensor (copyBase Y L) (copyTransport Y (𝟙 U))).submatrix
      (ltensorCoords eU lB) (ltensorCoords eU lB) * V = V) :
    (copyTransport Y (𝟙 U ⊗ₘ e)).submatrix (copyColsAt Y L U lB eU) (copyColsAt Y L U lB eU) * V =
      (Codes.FrameChain.passBeside Pi Xc)ᴴ * ((1 : Matrix Wt Wt ℂ) ⊗ₖ G) * Codes.FrameChain.passBeside Pi Xc * V := by
  have h1 := copyTransport_realize_tensorHom Y (𝟙 U) e
  have hL := ltensorMat_submatrix_coords
    (S.outer.compPass (Fine.wordCar (PcY) (copyBase Y U)) Y.O.sort Y.O.res.ι) (copyTransport Y e) eU lB Pi G
    hPi hX
  have hL' := ltensor_eq_ltensorMat Y (copyBase Y U) (copyTransport Y e)
  have hA := (congrArg (fun E' : (Fin Y.O.k × Wt) × Xc ≃ Fin Y.O.k × Fine.wordTy (YB) (copyBase Y (U ⊗ L)) =>
      (copyTransport Y (𝟙 U ⊗ₘ e)).submatrix E' E') (copyColsAt_eq Y L U lB eU)).trans
    (submatrix_trans_equiv (copyTransport Y (𝟙 U ⊗ₘ e)) (ltensorCoords eU lB)
      ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y U L).symm))
  have h4 := congrArg (fun M : Matrix (Fin Y.O.k × (Fine.wordTy (YB) (copyBase Y U) × Fine.wordTy (YB) (copyBase Y
      L))) (Fin Y.O.k × (Fine.wordTy (YB) (copyBase Y U) × Fine.wordTy (YB) (copyBase Y L))) ℂ => M.submatrix
      (ltensorCoords eU lB) (ltensorCoords eU lB)) h1
  have h5 := Matrix.submatrix_mul_equiv (Fine.ltensor Y.O.res (PcY) (copyBase Y U) (copyTransport Y e))
    (Fine.rtensor (copyBase Y L) (copyTransport Y (𝟙 U))) (ltensorCoords eU lB) (ltensorCoords eU lB)
    (ltensorCoords eU lB)
  have hX1 := hA.trans (h4.trans h5.symm)
  have hL1 := (congrArg (fun M : Matrix (Fin Y.O.k × (Fine.wordTy (YB) (copyBase Y U) × Fine.wordTy (YB) (copyBase Y
      L))) (Fin Y.O.k × (Fine.wordTy (YB) (copyBase Y U) × Fine.wordTy (YB) (copyBase Y L))) ℂ => M.submatrix
      (ltensorCoords eU lB) (ltensorCoords eU lB))
    hL').trans hL
  refine (congrArg (· * V) hX1).trans ((Matrix.mul_assoc _ _ _).trans ?_)
  refine (congrArg (_ * ·) hRV).trans ?_
  exact congrArg (· * V) hL1

/-- **The transport of `1_U ⊗ 1_L` on the coordinates `copyColsAt`, after `V`** (Section 15): it is
`(Π ⊗ 1)ᴴ (1 ⊗ G) (Π ⊗ 1)` after `V`, when the frame passage through the base word of `U` reads as `Π`, the
transport of the identity of `L` reads as `G`, and the right rule of the transport of the identity of `U` fixes
`V`. -/
theorem copyAgreeV_id_at (L U : CopyWords Y) (lB : Fine.wordTy (YB) (copyBase Y L) ≃ Xc)
    (eU : Fine.wordTy (YB) (copyBase Y U) ≃ Wt) (Pi : Matrix (Wt × Fin Y.O.k) (Fin Y.O.k × Wt) ℂ)
    (G : Matrix (Fin Y.O.k × Xc) (Fin Y.O.k × Xc) ℂ) (V : Matrix ((Fin Y.O.k × Wt) × Xc) Z ℂ)
    (hPi : (S.outer.compPass (Fine.wordCar (PcY) (copyBase Y U)) Y.O.sort Y.O.res.ι).submatrix
      (eU.symm.prodCongr (Equiv.refl (Fin Y.O.k))) ((Equiv.refl (Fin Y.O.k)).prodCongr eU.symm) = Pi)
    (hX : (copyTransport Y (𝟙 L)).submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr lB.symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr lB.symm) = G)
    (hRV : (Fine.rtensor (copyBase Y L) (copyTransport Y (𝟙 U))).submatrix
      (ltensorCoords eU lB) (ltensorCoords eU lB) * V = V) :
    (copyTransport Y (𝟙 U ⊗ₘ 𝟙 L)).submatrix (copyColsAt Y L U lB eU) (copyColsAt Y L U lB eU) * V =
      (Codes.FrameChain.passBeside Pi Xc)ᴴ * ((1 : Matrix Wt Wt ℂ) ⊗ₖ G) * Codes.FrameChain.passBeside Pi Xc * V :=
  copyAgreeV_at Y L U (𝟙 L) lB eU Pi G V hPi hX hRV

/-- **The tie of a passage `p` of a word `L` through `U` after `V`** (Section 15): if its adjoint `κ`, then `p`, is
`1_U ⊗ e`, the transported passage after its transported adjoint is `(Π ⊗ 1)ᴴ (1 ⊗ G) (Π ⊗ 1)` after `V`, `G` the
transport of `e`. -/
theorem copyCut_tieV (L U : CopyWords Y) (p : L ⊗ U ⟶ U ⊗ L) (κ : U ⊗ L ⟶ L ⊗ U) (e : L ⟶ L)
    (hκp : κ ≫ p = @CategoryStruct.id (CopyWords Y) _ U ⊗ₘ e) (lB : Fine.wordTy (YB) (copyBase Y L) ≃ Xc)
    (eU : Fine.wordTy (YB) (copyBase Y U) ≃ Wt) (Pi : Matrix (Wt × Fin Y.O.k) (Fin Y.O.k × Wt) ℂ)
    (G : Matrix (Fin Y.O.k × Xc) (Fin Y.O.k × Xc) ℂ) (V : Matrix ((Fin Y.O.k × Wt) × Xc) Z ℂ)
    (hPi : (S.outer.compPass (Fine.wordCar (PcY) (copyBase Y U)) Y.O.sort Y.O.res.ι).submatrix
      (eU.symm.prodCongr (Equiv.refl (Fin Y.O.k))) ((Equiv.refl (Fin Y.O.k)).prodCongr eU.symm) = Pi)
    (hX : (copyTransport Y e).submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr lB.symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr lB.symm) = G)
    (hRV : (Fine.rtensor (copyBase Y L)
      (copyTransport Y (@CategoryStruct.id (CopyWords Y) _ U))).submatrix (ltensorCoords eU lB) (ltensorCoords eU lB)
      * V = V) :
    (copyTransport Y p).submatrix (copyColsAt Y L U lB eU) (copyRowsAt Y L U lB eU) *
      (copyTransport Y κ).submatrix (copyRowsAt Y L U lB eU) (copyColsAt Y L U lB eU) * V =
      (Codes.FrameChain.passBeside Pi Xc)ᴴ * ((1 : Matrix Wt Wt ℂ) ⊗ₖ G) * Codes.FrameChain.passBeside Pi Xc * V :=
  copyTransport_tie_bridge Y p κ (@CategoryStruct.id (CopyWords Y) _ U ⊗ₘ e) rfl (heq_of_eq hκp)
    (copyColsAt Y L U lB eU) (copyColsAt Y L U lB eU) HEq.rfl (copyRowsAt Y L U lB eU) V _
    (copyAgreeV_at Y L U e lB eU Pi G V hPi hX hRV)

/-- **The tie of the passage of the strand of the vacuum lift `x` after `V`** (Section 15): the transported
passage of the strand through `U` after its transported adjoint is `(Π ⊗ 1)ᴴ (1 ⊗ G) (Π ⊗ 1)` after `V`. -/
theorem copyStrand_tieV (x : Bool) (U : CopyWords Y) (lB : Fine.wordTy (YB) (copyBase Y (copyLiftLetter Y x)) ≃ Xc)
    (eU : Fine.wordTy (YB) (copyBase Y U) ≃ Wt) (Pi : Matrix (Wt × Fin Y.O.k) (Fin Y.O.k × Wt) ℂ)
    (G : Matrix (Fin Y.O.k × Xc) (Fin Y.O.k × Xc) ℂ) (V : Matrix ((Fin Y.O.k × Wt) × Xc) Z ℂ)
    (hPi : (S.outer.compPass (Fine.wordCar (PcY) (copyBase Y U)) Y.O.sort Y.O.res.ι).submatrix
      (eU.symm.prodCongr (Equiv.refl (Fin Y.O.k))) ((Equiv.refl (Fin Y.O.k)).prodCongr eU.symm) = Pi)
    (hX : (copyTransport Y (@CategoryStruct.id (CopyWords Y) _ (copyLiftLetter Y x))).submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr lB.symm) ((Equiv.refl (Fin Y.O.k)).prodCongr lB.symm) = G)
    (hRV : (Fine.rtensor (copyBase Y (copyLiftLetter Y x))
      (copyTransport Y (@CategoryStruct.id (CopyWords Y) _ U))).submatrix (ltensorCoords eU lB) (ltensorCoords eU lB)
      * V = V) :
    (copyTransport Y (copyStrandPassF Y x U)).submatrix
        (copyColsAt Y (copyLiftLetter Y x) U lB eU) (copyRowsAt Y (copyLiftLetter Y x) U lB eU) *
      (copyTransport Y (copyStrandPassFAdj Y x U)).submatrix
        (copyRowsAt Y (copyLiftLetter Y x) U lB eU) (copyColsAt Y (copyLiftLetter Y x) U lB eU) * V =
      (Codes.FrameChain.passBeside Pi Xc)ᴴ * ((1 : Matrix Wt Wt ℂ) ⊗ₖ G) * Codes.FrameChain.passBeside Pi Xc * V :=
  copyTransport_tie_bridge Y (copyStrandPassF Y x U) (copyStrandPassFAdj Y x U)
    (@CategoryStruct.id (CopyWords Y) _ U ⊗ₘ @CategoryStruct.id (CopyWords Y) _ (copyLiftLetter Y x)) rfl
    (heq_of_eq ((copyStrandPassFAdj_tensor_id Y x U).trans rfl))
    (copyColsAt Y (copyLiftLetter Y x) U lB eU) (copyColsAt Y (copyLiftLetter Y x) U lB eU) HEq.rfl
    (copyRowsAt Y (copyLiftLetter Y x) U lB eU) V _
    (copyAgreeV_id_at Y (copyLiftLetter Y x) U lB eU Pi G V hPi hX hRV)

end Generic

section Frame

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable (N : FrobNewCodes S) {Cd : N.family.Coords}
  (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool)))

/-- The transported projection of the cut `e` of a strand at a copy, written out. -/
theorem strandCopyProj_eq_beside {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) :
    strandCopyProj Y N Sw e =
    (FrameChain.passBeside (S.outer.compPass (Fine.wordCar (PcY)
      (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) Y.O.sort Y.O.res.ι)
      (Fine.wordTy (YB) ((CBaseY) A)))ᴴ *
    ((1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
      (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ) ⊗ₖ
      (CTY) e) *
    FrameChain.passBeside (S.outer.compPass (Fine.wordCar (PcY)
      (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) Y.O.sort Y.O.res.ι)
      (Fine.wordTy (YB) ((CBaseY) A)) := rfl

/-- **The cell-level tie `hKV` of the copy of a strand at the pairs `c`** (Section 15): the transported passage `p`
of the word `Z` of a strand `A` through the word of the new points at `c`, after the transported adjoint passage `κ`
(with `κ ≫ p = 1 ⊗ e'`), is the transported projection `strandCopyProj e` after `V`, when the transport of `e'` is
that of `e` (`hX`) and the right rule of the transport of the identity of the word fixes `V` (`hRV`). -/
theorem strandCopy_tieV {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A)) (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z)
    (κ : ∀ U, U ⊗ Z ⟶ Z ⊗ U) (e' : Z ⟶ Z)
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (hκp : κ (copyCellWord Y Sw (newPairs Y N c)) ≫ p (copyCellWord Y Sw (newPairs Y N c)) =
      @CategoryStruct.id (CopyWords Y) _ (copyCellWord Y Sw (newPairs Y N c)) ⊗ₘ e') {Z' : Type}
    (V : Matrix ((Fin Y.O.k × Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd
      (fun t => (CBaseY) (Sw t)))) × Fine.wordTy (YB) ((CBaseY) A)) Z' ℂ)
    (hX : (copyTransport Y e').submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm) = (CTY) e)
    (hRV : (Fine.rtensor (copyBase Y Z)
      (copyTransport Y (@CategoryStruct.id (CopyWords Y) _ (copyCellWord Y Sw (newPairs Y N c))))).submatrix
      (ltensorCoords (cellCopyEquiv Y N Sw c) eZ) (ltensorCoords (cellCopyEquiv Y N Sw c) eZ) * V = V) :
    strandLetterPassAt Y N Sw A Z eZ p c *
      (copyTransport Y (κ (copyCellWord Y Sw (newPairs Y N c)))).submatrix
        (copyRowsAt Y Z (copyCellWord Y Sw (newPairs Y N c)) eZ (cellCopyEquiv Y N Sw c))
        (copyColsAt Y Z (copyCellWord Y Sw (newPairs Y N c)) eZ (cellCopyEquiv Y N Sw c)) * V =
      strandCopyProj Y N Sw e * V := by
  have h1 := strandLetterPassAt_eq_at Y N Sw A Z eZ p c
  have h2 := copyCut_tieV Y Z (copyCellWord Y Sw (newPairs Y N c)) (p _) (κ _) e' hκp eZ (cellCopyEquiv Y N Sw c)
    (S.outer.compPass (Fine.wordCar (PcY) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
      Y.O.sort Y.O.res.ι) ((CTY) e) V (cellCopy_compPass_read Y N Sw c) hX hRV
  rw [h1, strandCopyProj_eq_beside]
  kernel_exact h2

/-- The transported projection of the lift at a copy, written out. -/
theorem cellCopyProj_eq_beside (x : Bool) :
    cellCopyProj Y N Sw x =
    (FrameChain.passBeside (S.outer.compPass (Fine.wordCar (PcY)
      (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) Y.O.sort Y.O.res.ι)
      (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))))ᴴ *
    ((1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
      (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ) ⊗ₖ
      (CTY) (𝟙 (cellLiftLetter Y x))) *
    FrameChain.passBeside (S.outer.compPass (Fine.wordCar (PcY)
      (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) Y.O.sort Y.O.res.ι)
      (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) := rfl

/-- **The cell-level tie `hKV` of the copy at the pairs `c`** (Section 15): the transported
passage of the lift `x` through the word of the new points at `c`, after the transported adjoint passage `K`, is the
transported projection `cellCopyProj x` after `V`, when the transport of the identity of the lift is that of the
cell (`hX`) and the right rule of the transport of the identity of the word fixes `V` (`hRV`). -/
theorem cellCopy_tieV (x : Bool) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) {Z : Type}
    (V : Matrix ((Fin Y.O.k × Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd
      (fun t => (CBaseY) (Sw t)))) × Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) Z ℂ)
    (hX : (copyTransport Y (@CategoryStruct.id (CopyWords Y) _ (copyLiftLetter Y x))).submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr (liftBaseEquiv Y x).symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr (liftBaseEquiv Y x).symm) = (CTY) (𝟙 (cellLiftLetter Y x)))
    (hRV : (Fine.rtensor (copyBase Y (copyLiftLetter Y x))
      (copyTransport Y (@CategoryStruct.id (CopyWords Y) _ (copyCellWord Y Sw (newPairs Y N c))))).submatrix
      (ltensorCoords (cellCopyEquiv Y N Sw c) (liftBaseEquiv Y x))
      (ltensorCoords (cellCopyEquiv Y N Sw c) (liftBaseEquiv Y x)) * V = V) :
    cellCopyLetterPass Y N Sw x c *
      (copyTransport Y (copyStrandPassFAdj Y x (copyCellWord Y Sw (newPairs Y N c)))).submatrix
        (copyRowsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (newPairs Y N c)) (liftBaseEquiv Y x)
          (cellCopyEquiv Y N Sw c))
        (copyColsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (newPairs Y N c)) (liftBaseEquiv Y x)
          (cellCopyEquiv Y N Sw c)) * V = cellCopyProj Y N Sw x * V :=
  (congrArg (fun A => A * (copyTransport Y (copyStrandPassFAdj Y x (copyCellWord Y Sw (newPairs Y N c)))).submatrix
        (copyRowsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (newPairs Y N c)) (liftBaseEquiv Y x)
          (cellCopyEquiv Y N Sw c))
        (copyColsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (newPairs Y N c)) (liftBaseEquiv Y x)
          (cellCopyEquiv Y N Sw c)) * V) (cellCopyLetterPass_eq_at Y N Sw x c)).trans
    ((copyStrand_tieV Y x (copyCellWord Y Sw (newPairs Y N c)) (liftBaseEquiv Y x) (cellCopyEquiv Y N Sw c) _ _ V
      (cellCopy_compPass_read Y N Sw c) hX hRV).trans (congrArg (· * V) (cellCopyProj_eq_beside Y N Sw x).symm))

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
