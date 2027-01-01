module

public import SymPlGH.Evaluation.Frames.FrameAlgebra
public import SymPlGH.Evaluation.Frames.PhysicalLinear

/-!
# The physical pointed regular frame in orthonormal coordinates

See Lemma 13.19.

For a linear physical rule `D` of the literal code category with copy coordinates `B` of the code:
* the realization in copy coordinates preserves traces on the frame words (`physCopy_trace`): the trace
  is read through the cups of the code letter, `μ* η`, realized as the coordinate cups of the copy
  coordinates, one letter at a time (the partial trace over the first letter, `litCupOn_conj`);
* hence the realized pointed regular projection has rank the number of pointed injective tuples
  (`frameProjC_trace`), the squared norm of the realized unit;
* in orthonormal coordinates `κ` of its range (`frameCoord`, of dimension `frameDim`), the realized
  product and unit form a special dagger Frobenius algebra with identity `1` (`frameC_sdf`) whose unit
  functional is the trace of the left regular representation (`frameC_std`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Frames.CodeOpeningCoordinates

open Matrix SymPlGH.Decision.Spaces OrderedCoordinateMatrix SymPlGH.CopyPartition
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Symmetric CopyCoordinates
open scoped Matrix Kronecker

/-- The product of matrices, with the instance of `Matrix`. -/
local notation:70 A:70 " ⬝ " B:71 =>
  @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ _ _ _) A B

section Literal

variable {k : ℕ} (x₀ : Fin k)

local notation "Lit" => ordinary k (CodeGen k) (codeGenRead x₀)
local notation "I[" w "]" => Word.Index (fun _ : Bool => k) w
local notation "M[" X ", " Y "]" => Word.Mat (fun _ : Bool => k) X Y
local notation "ℓ" => (Word.letter true : Word Bool)

/-- The cup of the code letter, `μ* η`. -/
abbrev litCup : M[.empty, .tensor ℓ ℓ] := (codeGenRead x₀ CodeGen.mul)ᴴ ⬝ codeGenRead x₀ CodeGen.unit

/-- The literal cup lies in the literal span. -/
theorem litCup_mem : litCup x₀ ∈ (Lit).homSpan .empty (.tensor ℓ ℓ) :=
  (Lit).comp_mem (given_mem (n := k) (t := codeGenRead x₀) CodeGen.unit)
    ((Lit).adjoint_mem (given_mem (n := k) (t := codeGenRead x₀) CodeGen.mul))

/-- The literal cup is the copy cup on the colours. -/
theorem litCup_eq : litCup x₀ = copyCup (Fin k) := by
  ext ⟨a, b⟩ u
  show ((codeGenRead x₀ CodeGen.mul)ᴴ ⬝ codeGenRead x₀ CodeGen.unit) (a, b) u = _
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · simp [codeGenRead, conjTranspose_apply, copyCup, eq_comm]
  · intro i _ hi
    simp [codeGenRead, conjTranspose_apply, Ne.symm hi]
  · simp

/-- The cup of the code letter on the first factor of `ℓ ⊗ (ℓ ⊗ V)`, read from `V`. -/
abbrev litCupOn (V : Word Bool) : M[V, .tensor ℓ (.tensor ℓ V)] :=
  (ofEquiv (Equiv.prodAssoc I[ℓ] I[ℓ] I[V]) : M[.tensor (.tensor ℓ ℓ) V, .tensor ℓ (.tensor ℓ V)]) ⬝
    ((litCup x₀ ⊗ₖ (1 : M[V, V]) : M[.tensor .empty V, .tensor (.tensor ℓ ℓ) V]) ⬝
      (ofEquiv (Equiv.uniqueProd I[V] Unit) : M[.tensor .empty V, V])ᴴ)

/-- The literal cup beside a word `V` lies in the literal span. -/
theorem litCupOn_mem (V : Word Bool) : litCupOn x₀ V ∈ (Lit).homSpan V (.tensor ℓ (.tensor ℓ V)) :=
  (Lit).comp_mem ((Lit).comp_mem ((Lit).adjoint_mem ((Lit).unitL_mem V))
    ((Lit).tensor_mem (litCup_mem x₀) ((Lit).one_mem V))) ((Lit).assoc_mem ℓ ℓ V)

/-- The literal cup beside a word is the copy cup beside that word. -/
theorem litCupOn_eq (V : Word Bool) : litCupOn x₀ V = copyCupOn (A := Fin k) I[V] := by
  rw [litCupOn, copyCupOn, litCup_eq]

end Literal

namespace CopyCoordinates

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : CodeOpeningInput Φ.passage}
  (B : CopyCoordinates Kin) {k : ℕ} {x₀ : Fin k} (D : PhysicalRule Kin k x₀)

local notation "Lit" => ordinary k (CodeGen k) (codeGenRead x₀)
local notation "I[" w "]" => Word.Index (fun _ : Bool => k) w
local notation "L[" w "]" => Word.Index (fun _ : Bool => B.k) w
local notation "ℓ" => (Word.letter true : Word Bool)

/-- The copy-coordinate realization of the literal multiplication is the coordinate multiplication. -/
theorem physCopy_mul :
    B.physCopy D (codeGenRead x₀ CodeGen.mul) (given_mem (n := k) (t := codeGenRead x₀) CodeGen.mul) =
      (coordinateCopy (C := Fin B.k))ᴴ := by
  rw [← B.coordMul_eq]
  simp only [physCopy]
  rw [D.phys_mul]
  rfl

/-- The copy-coordinate realization of the literal unit is the coordinate unit. -/
theorem physCopy_unit :
    B.physCopy D (codeGenRead x₀ CodeGen.unit) (given_mem (n := k) (t := codeGenRead x₀) CodeGen.unit) =
      Matrix.of fun _ _ => (1 : ℂ) := by
  simp only [physCopy]
  rw [D.phys_unit, B.unit_eq_iota]
  change B.iotaᴴ ⬝ (B.iota ⬝ B.coordUnit) ⬝ (1 : Matrix Unit Unit ℂ) = _
  rw [Matrix.mul_one, ← Matrix.mul_assoc, B.iota_isometry, Matrix.one_mul]
  rfl

/-- The copy-coordinate realization of the literal cup is the copy cup on the code colours. -/
theorem physCopy_litCup : B.physCopy D (litCup x₀) (litCup_mem x₀) = copyCup (Fin B.k) := by
  have hmul := given_mem (n := k) (t := codeGenRead x₀) CodeGen.mul
  have hunit := given_mem (n := k) (t := codeGenRead x₀) CodeGen.unit
  have hmulA : (codeGenRead x₀ CodeGen.mul)ᴴ ∈ (Lit).homSpan ℓ (.tensor ℓ ℓ) := (Lit).adjoint_mem hmul
  have e1 : B.physCopy D (litCup x₀) (litCup_mem x₀) =
      B.physCopy D (codeGenRead x₀ CodeGen.mul)ᴴ hmulA ⬝ B.physCopy D (codeGenRead x₀ CodeGen.unit) hunit :=
    B.physCopy_comp D hunit hmulA
  have e2 : B.physCopy D (codeGenRead x₀ CodeGen.mul)ᴴ hmulA = (B.physCopy D _ hmul)ᴴ := B.physCopy_adjoint D hmul
  rw [e1, e2, physCopy_mul, physCopy_unit]
  ext ⟨a, b⟩ u
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · simp [conjTranspose_apply, coordinateCopy, copyCup, eq_comm]
  · intro i _ hi
    simp [conjTranspose_apply, coordinateCopy, Ne.symm hi]
  · simp

/-- The copy-coordinate realization of the literal cup beside `V` is the copy cup beside `V`. -/
theorem physCopy_litCupOn (V : Word Bool) :
    B.physCopy D (litCupOn x₀ V) (litCupOn_mem x₀ V) = copyCupOn (A := Fin B.k) L[V] := by
  have hA := (Lit).assoc_mem ℓ ℓ V
  have hL := (Lit).unitL_mem V
  have hLa := (Lit).adjoint_mem hL
  have h1 := (Lit).one_mem V
  have hT := (Lit).tensor_mem (litCup_mem x₀) h1
  have hC := (Lit).comp_mem hLa hT
  have e1 : B.physCopy D (litCupOn x₀ V) (litCupOn_mem x₀ V) = B.physCopy D _ hA ⬝ B.physCopy D _ hC :=
    B.physCopy_comp D hC hA
  have e2 : B.physCopy D _ hC = B.physCopy D _ hT ⬝ B.physCopy D _ hLa := B.physCopy_comp D hLa hT
  have e3 : B.physCopy D _ hT = B.physCopy D (litCup x₀) (litCup_mem x₀) ⊗ₖ B.physCopy D _ h1 :=
    B.physCopy_tensor D (litCup_mem x₀) h1
  have e4 : B.physCopy D _ hLa = (B.physCopy D _ hL)ᴴ := B.physCopy_adjoint D hL
  have e5 : B.physCopy D _ hA = ofEquiv (Equiv.prodAssoc L[ℓ] L[ℓ] L[V]) := B.physCopy_assoc D ℓ ℓ V hA
  have e6 : B.physCopy D _ hL = ofEquiv (Equiv.uniqueProd L[V] Unit) := B.physCopy_unitL D V hL
  have e7 : B.physCopy D _ h1 = 1 := B.physCopy_one D V
  rw [e1, e2, e3, e4, e5, e6, e7, physCopy_litCup]
  rfl

/-- **The realization in copy coordinates preserves traces on the frame words.** -/
theorem physCopy_trace (hD : D.IsLinear) : ∀ (n : ℕ) (f : Word.Mat (fun _ => k) (frameLetters n) (frameLetters n))
    (hf : f ∈ (Lit).homSpan (frameLetters n) (frameLetters n)), (B.physCopy D f hf).trace = f.trace
  | 0, f, hf => by
    have ef : f = f () () • (1 : Word.Mat (fun _ => k) .empty .empty) := by
      ext ⟨⟩ ⟨⟩
      simp
    have h1 := (Lit).one_mem .empty
    have e : B.physCopy D f hf = B.physCopy D (f () () • (1 : Word.Mat (fun _ => k) .empty .empty))
        (Submodule.smul_mem _ _ h1) := B.physCopy_congr D ef hf _
    have e2 : B.physCopy D (f () () • (1 : Word.Mat (fun _ => k) .empty .empty)) (Submodule.smul_mem _ _ h1) =
        f () () • B.physCopy D (1 : Word.Mat (fun _ => k) .empty .empty) h1 := by
      simp only [physCopy]
      rw [hD.2 _ _ h1, Matrix.mul_smul, Matrix.smul_mul]
    have e3 : B.physCopy D (1 : Word.Mat (fun _ => k) .empty .empty) h1 = 1 := B.physCopy_one D .empty
    rw [e, e2, e3]
    change ((f () () • (1 : Matrix Unit Unit ℂ)) : Matrix Unit Unit ℂ).trace = (f : Matrix Unit Unit ℂ).trace
    simp only [Matrix.trace, Matrix.diag, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rfl
  | n + 1, f, hf => by
    let V := frameLetters n
    have hf' : f ∈ (Lit).homSpan (.tensor ℓ V) (.tensor ℓ V) := hf
    have hC := litCupOn_mem x₀ V
    have h1 := (Lit).one_mem ℓ
    have hT := (Lit).tensor_mem h1 hf'
    have hTC := (Lit).comp_mem hC hT
    have hCa := (Lit).adjoint_mem hC
    have hP := (Lit).comp_mem hTC hCa
    -- the literal partial trace
    have eLit : (litCupOn x₀ V)ᴴ ⬝ (((1 : Word.Mat (fun _ => k) ℓ ℓ) ⊗ₖ f :
        Word.Mat (fun _ => k) (.tensor ℓ (.tensor ℓ V)) (.tensor ℓ (.tensor ℓ V))) ⬝ litCupOn x₀ V) =
        Matrix.of fun v w => ∑ a, f (a, v) (a, w) := by
      rw [litCupOn_eq]
      exact copyCupOn_conj (A := Fin k) f
    -- the realized partial trace
    have e1 : B.physCopy D _ hP = B.physCopy D _ hCa ⬝ B.physCopy D _ hTC := B.physCopy_comp D hTC hCa
    have e2 : B.physCopy D _ hTC = B.physCopy D _ hT ⬝ B.physCopy D _ hC := B.physCopy_comp D hC hT
    have e3 : B.physCopy D _ hT = B.physCopy D _ h1 ⊗ₖ B.physCopy D f hf' := B.physCopy_tensor D h1 hf'
    have e4 : B.physCopy D _ hCa = (B.physCopy D _ hC)ᴴ := B.physCopy_adjoint D hC
    have e5 : B.physCopy D _ h1 = 1 := B.physCopy_one D ℓ
    have e6 : B.physCopy D _ hC = copyCupOn (A := Fin B.k) L[V] := physCopy_litCupOn B D V
    have ePhys : B.physCopy D _ hP = Matrix.of fun v w => ∑ a, B.physCopy D f hf' (a, v) (a, w) := by
      rw [e1, e2, e3, e4, e5, e6]
      exact copyCupOn_conj (A := Fin B.k) (B.physCopy D f hf')
    have ih := physCopy_trace hD n _ hP
    have hpt : (B.physCopy D f hf').trace = (B.physCopy D _ hP).trace := by
      rw [ePhys]
      exact (trace_partial (A := Fin B.k) (B.physCopy D f hf')).symm
    have ePt : ((litCupOn x₀ V)ᴴ ⬝ (((1 : Word.Mat (fun _ => k) ℓ ℓ) ⊗ₖ f :
        Word.Mat (fun _ => k) (.tensor ℓ (.tensor ℓ V)) (.tensor ℓ (.tensor ℓ V))) ⬝ litCupOn x₀ V)).trace =
        f.trace := by
      rw [eLit]
      exact trace_partial (A := Fin k) f
    exact hpt.trans (ih.trans ePt)

/-! ### The realized pointed regular frame -/

local notation "W[" m "]" => (Word.tensor (Word.letter true) (frameLetters m) : Word Bool)

variable (m : ℕ)

/-- The realized product of the pointed regular frame, in copy coordinates. -/
abbrev frameMulC : Matrix L[W[m]] L[.tensor W[m] W[m]] ℂ :=
  B.physCopy D (litFrameMul x₀ m) (litFrameMul_mem x₀ m)

/-- The realized unit of the pointed regular frame, in copy coordinates. -/
abbrev frameUnitC : Matrix L[W[m]] L[.empty] ℂ := B.physCopy D (litFrameUnit x₀ m) (litFrameUnit_mem x₀ m)

/-- The realized pointed regular projection, in copy coordinates. -/
abbrev frameProjC : Matrix L[W[m]] L[W[m]] ℂ :=
  B.physCopy D (diagonal (litFrameProj x₀ m)) (litFrameProj_mem x₀ m)

/-- The frame multiplication, unit and projection in orthonormal coordinates form a special dagger
    Frobenius algebra. -/
theorem frameC_sdf :
    SpecialDaggerFrobeniusMatrix (B.frameMulC D m) (B.frameUnitC D m) (B.frameProjC D m) :=
  B.physCopy_sdf D _ _ _ (litFrame_sdf x₀ m)

/-- The frame projection in orthonormal coordinates is idempotent. -/
theorem frameProjC_idem : B.frameProjC D m ⬝ B.frameProjC D m = B.frameProjC D m := by
  have hP := litFrameProj_mem x₀ m
  have e1 : B.physCopy D _ ((Lit).comp_mem hP hP) = B.physCopy D _ hP ⬝ B.physCopy D _ hP := B.physCopy_comp D hP hP
  rw [← e1]
  exact B.physCopy_congr D (litFrameProj_idem x₀ m) _ _

/-- The frame projection in orthonormal coordinates is self-adjoint. -/
theorem frameProjC_adjoint : (B.frameProjC D m)ᴴ = B.frameProjC D m := by
  have hP := litFrameProj_mem x₀ m
  have e1 : B.physCopy D _ ((Lit).adjoint_mem hP) = (B.physCopy D _ hP)ᴴ := B.physCopy_adjoint D hP
  rw [← e1]
  exact B.physCopy_congr D (litFrameProj_adjoint x₀ m) _ _

/-- The frame projection absorbs the output of the frame multiplication in orthonormal coordinates. -/
theorem frameProjC_mul_mul : B.frameProjC D m ⬝ B.frameMulC D m = B.frameMulC D m := by
  have hP := litFrameProj_mem x₀ m
  have hm := litFrameMul_mem x₀ m
  have e1 : B.physCopy D _ ((Lit).comp_mem hm hP) = B.physCopy D _ hP ⬝ B.physCopy D _ hm := B.physCopy_comp D hm hP
  rw [← e1]
  exact B.physCopy_congr D (litFrameProj_mul_frameMul x₀ m) _ _

/-- The frame multiplication in orthonormal coordinates absorbs the projection on both inputs. -/
theorem frameMulC_mul_proj :
    B.frameMulC D m ⬝ (B.frameProjC D m ⊗ₖ B.frameProjC D m) = B.frameMulC D m := by
  have hP := litFrameProj_mem x₀ m
  have hm := litFrameMul_mem x₀ m
  have hPP := (Lit).tensor_mem hP hP
  have e1 : B.physCopy D _ ((Lit).comp_mem hPP hm) = B.physCopy D _ hm ⬝ B.physCopy D _ hPP := B.physCopy_comp D hPP hm
  have e2 : B.physCopy D _ hPP = B.physCopy D _ hP ⊗ₖ B.physCopy D _ hP := B.physCopy_tensor D hP hP
  rw [← e2, ← e1]
  exact B.physCopy_congr D (litFrameMul_mul_proj x₀ m) _ _

/-- The frame projection in orthonormal coordinates fixes the frame unit. -/
theorem frameProjC_mul_unit : B.frameProjC D m ⬝ B.frameUnitC D m = B.frameUnitC D m := by
  have hP := litFrameProj_mem x₀ m
  have hu := litFrameUnit_mem x₀ m
  have e1 : B.physCopy D _ ((Lit).comp_mem hu hP) = B.physCopy D _ hP ⬝ B.physCopy D _ hu := B.physCopy_comp D hu hP
  rw [← e1]
  exact B.physCopy_congr D (litFrameProj_mul_unit x₀ m) _ _

/-- **The realized pointed regular projection has rank the number of pointed injective tuples.** -/
theorem frameProjC_trace (hD : D.IsLinear) :
    (B.frameProjC D m).trace = ((k - 1).descFactorial m : ℂ) := by
  have h := B.physCopy_trace D hD (m + 1) (diagonal (litFrameProj x₀ m)) (litFrameProj_mem x₀ m)
  refine h.trans ?_
  rw [← sum_litFrameProj x₀ m]
  exact Matrix.trace_diagonal _

/-- The squared norm of the realized unit is the number of pointed injective tuples. -/
theorem frameUnitC_norm (hD : D.IsLinear) :
    ((B.frameUnitC D m)ᴴ ⬝ B.frameUnitC D m) () () = ((k - 1).descFactorial m : ℂ) := by
  have hu := litFrameUnit_mem x₀ m
  have hA := (Lit).adjoint_mem hu
  have hO := (Lit).one_mem .empty
  have e1 : B.physCopy D _ ((Lit).comp_mem hu hA) = B.physCopy D _ hA ⬝ B.physCopy D _ hu := B.physCopy_comp D hu hA
  have e2 : B.physCopy D _ hA = (B.physCopy D _ hu)ᴴ := B.physCopy_adjoint D hu
  have e3 : B.physCopy D _ ((Lit).comp_mem hu hA) =
      B.physCopy D (((k - 1).descFactorial m : ℂ) • (1 : Word.Mat (fun _ => k) .empty .empty))
        (Submodule.smul_mem _ _ hO) := B.physCopy_congr D (litFrameUnit_gram x₀ m) _ _
  have e4 : B.physCopy D (((k - 1).descFactorial m : ℂ) • (1 : Word.Mat (fun _ => k) .empty .empty))
      (Submodule.smul_mem _ _ hO) = ((k - 1).descFactorial m : ℂ) • B.physCopy D _ hO := by
    simp only [physCopy]
    rw [hD.2 _ _ hO, Matrix.mul_smul, Matrix.smul_mul]
  have e5 : B.physCopy D _ hO = 1 := B.physCopy_one D .empty
  rw [← e2, ← e1, e3, e4, e5]
  simp

/-- Orthonormal coordinates of the range of the realized pointed regular projection. -/
theorem exists_frameCoord :
    ∃ (r : ℕ) (κ : Matrix L[W[m]] (Fin r) ℂ), κᴴ ⬝ κ = 1 ∧ κ ⬝ κᴴ = B.frameProjC D m :=
  hermitianProjection_coordinates _ (B.frameProjC_idem D m) (B.frameProjC_adjoint D m)

/-- The dimension of the realized pointed regular frame. -/
def frameDim : ℕ := Classical.choose (B.exists_frameCoord D m)

/-- **Orthonormal coordinates of the realized pointed regular frame.** -/
def frameCoord : Matrix L[W[m]] (Fin (B.frameDim D m)) ℂ :=
  Classical.choose (Classical.choose_spec (B.exists_frameCoord D m))

/-- The frame coordinates are an isometry. -/
theorem frameCoord_iso : (B.frameCoord D m)ᴴ ⬝ B.frameCoord D m = 1 :=
  (Classical.choose_spec (Classical.choose_spec (B.exists_frameCoord D m))).1

/-- The range projection of the frame coordinates is the frame projection. -/
theorem frameCoord_range : B.frameCoord D m ⬝ (B.frameCoord D m)ᴴ = B.frameProjC D m :=
  (Classical.choose_spec (Classical.choose_spec (B.exists_frameCoord D m))).2

/-- **The realized frame has dimension the number of pointed injective tuples.** -/
theorem frameDim_eq (hD : D.IsLinear) : B.frameDim D m = (k - 1).descFactorial m := by
  have h1 : ((B.frameCoord D m)ᴴ ⬝ B.frameCoord D m).trace = (B.frameDim D m : ℂ) := by
    rw [B.frameCoord_iso D m, Matrix.trace_one, Fintype.card_fin]
  have h2 : ((B.frameCoord D m)ᴴ ⬝ B.frameCoord D m).trace = (B.frameProjC D m).trace := by
    rw [Matrix.trace_mul_comm, B.frameCoord_range D m]
  rw [h2, B.frameProjC_trace D m hD] at h1
  exact_mod_cast h1.symm

/-- The realized product of the pointed regular frame in its orthonormal coordinates. -/
def frameMulCo : Matrix (Fin (B.frameDim D m)) (Fin (B.frameDim D m) × Fin (B.frameDim D m)) ℂ :=
  (B.frameCoord D m)ᴴ ⬝ B.frameMulC D m ⬝ (B.frameCoord D m ⊗ₖ B.frameCoord D m)

/-- The realized unit of the pointed regular frame in its orthonormal coordinates. -/
def frameUnitCo : Matrix (Fin (B.frameDim D m)) Unit ℂ := (B.frameCoord D m)ᴴ ⬝ B.frameUnitC D m

/-- **The realized pointed regular frame is special dagger Frobenius** in its orthonormal
coordinates, with identity `1`. -/
theorem frameCo_sdf : SpecialDaggerFrobeniusMatrix (B.frameMulCo D m) (B.frameUnitCo D m) 1 :=
  specialDaggerFrobeniusMatrix_compress _ _ _ (B.frameC_sdf D m) (B.frameProjC_mul_mul D m)
    (B.frameMulC_mul_proj D m) (B.frameProjC_mul_unit D m) _ (B.frameCoord_iso D m) (B.frameCoord_range D m)

/-- For a linear datum, the squared norm of the frame unit is the falling factorial `(k - 1)(k -
    2)…(k - m)`. -/
theorem frameUnitCo_norm (hD : D.IsLinear) :
    ((B.frameUnitCo D m)ᴴ ⬝ B.frameUnitCo D m) () () = ((k - 1).descFactorial m : ℂ) := by
  rw [frameUnitCo, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (B.frameCoord D m), B.frameCoord_range D m, B.frameProjC_mul_unit D m]
  exact B.frameUnitC_norm D m hD

/-- **The unit functional of the realized frame is the trace of its left regular representation**
(the standard form): the squared norm of the unit is the dimension. -/
theorem frameCo_std (hD : D.IsLinear) (a : Matrix (Fin (B.frameDim D m)) Unit ℂ) :
    ((B.frameUnitCo D m)ᴴ * a) () () = (frobeniusLeftAction (B.frameMulCo D m) a).trace := by
  refine frobeniusUnitValue_eq_leftTrace (B.frameCo_sdf D m) Matrix.conjTranspose_one (Matrix.one_mul _)
    (by rw [Matrix.one_kronecker_one, Matrix.mul_one]) (by rw [Matrix.one_kronecker_one, Matrix.mul_one])
    (Matrix.one_mul _) ?_ a (Matrix.one_mul _)
  rw [Matrix.trace_one, Fintype.card_fin]
  have h := B.frameUnitCo_norm D m hD
  refine h.trans ?_
  rw [B.frameDim_eq D m hD]

end CopyCoordinates

end SymPlGH.Evaluation.Frames.CodeOpeningCoordinates
