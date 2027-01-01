module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutListR
public import SymPlGH.Evaluation.Odd.Record.MergedMapMerges
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The cell-level cut of the copy

The passage of the frame beside a strand (`besideStrand`) and its compatibility with Kronecker factors and isometries,
and the list forms of the presented passage, the realized projection of the lift beside the cell word of a list of
codes, and the projection passed back through the old frame. The merge at the pairs carries the realized projection to
the identity of the lift passed back through the cell word (Lemma 15.17).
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
  Notation.FObjY Notation.LObjY Notation.EActY


section BesideAlgebra

variable {W K K' Xc : Type} [Fintype W] [DecidableEq W] [Fintype K] [DecidableEq K] [Fintype K'] [DecidableEq K']
  [Fintype Xc] [DecidableEq Xc]

/-- **A passage of the frame through a word, beside a strand**: `B ⊗ 1`, reassociated. -/
abbrev besideStrand (Xc : Type) [Fintype Xc] [DecidableEq Xc] {K₁ K₂ : Type} (B : Matrix (W × K₁) (K₂ × W) ℂ) :
    Matrix (W × (K₁ × Xc)) ((K₂ × W) × Xc) ℂ :=
  (B ⊗ₖ (1 : Matrix Xc Xc ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id

/-- The passage beside a strand of `B` followed by `m ⊗ 1` is the passage beside the strand of `B` followed by `(m ⊗
1) ⊗ 1`. -/
theorem besideStrand_kron_right (B : Matrix (W × K') (K' × W) ℂ) (m : Matrix K' K ℂ) :
    besideStrand Xc (B * (m ⊗ₖ (1 : Matrix W W ℂ))) =
      besideStrand Xc B * ((m ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Xc Xc ℂ)) := by
  have k : (B * (m ⊗ₖ (1 : Matrix W W ℂ))) ⊗ₖ (1 : Matrix Xc Xc ℂ) =
      (B ⊗ₖ (1 : Matrix Xc Xc ℂ)) * ((m ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Xc Xc ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  rw [besideStrand, besideStrand, k]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, id]

/-- The passage beside a strand of `(1 ⊗ m) B` is `1 ⊗ (m ⊗ 1)` after the passage beside the strand of `B`. -/
theorem besideStrand_one_kron (m : Matrix K' K ℂ) (B : Matrix (W × K) (K × W) ℂ) :
    besideStrand Xc (((1 : Matrix W W ℂ) ⊗ₖ m) * B) =
      ((1 : Matrix W W ℂ) ⊗ₖ (m ⊗ₖ (1 : Matrix Xc Xc ℂ))) * besideStrand Xc B := by
  have k : (((1 : Matrix W W ℂ) ⊗ₖ m) * B) ⊗ₖ (1 : Matrix Xc Xc ℂ) =
      (((1 : Matrix W W ℂ) ⊗ₖ m) ⊗ₖ (1 : Matrix Xc Xc ℂ)) * (B ⊗ₖ (1 : Matrix Xc Xc ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  have k2 : (((1 : Matrix W W ℂ) ⊗ₖ m) ⊗ₖ (1 : Matrix Xc Xc ℂ)).submatrix (Equiv.prodAssoc W K' Xc).symm
      (Equiv.prodAssoc W K Xc).symm = (1 : Matrix W W ℂ) ⊗ₖ (m ⊗ₖ (1 : Matrix Xc Xc ℂ)) := by
    ext ⟨w, k, z⟩ ⟨w', k', z'⟩
    simp only [Matrix.submatrix_apply, kroneckerMap_apply, Equiv.prodAssoc_symm_apply]
    ring
  rw [besideStrand, besideStrand, k, ← k2, Matrix.submatrix_mul_equiv]

/-- The passage beside a strand of an isometry is an isometry. -/
theorem besideStrand_iso (B : Matrix (W × K) (K × W) ℂ) (h : Bᴴ * B = 1) :
    (besideStrand Xc B)ᴴ * besideStrand Xc B = 1 := by
  rw [besideStrand, conjTranspose_submatrix, Matrix.submatrix_mul_equiv, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, h, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.submatrix_id_id]

/-- The passage beside a strand of a coisometry is a coisometry. -/
theorem besideStrand_coiso (B : Matrix (W × K) (K × W) ℂ) (h : B * Bᴴ = 1) :
    besideStrand Xc B * (besideStrand Xc B)ᴴ = 1 := by
  rw [besideStrand, conjTranspose_submatrix]
  show (B ⊗ₖ (1 : Matrix Xc Xc ℂ)).submatrix (Equiv.prodAssoc W K Xc).symm (Equiv.refl _) *
    (B ⊗ₖ (1 : Matrix Xc Xc ℂ))ᴴ.submatrix (Equiv.refl _) (Equiv.prodAssoc W K Xc).symm = 1
  rw [Matrix.submatrix_mul_equiv, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, h,
    Matrix.one_mul, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- **The merges pass the realized projection**, as matrix algebra: if the passage `A` of the frame with the pairs is
natural for the merge `m` (`A (m ⊗ 1) = (1 ⊗ m) Π`), `A` and `Π` unitary, and `mᴴ` carries the merged map `M` to `f`,
then `(m ⊗ 1)ᴴ` carries `Aᴴ (1 ⊗ M) A` to `Πᴴ (1 ⊗ f) Π`, all beside the strand. -/
theorem merge_conj_algebra (A : Matrix (W × K') (K' × W) ℂ) (Pi : Matrix (W × K) (K × W) ℂ) (m : Matrix K' K ℂ)
    (MM : Matrix (K' × Xc) (K' × Xc) ℂ) (f : Matrix (K × Xc) (K × Xc) ℂ)
    (hAm : A * (m ⊗ₖ (1 : Matrix W W ℂ)) = ((1 : Matrix W W ℂ) ⊗ₖ m) * Pi) (hA : Aᴴ * A = 1) (hPi : Pi * Piᴴ = 1)
    (hM : (m ⊗ₖ (1 : Matrix Xc Xc ℂ))ᴴ * MM = f * (m ⊗ₖ (1 : Matrix Xc Xc ℂ))ᴴ) :
    ((m ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix Xc Xc ℂ)) *
        ((besideStrand Xc A)ᴴ * ((1 : Matrix W W ℂ) ⊗ₖ MM) * besideStrand Xc A) =
      ((besideStrand Xc Pi)ᴴ * ((1 : Matrix W W ℂ) ⊗ₖ f) * besideStrand Xc Pi) *
        ((m ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix Xc Xc ℂ)) := by
  have e1 : besideStrand Xc A * ((m ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Xc Xc ℂ)) =
      ((1 : Matrix W W ℂ) ⊗ₖ (m ⊗ₖ (1 : Matrix Xc Xc ℂ))) * besideStrand Xc Pi := by
    rw [← besideStrand_kron_right, hAm, besideStrand_one_kron]
  have e2 : ((m ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix Xc Xc ℂ)) * (besideStrand Xc A)ᴴ =
      (besideStrand Xc Pi)ᴴ * ((1 : Matrix W W ℂ) ⊗ₖ (m ⊗ₖ (1 : Matrix Xc Xc ℂ))ᴴ) := by
    have h := congrArg conjTranspose e1
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] at h ⊢
    exact h
  have hAi := besideStrand_iso (Xc := Xc) A hA
  have hPc := besideStrand_coiso (Xc := Xc) Pi hPi
  have e3 : ((1 : Matrix W W ℂ) ⊗ₖ (m ⊗ₖ (1 : Matrix Xc Xc ℂ))ᴴ) * besideStrand Xc A =
      besideStrand Xc Pi * ((m ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix Xc Xc ℂ)) := by
    calc ((1 : Matrix W W ℂ) ⊗ₖ (m ⊗ₖ (1 : Matrix Xc Xc ℂ))ᴴ) * besideStrand Xc A
        = besideStrand Xc Pi * ((besideStrand Xc Pi)ᴴ *
            ((1 : Matrix W W ℂ) ⊗ₖ (m ⊗ₖ (1 : Matrix Xc Xc ℂ))ᴴ) * besideStrand Xc A) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPc, Matrix.one_mul]
      _ = besideStrand Xc Pi * (((m ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix Xc Xc ℂ)) * (besideStrand Xc A)ᴴ *
            besideStrand Xc A) := by rw [← e2]
      _ = _ := by rw [Matrix.mul_assoc _ (besideStrand Xc A)ᴴ, hAi, Matrix.mul_one]
  calc ((m ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix Xc Xc ℂ)) *
        ((besideStrand Xc A)ᴴ * ((1 : Matrix W W ℂ) ⊗ₖ MM) * besideStrand Xc A)
      = (besideStrand Xc Pi)ᴴ * (((1 : Matrix W W ℂ) ⊗ₖ (m ⊗ₖ (1 : Matrix Xc Xc ℂ))ᴴ) *
          ((1 : Matrix W W ℂ) ⊗ₖ MM)) * besideStrand Xc A := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e2]; simp only [Matrix.mul_assoc]
    _ = (besideStrand Xc Pi)ᴴ * ((1 : Matrix W W ℂ) ⊗ₖ f) *
          (((1 : Matrix W W ℂ) ⊗ₖ (m ⊗ₖ (1 : Matrix Xc Xc ℂ))ᴴ) * besideStrand Xc A) := by
        rw [← mul_kronecker_mul, Matrix.one_mul, hM, ← Matrix.one_mul (1 : Matrix W W ℂ), mul_kronecker_mul,
          Matrix.one_mul]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [e3]; simp only [Matrix.mul_assoc]

end BesideAlgebra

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



/-- **The passage of a strand through the old frame and the opened codes `ts`, presented** (`Pr_ts`): the old frame,
then the regrouped opened passages of the codes, on the coordinates of the old frame with the pairs beside the cell
word of `ts`. -/
abbrev strandListPresentedPass (A : Detectors.Alpha.AWords (LObjY))
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t) (I t × (Fine.wordTy (YB) ((CBaseY)
        A))) ℂ) (ts : List N.τ) :
    Matrix (Fine.wordTy (YB) ((CBaseY) A) ×
        ((Fin Y.O.k × (Fin ts.length → S.outer.X false × S.outer.X true)) ×
          Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)))
      (((Fin Y.O.k × (Fin ts.length → S.outer.X false × S.outer.X true)) ×
          Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ×
        Fine.wordTy (YB) ((CBaseY) A)) ℂ :=
  (successiveCablePassage
    (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι)
    (((1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY)
        A)) ℂ) ⊗ₖ regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI ts) *
      FrameChain.listPass Q ts * (regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI ts ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY)
          A)) ℂ))ᴴ)).submatrix
    ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _)) ((Equiv.prodAssoc _ _ _).prodCongr (Equiv.refl _))

/-- **The transported cut of a strand beside the cell word of `ts`, passed back through it by the old frame**
(`Π_old,tsᴴ (1 ⊗ f) Π_old,ts`). -/
abbrev strandListOldConj {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (ts : List N.τ) :
    Matrix ((Fin Y.O.k × Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ×
        Fine.wordTy (YB) ((CBaseY) A))
      ((Fin Y.O.k × Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ×
        Fine.wordTy (YB) ((CBaseY) A)) ℂ :=
  (besideStrand (Fine.wordTy (YB) ((CBaseY) A))
      (S.outer.compPass (Fine.wordCar (PcY) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) Y.O.sort Y.O.res.ι))ᴴ *
    ((1 : Matrix (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts))
        (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ℂ) ⊗ₖ (CTY) e) *
    besideStrand (Fine.wordTy (YB) ((CBaseY) A))
      (S.outer.compPass (Fine.wordCar (PcY) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) Y.O.sort Y.O.res.ι)

/-- **The merge at `cs` carries the realized cut of a strand beside the cell word of `ts` to the cut passed back through the cell word by the old frame**: `((m_cs ⊗ 1)ᴴ ⊗ 1) P_R,ts = (Π_oldᴴ (1 ⊗ f) Π_old)
((m_cs ⊗ 1)ᴴ ⊗ 1)`. -/
theorem strandListMerge_presentProj {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (ts : List N.τ) (cs : Fin ts.length → PositionPair S.outer Y.O) :
    ((mergeCoordOn S.outer Y.O ts.length cs ⊗ₖ (1 : Matrix (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t))
        ts)) (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ℂ))ᴴ ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY)
          A)) ℂ)) * strandListPresentProj Y N Sw e ts =
      strandListOldConj Y N Sw e ts *
        ((mergeCoordOn S.outer Y.O ts.length cs ⊗ₖ (1 : Matrix (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY)
          (Sw t)) ts)) (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ℂ))ᴴ ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY)
          A)) ℂ)) := by
  have hE := adjoinedPass_eq_successive S.outer Y.O (Fine.wordCar (PcY) (regroupWord (fun t => (CBaseY) (Sw t)) ts))
    ts.length
  have hAm := adjoinedPass_merge S.outer Y.O (Fine.wordCar (PcY) (regroupWord (fun t => (CBaseY) (Sw t)) ts))
    ts.length cs
  have hA := (adjoinedPass_unitary S.outer Y.O (Fine.wordCar (PcY) (regroupWord (fun t => (CBaseY) (Sw t)) ts))
    ts.length).1
  rw [hE] at hAm hA
  have hPi := (compPass_old_unitary S.outer Y.O (Fine.wordCar (PcY) (regroupWord (fun t => (CBaseY) (Sw t)) ts))).2
  have hM := mergeCoordOn_adjoint_mergedMap S.outer Y.O ts.length cs ((CTY) e)
  exact merge_conj_algebra _ _ _ _ _ hAm hA hPi hM

/-- **The passage of the lift through the old frame and the opened codes `ts`, presented** (`Pr_ts`): the old frame,
then the regrouped opened passages of the codes, on the coordinates of the old frame with the pairs beside the cell
word of `ts`. -/
abbrev listPresentedPass (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t) (I t × (Fine.wordTy (YB) ((CBaseY)
        (cellLiftLetter Y x)))) ℂ) (ts : List N.τ) :
    Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)) ×
        ((Fin Y.O.k × (Fin ts.length → S.outer.X false × S.outer.X true)) ×
          Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)))
      (((Fin Y.O.k × (Fin ts.length → S.outer.X false × S.outer.X true)) ×
          Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ×
        Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ :=
  strandListPresentedPass Y N Sw eI (cellLiftLetter Y x) Q ts

/-- **The transported identity of the lift beside the cell word of `ts`, passed back through it by the old frame**
(`Π_old,tsᴴ (1 ⊗ f) Π_old,ts`). -/
abbrev listOldConj (x : Bool) (ts : List N.τ) :
    Matrix ((Fin Y.O.k × Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ×
        Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
      ((Fin Y.O.k × Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ×
        Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ :=
  strandListOldConj Y N Sw (𝟙 (cellLiftLetter Y x)) ts

/-- **The merge at `cs` carries the realized projection of the lift beside the cell word of `ts` to the identity of
the lift passed back through the cell word by the old frame**: `((m_cs ⊗ 1)ᴴ ⊗ 1) P_R,ts = (Π_oldᴴ (1 ⊗ f) Π_old)
((m_cs ⊗ 1)ᴴ ⊗ 1)`. -/
theorem listMerge_presentProj (x : Bool) (ts : List N.τ) (cs : Fin ts.length → PositionPair S.outer Y.O) :
    ((mergeCoordOn S.outer Y.O ts.length cs ⊗ₖ (1 : Matrix (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t))
        ts)) (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ℂ))ᴴ ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) (Fine.wordTy (YB) ((CBaseY)
          (cellLiftLetter Y x))) ℂ)) * listPresentProj Y N Sw x ts =
      listOldConj Y N Sw x ts *
        ((mergeCoordOn S.outer Y.O ts.length cs ⊗ₖ (1 : Matrix (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY)
          (Sw t)) ts)) (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ℂ))ᴴ ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) (Fine.wordTy (YB) ((CBaseY)
          (cellLiftLetter Y x))) ℂ)) :=
  strandListMerge_presentProj Y N Sw (𝟙 (cellLiftLetter Y x)) ts cs

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
