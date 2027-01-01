module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairMergeRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandRecordCable
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The step merge at the pair of the cell carries the pin reading of the strand to its transported passage
(Lemmas 15.17 and 15.16)

Lemma 15.17 (the codes read at the pair of slots of the cell), Lemma 15.16 (the passage of a lift through a word).

* `RNatCell.stepOne_cellPair_pinRead`: **the adjoint of the step merge at the pair of the cell carries the adjoint of
  the pin reading of the passage of the strand of the vacuum lift `x` through a word `U` (`cellPinRead`), beside the
  old frame, to the adjoint of its transported passage (`cellLetterPass`)**: the reading at the cell of the adjoint
  passage, merged by the pair of the cell, is its transport (`stepOne_cellPair_read`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

section PinReadAlgebra

variable {T Pp T2 At Bt Xc Wu : Type} [Fintype T] [DecidableEq T] [Fintype Pp] [DecidableEq Pp] [Fintype T2]
  [DecidableEq T2] [Fintype At] [DecidableEq At] [Fintype Bt] [DecidableEq Bt] [Fintype Xc] [DecidableEq Xc]
  [Fintype Wu] [DecidableEq Wu]

/-- The merge-read of an adjoint map, read through bijections of the word coordinates (matrix algebra). -/
theorem merge_read_reindex (Sd : Matrix T (T × Pp) ℂ) (pe : T2 ≃ Pp) (e1 : Bt ≃ Xc × Wu) (e2 : At ≃ Wu × Xc)
    (Cr : Matrix (T2 × At) (T2 × Bt) ℂ) (Ct : Matrix (T × At) (T × Bt) ℂ) (Ca : Matrix (T2 × Bt) (T2 × At) ℂ)
    (Ta : Matrix (T × Bt) (T × At) ℂ) (hR : Ca = Crᴴ) (hT : Ta = Ctᴴ)
    (Pin : Matrix ((T2 × Wu) × Xc) (T2 × (Xc × Wu)) ℂ)
    (hPin : Pin = Cr.submatrix ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr e2.symm))
      ((Equiv.refl _).prodCongr e1.symm))
    (L : Matrix ((T × Wu) × Xc) (T × (Xc × Wu)) ℂ)
    (hL : L = Ct.submatrix ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr e2.symm))
      ((Equiv.refl _).prodCongr e1.symm))
    (h : (Sd ⊗ₖ (1 : Matrix Bt Bt ℂ)) * ((1 : Matrix T T ℂ) ⊗ₖ Ca.submatrix (Prod.map pe.symm id)
        (Prod.map pe.symm id)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      Ta * (Sd ⊗ₖ (1 : Matrix At At ℂ))) :
    (Sd ⊗ₖ (1 : Matrix (Xc × Wu) (Xc × Wu) ℂ)) *
        ((1 : Matrix T T ℂ) ⊗ₖ Pinᴴ.submatrix (fun r => (pe.symm r.1.1, (r.1.2, r.2)))
          (fun c => ((pe.symm c.1.1, c.1.2), c.2))).submatrix
          (fun r => (r.1.1, ((r.1.2, r.2.1), r.2.2))) (fun c => (c.1.1, ((c.1.2, c.2.1), c.2.2))) =
      Lᴴ.submatrix id (Equiv.prodAssoc _ _ _).symm * (Sd ⊗ₖ (1 : Matrix (Wu × Xc) (Wu × Xc) ℂ)) := by
  subst hR hT hPin hL
  have hs := congrArg (fun M => M.submatrix (Prod.map id e1.symm) (Prod.map id e2.symm)) h
  simp only at hs
  rw [← Matrix.submatrix_mul_equiv _ _ _ ((Equiv.refl (T × Pp)).prodCongr e1.symm),
    ← Matrix.submatrix_mul_equiv _ _ _ ((Equiv.refl T).prodCongr e2.symm)] at hs
  have k1 : (Sd ⊗ₖ (1 : Matrix Bt Bt ℂ)).submatrix (Prod.map id e1.symm) ((Equiv.refl (T × Pp)).prodCongr e1.symm) =
      Sd ⊗ₖ (1 : Matrix (Xc × Wu) (Xc × Wu) ℂ) := by
    ext ⟨t, v⟩ ⟨⟨a, p⟩, v'⟩
    simp [Matrix.one_apply]
  have k2 : (Sd ⊗ₖ (1 : Matrix At At ℂ)).submatrix ((Equiv.refl T).prodCongr e2.symm) (Prod.map id e2.symm) =
      Sd ⊗ₖ (1 : Matrix (Wu × Xc) (Wu × Xc) ℂ) := by
    ext ⟨t, v⟩ ⟨⟨a, p⟩, v'⟩
    simp [Matrix.one_apply]
  rw [k1, k2] at hs
  refine Eq.trans ?_ (hs.trans ?_) <;> congr 1

end PinReadAlgebra


open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CTY Notation.CBaseY Notation.ExtCY_2
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.CRY Notation.TUPY
  Notation.EActY Notation.EDagY Notation.AWY

end RNatCell

end SymPlGH.Evaluation.Odd.Record
