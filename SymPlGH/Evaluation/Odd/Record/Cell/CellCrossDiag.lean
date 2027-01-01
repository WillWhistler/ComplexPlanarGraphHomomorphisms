module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedSubCodeCable
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsLeftDiag
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellCodes

/-!
# The cross laws of the codes of a cell with the comparison codes on their sub-codes (Section 15)

Lemma 15.17 (the opening of a code is one copy: the sum over the position pairs of its
transported lifts), Lemma 15.16.

`cellCrossLaws_diag`: when the codes of the cell at the sorts (`sortsLeft`) have the cross laws, the codes with the
comparison codes on their sub-codes (`sortsLeftD`) have the cross laws, provided the passage of every code of the cell
through the opened word of each comparison code commutes, block by block, with the opened range of its sub-code
(`natQ`). The isometries are `1` at the grade and the centre and `v` of the sub-code at the comparison sorts
(`diagV`), the scales `1` and `κ` (`diagκ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces
  Word
open scoped Kronecker

section One

variable {X H : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]

/-- Compressing a cable by the identity gives the cable. -/
theorem cabCompress_one (R : Matrix (X × H) (H × X) ℂ) : cabCompress (1 : Matrix H H ℂ) R = R := by
  rw [cabCompress_eq, conjTranspose_one, Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.one_mul,
    Matrix.mul_one]

/-- Every passage is natural for the identity. -/
theorem passNatural_one_one (R : Matrix (X × H) (H × X) ℂ) :
    MatrixPassNatural R R ((1 : Matrix H H ℂ) * (1 : Matrix H H ℂ)ᴴ) := by
  unfold MatrixPassNatural
  rw [conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.one_mul,
    Matrix.mul_one]

/-- The identity is an isometry. -/
theorem subOne_iso : (1 : Matrix H H ℂ)ᴴ * 1 = 1 := by rw [conjTranspose_one, Matrix.one_mul]

/-- A projection is its own compression by the identity. -/
theorem subOne_P (P : Matrix H H ℂ) : P = (1 : Matrix H H ℂ)ᴴ * P * 1 := by
  rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- A multiplication is its own compression by the identity. -/
theorem subOne_m (m : Matrix H (H × H) ℂ) : m = (1 : ℂ) • ((1 : Matrix H H ℂ)ᴴ * m * ((1 : Matrix H H ℂ) ⊗ₖ 1)) := by
  simp only [conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one, one_smul]
  exact (Matrix.mul_one m).symm

/-- Naturality for the identity sub-code from naturality for `E`. -/
theorem subOne_natE {O : Type} [Fintype O] [DecidableEq O] (B : Matrix O O ℂ) (E : Matrix O H ℂ)
    (h : B * (E * Eᴴ) = (E * Eᴴ) * B) :
    B * (E * ((1 : Matrix H H ℂ) * (1 : Matrix H H ℂ)ᴴ) * Eᴴ) =
      (E * ((1 : Matrix H H ℂ) * (1 : Matrix H H ℂ)ᴴ) * Eᴴ) * B := by
  rw [conjTranspose_one, Matrix.mul_one, Matrix.mul_one]; exact h

/-- Naturality for the identity sub-code from naturality for `P`. -/
theorem subOne_natP {O : Type} [Fintype O] [DecidableEq O] (B : Matrix O O ℂ) (E : Matrix O H ℂ) (P : Matrix H H ℂ)
    (h : B * (E * P * Eᴴ) = (E * P * Eᴴ) * B) :
    B * (E * ((1 : Matrix H H ℂ) * (1 : Matrix H H ℂ)ᴴ * P * ((1 : Matrix H H ℂ) * (1 : Matrix H H ℂ)ᴴ)) * Eᴴ) =
      (E * ((1 : Matrix H H ℂ) * (1 : Matrix H H ℂ)ᴴ * P * ((1 : Matrix H H ℂ) * (1 : Matrix H H ℂ)ᴴ)) * Eᴴ) * B := by
  rw [conjTranspose_one, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]; exact h

/-- Naturality for `Q P` from naturality for `Q`. -/
theorem natQP_of_natQ {O H' : Type} [Fintype O] [DecidableEq O] [Fintype H'] [DecidableEq H'] (B : Matrix O O ℂ)
    (E : Matrix O H ℂ) (v : Matrix H H' ℂ) (hv : vᴴ * v = 1)
    (h : B * (E * (v * vᴴ) * Eᴴ) = (E * (v * vᴴ) * Eᴴ) * B) :
    B * (E * (v * vᴴ * (1 : Matrix H H ℂ) * (v * vᴴ)) * Eᴴ) =
      (E * (v * vᴴ * (1 : Matrix H H ℂ) * (v * vᴴ)) * Eᴴ) * B := by
  have e : v * vᴴ * (1 : Matrix H H ℂ) * (v * vᴴ) = v * vᴴ := by
    rw [Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc vᴴ, hv, Matrix.one_mul]
  rw [e]; exact h

end One

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))

/-- The isometries of the sub-codes at the sorts: `1` at the grade and the centre, `v` at the comparison sorts. -/
def diagV : ∀ t, Matrix (cellCodes Y (Y.sortsLeft hper sc) t).code.H
    (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).code.H ℂ
  | .grade => (1 : Matrix (cellCodes Y (Y.sortsLeft hper sc) .grade).code.H
      (cellCodes Y (Y.sortsLeft hper sc) .grade).code.H ℂ)
  | .centre => (1 : Matrix (cellCodes Y (Y.sortsLeft hper sc) .centre).code.H
      (cellCodes Y (Y.sortsLeft hper sc) .centre).code.H ℂ)
  | .comp j => (Dd j).v

/-- The scales of the products of the sub-codes at the sorts: `1` at the grade and the centre, `κ` at the comparison
sorts. -/
def diagκ : RNatSort → ℂ
  | .grade => 1
  | .centre => 1
  | .comp j => (Dd j).κ

/-- The data of the sub-code at a comparison sort (the data of `cellDiagLeftCode`). -/
def diagDg (j : Fin 2) : SubCodeData ((sc (.comp j)).leftCode hper) (kc j) :=
  SubCodeData.ofCompressed (cellLeftOpenedCode Y (sc (.comp j)).K (sc (.comp j)).Pw hper (sc (.comp j)).Hd)
    ((Dd j).κ • ((Dd j).Dmᴴ * (sc (.comp j)).K.code.m * ((Dd j).Dm ⊗ₖ (Dd j).Dm)))
    ((Dd j).κ⁻¹ • ((Dd j).Dmᴴ * (sc (.comp j)).K.code.η)) (Dd j).frob (Dd j).κ (Dd j).κ_field
    (Dd j).v (Dd j).v_iso (Dd j).v_algebraic (by rw [← (Dd j).v_mul]; rfl) (by rw [← (Dd j).v_unit]; rfl)
    (Matrix.one_mul _)
    (fun g => compress_keep (sc (.comp j)).K.rangeIso (Dd j).Dm (sc (.comp j)).K.code.P
      (sc (.comp j)).K.rangeIso_range (Dd j).hPD _ ((Dd j).passKeep _))
    (fun o => by
      have e := compress_keep (sc (.comp j)).K.rangeIso (Dd j).Dm (sc (.comp j)).K.code.P
        (sc (.comp j)).K.rangeIso_range (Dd j).hPD _ ((Dd j).mixKeep o)
      rw [← CellDiagData.oldMix_range_adj (K := (sc (.comp j)).K) o] at e
      exact e)
    (by
      have h := (Dd j).full
      rw [← (Dd j).embR_range] at h
      exact h)
    (by
      have h := (Dd j).oldQ
      rw [← (Dd j).embR_range] at h
      exact h)

/-- The embeddings of the codes of the cell at the sorts, at the words of the sub-codes. -/
def diagE : ∀ t, Matrix (openedIdx S (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).word)
    (cellCodes Y (Y.sortsLeft hper sc) t).code.H ℂ
  | .grade => (cellCodes Y (Y.sortsLeft hper sc) .grade).emb
  | .centre => (cellCodes Y (Y.sortsLeft hper sc) .centre).emb
  | .comp j => (cellCodes Y (Y.sortsLeft hper sc) (.comp j)).emb

/-- **The cross laws of the codes of a cell with the comparison codes on their sub-codes**
(Section 15): from the cross laws of the codes of the cell at the sorts, when the passage of every code of the cell
through the opened word of each comparison code commutes, block by block, with the opened range of its sub-code. -/
theorem cellCrossLaws_diag (Lw : CrossLaws (cellCodes Y (Y.sortsLeft hper sc)))
    (natQ : ∀ s j (b b' : (cellCodes Y (Y.sortsLeft hper sc) s).code.H),
      passageBlock ((cellCodes Y (Y.sortsLeft hper sc) s).cable
          (cellCodes Y (Y.sortsLeft hper sc) (.comp j)).word) b b' *
        ((cellCodes Y (Y.sortsLeft hper sc) (.comp j)).emb *
          (Y.diagV hper sc kc Dd (.comp j) * (Y.diagV hper sc kc Dd (.comp j))ᴴ) *
          ((cellCodes Y (Y.sortsLeft hper sc) (.comp j)).emb)ᴴ) =
      ((cellCodes Y (Y.sortsLeft hper sc) (.comp j)).emb *
          (Y.diagV hper sc kc Dd (.comp j) * (Y.diagV hper sc kc Dd (.comp j))ᴴ) *
          ((cellCodes Y (Y.sortsLeft hper sc) (.comp j)).emb)ᴴ) *
        passageBlock ((cellCodes Y (Y.sortsLeft hper sc) s).cable
          (cellCodes Y (Y.sortsLeft hper sc) (.comp j)).word) b b') :
    CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) := by
  refine CrossLaws.ofSub (cellCodes Y (Y.sortsLeft hper sc)) (cellCodes Y (Y.sortsLeftD hper sc kc Dd))
    (Y.diagV hper sc kc Dd) ?_ (Y.diagE hper sc kc Dd) ?_ ?_ ?_ (Y.diagκ sc kc Dd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro t
    rcases t with _ | _ | j
    · exact subOne_iso
    · exact subOne_iso
    · exact (Dd j).v_iso
  · intro t
    rcases t with _ | _ | j
    · exact (cellCodes Y (Y.sortsLeft hper sc) .grade).embIso
    · exact (cellCodes Y (Y.sortsLeft hper sc) .centre).embIso
    · exact (cellCodes Y (Y.sortsLeft hper sc) (.comp j)).embIso
  · intro t
    rcases t with _ | _ | j
    · exact (Matrix.mul_one _).symm
    · exact (Matrix.mul_one _).symm
    · rfl
  · intro t
    rcases t with _ | _ | j
    · exact subOne_P _
    · exact subOne_P _
    · exact subCode_P _ _ _ _ _ _
  · intro t
    rcases t with _ | _ | j
    · exact subOne_m _
    · exact subOne_m _
    · exact subCode_m _ _ _ _ _ _
  · intro t w
    rcases t with _ | _ | j
    · exact (cabCompress_one _).symm
    · exact (cabCompress_one _).symm
    · exact subCode_cable _ _ _ _ _ _ w
  · intro t a w
    rcases t with _ | _ | j
    · exact (cabCompress_one _).symm
    · exact (cabCompress_one _).symm
    · exact subCode_succ_left _ _ _ _ _ _ a w
  · intro t a w
    rcases t with _ | _ | j
    · exact (cabCompress_one _).symm
    · exact (cabCompress_one _).symm
    · exact subCode_succ_right _ _ _ _ _ _ a w
  · intro t w
    rcases t with _ | _ | j
    · exact passNatural_one_one _
    · exact passNatural_one_one _
    · exact toOpened_cable_keep _ (Y.diagDg hper sc kc Dd j) _ _ _ _ w
  · intro s t b b'
    rcases t with _ | _ | j
    · exact subOne_natE _ _ (Lw.natE s .grade b b')
    · exact subOne_natE _ _ (Lw.natE s .centre b b')
    · exact natQ s j b b'
  · intro s t b b'
    rcases t with _ | _ | j
    · exact subOne_natP _ _ _ (Lw.natProgram s .grade b b')
    · exact subOne_natP _ _ _ (Lw.natProgram s .centre b b')
    · exact natQP_of_natQ _ _ _ (Dd j).v_iso (natQ s j b b')
  · intro s t a ha b b'
    rcases t with _ | _ | j
    · exact Lw.natPass s .grade a ha b b'
    · exact Lw.natPass s .centre a ha b b'
    · exact Lw.natPass s (.comp j) a ha b b'
  · intro s t
    rcases s with _ | _ | i <;> rcases t with _ | _ | j <;> exact Lw.symm _ _
  · intro s
    rcases s with _ | _ | j
    · exact Lw.comm .grade
    · exact Lw.comm .centre
    · exact Lw.comm (.comp j)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
