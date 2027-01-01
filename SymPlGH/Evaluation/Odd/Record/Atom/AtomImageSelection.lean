module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopySupportAtoms
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBimCat

/-!
# Selecting the image of an atom of a letter algebra

For an atom `c` of a letter algebra `P` and a family of idempotent maps that each act on the columns of `c ⊗ 1` by an
element of `P`, commute with that element, and sum to the identity there, one of the maps fixes those columns. The
step behind it is the dichotomy for an element `g` of `P` at an atom: `g c` is zero or has a left inverse on `c`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SymPlGH.Evaluation.Odd.Record.RecordDatum
open Matrix
open scoped Kronecker
open PlanarCounting.Statement (ExactFieldPresentation)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {ls : Set (Fin R.letters)}
  {P : R.LetterAlgebra laws ls} {c g : R.Reg → L.K}

/-- **An element of a letter algebra at an atom is zero or invertible there**: for an atom `c` and an element `g` of
`P`, either `g c = 0` or some matrix `N` satisfies `N (g c) = c`. -/
theorem LetterAlgebra.atom_inverse_or_zero (hc : P.IsAtom c) (hg : P.mem g) :
    R.leftMulC g * R.leftMulC c = 0 ∨
      ∃ N : Matrix R.Reg R.Reg ℂ, N * (R.leftMulC g * R.leftMulC c) = R.leftMulC c := by
  classical
  have hA : P.letterCentralAlgebra ≤ centralMul laws := LetterAlgebra.letterCentralAlgebra_le
  obtain ⟨S⟩ := exists_algebraComponents laws hA LetterAlgebra.adj_mem_letterCentralAlgebra
  have hsum : ∑ u, R.prod c (S.supp u) = c := by
    rw [← R.prod_sum_right, S.sum_eq, R.prod_unit_right' laws]
  obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := fun u => R.prod c (S.supp u)) (by rw [hsum]; exact hc.2.2.2.1)
  have hs : P.mem (S.supp u) := LetterAlgebra.leftMul_mem_letterCentralAlgebra.1 (S.mem u)
  have he : R.prod c (S.supp u) = c :=
    (LetterAlgebra.atom_prod_eq_zero_or hc hs (S.star_eq u) (S.idem u)).resolve_left hu
  have hsc : R.leftMul (S.supp u) * R.leftMul c = R.leftMul c := by
    rw [leftMul_mul_leftMul laws, prod_comm_of_central (S.central u), he]
  have hg' : R.leftMul g ∈ P.letterCentralAlgebra := LetterAlgebra.leftMul_mem_letterCentralAlgebra.2 hg
  by_cases hb : R.leftMul (S.supp u) * R.leftMul g = 0
  · left
    have h0 : R.leftMul g * R.leftMul c = 0 := by
      rw [← hsc, ← Matrix.mul_assoc, mul_comm_of_le_centralMul laws hA hg' (S.mem u), hb, Matrix.zero_mul]
    rw [leftMulC, leftMulC, ← Matrix.map_mul, h0, Matrix.map_zero _ (map_zero _)]
  · right
    obtain ⟨N,hN,hn⟩ := S.field u _ hg' hb
    have e : N * (R.leftMul g * R.leftMul c) = R.leftMul c := by
      rw [← hsc, ← Matrix.mul_assoc (R.leftMul g), mul_comm_of_le_centralMul laws hA hg' (S.mem u),
        ← Matrix.mul_assoc, mul_comm_of_le_centralMul laws hA hN (P.letterCentralAlgebra.mul_mem (S.mem u) hg'), hn]
    exact ⟨N.map L.complexEmbedding, by rw [leftMulC, leftMulC, ← Matrix.map_mul, ← Matrix.map_mul, e]⟩

variable {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W]

/-- **An idempotent acting by an algebra element on an atom is zero or the identity there**: if `V` lies in the range
of `c ⊗ 1` for an atom `c`, `T` is idempotent on `V`, acts on `V` as `g ⊗ 1` for an element `g` of `P`, and commutes
with `g ⊗ 1` on `V`, then `T V = 0` or `T V = V`. -/
theorem LetterAlgebra.fix_of_atom_image (hc : P.IsAtom c) (hg : P.mem g)
    (V : Matrix (R.Reg × Y) W ℂ) (T : Matrix (R.Reg × Y) (R.Reg × Y) ℂ)
    (hcV : (R.leftMulC c ⊗ₖ (1 : Matrix Y Y ℂ)) * V = V)
    (hT : T * V = (R.leftMulC g ⊗ₖ (1 : Matrix Y Y ℂ)) * V)
    (hTV : T * (T * V) = T * V)
    (hcomm : (R.leftMulC g ⊗ₖ (1 : Matrix Y Y ℂ)) * (T * V) =
      T * ((R.leftMulC g ⊗ₖ (1 : Matrix Y Y ℂ)) * V)) :
    T * V = 0 ∨ T * V = V := by
  let I := (1 : Matrix Y Y ℂ)
  have h (N : Matrix R.Reg R.Reg ℂ) :
      (N ⊗ₖ I) * (T * V) = ((N * (R.leftMulC g * R.leftMulC c)) ⊗ₖ I) * V := by
    rw [hT, ← hcV]
    simp only [I, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      leftMulC_mul laws]
    rw [Matrix.mul_assoc N, leftMulC_mul laws, R.prod_assoc laws, hc.2.2.1]
  rcases LetterAlgebra.atom_inverse_or_zero hc hg with h0 | ⟨N,hN⟩
  · left
    have h1 := h 1
    simpa only [I, h0, Matrix.mul_zero, Matrix.zero_kronecker, Matrix.one_kronecker_one, Matrix.one_mul,
      Matrix.zero_mul] using h1
  · right
    have he : (N ⊗ₖ I) * (T * V) = V := by rw [h, hN]; exact hcV
    have hv := congrArg ((N ⊗ₖ I) * ·) hcomm
    rw [← hT, hTV, he] at hv
    have hfix : (R.leftMulC c ⊗ₖ I) * (T * V) = T * V := by
      rw [hT, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, leftMulC_mul laws,
        prod_comm_of_central (P.letterCentral hc.1).1, ← leftMulC_mul laws, Matrix.one_mul]
      have hf := congrArg ((R.leftMulC g ⊗ₖ I) * ·) hcV
      rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one] at hf
      exact hf
    have hfix' := congrArg (fun M => (N ⊗ₖ I) * ((R.leftMulC g ⊗ₖ I) * M)) hfix
    rw [hv] at hfix'
    rw [← Matrix.mul_assoc (R.leftMulC g ⊗ₖ I), ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, hN] at hfix'
    simpa only [I, Matrix.mul_one, hfix] using hfix'

/-- **One map of a decomposition fixes the columns of an atom**: if `V ≠ 0` lies in the range of `c ⊗ 1` for an atom
`c`, and the maps `T k` sum to the identity on `V`, are idempotent on `V`, and each nonzero one acts on `V` as an
element of `P` with which it commutes, then some `T k` fixes `V`. -/
theorem LetterAlgebra.land_of_atom_images {ι : Type} [Fintype ι] (hc : P.IsAtom c)
    (V : Matrix (R.Reg × Y) W ℂ) (T : ι → Matrix (R.Reg × Y) (R.Reg × Y) ℂ)
    (hcV : (R.leftMulC c ⊗ₖ (1 : Matrix Y Y ℂ)) * V = V) (hV : V ≠ 0)
    (hsum : ∑ k, T k * V = V) (hid : ∀ k, T k * (T k * V) = T k * V)
    (hmatch : ∀ k, T k * V ≠ 0 → ∃ g, P.mem g ∧ T k * V = (R.leftMulC g ⊗ₖ (1 : Matrix Y Y ℂ)) * V ∧
       (R.leftMulC g ⊗ₖ (1 : Matrix Y Y ℂ)) * (T k * V) =
          T k * ((R.leftMulC g ⊗ₖ (1 : Matrix Y Y ℂ)) * V)) :
    ∃ k, T k * V = V := by
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := fun k => T k * V) (by rwa [hsum])
  obtain ⟨g,hg,eq,comm⟩ := hmatch k hk
  exact ⟨k, (LetterAlgebra.fix_of_atom_image hc hg V (T k) hcV eq (hid k) comm).resolve_left hk⟩

end SymPlGH.Evaluation.Odd.Record.RecordDatum
