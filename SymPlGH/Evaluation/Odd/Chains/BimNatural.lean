module

public import SymPlGH.Evaluation.Odd.Chains.BimShift

/-!
# Maps of bracketings and the naturality of comparisons

See Section 43. A family of maps of the letters of two bracketings of the same shape
(`BimTree.TreeHom`) acts on the Kronecker products of the letters (`kmat`, the Kronecker product
of the matrices) and on the iterated balanced products (`omap`, iterated `tensorHom`). The
flat coordinates intertwine the two (`kmat_Q`), and the Kronecker map commutes with the flat
projections (`kmat_P`). Hence comparisons along shifts are natural for maps whose Kronecker
products are carried along the reindexings (`Shift.cmp_natural`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory Matrix MulOpposite OrderedCoordinateMatrix
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

section KStep

variable {a a' b b' x x' y y' : Type*} [Fintype a] [Fintype a'] [Fintype b] [Fintype b']
  [Fintype x] [Fintype x'] [Fintype y] [Fintype y'] {r r' : ℕ}

/-- Matrix step for the naturality of comparisons: intertwining of the letter maps with the
    embeddings passes to the balanced products. -/
theorem bim_kq_step (kA : Matrix a' a ℂ) (kB : Matrix b' b ℂ) (QA : Matrix a x ℂ)
    (QB : Matrix b y ℂ) (QA' : Matrix a' x' ℂ) (QB' : Matrix b' y' ℂ) (mA : Matrix x' x ℂ)
    (mB : Matrix y' y ℂ) (E : Matrix (x × y) (Fin r) ℂ) (E' : Matrix (x' × y') (Fin r') ℂ)
    (Pi : Matrix (x × y) (x × y) ℂ) (Pi' : Matrix (x' × y') (x' × y') ℂ)
    (hA : kA * QA = QA' * mA) (hB : kB * QB = QB' * mB) (hE' : E' * E'ᴴ = Pi')
    (hEP : Pi * E = E) (hT : Pi' * (mA ⊗ₖ mB) = (mA ⊗ₖ mB) * Pi) :
    (kA ⊗ₖ kB) * ((QA ⊗ₖ QB) * E) = ((QA' ⊗ₖ QB') * E') * (E'ᴴ * (mA ⊗ₖ mB) * E) := by
  calc (kA ⊗ₖ kB) * ((QA ⊗ₖ QB) * E) = (QA' ⊗ₖ QB') * ((mA ⊗ₖ mB) * (Pi * E)) := by
        rw [hEP, ← Matrix.mul_assoc, ← mul_kronecker_mul, hA, hB, mul_kronecker_mul,
          Matrix.mul_assoc]
    _ = (QA' ⊗ₖ QB') * ((E' * E'ᴴ) * (mA ⊗ₖ mB) * E) := by
        rw [hE', ← Matrix.mul_assoc (mA ⊗ₖ mB), ← hT, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

end KStep

namespace BimTree

open BimCat

/-- Maps of the letters of two bracketings of the same shape. -/
inductive TreeHom : BimTree F → BimTree F → Type 1
  | leaf {M M' : BimCat F} (f : M ⟶ M') : TreeHom (leaf M) (leaf M')
  | node {u u' v v' : BimTree F} (φ : TreeHom u u') (ψ : TreeHom v v') :
      TreeHom (node u v) (node u' v')

namespace TreeHom

/-- The Kronecker product of the letter maps. -/
def kmat : {w w' : BimTree F} → TreeHom w w' → Matrix (Ix w') (Ix w) ℂ
  | _, _, leaf f => mat f
  | _, _, node φ ψ => kmat φ ⊗ₖ kmat ψ

/-- The iterated balanced product of the letter maps. -/
def omap : {w w' : BimTree F} → TreeHom w w' → (obj w ⟶ obj w')
  | _, _, leaf f => f
  | _, _, node φ ψ => tensorHom (omap φ) (omap ψ)

/-- The Kronecker matrix of a map of bracketings intertwines the tree embeddings with the matrix of
    the induced map. -/
theorem kmat_Q : {w w' : BimTree F} → (φ : TreeHom w w') → kmat φ * Q w = Q w' * mat (omap φ)
  | _, _, leaf f => by simp [kmat, Q, omap]
  | _, _, node (u := u) (u' := u') (v := v) (v' := v') φ ψ =>
    bim_kq_step (kmat φ) (kmat ψ) (Q u) (Q v) (Q u') (Q v') (mat (omap φ)) (mat (omap ψ))
      (bc (obj u) (obj v)).E (bc (obj u') (obj v')).E _ _ (kmat_Q φ) (kmat_Q ψ)
      (bc (obj u') (obj v')).range (bc (obj u) (obj v)).balancing_E
      (RefBimodule.balancing_tensor_comm F.toSeparability (omap φ) (omap ψ))

end TreeHom

namespace Shift

variable {w1 w2 w1' w2' : BimTree F}

/-- **Comparisons are natural** for maps of bracketings whose Kronecker products are carried
along the reindexings. -/
theorem cmp_natural (S : Shift w1 w2) (S' : Shift w1' w2') (φ1 : TreeHom w1 w1')
    (φ2 : TreeHom w2 w2') (h : ofEquiv S'.σ * φ1.kmat = φ2.kmat * ofEquiv S.σ) :
    S'.cmp * mat φ1.omap = mat φ2.omap * S.cmp := by
  unfold cmp
  calc (Q w2')ᴴ * ofEquiv S'.σ * Q w1' * mat φ1.omap
      = (Q w2')ᴴ * (ofEquiv S'.σ * φ1.kmat) * Q w1 := by
        rw [Matrix.mul_assoc _ (Q w1'), ← TreeHom.kmat_Q]; simp only [Matrix.mul_assoc]
    _ = (Q w2')ᴴ * φ2.kmat * (P w2 * ofEquiv S.σ) * Q w1 := by
        rw [h, ← S.P_comm]; simp only [Matrix.mul_assoc]; rw [P_Q]
    _ = (Q w2')ᴴ * (φ2.kmat * Q w2) * ((Q w2)ᴴ * ofEquiv S.σ * Q w1) := by
        rw [← Q_range]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [TreeHom.kmat_Q, ← Matrix.mul_assoc (Q w2')ᴴ, Q_iso, Matrix.one_mul]

end Shift

end BimTree

end SymPlGH.Evaluation.Odd.Chains
