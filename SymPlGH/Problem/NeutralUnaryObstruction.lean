module

public import SymPlGH.Problem.NeutralSchurUnary
public import SymPlGH.Problem.Original.OriginalProportionalUniformity

/-!
# The neutral unary obstruction on a zero-free block

When the two declared domains are the shores of a zero-free block,
public nonhardness forces every paid neutral nonnegative unary to be
constant on its positive support.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases
open scoped Matrix

variable {q b u dt hostColours : ℕ}

/-- The two shore uniformity theorems rule out the neutral unary
branch of paid Schur tests under public nonhardness. -/
theorem not_hasNeutralUnaryLabel_of_public_notHard
    (P : SymPlGH.GHStatement.Presentation hostColours) (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q)) (twins : ∀ tag, D tag → D tag → Prop)
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (original : Fin b) (rowTag colTag : Fin dt) (placed : B original rowTag colTag)
    [Nonempty (D rowTag)] [Nonempty (D colTag)]
    (zeroFree : ∀ (i : D rowTag) (j : D colTag), M original i.val j.val ≠ 0)
    (shores : ∀ tag, tag = rowTag ∨ tag = colTag)
    (leftClass : ∀ (i j : D rowTag), FlatRowsProportional
      (fun (x : D rowTag) (y : D colTag) => F.complexEmbedding (M original x.val y.val)) i j →
      twins rowTag i j)
    (rightClass : ∀ (i j : D colTag), FlatRowsProportional
      (fun (x : D colTag) (y : D rowTag) => F.complexEmbedding (M original y.val x.val)) i j →
      twins colTag i j)
    (paid : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (SymPlGH.GHStatement.value P))
    (notHard : ¬ IsTuringHard P) :
    ¬ HasNeutralUnaryLabel F.complexEmbedding D twins U T := by
  classical
  rintro ⟨mark, tag, markPlaced, neutral, nonnegative, different⟩
  let Support := {i : Fin q // i ∈ D tag ∧ U mark i ≠ 0}
  let e := (Fintype.equivFin Support).symm
  choose w nonneg read using fun i => nonnegative ⟨(e i).val, (e i).property.1⟩
  have flat : ∀ i j, w i = w j := by
    have atTwins (i j : Fin (Fintype.card Support)) (same :
        twins tag ⟨(e i).val, (e i).property.1⟩ ⟨(e j).val, (e j).property.1⟩) :
        w i = w j := Complex.ofReal_injective ((read i).symm.trans
      ((congrArg F.complexEmbedding (neutral _ _ same)).trans (read j)))
    rcases shores tag with shore | shore
    · subst tag
      exact paidZeroFreeBlock_uniformProportionalRowUnary P F M U D B T
        original mark rowTag colTag placed markPlaced zeroFree e w read nonneg
        (fun i j same => atTwins i j (leftClass _ _ same)) paid notHard
    · subst tag
      exact paidZeroFreeBlock_uniformProportionalColumnUnary P F M U D B T
        original mark rowTag colTag placed markPlaced zeroFree e w read nonneg
        (fun i j same => atTwins i j (rightClass _ _ same)) paid notHard
  obtain ⟨x, y, a, c, aPositive, cPositive, unequal, readX, readY⟩ := different
  let support (z : D tag) (v : ℝ) (hv : 0 < v)
      (readZ : F.complexEmbedding (U mark z.val) = (v : ℂ)) : Support :=
    ⟨z.val, z.property, by
      intro zero
      rw [zero, map_zero] at readZ
      exact hv.ne' (Complex.ofReal_injective (readZ.symm.trans Complex.ofReal_zero.symm))⟩
  let i := e.symm (support x a aPositive readX)
  let j := e.symm (support y c cPositive readY)
  have ai : a = w i := by
    apply Complex.ofReal_injective
    rw [← readX, ← read i]
    simp only [i, Equiv.apply_symm_apply, support]
  have cj : c = w j := by
    apply Complex.ofReal_injective
    rw [← readY, ← read j]
    simp only [j, Equiv.apply_symm_apply, support]
  exact unequal (ai.trans ((flat i j).trans cj.symm))

end SymPlGH.TwoSorted
