module

public import SymPlGH.Hardness.Ordinary.ClassLevelAccessQ
public import SymPlGH.Hardness.Ordinary.Channel.UniversalBase

/-!
# Class labels with access over a field closed under conjugation

See Section 37. A finite family `R` of adjoinable class matrices, read in `Qbar`, is
carried, together with the class interaction `H` (charge one), its conjugate
(charge minus one) and the class identity (charge zero), by binary labels on
the class alphabet whose undirected balanced plane graphs have access to the
host (`levelAccess_classAdjoinable`). Read in the conjugation-closed extension
of the field of the labels, the access persists (`exists_chartLabels`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary PlanarCounting.Statement
open scoped ComplexConjugate

variable {q : ℕ} {P : SymPlGH.GHStatement.Presentation q}

/-- **Class labels with access**: the family `R` with `H`, `H̄` and the
identity, over an exact field closed under conjugation. -/
structure ChartLabels (L : OrdLift P) {m : ℕ} (R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar) where
  F : ExactFieldPresentation
  nb : ℕ
  M : Fin nb → Matrix (Fin L.order) (Fin L.order) F.K
  charge : Fin nb → ℤ
  access : BinaryPaletteAccessU P F M charge
  one : Fin nb
  hp : Fin nb
  hm : Fin nb
  lab : Fin m → Fin nb
  conjClosed : ∀ z ∈ Sorted.Cycles.coeffField F, conj z ∈ Sorted.Cycles.coeffField F
  oneRead : ∀ x y, M one x y = if x = y then 1 else 0
  oneCharge : charge one = 0
  hpRead : ∀ x y, F.complexEmbedding (M hp x y) = L.core x y
  hpCharge : charge hp = 1
  hmRead : ∀ x y, F.complexEmbedding (M hm x y) = conj (L.core x y)
  hmCharge : charge hm = -1
  labRead : ∀ j x y, F.complexEmbedding (M (lab j) x y) = SymPlGH.Bridge.qbarComplexEmbedding (R j x y)
  labCharge : ∀ j, charge (lab j) = 0

/-- **Every finite family of adjoinable class matrices has class labels with
access** over a field closed under conjugation. -/
theorem exists_chartLabels (L : OrdLift P) {m : ℕ} (R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar)
    (hR : ∀ j, ClassAdjoinable L (R j)) : Nonempty (ChartLabels L R) := by
  obtain ⟨F₀, nb, M, charge, one, hp, hm, lab, acc, oneR, one0, hpR, hp1, hmR, hm1, labR, lab0⟩ :=
    levelAccess_classAdjoinable L R hR
  let φ := F₀.conjugateExtensionMap
  have hφ : ∀ z, F₀.conjugateExtension.complexEmbedding (φ z) = F₀.complexEmbedding z :=
    Channel.conjugateExtensionMap_complex F₀
  obtain ⟨query⟩ := acc
  refine ⟨{
    F := F₀.conjugateExtension
    nb := nb
    M := fun l x y => φ (M l x y)
    charge := charge
    access := ⟨query.comp (PlanarHom.Complexity.MixedCode.promiseFieldMapStructuredFiniteQuery
      undirectedPromise F₀.planarHomBasis F₀.conjugateExtension.planarHomBasis φ M charge)⟩
    one := one
    hp := hp
    hm := hm
    lab := lab
    conjClosed := Channel.conj_mem_coeffField_conjugateExtension F₀
    oneRead := fun x y => by rw [oneR]; split_ifs <;> simp
    oneCharge := one0
    hpRead := fun x y => by rw [hφ, hpR]
    hpCharge := hp1
    hmRead := fun x y => by rw [hφ, hmR]
    hmCharge := hm1
    labRead := fun j x y => by
      rw [hφ]
      show SymPlGH.Bridge.qbarComplexEmbedding (F₀.intoQbar (M (lab j) x y)) = _
      rw [labR]
    labCharge := lab0 }⟩

end SymPlGH.Hardness.Ordinary.Moments
