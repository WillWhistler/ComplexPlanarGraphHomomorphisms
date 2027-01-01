module

public import SymPlGH.Hardness.Sorted.ThreadCompress
public import SymPlGH.Hardness.Sorted.CyclesClass
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate

/-!
# Theorem 28.6: the atoms of the class at one block

Theorem 28.6. The palette of the finite planar CSP at the block
`l`: the compressed threaded tensor `T` of one gadget (`threadedAtomCross`
in the crossing order `(x, t, y, b)`, `threadedAtomPar` in the parallel
order `(x, t, t', y)`, read as in `Thread.crossIdentity` and
`Thread.parIdentity`), and the compressed bit edge `D = a² ⊗ W(ρ_i)`
(`bitEdgeAtom`). `FValued F n T` says that `T` takes, on lists of length
`n`, values in the exact field `F` read through its complex embedding.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Pump

open Channel Thread Cycles
open PlanarHom.Boolean (Cube)

variable {k e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ} {R : RatioCube lab ρ K} {Ω : Type} [Fintype Ω]

/-- **The compressed threaded atom, crossing order** `(x, t, y, b)`. -/
def threadedAtomCross {h base : ℕ} (H : History κ R h base)
    (W : (Fin e → Bool) → (Fin e → Bool) → Ω → ℂ)
    (Lo : (Fin e → Bool) → (Fin e → Bool) → Ω → ℕ → ι)
    (clo : (Fin e → Bool) → (Fin e → Bool) → Ω → κ → R.J) (l : Fin k) : Cycles.Tensor e :=
  fun L => compT H (W (L.getD 0 cube0) (L.getD 2 cube0)) (Lo (L.getD 0 cube0) (L.getD 2 cube0))
    (clo (L.getD 0 cube0) (L.getD 2 cube0)) (l, L.getD 1 cube0) (l, L.getD 3 cube0)

/-- **The compressed threaded atom, parallel order** `(x, t, t', y)`. -/
def threadedAtomPar {h base : ℕ} (H : History κ R h base)
    (W : (Fin e → Bool) → (Fin e → Bool) → Ω → ℂ)
    (Lo : (Fin e → Bool) → (Fin e → Bool) → Ω → ℕ → ι)
    (clo : (Fin e → Bool) → (Fin e → Bool) → Ω → κ → R.J) (l : Fin k) : Cycles.Tensor e :=
  fun L => compT H (W (L.getD 0 cube0) (L.getD 3 cube0)) (Lo (L.getD 0 cube0) (L.getD 3 cube0))
    (clo (L.getD 0 cube0) (L.getD 3 cube0)) (l, L.getD 1 cube0) (l, L.getD 2 cube0)

/-- **The compressed bit edge** `D = a² ⊗ W(ρ_i)` at one block. -/
def bitEdgeAtom (a : ℕ) (ρ : Fin e → ℝ) : Cycles.Tensor e :=
  fun L => ((a : ℂ) ^ 2) * (frameTable ρ (L.getD 0 cube0) (L.getD 1 cube0) : ℂ)

end SymPlGH.Hardness.Sorted.Pump
