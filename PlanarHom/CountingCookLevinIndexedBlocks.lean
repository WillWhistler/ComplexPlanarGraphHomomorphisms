/-
Adapted from `planar-homomorphisms-lean/PlanarHom/CountingCookLevinIndexedBlocks.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.CountingCookLevinBlockLayers
public import Mathlib.Data.List.FinRange

@[expose] public section

namespace PlanarHom.CountingCookLevin.Expr

/-- Fixed-size blocks can be emitted by independent arithmetic index formulas. -/
theorem regularLayer_ofFn {V : Type} {n : ℕ} (f : Fin n → Expr V) (C start : ℕ) (ρ : V → ℕ) :
    regularLayer (List.ofFn f) C start ρ=
      (List.finRange n).flatMap (fun i => (f i).regularBlock C (start+4*C*i.val) ρ) := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,regularLayer,List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
    congr 1
    rw [ih]
    apply List.flatMap_congr
    intro i _
    congr 1
    simp only [Fin.val_succ]
    ring

end PlanarHom.CountingCookLevin.Expr
