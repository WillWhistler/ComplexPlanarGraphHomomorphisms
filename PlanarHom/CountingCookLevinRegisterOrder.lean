/-
Adapted from `planar-homomorphisms-lean/PlanarHom/CountingCookLevinRegisterOrder.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.CountingCookLevinUniformSizes
public import Mathlib.Data.List.OfFn

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
namespace PlanarHom.CountingCookLevin
open SingleTapeNondeterministic

/-- The emitter's nested loops enumerate the canonical arithmetic state slots. -/
theorem stateRegisterOrder_eq (m : Machine) (L : ℕ) :
    stateRegisterOrder m L =
      (fixedOrder (BaseStateBit m)).map Sum.inl ++
      (fixedOrder Bool).flatMap (fun side => (List.finRange (L+1)).flatMap
        (fun i => (fixedOrder (Option m.Γ)).map (fun a => Sum.inr (side,i,a)))) := by
  simp only [stateRegisterOrder,fixedOrder,List.flatMap,List.map_ofFn,List.finRange]
  dsimp only [stateRegisterCount]
  rw [List.ofFn_add]
  congr 1
  · apply congrArg List.ofFn
    funext i
    have hi : i.val < Fintype.card (Control m.Q) + (Fintype.card m.Γ + 2) := by
      simpa [BaseStateBit, Fintype.card_sum, Fintype.card_option] using i.isLt
    simp [stateIndexEquiv, finSumFinEquiv, Fin.addCases, Fin.castLE, hi]
  · rw [List.ofFn_mul]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    rw [List.ofFn_mul]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext j
    apply congrArg List.ofFn
    funext k
    simp [stateIndexEquiv, finSumFinEquiv, finProdFinEquiv, Fin.addCases,
      Fin.natAdd, Function.comp_def]
    have htransport (u : Fin (2 * ((L + 1) * Fintype.card (Option m.Γ))))
        (hu : u.val = i.val * ((L + 1) * Fintype.card (Option m.Γ)) +
          (j.val * Fintype.card (Option m.Γ) + k.val)) :
        u.divNat = i ∧ u.modNat.divNat = j ∧ u.modNat.modNat = k := by
      have hq : u = Fin.mkDivMod i (Fin.mkDivMod j k) := by
        apply Fin.ext
        simp only [hu, Fin.coe_mkDivMod, Nat.mkDivMod_def]
        ring
      simp [hq]
    apply htransport
    simp [Fintype.card_option]

end PlanarHom.CountingCookLevin
