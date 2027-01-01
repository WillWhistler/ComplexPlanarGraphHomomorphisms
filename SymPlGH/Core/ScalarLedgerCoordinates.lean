module

public import SymPlGH.Core.SUnitLedgerBasis

/-!
# Exact group coordinates for the scalar ledger

Finite-order phases and integer exponents multiply componentwise.
The represented field value is recovered by the exact group map.
-/

@[expose] public section

namespace SymPlGH.UnitEquation

variable {G : Type*} [CommGroup G] {k : ℕ}

/-- A scalar ledger: a torsion phase and an integer exponent vector. -/
abbrev ScalarLedger (G : Type*) [CommGroup G] (k : ℕ) :=
  CommGroup.torsion G × Multiplicative (Fin k → ℤ)

/-- Integer exponents in their fixed generator order. -/
def ledgerPowers (g : Fin k → G) : Multiplicative (Fin k → ℤ) →* G where
  toFun b := ∏ i, g i ^ (b.toAdd i)
  map_one' := by
    change (∏ i : Fin k, g i ^ (0 : ℤ)) = 1
    simp
  map_mul' a b := by
    change (∏ i, g i ^ (a.toAdd i + b.toAdd i)) = (∏ i, g i ^ (a.toAdd i)) * ∏ i, g i ^ (b.toAdd i)
    simp only [zpow_add, Finset.prod_mul_distrib]

/-- Forget the ledger coordinates inside the actual unit group. -/
def ledgerEvaluation (g : Fin k → G) : ScalarLedger G k →* G :=
  ((CommGroup.torsion G).subtype.comp (MonoidHom.fst _ _)) *
    ((ledgerPowers g).comp (MonoidHom.snd _ _))

/-- The ledger evaluation is the scalar times the product of the generators to the exponents. -/
@[simp] theorem ledgerEvaluation_apply (g : Fin k → G) (u : ScalarLedger G k) :
    ledgerEvaluation g u = u.1.val * ∏ i, g i ^ u.2.toAdd i := rfl

/-- Fixed free generators and the torsion group give a unique
multiplicative ledger for every group element. -/
theorem exists_scalarLedgerEquiv (G : Type*) [CommGroup G] [Group.FG G] :
    ∃ (k : ℕ) (g : Fin k → G) (e : ScalarLedger G k ≃* G),
      ∀ u, e u = u.1.val * ∏ i, g i ^ u.2.toAdd i := by
  obtain ⟨k,g,independent,represented⟩ := exists_groupLedgerGenerators G
  let ε := ledgerEvaluation g
  have left : Function.Injective ε := by
    apply (injective_iff_map_eq_one ε).mpr
    intro u h
    let p := ledgerPowers g u.2
    have read : u.1.val * p = 1 := h
    have pEq : p = u.1.val⁻¹ := by
      calc
        _ = u.1.val⁻¹ * (u.1.val * p) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
        _ = _ := by rw [read, mul_one]
    have order : IsOfFinOrder p := by
      rw [pEq]
      exact ((CommGroup.mem_torsion u.1.val).mp u.1.property).inv
    have noExponent : u.2 = 1 := independent u.2.toAdd order
    have trivialPhase : u.1.val = 1 := by
      have proj : p = 1 := by dsimp only [p]; rw [noExponent,map_one]
      rwa [proj,mul_one] at read
    exact Prod.ext (Subtype.ext trivialPhase) noExponent
  have right : Function.Surjective ε := by
    intro z
    obtain ⟨b,t,h,read⟩ := represented z
    exact ⟨(⟨t,h⟩,Multiplicative.ofAdd b),read.symm⟩
  exact ⟨k,g,MulEquiv.ofBijective ε ⟨left,right⟩,fun _ => rfl⟩

end SymPlGH.UnitEquation
