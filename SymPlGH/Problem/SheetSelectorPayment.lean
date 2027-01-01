module

public import SymPlGH.Problem.SheetPowerPayment
public import SymPlGH.Problem.SymmetricUnaryPayment

/-!
# Paying the indicator of one Ising sheet relation

A positive rational probe assigns a product power to each edge.
The exponent is a nonnegative sheet distance. Equal nonzero
products preserve the sum of these distances, so the same
interpolation pays the zero-distance indicator.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open SymPlGH.GHStatement (symmetricFullDomain)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases PlanarHom.ProductCompatibility
open SymPlGH.Reduction.Exact
open scoped Classical

variable {K I : Type} [Field K] [CharZero K]

variable [Algebra ℚ K] {q b u dimension : ℕ} {S : Type}

/-- An input palette with a placed power probe pays the exact binary
sheet equality, keeping all existing labels and placement policies. -/
def appendStructuredFiniteQuery (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix (Fin q) (Fin q) K) (U : Fin u → Fin q → K)
    (B : Fin b → Fin 1 → Fin 1 → Prop) (T : Fin u → Fin 1 → Prop)
    (probe : Fin b) (sheet : Fin q → S)
    (distance : Fin q → Fin q → ℕ) (zero : ∀ i j, distance i j = 0 ↔ sheet i = sheet j)
    (base : ℚ) (positive : 0 < base) (active : base ≠ 1)
    (read : ∀ i j, M probe i j = ((base ^ distance i j : ℚ) : K)) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph (appendOne B (B probe)) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g => totalEvaluation (appendOne M (fun i j => if sheet i = sheet j then 1 else 0))
        (extendedUnaries U (symmetricFullDomain q)) (fun _ => 1) g.val)
      (fun g => totalEvaluation M (extendedUnaries U (symmetricFullDomain q)) (fun _ => 1) g.val) := by
  let paid := appendDistancePowerStructuredFiniteQuery basis M U (symmetricFullDomain q)
    B T probe (B probe) (fun _ _ => id) distance base 0 positive active read
  have exactMask : (fun i j => (0 : K) ^ distance i j) =
      (fun i j => if sheet i = sheet j then 1 else 0) := by
    funext i j
    simp only [zero_pow_eq, zero]
  rw [exactMask] at paid
  exact paid

end SymPlGH.SheetSelector
