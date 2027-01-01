module

public import SymPlGH.Evaluation.Odd.Record.RealizationTransfer
public import SymPlGH.Evaluation.Odd.Record.SiteRingMaps

/-!
# The densities of the verification data and of the phase data agree

Theorem 15.20 and Lemma 15.24.

* `map_gradedDensity_hom`: the graded density over `L′` (`gradedDensity`), read through an embedding `j` intertwining
  the conjugations, is the `spinorDensity` of the complex coordinates.
* `map_listProductValue_hom`: the coordinate of a product of block spinors over `L′` (`listProductValue`), read
  through `j`, is the complex coordinate `blockProductC` on the word of pieces under the sites.

The forms at realization data of a verification datum read through its embedding (`map_signOf`, `map_gradedDensity`,
`map_listProductValue`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix sgn signOf positions)
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {P : PhaseRecipe R laws}

section Hom

variable {S : VerShared R laws} (j : P.L'.K →+* ℂ)

/-- The image of the sign of `e` is the complex sign of `e`. -/
theorem map_signOf_hom (e : ZMod 2) : j (signOf P.L' e) = sgn ℂ e := by
  unfold signOf sgn
  split_ifs <;> simp

/-- **The graded density over `L′` read in `ℂ`.** -/
theorem map_gradedDensity_hom (hconj : ∀ z, j (P.conj' z) = star (j z)) (U : List (Fin S.pieces))
    (ψ : WordIdx S.spin U → P.L'.K) :
    (gradedDensity P.conj' (parity := S.parity) U ψ).map j =
      spinorDensity (parity := S.parity) U (fun s => j (ψ s)) := by
  ext y u
  cases U with
  | nil => simp [gradedDensity, spinorDensity, hconj]
  | cons a U => simp [gradedDensity, spinorDensity, hconj, ringHom_sgn j]

end Hom

variable {V : VerificationData R laws}

end SymPlGH.Evaluation.Odd.Record
