module

public import SymPlGH.Problem.Local.LocalPeriodRawType
public import SymPlGH.Core.Finite.FinitePowerTableCalibration
public import SymPlGH.Core.DiagonalScalarConeConstantModulus

/-!
# Constant modulus from actual residue powers

At a fixed ordered shore word, a gadget with all of its positive
pointwise powers realized in the residue language has constant
nonzero modulus if that word has finitely many rays.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open SymPlGH

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin n → Bool}

/-- Comparing projective rays of actual powers calibrates the
nonzero entries in the original field and the chosen embedding. -/
theorem equal_nonzero_moduli_of_finite_power_rays
    (G : ResidueBoundaryGadget R word) (embed : P.field.K →+* ℂ)
    (finite : (rays R word).Finite)
    (powers : ∀ k : ℕ, ∃ H : ResidueBoundaryGadget R word,
      ∀ c, H.tensor c = G.tensor c ^ (k + 1))
    {a b : Fin n → Fin l ⊕ Fin r} (nonzeroA : G.tensor a ≠ 0) (nonzeroB : G.tensor b ≠ 0) :
    ‖embed (G.tensor a)‖ = ‖embed (G.tensor b)‖ := by
  classical
  choose H power using powers
  let host : Set ((Fin n → Fin l ⊕ Fin r) → P.field.K) :=
    {f | f ≠ 0 ∧ ∃ T : ResidueBoundaryGadget R word, T.tensor = f}
  have frame : (projectiveRay P.field.K '' host).Finite := by
    apply finite.subset
    rintro _ ⟨_, ⟨nz, T, rfl⟩, rfl⟩
    exact ⟨T, nz, rfl⟩
  have actual (k : ℕ) : (H k).tensor ∈ host := by
    refine ⟨?_, H k, rfl⟩
    intro h
    have hz : (H k).tensor a = 0 := congrFun h a
    rw [power] at hz
    exact pow_ne_zero _ nonzeroA hz
  have readout (k : ℕ) (c : Fin n → Fin l ⊕ Fin r) :
      (H k).tensor (id c) = G.tensor c ^ ((k + 1) * 1) := by
    simpa only [id_eq, mul_one] using power k c
  have torsion := finite_power_tables_nonzero_entry_ratio_has_finite_order host frame
    G.tensor id 1 Nat.one_pos (fun k => (H k).tensor) actual readout nonzeroA nonzeroB
  exact embedded_norm_eq_of_ratio_finiteOrder embed _ _ ((map_ne_zero embed).mpr nonzeroB)
    (isOfFinOrder_iff_pow_eq_one.mpr torsion)

end SymPlGH.TwoSorted.ResidueBoundaryGadget
