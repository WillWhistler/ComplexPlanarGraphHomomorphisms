module

public import SymPlGH.Problem.Native.NativeBasedCurrentTransport
public import SymPlGH.Problem.Marked.MarkedChartSewing
public import SymPlGH.Problem.Marked.MarkedCheckerboardEncoder

/-!
# Put the whole current transport on the original physical cut

The actual old-carrier identity and the input current's placed
projector cut down the original whole cable. Its two chart
restrictions read the transport and the genuine adjoint with
their exact field multipliers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Matrix Kronecker

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {host : Fin a → Bool} {probe : Fin b → Bool}
  {H D U V : Type} [Fintype H] [Fintype D] [Fintype U] [Fintype V]
  [DecidableEq H] [DecidableEq D]

local notation "Colour" => Fin l ⊕ Fin r

omit [Fintype H] [Fintype D] [Fintype U] [Fintype V]
  [DecidableEq H] [DecidableEq D] in
private theorem orderedProductChart_compose
    {X Y X' Y' : Type*} [Fintype X] [Fintype Y]
    (B : Matrix (Fin a → Colour) X ℂ) (J : Matrix (Fin b → Colour) Y ℂ)
    (S : Matrix X X' ℂ) (T : Matrix Y Y' ℂ) :
    orderedProductChart B J * (S ⊗ₖ T) = orderedProductChart (B * S) (J * T) := by
  unfold orderedProductChart
  change (B ⊗ₖ J).submatrix (Fin.appendEquiv a b).symm (Equiv.refl (X × Y)) *
    (S ⊗ₖ T).submatrix (Equiv.refl (X × Y)) id = _
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]

/-- Restrict the paid cable on its literal marked input cut.
The proof keeps every current on the old carrier. -/
theorem table_nativeSupportedTransport_onMarkedCut
    (K : Matrix (Fin a → Colour) H ℂ) (J : Matrix (Fin b → Colour) D ℂ)
    (kIso : Kᴴ * K = 1) (jIso : Jᴴ * J = 1)
    (C₀ : Matrix H U ℂ) (C₁ : Matrix H V ℂ)
    (W : Matrix (H × D) (D × H) ℂ) (β : Matrix (V × D) (D × U) ℂ)
    (slide : W * ((1 : Matrix D D ℂ) ⊗ₖ C₀) = (C₁ ⊗ₖ (1 : Matrix D D ℂ)) * β)
    {probeCurrent : Fin b → R.PortCurrent} {hostCurrent : Fin a → R.PortCurrent}
    (E : MarkedRectangularOperator R probe probe probeCurrent probeCurrent)
    (Q : MarkedRectangularOperator R host host hostCurrent hostCurrent)
    (L : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe)
      (Fin.append probeCurrent hostCurrent) (Fin.append hostCurrent probeCurrent))
    (embed : P.field.K →+* ℂ) (e q s : P.field.K)
    (readE : E.table.map embed = embed e • (J * Jᴴ))
    (readQ : Q.table.map embed = embed q • ((K * C₀) * (K * C₀)ᴴ))
    (readL : L.table.map embed = embed s • (orderedProductChart K J * W * (orderedProductChart J K)ᴴ)) :
    ((E.parallel Q).series L).table.map embed =
      embed (s * (e * q)) • (orderedProductChart (K * C₁) J * β *
        (orderedProductChart J (K * C₀))ᴴ) := by
  let input := orderedProductChart J (K * C₀)
  let middle := orderedProductChart J K
  let output := orderedProductChart K J
  have projected : (E.parallel Q).table.map embed = embed (e * q) • (input * inputᴴ) := by
    classical
    exact table_map_parallel_projection E Q embed J (K * C₀) e q readE readQ
  have entry : middleᴴ * input = (1 : Matrix D D ℂ) ⊗ₖ C₀ := by
    have inputRead : middle * ((1 : Matrix D D ℂ) ⊗ₖ C₀) = input := by
      simp only [middle, input, orderedProductChart_compose, Matrix.mul_one]
    rw [← inputRead, ← Matrix.mul_assoc, orderedProductChart_isometry J K jIso kIso, Matrix.one_mul]
  have exit : output * (C₁ ⊗ₖ (1 : Matrix D D ℂ)) = orderedProductChart (K * C₁) J := by
    simp only [output, orderedProductChart_compose, Matrix.mul_one]
  rw [table_map_series, readL, projected, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul]
  congr 1
  change (output * W * middleᴴ) * (input * inputᴴ) = _
  calc
    _ = output * (W * (middleᴴ * input)) * inputᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [entry, slide, ← Matrix.mul_assoc output, exit]

end SymPlGH.TwoSorted.MarkedRectangularOperator
