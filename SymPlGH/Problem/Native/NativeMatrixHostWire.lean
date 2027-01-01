module

public import SymPlGH.Problem.Native.NativePhysicalHostChart
public import SymPlGH.Problem.NeutralCodeMapBankParallel
public import SymPlGH.Problem.Marked.MarkedSuccessiveProbeRead

/-!
# The actual identity on the matrix host

Two copies of the original neutral one-site wire give the
identity on the ordered row-column labels of the host.
The two-site scalar is the square of the one-site scalar.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  (colour : I ↪ (Fin l ⊕ Fin r)) (embed : P.field.K →+* ℂ)

local notation "site" => (fun _ : Fin 1 => side)
local notation "host" => neutralChannelWord side
local notation "pin" => singleHostNumbering colour
local notation "pins" => physicalChannelNumbering colour
local notation "K" => physicalPinChart pins

/-- The supported matrix identity is placed by the ordered
product of the two original one-site wires. -/
theorem exists_nativeMatrixHostWire
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (wire : MarkedRectangularOperator R site site 0 0) (s : P.field.K)
    (identity : ∀ i j : I, wire.table (pin i) (pin j) = if i = j then s else 0) :
    ∃ H : MarkedRectangularOperator R host host 0 0,
      H.table.map embed = embed (s^2) • (K*Kᴴ) := by
  have word : Fin.append site site = host := by
    funext i
    fin_cases i <;> rfl
  let H := recastNeutralCuts (wire.neutralParallel wire) rfl rfl word word rfl rfl
  refine ⟨H,?_⟩
  have order (i j : I) : pins (i,j) = Fin.append (pin i) (pin j) := by
    funext k
    fin_cases k <;> rfl
  have read : (H.table.submatrix pins pins).map embed =
      embed (s^2) • (1 : Matrix (I×I) (I×I) ℂ) := by
    ext ⟨i,j⟩ ⟨k,v⟩
    simp only [Matrix.map_apply,Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,Prod.mk.injEq,H,table_recastNeutralCuts,Fin.cast_refl,Function.comp_id,order]
    change embed ((wire.parallel wire).table (Fin.append (pin i) (pin j)) (Fin.append (pin k) (pin v))) = _
    rw [table_parallel,identity,identity]
    by_cases equal : i = k <;> by_cases same : j = v <;> simp [equal,same,pow_two]
  simpa only [Matrix.mul_one] using nativeChannelTable_support colour embed complete H _ _ read

end SymPlGH.TwoSorted.MarkedRectangularOperator
