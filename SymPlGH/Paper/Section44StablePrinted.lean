module

public import SymPlGH.Paper.Section44SupplyAtLength
public import SymPlGH.Paper.Section44HomUnit
public import SymPlGH.Decision.Bounded.SharpB
public import SymPlGH.Decision.Bounded.JointCorner

/-!
# The stable interval at the printed numbers (Theorem 44.4, Step 5; Lemma 43.8)

For the function `G` of row 25 (`gFun n ℓ`), with the lengths `len₀ = 6`,
`len_{j+1} = 2 (G(len_j) + len_j)` (`lenSeq`), Lemma 43.8 gives a stable index
`ia ≤ n′_rk + β = printedIdx n ℓ` (`exists_stableIndex_printed`) when

* the products `R̄_i R_j` of the duals of the remainders and the remainders (the unit included) have
  dimensions summing to at most `n′_rk`, the bound of (44.rk-var); and
* the exchangeable wire has dimension at most `ν_num + n_Z + n_Z²` and the reference at most
  `ν_num`: there are at most `dim 𝒩` jointly faithful ordinary readings (the minimal projections of
  the scalars), each of dimension at most `dim Ex`, so the unitaries of the readings have at most
  `2 ν_num (ν_num + n_Z + n_Z²)² = n′_var` real coordinates.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.PrintedRows

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Bounded SymPlGH.Paper.OddMomentSharp

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C}

/-- **The stable index of Step 5 at the printed numbers** (Lemma 43.8 with (44.rk-var)). -/
theorem exists_stableIndex_printed (rows : ∀ X : C, d.toComplexDagger.RowState X)
    (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (Z : CentralLetters D d)
    {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false} (hc : ConjugateCups C d D r s)
    (hx : s ≫ Z.hb true (D false) = r) (dR : Option κ → C)
    (pairW : ∀ V, ExactPairing (real D (dualD V)) (real D V)) (n ℓ : ℕ)
    (hk : F.k ≤ nuNum n) (hD : ∀ b, Fintype.card (G.obj (D b)).bim.ι ≤ dEx n)
    (hϱ : ∑ t : Option κ × Option κ, Fintype.card (G.obj (dR t.1 ⊗ rem R t.2)).bim.ι ≤ nRk n) :
    ∃ ia, ia ≤ printedIdx n ℓ ∧ StableIndexAt d fin dR R r s (gFun n ℓ) ia := by
  have hK : ∀ w : Word Bool, 0 < wlen w → Module.finrank ℂ (𝟙_ C ⟶ real D w) ≤ dEx n ^ wlen w := fun w hw =>
    (finrank_states_le_card G D w hw).trans (Nat.pow_le_pow_left (max_le (hD false) (hD true)) _)
  obtain ⟨J, hJ⟩ := exists_jointRead Z rows fin hc hx hK
  have hJa : J.a ≤ nuNum n := (hJ.trans (finrank_end_unit_le G)).trans hk
  have hvar : J.a * (2 * dEx n * dEx n) ≤ nVar n := by
    unfold nVar
    calc J.a * (2 * dEx n * dEx n) ≤ nuNum n * (2 * dEx n * dEx n) := Nat.mul_le_mul_right _ hJa
      _ = 2 * nuNum n * dEx n ^ 2 := by ring
  obtain ⟨a, ha, hQ, hS⟩ := exists_stable_interval_of_le fin dR dualD pairW wlen_dualD J
    SymPlGH.Tensor.Symmetry.fixedTensorsStatement
    (fun t => EndMatRep.ofBimFunctor G (dR t.1 ⊗ rem R t.2)) (ϱ := nRk n) hϱ
    (jcoordEmb J.n J.n_le hvar) (fun m => 2 * (gFun n ℓ m + m)) (fun m => by omega) (le_refl 6)
  exact ⟨a, ha, hQ, hS⟩

end SymPlGH.Paper.PrintedRows
