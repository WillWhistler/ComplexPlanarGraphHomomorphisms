module

public import SymPlGH.Paper.Section44SharpSum

/-!
# Step 5 at the sum of the corners of the detector setups (Theorem 44.4)

`sumGenAllPrinted : SumGenAllPrinted`. At the sum of the corners of the detector setups of a
separated family of simple units of `T_c`, the generating wires of dimension at most `n_P` give

* every central letter (a range of `P ⊗ P`) dimension at most `n_P²`, and every chain word of
  `j ≥ 1` letters dimension at most `n_P^j` (the empty word: the reference, of dimension at most
  `ν_num`), so that their compressions to the corners have these dimensions in total
  (`sum_card_cmpRange_le`);
* and then the bounded expressions of Step 5 at the printed numbers (`exists_sumGenAll_printed`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.PrintedRows

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Tensor.Symmetry SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.OddCol
open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language SymPlGH.Paper.OddMomentSharp

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

section Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)

/-- **A word of `j ≥ 1` letters of dimension at most `c`** has dimension at most `c^j`. -/
theorem card_listObj_cons_le {L : Type} (P : L → C) {c : ℕ} (hc : ∀ a, Fintype.card (G.obj (P a)).bim.ι ≤ c) :
    ∀ (a : L) (w : List L), Fintype.card (G.obj (listObj P (a :: w))).bim.ι ≤ c ^ (w.length + 1)
  | a, [] => by
    rw [show (listObj P [a]) = P a ⊗ 𝟙_ C from rfl, card_obj_eq G (ρ_ (P a))]
    simpa using hc a
  | a, b :: w => by
    refine (card_tensor_obj_le G _ _).trans ?_
    calc Fintype.card (G.obj (P a)).bim.ι * Fintype.card (G.obj (listObj P (b :: w))).bim.ι
        ≤ c * c ^ (w.length + 1) := Nat.mul_le_mul (hc a) (card_listObj_cons_le P hc b w)
      _ = c ^ ((b :: w).length + 1) := by simp only [List.length_cons]; ring

/-- **A word of `j` letters of dimension at most `c`** has dimension at most `max k (c^j)`, with the
reference of dimension `k` for the empty word. -/
theorem card_listObj_le {L : Type} (P : L → C) {c : ℕ} (hc : ∀ a, Fintype.card (G.obj (P a)).bim.ι ≤ c) :
    ∀ w : List L, Fintype.card (G.obj (listObj P w)).bim.ι ≤ max F.k (c ^ w.length)
  | [] => by
    rw [card_unit_obj]
    exact le_max_of_le_left (le_of_eq (Fintype.card_fin _))
  | a :: w => le_max_of_le_right (card_listObj_cons_le G P hc a w)

end Words

/-- **Step 5 at the sum of the corners of the detector setups, at the printed numbers.** -/
theorem sumGenAllPrinted : SumGenAllPrinted.{u, v} := by
  intro C _ _ _ _ _ _ d Od rows fin Q sums Us ι _ a _ hs hsep K _ _ _ F G₀ n ℓ hn hΓ hk0 hk _ hP
  classical
  have : Fact (UnitProj (tcDagger Od.Xs Od.gens) (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c)))) :=
    ⟨unitProj_oSum (fun _ => Fact.out) fun _ _ hne => hsep.orth hne⟩
  have hZ : ∀ c x, lact (unitK (tcDagger Od.Xs Od.gens) (tcUnit (gens := Od.gens) (Us.o (a c)))) (Od.R.letter x) =
      ract (unitK (tcDagger Od.Xs Od.gens) (tcUnit (gens := Od.gens) (Us.o (a c)))) (Od.R.letter x) :=
    fun c x => Od.letter_lact x
  -- the central letters: ranges of `P ⊗ P`
  have hL : ∀ x, Fintype.card ((tcRealization Od G₀).ranges.obj (Od.R.letter x)).bim.ι ≤ nP n ^ 2 := fun x => by
    refine (card_le_of_isometry (tcRealization Od G₀).ranges (Od.ι x) (Od.iso x)).trans ?_
    refine (card_tensor_obj_le (tcRealization Od G₀).ranges _ _).trans ?_
    rw [pow_two]
    exact Nat.mul_le_mul (hP x) (hP x)
  have hzS : ∀ (b : Bool) x, ∑ c, Fintype.card ((tcRealization Od G₀).ranges.obj
      (cmpRange (tcUnit (gens := Od.gens) (Us.o (a c))) (Od.R.letter (if b then x else Q.conj x)))).bim.ι ≤
        nP n ^ 2 := fun b x =>
    (sum_card_cmpRange_le hsep (tcRealization Od G₀).ranges _).trans (hL _)
  have hwS : ∀ w : List Od.Γ, w.length ≤ Fintype.card Od.Γ → ∑ c, Fintype.card ((tcRealization Od G₀).ranges.obj
      (cmpRange (tcUnit (gens := Od.gens) (Us.o (a c))) (listObj (tcChain Od) w))).bim.ι ≤
        nP n ^ (2 * nPrime n) := fun w hw => by
    refine (sum_card_cmpRange_le hsep (tcRealization Od G₀).ranges _).trans
      ((card_listObj_le (tcRealization Od G₀).ranges (tcChain Od) hP w).trans (max_le ?_ ?_))
    · change F.k ≤ _
      exact hk.trans (nuNum_le_pow hn)
    · exact Nat.pow_le_pow_right (nP_pos hn) (hw.trans hΓ)
  obtain ⟨ia, hia, hst, Gs, E₀, hall, hlv, hlen, hE₀, hcov⟩ := exists_sumGenAll_printed hsep (tcRowState rows)
    (tc_finiteDimensional fin) (tc_hasOrthSums sums)
    ((tcRealization Od G₀).ranges.restrictFull
      (SymRange (tcDagger Od.Xs Od.gens) (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c))))) hZ
    (detU Od rows fin Q Us a hs) id (tcChain Od) Od.pair (fun q => (frobeniusConjugate (Od.chainTc q)).exactPairing)
    n ℓ hn hΓ hk0 hk (fun b x => hzS b x) hwS
  refine ⟨ia, hia, hst, Gs, E₀, ?_, hlv, hlen, hE₀, hcov⟩
  rw [listedGens_eq_mem]
  exact hall

end SymPlGH.Paper.PrintedRows
