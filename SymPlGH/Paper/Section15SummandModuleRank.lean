module

public import SymPlGH.Paper.Section15RefinedBlocks

/-!
# The dimension of the module spanned by the summand units

At a cut with its crossings and vacuum, for states `c_i` of the host natural for both strands, in the vacuum, fixed
by the loops and with left multiplications orthogonal idempotents, the module `Σ_j l(K) v_j` over the corner spanned
by their values is the direct sum of the `l(K) v_j`: a summand picks out its part (`copy_mul_combination`). So when
each `t ↦ l(t) v_j` is injective, its dimension is `n · dim K` (`finrank_summandModule`), `dim K` the size of the basis of the reference.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces

attribute [local instance] StrandComponent.positionGroup

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fr : RefFrobenius K} {ℓ : Type}
  {Aw : ℓ → BimCat Fr} {R : PositiveRead (BalObj.monoidalDagger Aw)} {Ks : CutStrands R}
  {Cr : CutCrossingsCore Ks} {W : CutVacuumCentre Cr} (laws : Ks.host.FrobeniusLaws) (hstd : Ks.host.FlatStandard)
  {nc : ℕ} {c : Fin nc → (𝟙_ (BalObj Aw) ⟶ Ks.hostObj)}
  (hnat : ∀ i, NaturalStateC Cr (c i))
  (hvac : ∀ i, vacF W * hostStateVec Ks.host (c i) = hostStateVec Ks.host (c i))
  (hloop : ∀ i, loopF W * hostStateVec Ks.host (c i) = hostStateVec Ks.host (c i))
  (hvv : ∀ i j, frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) *
    frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c j)) =
      if i = j then frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) else 0)

include laws hstd hnat hvac hloop hvv in
/-- **The summand map is injective** when each `t ↦ l(t) v_j` is. -/
theorem summandMap_injective
    (hinj : ∀ j (t : K), Ks.host.H.bo.bim.left t * hostStateVec Ks.host (c j) = 0 → t = 0) :
    Function.Injective (summandMap c) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro t ht
  have hsum : ∑ j, Ks.host.H.bo.bim.left (t j) * hostStateVec Ks.host (c j) = 0 := by
    ext i u
    rcases u
    exact congrFun ht i
  funext j
  refine hinj j (t j) ?_
  rw [← copy_mul_combination laws hstd hnat hvac hloop hvv t j, hsum, Matrix.mul_zero]

include laws hstd hnat hvac hloop hvv in
/-- **The dimension of the module spanned by the summand units** is `n · dim K` when each `t ↦ l(t) v_j` is
injective. -/
theorem finrank_summandModule
    (hinj : ∀ j (t : K), Ks.host.H.bo.bim.left t * hostStateVec Ks.host (c j) = 0 → t = 0) :
    Module.finrank ℂ (summandModule c) = nc * Fr.k := by
  haveI := Module.Finite.of_basis Fr.basis
  unfold summandModule
  rw [LinearMap.finrank_range_of_inj (summandMap_injective laws hstd hnat hvac hloop hvv hinj),
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Module.finrank_eq_card_basis Fr.basis, Fintype.card_fin]

end SymPlGH.Paper.Section15
