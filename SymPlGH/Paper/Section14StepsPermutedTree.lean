module

public import SymPlGH.Paper.Section14StepsPermutedStrings
public import SymPlGH.Paper.Section14StepsPermutedClauses
public import SymPlGH.Paper.Section13StepsFamilyTree
/-!
# The tree and the renumberings for a family whose wires a passed wire permutes (Lemma 14.26(ii)(f))

For a family of label wires that passes wires with permutations (`PermPasses`, Step P), the passage of its list
wire through a wire `Y` passed with `π`, restricted to the algebra of numberings, is the reference passage
`permRefPass K` (Lemma 14.26(ii)(a): unitary, with the product law and carrying the unit across).

* `perm_tree`: **Lemma 13.25 for the family passed with permutations**: completions over the algebra of numberings
  of the family, with the passages of the list wire through wires passed with `π` (for `f : Y → V`, both passed with
  the same `π`): (a) `f̂` commutes with both actions, is the only such map with `f̂(1 ⊗ 1 ⊗ y) = 1 ⊗ f(y)`, and is
  `η ⊗ η' ⊗ y ↦ η η' ⊗ f(y)` when `f` commutes with the passages; (b) `(q f)^` is the composition node of `q̂` and
  `f̂`; (c) the completion of `f ⊗ f'`, the strings `Y X` and `V X'` passed with `π' π`, is the tensor node of `f̂` and
  `f̂'`; (d) a number `z`, read as a map of the empty string, has `ẑ(η ⊗ η') = z η η'`.
* `perm_renumberings`: **Lemma 13.27 for the family passed with permutations**: its clauses, with the last assertion
  of (b) read as Lemma 14.26(ii)(c), `P_{NY}(ren_g ⊗ 1) = (1 ⊗ ren_{g^σ})P_{NY}`, and the branching of an edge led
  through `Y` as in Lemma 14.26(iii).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsPermutedTree

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsFamilyTree SymPlGH.Paper.Renumberings
open SymPlGH.Paper.StepsPermuted SymPlGH.Paper.StepsPermuted.PermPasses SymPlGH.Paper.StepsPermutedStrings
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} (sort : Fin (n + 2) → σ)
  {k : ℕ} (R : F.SlotResolution sort k) (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))

/-! ### The passage of the list wire through a wire passed with a permutation -/

section RefPass

variable {π : Equiv.Perm σ} {Y : Type} [Fintype Y] [DecidableEq Y] (K : PermPasses F π Y)
  (eX : ∀ s, F.X s ≃ F.X (π s))

/-- **The passage of the list wire through a wire passed with a permutation, restricted to the numberings**, as a
reference passage. -/
def permRefPass : RefPassage (Fin k) Y ℂ where
  c := K.Pn sort R full eX
  cinv := (K.Pn sort R full eX)ᴴ
  c_cinv := (K.Pn_unitary sort R full eX).2
  cinv_c := (K.Pn_unitary sort R full eX).1

theorem permRefPass_productLaw : PassageProductLaw (famRegAlg R) (permRefPass sort R full K eX) :=
  fun y' v x y x' => (K.permPass sort R full eX).mul y' v x x' y

theorem permRefPass_unit : (permRefPass sort R full K eX).PassUnit (famRegAlg R) :=
  fun y' v y => K.Pn_unit sort R full eX y' v y

end RefPass

/-- **The list wire passes a string one wire after the other** (Lemma 14.26(iv)): the passage through `Y Y'`,
passed with `π' π`, is the cable of the passages through `Y` and through `Y'`. -/
theorem permRefPass_string {π π' : Equiv.Perm σ} {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y']
    [DecidableEq Y'] (K : PermPasses F π Y) (K' : PermPasses F π' Y') (eX : ∀ s, F.X s ≃ F.X (π s))
    (eX' : ∀ s, F.X s ≃ F.X (π' s)) (eXs : ∀ s, F.X s ≃ F.X ((π' * π) s)) :
    permRefPass sort R full (stringPasses K K') eXs =
      (permRefPass sort R full K eX).cable (permRefPass sort R full K' eX') := by
  apply refPassage_ext
  ext ⟨⟨y, z⟩, v⟩ ⟨u, ⟨y₀, z₀⟩⟩
  rw [RefPassage.cable_c_apply]
  change (stringPasses K K').Pn sort R full eXs ((y, z), v) (u, (y₀, z₀)) = _
  rw [stringPasses_Pn sort R full K K' eX eX' eXs]
  have h := congrFun (congrFun (passageBlock_successiveCarrierPassage (K.Pn sort R full eX)
    (K'.Pn sort R full eX') v u) (y, z)) (y₀, z₀)
  simp only [passageBlock, Matrix.sum_apply, Matrix.kroneckerMap_apply] at h
  exact h

/-! ### Lemma 13.25 for the family passed with permutations -/

/-- **Lemma 13.25 for a family that passes its wires with permutations** (Lemma 14.26(ii)(f)). Completions over the
algebra of numberings of the family, with the passages of the list wire through wires passed with permutations:
(a) for `f : Y → V`, the wires passed with one `π`, `f̂` commutes with both actions, is the only such map with
`f̂(1 ⊗ 1 ⊗ y) = 1 ⊗ f(y)`, and is `η ⊗ η' ⊗ y ↦ η η' ⊗ f(y)` when `f` commutes with the passages; (b) `(q f)^` is the
composition node of `q̂` and `f̂`, entry by entry; (c) the completion of `f ⊗ f'`, with `X`, `X'` passed with `π'`
and the strings passed with `π' π`, is the tensor node of `f̂` and `f̂'`; (d) a number `z`, read as a map of the empty
string, has `ẑ(η ⊗ η') = z η η'`. -/
theorem perm_tree {π π' : Equiv.Perm σ} {Y V Y'' X X' : Type} [Fintype Y] [DecidableEq Y] [Fintype V]
    [DecidableEq V] [Fintype Y''] [DecidableEq Y''] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    (KY : PermPasses F π Y) (KV : PermPasses F π V) (KY'' : PermPasses F π Y'') (KX : PermPasses F π' X)
    (KX' : PermPasses F π' X') (eX : ∀ s, F.X s ≃ F.X (π s)) (eX' : ∀ s, F.X s ≃ F.X (π' s))
    (eXs : ∀ s, F.X s ≃ F.X ((π' * π) s)) (f : Matrix V Y ℂ) (q : Matrix Y'' V ℂ) (f' : Matrix X' X ℂ) :
    let A := famRegAlg R
    let PY := permRefPass sort R full KY eX
    let PV := permRefPass sort R full KV eX
    -- (a)
    ((∀ x : Fin k → ℂ, completion A PY PV f * edgeLeftAct A x =
        (leftMulR A x ⊗ₖ (1 : Matrix V V ℂ)) * completion A PY PV f) ∧
      (∀ z : Fin k → ℂ, completion A PY PV f * edgeRightAct A PY z =
        numberedRightAct A PV z * completion A PY PV f) ∧
      completion A PY PV f * edgeUnits A = unitCols A * f ∧
      (∀ T : Matrix (Fin k × V) ((Fin k × Fin k) × Y) ℂ,
        (∀ x : Fin k → ℂ, T * edgeLeftAct A x = (leftMulR A x ⊗ₖ (1 : Matrix V V ℂ)) * T) →
        (∀ z : Fin k → ℂ, T * edgeRightAct A PY z = numberedRightAct A PV z * T) →
        T * edgeUnits A = unitCols A * f → T = completion A PY PV f) ∧
      (PV.c * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * PY.c →
        completion A PY PV f = Matrix.of fun p r => A.mul p.1 r.1 * f p.2 r.2)) ∧
    -- (b)
    (completion A PY (permRefPass sort R full KY'' eX) (q * f) =
        compNode A (completion A PV (permRefPass sort R full KY'' eX) q) (completion A PY PV f) ∧
      ∀ (i : Fin k) (y'' : Y'') (a b : Fin k) (y : Y),
        completion A PY (permRefPass sort R full KY'' eX) (q * f) (i, y'') ((a, b), y) =
          ∑ t, ∑ v : V, completion A PV (permRefPass sort R full KY'' eX) q (i, y'') ((a, t), v) *
            ∑ u, A.unit u * completion A PY PV f (t, v) ((u, b), y)) ∧
    -- (c)
    completion A (permRefPass sort R full (stringPasses KY KX) eXs)
        (permRefPass sort R full (stringPasses KV KX') eXs) (f ⊗ₖ f') =
      tensorNode A PY (completion A PY PV f)
        (completion A (permRefPass sort R full KX eX') (permRefPass sort R full KX' eX') f') ∧
    -- (d)
    (∀ (z : Matrix Unit Unit ℂ) (i a b : Fin k),
      completion A (RefPassage.trivial (Fin k) ℂ) (RefPassage.trivial (Fin k) ℂ) z (i, ()) ((a, b), ()) =
        z () () * A.mul i (a, b)) := by
  intro A PY PV
  refine ⟨completion_actions A (famRegAlg_assoc R) (famRegAlg_mul_unit R) PY PV
      (permRefPass_productLaw sort R full KY eX) (permRefPass_productLaw sort R full KV eX)
      (permRefPass_unit sort R full KY eX) (permRefPass_unit sort R full KV eX) f,
    completion_comp_printed A PY PV (permRefPass sort R full KY'' eX) q f, ?_, completion_trivial A⟩
  rw [permRefPass_string sort R full KY KX eX eX' eXs, permRefPass_string sort R full KV KX' eX eX' eXs]
  exact completion_tensor A PY PV (permRefPass sort R full KX eX') (permRefPass sort R full KX' eX') f f'

/-! ### Lemma 13.27 for the family passed with permutations -/

/-- **Lemma 13.27 for a family that passes a wire `Y` with a permutation `π`** (Lemma 14.26(ii)(f)), the
comparisons made for each number of each wire: (a) `π_g π_h^* = [g = h]`, `∑ π_g^* π_g = 1`, so the `Q_g` are
pairwise orthogonal projections with sum `1`; (b) `π_g` commutes with the left action,
`π_g(η ⊗ η' η'') = π_g(η ⊗ η') α_g(η'')`, and, in the place of the last assertion, the renumberings pass `Y` renamed
(Lemma 14.26(ii)(c)): `P_{NY}(ren_g ⊗ 1) = (1 ⊗ ren_{g^σ}) P_{NY}`; (c) at a branching, `(π_g ⊗ π_h) δ` vanishes on
the component of `k'` unless `k' = g h`, and, for an edge led through `Y` (Lemma 14.26(iii)), the component of `g`
arrives in that of `g^σ`; (d) `π_g (1 ⊗ γ_j) = β_{g(j)}`; (e) `D_{ji}` is the sum of the `Q_g` with `g(i) = j`, and
`Q_g = ∏_i D_{g(i) i}`. -/
theorem perm_renumberings {π : Equiv.Perm σ} {Y : Type} [Fintype Y] [DecidableEq Y] (K : PermPasses F π Y)
    (eX : ∀ s, F.X s ≃ F.X (π s)) :
    -- (a)
    (∀ g h, F.compPi sort R.ι R.α g * (F.compPi sort R.ι R.α h)ᴴ = if g = h then 1 else 0) ∧
    ∑ g, (F.compPi sort R.ι R.α g)ᴴ * F.compPi sort R.ι R.α g = 1 ∧
    (∀ g h, resQ R g * resQ R h = if g = h then resQ R g else 0) ∧ (∀ g, (resQ R g)ᴴ = resQ R g) ∧
    -- (b)
    (∀ g (i a b c : Fin k), ∑ t, F.compPi sort R.ι R.α g i (t, c) * F.compMulOf sort R.ι t (a, b) =
      ∑ t, F.compMulOf sort R.ι i (a, t) * F.compPi sort R.ι R.α g t (b, c)) ∧
    (∀ g (i a b c : Fin k), ∑ t, F.compPi sort R.ι R.α g i (a, t) * F.compMulOf sort R.ι t (b, c) =
      ∑ t, ∑ s, F.compMulOf sort R.ι i (t, s) * F.compPi sort R.ι R.α g t (a, b) * R.α g s c) ∧
    (∀ g, K.Pn sort R full eX * (R.α g ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ R.α (renPerm sort full eX g)) * K.Pn sort R full eX) ∧
    -- (c)
    (∀ g h k', k' ≠ g * h →
      branch (F.compMulOf sort R.ι) (R.ιᴴ *ᵥ F.frameUnit sort) R.α g h *
        (F.compPi sort R.ι R.α k')ᴴ = 0) ∧
    (∀ g, K.P2 sort R full eX * (PermPasses.permQg sort R g ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ PermPasses.permQg sort R (renPerm sort full eX g)) * K.P2 sort R full eX) ∧
    -- (d)
    (∀ g j, F.compPi sort R.ι R.α g * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ slotMat F sort R j) =
      slotBeta F sort R (slotPerm sort g j)) ∧
    -- (e)
    (∀ j i, comparison R j i = ∑ g ∈ Finset.univ.filter (fun g : SlotPerm (F.slotCount sort) =>
      slotPerm sort g i = j), resQ R g) ∧
    (∀ g, resQ R g = (List.ofFn fun i => comparison R (slotPerm sort g i) i).prod) := by
  obtain ⟨a1, a2, a3, a4, b1, b2, -, c1, d1, e1, e2⟩ := fam_renumberings R full
  exact ⟨a1, a2, a3, a4, b1, b2, fun g => Pn_ren K sort R full eX g, c1, fun g => K.P2_Qg sort R full eX g, d1,
    e1, e2⟩

end SymPlGH.Paper.StepsPermutedTree
