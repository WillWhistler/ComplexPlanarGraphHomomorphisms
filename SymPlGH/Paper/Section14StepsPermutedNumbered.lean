module

public import SymPlGH.Paper.Section14StepsPermutedParts

/-!
# Identities at numbered wires and single numbered parts for a family whose wires a passed wire permutes
# (Lemma 14.26(ii)(f))

For a family of label wires that passes wires with permutations (`PermPasses`, Step P), with the passages `P_{NY}` of
its list wire:

* `perm_numMap_commutes`: **Lemma 13.21(b) for the family passed with permutations**: for a map
  `t : L_{s_1} ⊗ ⋯ ⊗ L_{s_k} ⊗ X → Y`, `X` and `Y` passed with one `π`, that commutes with the passages of the list
  wire (`P_{NY}(1 ⊗ t) = (t ⊗ 1) P_{N(L_{s_1} ⋯ L_{s_k} X)}`, the label legs passed by the family and `X` with `π`),
  the map `t_J = (1 ⊗ t)(β_J^* ⊗ 1)` with the numbered wires of the word `J` at its label legs commutes with both
  actions;
* `perm_numbered_identities`: **Lemma 13.21 for the family passed with permutations**: (a) `β_J` and `β_J^*` commute
  with both actions; (b) as `perm_numMap_commutes`; (c) a label leg of `L_i` led across `Y` with the number `j` arrives
  with the number `j` of `L_{σ(i)}`;
* `perm_Theta_commutes`, `perm_numberedParts_single`: **Lemma 13.23 for the family passed with permutations**: for a
  decomposition `θ` of `Y` by `L_s` commuting with the passages, carried as in Lemma 14.26(ii)(f) by `θ'` with
  `θ = θ' f_s`, with projections `Q_a`, `Q'_b` of rank at most one, `N ⊗ Y` is the orthogonal sum of the numbered parts
  `Θ_j`, each single.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsPermutedNumbered

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Opened SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsFamilyNumbering SymPlGH.Paper.StepsSingleParts
open SymPlGH.Paper.StepsFamilyTree SymPlGH.Paper.StepsNumberedPieces SymPlGH.Paper.StepsDualParts
open SymPlGH.Paper.StepsDualCarrier SymPlGH.Paper.StepsPermuted SymPlGH.Paper.StepsPermutedCriterion
open SymPlGH.Paper.StepsPermutedParts
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))

/-- **Lemma 13.21(b) for a family that passes its wires with permutations**: for `t : L_{s_1} ⊗ ⋯ ⊗ L_{s_k} ⊗ X → Y`,
with `X` and `Y` passed with one permutation `π`, commuting with the passages of the list wire (through the label legs,
passed by the family, then through `X`), the map `t_J = (1 ⊗ t)(β_J^* ⊗ 1)` with the numbered wires of the word `J`
at its label legs commutes with both actions of `N`, the right actions taken through `P_{NX}` and `P_{NY}`. -/
theorem perm_numMap_commutes (x : Leg F sort) (r : List (Leg F sort)) {π : Equiv.Perm σ} {X Y : Type} [Fintype X]
    [DecidableEq X] [Fintype Y] [DecidableEq Y] (KX : PermPasses F π X) (KY : PermPasses F π Y)
    (eX : ∀ s, F.X s ≃ F.X (π s)) (t : Matrix Y (WordT F sort x r × X) ℂ)
    (ht : KY.Pn sort R full eX * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ t) =
      (t ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *
        successiveCarrierPassage (F.compPass (WordC F sort x r) sort R.ι) (KX.Pn sort R full eX)) :
    (famAlg R).Commutes (KX.Pn sort R full eX) (KY.Pn sort R full eX) (numMap (wordBetaAdj R full x r) t) := by
  have hu := successiveCarrierPassage_unitary (F.compPass (WordC F sort x r) sort R.ι) (KX.Pn sort R full eX)
    (R.compPass_unitary' (WordC F sort x r)).1 (R.compPass_unitary' (WordC F sort x r)).2
    (KX.Pn_unitary sort R full eX).1 (KX.Pn_unitary sort R full eX).2
  have inv := matrixCarrierNaturality_inverse _ _ t ht hu.2 (KY.Pn_unitary sort R full eX).1
  obtain ⟨h₁, h₂, h₃, h₄⟩ := wordBetaAdj_props R full x r
  exact StepsNumberedAlgebra.numMap_commutes (famAlg R) _ t _ _ _ _ h₁ h₂ h₃ h₄
    (fun _ _ _ => by simp [NumAlg.InNum, famAlg])
    (fun a a' x' x'' w _ => NumWires.pv_successive _ _ a a' x' x'' w) inv.symm

/-- **Lemma 13.21 for a family that passes its wires with permutations** (Lemma 14.26(ii)(f)): (a) for a word `J` of
numbered wires of the family, `β_J` and its adjoint commute with both actions of `N`; (b) for `t` as in
`perm_numMap_commutes`, `t_J` commutes with both actions; (c) a label leg of `L_i` led across `Y` with the number `j`
arrives with the number `j` of `L_{σ(i)}`: `P_{NY}(γ^{(i)}_j(e_a) ⊗ e) = ∑_b f_i(b, a) e ⊗ γ^{(σ(i))}_j(e_b)`. -/
theorem perm_numbered_identities (x : Leg F sort) (r : List (Leg F sort)) {π : Equiv.Perm σ} {X Y : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (KX : PermPasses F π X) (KY : PermPasses F π Y)
    (eX : ∀ s, F.X s ≃ F.X (π s)) (t : Matrix Y (WordT F sort x r × X) ℂ)
    (ht : KY.Pn sort R full eX * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ t) =
      (t ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *
        successiveCarrierPassage (F.compPass (WordC F sort x r) sort R.ι) (KX.Pn sort R full eX)) :
    -- (a)
    (∀ w : Fin k → ℂ, (famAlg R).InNum w →
      (wordBeta R full x r * (famAlg R).lact w = leftMulM (famAlg R).m w * wordBeta R full x r ∧
        wordBeta R full x r * (famAlg R).ract (F.compPass (WordC F sort x r) sort R.ι) w =
          rightMulM (famAlg R).m w * wordBeta R full x r) ∧
      ((famAlg R).lact w * wordBetaAdj R full x r = wordBetaAdj R full x r * leftMulM (famAlg R).m w ∧
        (famAlg R).ract (F.compPass (WordC F sort x r) sort R.ι) w * wordBetaAdj R full x r =
          wordBetaAdj R full x r * rightMulM (famAlg R).m w)) ∧
    -- (b)
    (famAlg R).Commutes (KX.Pn sort R full eX) (KY.Pn sort R full eX) (numMap (wordBetaAdj R full x r) t) ∧
    -- (c)
    ∀ (s : σ) (j : Fin (F.slotCount sort s)) (a : F.X s) (e : Matrix Y Unit ℂ),
      KY.Pn sort R full eX * (col ((famWires R full).γ s j a) ⊗ₖ e) =
        ∑ b, (passageBlock (KY.passOf eX s) b (eX s a) * e) ⊗ₖ
          col ((famWires R full).γ (π s) (PermPasses.numShift sort full eX s j) b) :=
  ⟨fun w hw => fam_wordBeta_actions R full x r w hw, perm_numMap_commutes R full x r KX KY eX t ht,
    fun s j a e => (KY.permPass sort R full eX).slide s j a e⟩

/-- **The numbered parts of a decomposition commute with both actions**, for a wire `Y` passed with a permutation and a
decomposition `θ` of `Y` by `L_s` commuting with the passages of the list wire (through `L_s`, passed by the family,
then through `Y`). -/
theorem perm_Theta_commutes {π : Equiv.Perm σ} {Y : Type} [Fintype Y] [DecidableEq Y] (K : PermPasses F π Y)
    (eX : ∀ s, F.X s ≃ F.X (π s)) (s : σ) (θ : Matrix Y (F.X s × Y) ℂ)
    (hθ : K.Pn sort R full eX * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ θ) =
      (θ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *
        successiveCarrierPassage (F.compPass (F.lineCarrier s) sort R.ι) (K.Pn sort R full eX))
    (j : Fin (F.slotCount sort s)) :
    (famAlg R).Commutes (K.Pn sort R full eX) (K.Pn sort R full eX) ((famWires R full).Theta θ j) := by
  have hu := successiveCarrierPassage_unitary (F.compPass (F.lineCarrier s) sort R.ι) (K.Pn sort R full eX)
    (R.compPass_unitary' (F.lineCarrier s)).1 (R.compPass_unitary' (F.lineCarrier s)).2
    (K.Pn_unitary sort R full eX).1 (K.Pn_unitary sort R full eX).2
  have inv := matrixCarrierNaturality_inverse _ _ θ hθ hu.2 (K.Pn_unitary sort R full eX).1
  exact (famWires R full).Theta_commutes θ j _ _ _ (fam_selfEq R full s)
    (fun _ _ _ => by simp [NumAlg.InNum, famAlg])
    (fun a a' y' y w _ => NumWires.pv_successive _ _ a a' y' y w) inv.symm

/-- **Lemma 13.23 for a family that passes its wires with permutations** (Lemma 14.26(ii)(f)): let `L_s` decompose a
wire `Y` passed with `π` by `θ`, with projections `Q_a` of rank at most one, `θ` commuting with the passages of the list
wire, and let the decomposition be carried as in (ii)(f): `θ = θ' f_s`, with `θ' : Y ⊗ L_{π(s)} → Y` decomposing by
projections `Q'_b` of rank at most one that pass as the labels of `L_{π(s)}`. Then `N ⊗ Y` is the orthogonal sum of the
ranges of the numbered parts `Θ_j`, one for each number, and each numbered part is single. -/
theorem perm_numberedParts_single (W : Wedderburn (famAlg R)) {π : Equiv.Perm σ} {Y : Type} [Fintype Y]
    [DecidableEq Y] (K : PermPasses F π Y) (eX : ∀ s, F.X s ≃ F.X (π s)) (s : σ) (θ : Matrix Y (F.X s × Y) ℂ)
    (herm : ∀ a, (NumWires.decQ θ a).IsHermitian)
    (idem : ∀ a, NumWires.decQ θ a * NumWires.decQ θ a = NumWires.decQ θ a)
    (sum : ∑ a, NumWires.decQ θ a = 1) (rank : ∀ a, (NumWires.decQ θ a).rank ≤ 1)
    (hθc : K.Pn sort R full eX * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ θ) =
      (θ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *
        successiveCarrierPassage (F.compPass (F.lineCarrier s) sort R.ι) (K.Pn sort R full eX))
    (pii : Matrix (F.X (π s) × F.X (π s)) (F.X (π s) × F.X (π s)) ℂ)
    (hfix : pii * SymPlGH.Evaluation.Frames.copyMatrix (F.X (π s)) =
      SymPlGH.Evaluation.Frames.copyMatrix (F.X (π s)))
    (θ' : Matrix Y (Y × F.X (π s)) ℂ)
    (passes' : ∀ b a, passageBlock K.fpass ⟨π s, b⟩ ⟨s, a⟩ * θ' =
      θ' * ∑ h, passageBlock K.fpass ⟨π s, h⟩ ⟨s, a⟩ ⊗ₖ passageBlock pii b h)
    (herm' : ∀ b, (Matrix.of fun y y' => θ' y (y', b)).IsHermitian)
    (idem' : ∀ b, (Matrix.of fun y y' => θ' y (y', b)) * (Matrix.of fun y y' => θ' y (y', b)) =
      Matrix.of fun y y' => θ' y (y', b))
    (sum' : ∑ b, (Matrix.of fun y y' => θ' y (y', b)) = 1)
    (rank' : ∀ b, (Matrix.of fun y y' => θ' y (y', b)).rank ≤ 1)
    (hθ : θ = θ' * permFMat (K.permPass sort R full eX) s) :
    ((∀ j, (famAlg R).IsMap ((famWires R full).Theta θ j)) ∧
      (∀ j, ((famWires R full).Theta θ j)ᴴ = (famWires R full).Theta θ j) ∧
      (∀ j j', (famWires R full).Theta θ j * (famWires R full).Theta θ j' =
        if j = j' then (famWires R full).Theta θ j else 0) ∧
      ∑ j, (famWires R full).Theta θ j = (famAlg R).O ⊗ₖ (1 : Matrix Y Y ℂ)) ∧
    ∀ j, IsSingle (famAlg R) W (K.Pn sort R full eX)
      (LinearMap.range ((famWires R full).Theta θ j).mulVecLin) := by
  set L := K.permPass sort R full eX
  have hΘ := fun j => perm_Theta_commutes R full K eX s θ hθc j
  have parts := (famWires R full).Theta_parts θ herm idem sum
  have hρ : ∀ w, (famAlg R).InNum w → (famAlg R).ract L.Pn w = rhoPass (famAlg R) L.Pn w :=
    fun w _ => listPass_ract_eq_rho R L w
  have Θidem : ∀ j, (famWires R full).Theta θ j * (famWires R full).Theta θ j = (famWires R full).Theta θ j :=
    fun j => by rw [parts.2.2.1 j j]; simp
  refine ⟨parts, fun j => ?_⟩
  have right := permPass_criterion K sort R full eX s θ hΘ pii hfix θ' passes' herm' idem' sum' hθ j
  exact single_of_forms W L.iso L.coiso hρ (hΘ j) (Θidem j) ((famWires R full).γ s j) (NumWires.decQ θ)
    ((famWires R full).inN s j) (fun a => by rw [(famWires R full).mul_same]; simp)
    ((famWires R full).sum_x s j) idem rank rfl
    ((famWires R full).γ (π s) (PermPasses.numShift sort full eX s j))
    (fun b => Matrix.of fun y y' => θ' y (y', b))
    ((famWires R full).inN _ _) (fun a => by rw [(famWires R full).mul_same]; simp)
    ((famWires R full).sum_x _ _) idem' rank' right

end SymPlGH.Paper.StepsPermutedNumbered
