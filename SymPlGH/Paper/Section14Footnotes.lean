module

public import SymPlGH.Paper.Section14StepsPermutedDiagrams
public import SymPlGH.Paper.Section14StepsPermutedPassage
public import SymPlGH.Paper.Section14StepsPermutedClauses
public import SymPlGH.Paper.Section14StepsPermutedNumbered
public import SymPlGH.Paper.Section14StepsPermutedCriterion
public import SymPlGH.Paper.Section14StepsPermutedParts
public import SymPlGH.Paper.Section14StepsPermutedTree
public import SymPlGH.Paper.Section14StepsPermutedRestriction
public import SymPlGH.Paper.Section14StepsPermutedStrings
public import SymPlGH.Paper.Section14StepsBothLegs

/-!
# Lemmas 14.26 and 14.27, each as one statement

Each theorem states the clauses of the printed lemma in their printed order, and is assembled from the
declarations that prove the clauses one by one.
-/

@[expose] public section

namespace SymPlGH.Paper.StepsPermuted

open SymPlGH.Paper
open scoped Matrix Kronecker

/-- **Lemma 14.26** (Step P: a family whose wires are permuted), all clauses. -/
theorem lemma_14_26 {σ : Type} [Fintype σ] [DecidableEq σ] (F : SymPlGH.Evaluation.Frames.CodeFamily σ)
    (π : Equiv.Perm σ) :
    -- (i): `listCable_read`
    (∀ {Y : Type} [Fintype Y]
        [DecidableEq Y] (K : StepsPermuted.PermPasses F π Y) {m m' : ℕ} (τ : Equiv.Perm (Fin (m + 2)))
        (τ' : Equiv.Perm (Fin (m' + 2))) (D : StepsPermuted.FamDiagram σ (m + 2) (m' + 2)),
        ((1 : Matrix Y Y ℂ) ⊗ₖ (F.fρ m') τ') * K.cable m' *
            (StepsPermuted.famRead F D ⊗ₖ (1 : Matrix Y Y ℂ)) =
          ((1 : Matrix Y Y ℂ) ⊗ₖ StepsPermuted.famRead F (StepsPermuted.FamDiagram.sigmaConj (⇑π) τ τ' D)) *
            (((1 : Matrix Y Y ℂ) ⊗ₖ (F.fρ m) τ) * K.cable m)) ∧
    -- (i), the list wire: `listCable_famRead`
    (∀ {Y : Type} [Fintype Y]
        [DecidableEq Y] (K : StepsPermuted.PermPasses F π Y) {n : ℕ} (sort : Fin (n + 2) → σ)
        (full : ∀ (s : σ), F.slotCount sort s = Fintype.card (F.X s)) (eX : (s : σ) → F.X s ≃ F.X (π s))
        (D : StepsPermuted.FamDiagram σ (n + 2) (n + 2)),
        K.listCable n (StepsPermuted.PermPasses.tau sort full eX) *
            (StepsPermuted.famRead F D ⊗ₖ (1 : Matrix Y Y ℂ)) =
          ((1 : Matrix Y Y ℂ) ⊗ₖ StepsPermuted.famRead F
                (StepsPermuted.FamDiagram.sigmaConj (⇑π) (StepsPermuted.PermPasses.tau sort full eX)
                  (StepsPermuted.PermPasses.tau sort full eX) D)) *
            K.listCable n (StepsPermuted.PermPasses.tau sort full eX)) ∧
    -- (ii)(a), `P_{ΛY}` commutes with `p`: `listCable_range`
    (∀ {Y : Type} [Fintype Y]
        [DecidableEq Y] (K : StepsPermuted.PermPasses F π Y) {n : ℕ} (sort : Fin (n + 2) → σ) {k : ℕ}
        (R : F.SlotResolution sort k) (full : ∀ (s : σ), F.slotCount sort s = Fintype.card (F.X s))
        (eX : (s : σ) → F.X s ≃ F.X (π s)),
        K.listCable n (StepsPermuted.PermPasses.tau sort full eX) *
            ((StepsPermuted.PermPasses.listCoords sort R * (StepsPermuted.PermPasses.listCoords sort R)ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
          ((1 : Matrix Y Y ℂ) ⊗ₖ (StepsPermuted.PermPasses.listCoords sort R * (StepsPermuted.PermPasses.listCoords sort R)ᴴ)) *
            K.listCable n (StepsPermuted.PermPasses.tau sort full eX)) ∧
    -- (ii)(a), `P_{NY}` is unitary: `Pn_unitary`
    (∀ {Y : Type} [Fintype Y]
        [DecidableEq Y] (K : StepsPermuted.PermPasses F π Y) {n : ℕ} (sort : Fin (n + 2) → σ) {k : ℕ}
        (R : F.SlotResolution sort k) (full : ∀ (s : σ), F.slotCount sort s = Fintype.card (F.X s))
        (eX : (s : σ) → F.X s ≃ F.X (π s)),
        (K.Pn sort R full eX)ᴴ * K.Pn sort R full eX = (1 : Matrix (Fin k × Y) (Fin k × Y) ℂ) ∧
          K.Pn sort R full eX * (K.Pn sort R full eX)ᴴ = (1 : Matrix (Y × Fin k) (Y × Fin k) ℂ)) ∧
    -- (ii)(a), `P_{NY}` carries `1_N` across: `Pn_unit`
    (∀ {Y : Type} [Fintype Y]
        [DecidableEq Y] (K : StepsPermuted.PermPasses F π Y) {n : ℕ} (sort : Fin (n + 2) → σ) {k : ℕ}
        (R : F.SlotResolution sort k) (full : ∀ (s : σ), F.slotCount sort s = Fintype.card (F.X s))
        (eX : (s : σ) → F.X s ≃ F.X (π s)) (y' : Y) (v : Fin k) (y : Y),
        ∑ t : Fin k, (R.ιᴴ *ᵥ F.frameUnit sort) t * K.Pn sort R full eX (y', v) (t, y) =
          if y' = y then (R.ιᴴ *ᵥ F.frameUnit sort) v else (0 : ℂ)) ∧
    -- (ii)(a), `P_{NY}` respects the product of `N`: `Pn_mul`
    (∀ {Y : Type} [Fintype Y]
        [DecidableEq Y] (K : StepsPermuted.PermPasses F π Y) {n : ℕ} (sort : Fin (n + 2) → σ) {k : ℕ}
        (R : F.SlotResolution sort k) (full : ∀ (s : σ), F.slotCount sort s = Fintype.card (F.X s))
        (eX : (s : σ) → F.X s ≃ F.X (π s)),
        SymPlGH.CopyPartition.MatrixPassNatural
          (SymPlGH.CopyPartition.successiveCablePassage (K.Pn sort R full eX) (K.Pn sort R full eX)) (K.Pn sort R full eX)
          (F.compMulOf sort R.ι)) ∧
    -- (ii)(b), the first equation: `Pn_Gam`
    (∀ {Y : Type} [Fintype Y]
        [DecidableEq Y] (K : StepsPermuted.PermPasses F π Y) {n : ℕ} (sort : Fin (n + 2) → σ) {k : ℕ}
        (R : F.SlotResolution sort k) (full : ∀ (s : σ), F.slotCount sort s = Fintype.card (F.X s))
        (eX : (s : σ) → F.X s ≃ F.X (π s)) (s : σ) (j : Fin (F.slotCount sort s)),
        K.Pn sort R full eX *
            ((StepsFamilyNumbering.famWires R full).Gam s j ⊗ₖ (1 : Matrix Y Y ℂ)) =
          ((1 : Matrix Y Y ℂ) ⊗ₖ (StepsFamilyNumbering.famWires R full).Gam (π s) (StepsPermuted.PermPasses.numShift sort full eX s j)) *
            K.fMat s) ∧
    -- (ii)(b), the second equation: `oneF_beta_adjoint`
    (∀ {Y : Type} [Fintype Y]
        [DecidableEq Y] (K : StepsPermuted.PermPasses F π Y) {n : ℕ} (sort : Fin (n + 2) → σ) {k : ℕ}
        (R : F.SlotResolution sort k) (full : ∀ (s : σ), F.slotCount sort s = Fintype.card (F.X s))
        (eX : (s : σ) → F.X s ≃ F.X (π s)) (s : σ) (j : Fin (F.slotCount sort s)),
        K.oneF s *
            (((StepsFamilyNumbering.famWires R full).beta s j)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) =
          (K.PnOne sort R full eX s)ᴴ *
            (((1 : Matrix Y Y ℂ) ⊗ₖ ((StepsFamilyNumbering.famWires R full).beta (π s) (StepsPermuted.PermPasses.numShift sort full eX s j))ᴴ) *
              K.Pn sort R full eX)) ∧
    -- (ii)(c): `Pn_ren`
    (∀ {Y : Type} [Fintype Y]
        [DecidableEq Y] (K : StepsPermuted.PermPasses F π Y) {n : ℕ} (sort : Fin (n + 2) → σ) {k : ℕ}
        (R : F.SlotResolution sort k) (full : ∀ (s : σ), F.slotCount sort s = Fintype.card (F.X s))
        (eX : (s : σ) → F.X s ≃ F.X (π s)) (g : SymPlGH.Evaluation.Frames.SlotPerm (F.slotCount sort)),
        K.Pn sort R full eX * (R.α g ⊗ₖ (1 : Matrix Y Y ℂ)) =
          ((1 : Matrix Y Y ℂ) ⊗ₖ R.α (StepsPermuted.renPerm sort full eX g)) *
            K.Pn sort R full eX) ∧
    -- (ii)(d), the passages: `Pn_map`
    (∀ {Y : Type} [Fintype Y]
        [DecidableEq Y] (K : StepsPermuted.PermPasses F π Y) {n : ℕ} {Y' : Type} [Fintype Y']
        [DecidableEq Y'] (K' : StepsPermuted.PermPasses F π Y') (sort : Fin (n + 2) → σ) {k : ℕ}
        (R : F.SlotResolution sort k) (full : ∀ (s : σ), F.slotCount sort s = Fintype.card (F.X s))
        (eX : (s : σ) → F.X s ≃ F.X (π s)) {ψ : Matrix Y' Y ℂ},
        (∀ (s : σ) (b : F.X (π s)) (a : F.X s), K'.fBlock s b a * ψ = ψ * K.fBlock s b a) →
          K'.Pn sort R full eX * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ψ) =
            (ψ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * K.Pn sort R full eX) ∧
    -- (ii)(d), the two actions: `map_commutes`
    (∀ {Y : Type} [Fintype Y]
        [DecidableEq Y] (K : StepsPermuted.PermPasses F π Y) {n : ℕ} {Y' : Type} [Fintype Y']
        [DecidableEq Y'] (K' : StepsPermuted.PermPasses F π Y') (sort : Fin (n + 2) → σ) {k : ℕ}
        (R : F.SlotResolution sort k) (full : ∀ (s : σ), F.slotCount sort s = Fintype.card (F.X s))
        (eX : (s : σ) → F.X s ≃ F.X (π s)) {ψ : Matrix Y' Y ℂ},
        (∀ (s : σ) (b : F.X (π s)) (a : F.X s), K'.fBlock s b a * ψ = ψ * K.fBlock s b a) →
          ∀ (w : Fin k → ℂ),
            ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ψ) *
                  (StepsFamilyNumbering.famAlg R).lact w =
                (StepsFamilyNumbering.famAlg R).lact w *
                  ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ψ) ∧
              ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ψ) *
                  (StepsFamilyNumbering.famAlg R).ract (K.Pn sort R full eX) w =
                (StepsFamilyNumbering.famAlg R).ract (K'.Pn sort R full eX) w *
                  ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ψ)) ∧
    -- (ii)(e): `Pn_unit`
    (∀ {Y : Type} [Fintype Y]
        [DecidableEq Y] (K : StepsPermuted.PermPasses F π Y) {n : ℕ} (sort : Fin (n + 2) → σ) {k : ℕ}
        (R : F.SlotResolution sort k) (full : ∀ (s : σ), F.slotCount sort s = Fintype.card (F.X s))
        (eX : (s : σ) → F.X s ≃ F.X (π s)) (y' : Y) (v : Fin k) (y : Y),
        ∑ t : Fin k, (R.ιᴴ *ᵥ F.frameUnit sort) t * K.Pn sort R full eX (y', v) (t, y) =
          if y' = y then (R.ιᴴ *ᵥ F.frameUnit sort) v else (0 : ℂ)) ∧
    -- (ii)(f), Lemma 13.21: `perm_numbered_identities`
    (∀ {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
        (R : F.SlotResolution sort k) (full : ∀ (s : σ), F.slotCount sort s = Fintype.card (F.X s))
        (x : StepsFamilyNumbering.Leg F sort) (r : List (StepsFamilyNumbering.Leg F sort)) {X Y : Type}
        [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
        (KX : StepsPermuted.PermPasses F π X) (KY : StepsPermuted.PermPasses F π Y) (eX : (s : σ) → F.X s ≃ F.X (π s))
        (t : Matrix Y (StepsFamilyNumbering.WordT F sort x r × X) ℂ),
        KY.Pn sort R full eX * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ t) =
            (t ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *
              SymPlGH.CopyPartition.successiveCarrierPassage (F.compPass (StepsFamilyNumbering.WordC F sort x r) sort R.ι)
                (KX.Pn sort R full eX) →
          (∀ (w : Fin k → ℂ),
              (StepsFamilyNumbering.famAlg R).InNum w →
                (StepsFamilyNumbering.wordBeta R full x r * (StepsFamilyNumbering.famAlg R).lact w =
                      SymPlGH.Evaluation.Odd.Structure.leftMulM (StepsFamilyNumbering.famAlg R).m w *
                        StepsFamilyNumbering.wordBeta R full x r ∧
                    StepsFamilyNumbering.wordBeta R full x r *
                        (StepsFamilyNumbering.famAlg R).ract (F.compPass (StepsFamilyNumbering.WordC F sort x r) sort R.ι) w =
                      SymPlGH.Evaluation.Odd.Structure.rightMulM (StepsFamilyNumbering.famAlg R).m w *
                        StepsFamilyNumbering.wordBeta R full x r) ∧
                  (StepsFamilyNumbering.famAlg R).lact w * StepsFamilyNumbering.wordBetaAdj R full x r =
                      StepsFamilyNumbering.wordBetaAdj R full x r *
                        SymPlGH.Evaluation.Odd.Structure.leftMulM (StepsFamilyNumbering.famAlg R).m w ∧
                    (StepsFamilyNumbering.famAlg R).ract (F.compPass (StepsFamilyNumbering.WordC F sort x r) sort R.ι) w *
                        StepsFamilyNumbering.wordBetaAdj R full x r =
                      StepsFamilyNumbering.wordBetaAdj R full x r *
                        SymPlGH.Evaluation.Odd.Structure.rightMulM (StepsFamilyNumbering.famAlg R).m w) ∧
            (StepsFamilyNumbering.famAlg R).Commutes (KX.Pn sort R full eX) (KY.Pn sort R full eX)
                (StepsNumberedAlgebra.numMap (StepsFamilyNumbering.wordBetaAdj R full x r) t) ∧
              ∀ (s : σ) (j : Fin (F.slotCount sort s)) (a : F.X s) (e : Matrix Y Unit ℂ),
                KY.Pn sort R full eX *
                    (StepsNumberedAlgebra.col ((StepsFamilyNumbering.famWires R full).γ s j a) ⊗ₖ e) =
                  ∑ b : F.X (π s),
                    ((SymPlGH.CopyPartition.passageBlock (KY.passOf eX s) b ((eX s) a) * e) ⊗ₖ StepsNumberedAlgebra.col
                        ((StepsFamilyNumbering.famWires R full).γ (π s) (StepsPermuted.PermPasses.numShift sort full eX s j)
                          b))) ∧
    -- (ii)(f), the step Numbered parts and Lemma 13.23: `perm_numberedParts_single`
    (∀ {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
        (R : F.SlotResolution sort k) (full : ∀ (s : σ), F.slotCount sort s = Fintype.card (F.X s))
        (W : StepsSingleParts.Wedderburn (StepsFamilyNumbering.famAlg R)) {Y : Type} [Fintype Y]
        [DecidableEq Y] (K : StepsPermuted.PermPasses F π Y) (eX : (s : σ) → F.X s ≃ F.X (π s)) (s : σ)
        (θ : Matrix Y (F.X s × Y) ℂ),
        (∀ (a : F.X s), (StepsNumberedAlgebra.NumWires.decQ θ a).IsHermitian) →
          (∀ (a : F.X s),
              StepsNumberedAlgebra.NumWires.decQ θ a * StepsNumberedAlgebra.NumWires.decQ θ a =
                StepsNumberedAlgebra.NumWires.decQ θ a) →
            ∑ a : F.X s, StepsNumberedAlgebra.NumWires.decQ θ a = (1 : Matrix Y Y ℂ) →
              (∀ (a : F.X s), (StepsNumberedAlgebra.NumWires.decQ θ a).rank ≤ 1) →
                K.Pn sort R full eX * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ θ) =
                    (θ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *
                      SymPlGH.CopyPartition.successiveCarrierPassage (F.compPass (F.lineCarrier s) sort R.ι)
                        (K.Pn sort R full eX) →
                  ∀ (pii : Matrix (F.X (π s) × F.X (π s)) (F.X (π s) × F.X (π s)) ℂ),
                    pii * SymPlGH.Evaluation.Frames.copyMatrix (F.X (π s)) =
                        SymPlGH.Evaluation.Frames.copyMatrix (F.X (π s)) →
                      ∀ (θ' : Matrix Y (Y × F.X (π s)) ℂ),
                        (∀ (b : F.X (π s)) (a : F.X s),
                            SymPlGH.CopyPartition.passageBlock K.fpass ⟨π s, b⟩ ⟨s, a⟩ * θ' =
                              θ' *
                                ∑ h : F.X (π s),
                                  (SymPlGH.CopyPartition.passageBlock K.fpass ⟨π s, h⟩ ⟨s, a⟩ ⊗ₖ SymPlGH.CopyPartition.passageBlock pii b h)) →
                          (∀ (b : F.X (π s)), (Matrix.of fun (y y' : Y) => θ' y (y', b)).IsHermitian) →
                            (∀ (b : F.X (π s)),
                                ((Matrix.of fun (y y' : Y) => θ' y (y', b)) * Matrix.of fun (y y' : Y) => θ' y (y', b)) =
                                  Matrix.of fun (y y' : Y) => θ' y (y', b)) →
                              (∑ b : F.X (π s), Matrix.of fun (y y' : Y) => θ' y (y', b)) = (1 : Matrix Y Y ℂ) →
                                (∀ (b : F.X (π s)), (Matrix.of fun (y y' : Y) => θ' y (y', b)).rank ≤ 1) →
                                  θ = θ' * StepsPermutedCriterion.permFMat (K.permPass sort R full eX) s →
                                    ((∀ (j : Fin (F.slotCount sort s)),
                                          (StepsFamilyNumbering.famAlg R).IsMap
                                            ((StepsFamilyNumbering.famWires R full).Theta θ j)) ∧
                                        (∀ (j : Fin (F.slotCount sort s)),
                                            ((StepsFamilyNumbering.famWires R full).Theta θ j)ᴴ =
                                              (StepsFamilyNumbering.famWires R full).Theta θ j) ∧
                                          (∀ (j j' : Fin (F.slotCount sort s)),
                                              (StepsFamilyNumbering.famWires R full).Theta θ j *
                                                  (StepsFamilyNumbering.famWires R full).Theta θ j' =
                                                if j = j' then (StepsFamilyNumbering.famWires R full).Theta θ j
                                                else (0 : Matrix (Fin k × Y) (Fin k × Y) ℂ)) ∧
                                            ∑ j : Fin (F.slotCount sort s), (StepsFamilyNumbering.famWires R full).Theta θ j =
                                              ((StepsFamilyNumbering.famAlg R).O ⊗ₖ (1 : Matrix Y Y ℂ))) ∧
                                      ∀ (j : Fin (F.slotCount sort s)),
                                        StepsSingleParts.IsSingle (StepsFamilyNumbering.famAlg R) W (K.Pn sort R full eX)
                                          ((StepsFamilyNumbering.famWires R full).Theta θ j).mulVecLin.range) ∧
    -- (ii)(f), Lemma 13.22: `permPass_criterion`
    (∀ {Y : Type} [Fintype Y]
        [DecidableEq Y] (K : StepsPermuted.PermPasses F π Y) {n : ℕ} (sort : Fin (n + 2) → σ) {k : ℕ}
        (R : F.SlotResolution sort k) (full : ∀ (s : σ), F.slotCount sort s = Fintype.card (F.X s))
        (eX : (s : σ) → F.X s ≃ F.X (π s)) (s : σ) (θ : Matrix Y (F.X s × Y) ℂ),
        (∀ (j : Fin (F.slotCount sort s)),
            (StepsFamilyNumbering.famAlg R).Commutes (K.permPass sort R full eX).Pn (K.permPass sort R full eX).Pn
              ((StepsFamilyNumbering.famWires R full).Theta θ j)) →
          ∀ (pii : Matrix (F.X (π s) × F.X (π s)) (F.X (π s) × F.X (π s)) ℂ),
            pii * SymPlGH.Evaluation.Frames.copyMatrix (F.X (π s)) = SymPlGH.Evaluation.Frames.copyMatrix (F.X (π s)) →
              ∀ (θ' : Matrix Y (Y × F.X (π s)) ℂ),
                (∀ (b : F.X (π s)) (a : F.X s),
                    SymPlGH.CopyPartition.passageBlock K.fpass ⟨π s, b⟩ ⟨s, a⟩ * θ' =
                      θ' *
                        ∑ h : F.X (π s),
                          (SymPlGH.CopyPartition.passageBlock K.fpass ⟨π s, h⟩ ⟨s, a⟩ ⊗ₖ SymPlGH.CopyPartition.passageBlock pii b h)) →
                  (∀ (b : F.X (π s)), (Matrix.of fun (y y' : Y) => θ' y (y', b)).IsHermitian) →
                    (∀ (b : F.X (π s)),
                        ((Matrix.of fun (y y' : Y) => θ' y (y', b)) * Matrix.of fun (y y' : Y) => θ' y (y', b)) =
                          Matrix.of fun (y y' : Y) => θ' y (y', b)) →
                      (∑ b : F.X (π s), Matrix.of fun (y y' : Y) => θ' y (y', b)) = (1 : Matrix Y Y ℂ) →
                        θ = θ' * StepsPermutedCriterion.permFMat (K.permPass sort R full eX) s →
                          ∀ (j : Fin (F.slotCount sort s)),
                            (K.permPass sort R full eX).Pn * (StepsFamilyNumbering.famWires R full).Theta θ j *
                                (K.permPass sort R full eX).Pnᴴ =
                              ∑ b : F.X (π s),
                                ((Matrix.of fun (y y' : Y) => θ' y (y', b)) ⊗ₖ (SymPlGH.Evaluation.Odd.Structure.leftMulM (StepsFamilyNumbering.famAlg R).m
                                      ((StepsFamilyNumbering.famWires R full).γ (π s)
                                        (StepsPermuted.PermPasses.numShift sort full eX s j) b) *
                                    (StepsFamilyNumbering.famAlg R).O))) ∧
    -- (ii)(f), Lemma 13.25: `perm_tree`
    (∀ {n : ℕ} (sort : Fin (n + 2) → σ) {k : ℕ}
        (R : F.SlotResolution sort k) (full : ∀ (s : σ), F.slotCount sort s = Fintype.card (F.X s)) {π' : Equiv.Perm σ}
        {Y V Y'' X X' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
        [Fintype Y''] [DecidableEq Y''] [Fintype X] [DecidableEq X] [Fintype X']
        [DecidableEq X'] (KY : StepsPermuted.PermPasses F π Y) (KV : StepsPermuted.PermPasses F π V)
        (KY'' : StepsPermuted.PermPasses F π Y'') (KX : StepsPermuted.PermPasses F π' X)
        (KX' : StepsPermuted.PermPasses F π' X') (eX : (s : σ) → F.X s ≃ F.X (π s)) (eX' : (s : σ) → F.X s ≃ F.X (π' s))
        (eXs : (s : σ) → F.X s ≃ F.X ((π' * π) s)) (f : Matrix V Y ℂ) (q : Matrix Y'' V ℂ) (f' : Matrix X' X ℂ),
        have A := StepsFamilyTree.famRegAlg R;
        have PY := StepsPermutedTree.permRefPass sort R full KY eX;
        have PV := StepsPermutedTree.permRefPass sort R full KV eX;
        ((∀ (x : Fin k → ℂ),
              SymPlGH.Evaluation.Odd.Record.completion A PY PV f * edgeLeftAct A x =
                (SymPlGH.Evaluation.Odd.Record.leftMulR A x ⊗ₖ (1 : Matrix V V ℂ)) *
                  SymPlGH.Evaluation.Odd.Record.completion A PY PV f) ∧
            (∀ (z : Fin k → ℂ),
                SymPlGH.Evaluation.Odd.Record.completion A PY PV f * edgeRightAct A PY z =
                  numberedRightAct A PV z * SymPlGH.Evaluation.Odd.Record.completion A PY PV f) ∧
              SymPlGH.Evaluation.Odd.Record.completion A PY PV f * edgeUnits A = unitCols A * f ∧
                (∀ (T : Matrix (Fin k × V) ((Fin k × Fin k) × Y) ℂ),
                    (∀ (x : Fin k → ℂ),
                        T * edgeLeftAct A x =
                          (SymPlGH.Evaluation.Odd.Record.leftMulR A x ⊗ₖ (1 : Matrix V V ℂ)) *
                            T) →
                      (∀ (z : Fin k → ℂ), T * edgeRightAct A PY z = numberedRightAct A PV z * T) →
                        T * edgeUnits A = unitCols A * f → T = SymPlGH.Evaluation.Odd.Record.completion A PY PV f) ∧
                  (PV.c * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) =
                      (f ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * PY.c →
                    SymPlGH.Evaluation.Odd.Record.completion A PY PV f =
                      Matrix.of fun (p : Fin k × V) (r : (Fin k × Fin k) × Y) => A.mul p.1 r.1 * f p.2 r.2)) ∧
          (SymPlGH.Evaluation.Odd.Record.completion A PY (StepsPermutedTree.permRefPass sort R full KY'' eX) (q * f) =
                SymPlGH.Evaluation.Odd.Record.compNode A
                  (SymPlGH.Evaluation.Odd.Record.completion A PV (StepsPermutedTree.permRefPass sort R full KY'' eX) q)
                  (SymPlGH.Evaluation.Odd.Record.completion A PY PV f) ∧
              ∀ (i : Fin k) (y'' : Y'') (a b : Fin k) (y : Y),
                SymPlGH.Evaluation.Odd.Record.completion A PY (StepsPermutedTree.permRefPass sort R full KY'' eX) (q * f)
                    (i, y'') ((a, b), y) =
                  ∑ t : Fin k,
                    ∑ v : V,
                      SymPlGH.Evaluation.Odd.Record.completion A PV (StepsPermutedTree.permRefPass sort R full KY'' eX) q
                          (i, y'') ((a, t), v) *
                        ∑ u : Fin k, A.unit u * SymPlGH.Evaluation.Odd.Record.completion A PY PV f (t, v) ((u, b), y)) ∧
            SymPlGH.Evaluation.Odd.Record.completion A
                  (StepsPermutedTree.permRefPass sort R full (StepsPermuted.stringPasses KY KX) eXs)
                  (StepsPermutedTree.permRefPass sort R full (StepsPermuted.stringPasses KV KX') eXs)
                  (f ⊗ₖ f') =
                SymPlGH.Evaluation.Odd.Record.tensorNode A PY (SymPlGH.Evaluation.Odd.Record.completion A PY PV f)
                  (SymPlGH.Evaluation.Odd.Record.completion A (StepsPermutedTree.permRefPass sort R full KX eX')
                    (StepsPermutedTree.permRefPass sort R full KX' eX') f') ∧
              ∀ (z : Matrix Unit Unit ℂ) (i a b : Fin k),
                SymPlGH.Evaluation.Odd.Record.completion A (SymPlGH.Evaluation.Odd.Record.RefPassage.trivial (Fin k) ℂ)
                    (SymPlGH.Evaluation.Odd.Record.RefPassage.trivial (Fin k) ℂ) z (i, ()) ((a, b), ()) =
                  z () () * A.mul i (a, b)) ∧
    -- (ii)(f), Lemma 13.27: `perm_renumberings`
    (∀ {n : ℕ} (sort : Fin (n + 2) → σ) {k : ℕ}
        (R : F.SlotResolution sort k) (full : ∀ (s : σ), F.slotCount sort s = Fintype.card (F.X s)) {Y : Type} [Fintype Y] [DecidableEq Y] (K : StepsPermuted.PermPasses F π Y)
        (eX : (s : σ) → F.X s ≃ F.X (π s)),
        (∀ (g h : SymPlGH.Evaluation.Frames.SlotPerm (F.slotCount sort)),
            F.compPi sort R.ι R.α g * (F.compPi sort R.ι R.α h)ᴴ =
              if g = h then (1 : Matrix (Fin k) (Fin k) ℂ) else (0 : Matrix (Fin k) (Fin k) ℂ)) ∧
          ∑ g : SymPlGH.Evaluation.Frames.SlotPerm (F.slotCount sort), (F.compPi sort R.ι R.α g)ᴴ * F.compPi sort R.ι R.α g =
              (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ) ∧
            (∀ (g h : SymPlGH.Evaluation.Frames.SlotPerm (F.slotCount sort)),
                StepsFamilyTree.resQ R g * StepsFamilyTree.resQ R h =
                  if g = h then StepsFamilyTree.resQ R g else (0 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ)) ∧
              (∀ (g : SymPlGH.Evaluation.Frames.SlotPerm (F.slotCount sort)),
                  (StepsFamilyTree.resQ R g)ᴴ = StepsFamilyTree.resQ R g) ∧
                (∀ (g : SymPlGH.Evaluation.Frames.SlotPerm (F.slotCount sort)) (i a b c : Fin k),
                    ∑ t : Fin k, F.compPi sort R.ι R.α g i (t, c) * F.compMulOf sort R.ι t (a, b) =
                      ∑ t : Fin k, F.compMulOf sort R.ι i (a, t) * F.compPi sort R.ι R.α g t (b, c)) ∧
                  (∀ (g : SymPlGH.Evaluation.Frames.SlotPerm (F.slotCount sort)) (i a b c : Fin k),
                      ∑ t : Fin k, F.compPi sort R.ι R.α g i (a, t) * F.compMulOf sort R.ι t (b, c) =
                        ∑ t : Fin k,
                          ∑ s : Fin k, F.compMulOf sort R.ι i (t, s) * F.compPi sort R.ι R.α g t (a, b) * R.α g s c) ∧
                    (∀ (g : SymPlGH.Evaluation.Frames.SlotPerm (F.slotCount sort)),
                        K.Pn sort R full eX * (R.α g ⊗ₖ (1 : Matrix Y Y ℂ)) =
                          ((1 : Matrix Y Y ℂ) ⊗ₖ R.α (StepsPermuted.renPerm sort full eX g)) *
                            K.Pn sort R full eX) ∧
                      (∀ (g h k' : SymPlGH.Evaluation.Frames.SlotPerm (F.slotCount sort)),
                          k' ≠ g * h →
                            Renumberings.branch (F.compMulOf sort R.ι) (R.ιᴴ *ᵥ F.frameUnit sort) R.α g h *
                                (F.compPi sort R.ι R.α k')ᴴ =
                              (0 : Matrix (Fin k × Fin k) (Fin k) ℂ)) ∧
                        (∀ (g : SymPlGH.Evaluation.Frames.SlotPerm (F.slotCount sort)),
                            K.P2 sort R full eX *
                                (StepsPermuted.PermPasses.permQg sort R g ⊗ₖ (1 : Matrix Y Y ℂ)) =
                              ((1 : Matrix Y Y ℂ) ⊗ₖ StepsPermuted.PermPasses.permQg sort R (StepsPermuted.renPerm sort full eX g)) *
                                K.P2 sort R full eX) ∧
                          (∀ (g : SymPlGH.Evaluation.Frames.SlotPerm (F.slotCount sort)) (j : Fin (n + 2)),
                              F.compPi sort R.ι R.α g *
                                  ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Renumberings.slotMat F sort R j) =
                                Renumberings.slotBeta F sort R (((SymPlGH.Evaluation.Frames.slotPerm sort) g) j)) ∧
                            (∀ (j i : Fin (n + 2)),
                                Renumberings.comparison R j i =
                                  ∑ g : SymPlGH.Evaluation.Frames.SlotPerm (F.slotCount sort) with
                                    ((SymPlGH.Evaluation.Frames.slotPerm sort) g) i = j, StepsFamilyTree.resQ R g) ∧
                              ∀ (g : SymPlGH.Evaluation.Frames.SlotPerm (F.slotCount sort)),
                                StepsFamilyTree.resQ R g =
                                  (List.ofFn fun (i : Fin (n + 2)) =>
                                      Renumberings.comparison R (((SymPlGH.Evaluation.Frames.slotPerm sort) g) i) i).prod) ∧
    -- (ii)(f), Lemma 13.28: `perm_restriction`
    (∀ {n : ℕ} (sort : Fin (n + 2) → σ) {k : ℕ}
        (R : F.SlotResolution sort k) (full : ∀ (s : σ), F.slotCount sort s = Fintype.card (F.X s)) {Y : Type} [Fintype Y] [DecidableEq Y] (K : StepsPermuted.PermPasses F π Y)
        (eX : (s : σ) → F.X s ≃ F.X (π s)) {V : Type} [Fintype V] [DecidableEq V]
        (KV : StepsPermuted.PermPasses F π V) (f : Matrix V Y ℂ),
        have p := R.ι * R.ιᴴ;
        have fl :=
          SymPlGH.Evaluation.Odd.Record.completion StepsFamilyTree.frameRegAlg (StepsPermutedTree.permListPass sort full K eX)
            (StepsPermutedTree.permListPass sort full KV eX) f;
        F.frameMul sort * (p ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) =
            p * F.frameMul sort ∧
          F.frameMul sort * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ p) =
              p * F.frameMul sort ∧
            (∀ {π' : Equiv.Perm σ} {Z : Type} [Fintype Z] [DecidableEq Z]
                (KZ : StepsPermuted.PermPasses F π' Z) (eZ : (s : σ) → F.X s ≃ F.X (π' s)),
                (StepsPermutedTree.permListPass sort full KZ eZ).c *
                    (p ⊗ₖ (1 : Matrix Z Z ℂ)) =
                  ((1 : Matrix Z Z ℂ) ⊗ₖ p) *
                    (StepsPermutedTree.permListPass sort full KZ eZ).c) ∧
              fl *
                    ((p ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) =
                  (p ⊗ₖ (1 : Matrix V V ℂ)) * fl ∧
                (p ⊗ₖ (1 : Matrix V V ℂ)) * fl =
                    fl *
                      (((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ p) ⊗ₖ (1 : Matrix Y Y ℂ)) ∧
                  (R.ιᴴ ⊗ₖ (1 : Matrix V V ℂ)) *
                        ((p ⊗ₖ (1 : Matrix V V ℂ)) * fl) *
                      ((R.ι ⊗ₖ R.ι) ⊗ₖ (1 : Matrix Y Y ℂ)) =
                    SymPlGH.Evaluation.Odd.Record.completion (StepsFamilyTree.famRegAlg R)
                      (StepsPermutedTree.permRefPass sort R full K eX) (StepsPermutedTree.permRefPass sort R full KV eX) f) ∧
    -- (iii): `P2_Qg`
    (∀ {Y : Type} [Fintype Y]
        [DecidableEq Y] (K : StepsPermuted.PermPasses F π Y) {n : ℕ} (sort : Fin (n + 2) → σ) {k : ℕ}
        (R : F.SlotResolution sort k) (full : ∀ (s : σ), F.slotCount sort s = Fintype.card (F.X s))
        (eX : (s : σ) → F.X s ≃ F.X (π s)) (g : SymPlGH.Evaluation.Frames.SlotPerm (F.slotCount sort)),
        K.P2 sort R full eX *
            (StepsPermuted.PermPasses.permQg sort R g ⊗ₖ (1 : Matrix Y Y ℂ)) =
          ((1 : Matrix Y Y ℂ) ⊗ₖ StepsPermuted.PermPasses.permQg sort R (StepsPermuted.renPerm sort full eX g)) *
            K.P2 sort R full eX) ∧
    -- (iii), the branching: `branch_through`
    (∀ {Y : Type} [Fintype Y]
        [DecidableEq Y] (K : StepsPermuted.PermPasses F π Y) {n : ℕ} (sort : Fin (n + 2) → σ) {k : ℕ}
        (R : F.SlotResolution sort k) (full : ∀ (s : σ), F.slotCount sort s = Fintype.card (F.X s))
        (eX : (s : σ) → F.X s ≃ F.X (π s)) (g h g'' : SymPlGH.Evaluation.Frames.SlotPerm (F.slotCount sort)),
        g'' ≠ g * h →
          K.P2 sort R full eX *
                (StepsPermuted.PermPasses.permQg sort R h ⊗ₖ (1 : Matrix Y Y ℂ)) =
              ((1 : Matrix Y Y ℂ) ⊗ₖ StepsPermuted.PermPasses.permQg sort R (StepsPermuted.renPerm sort full eX h)) *
                K.P2 sort R full eX ∧
            Renumberings.branch (F.compMulOf sort R.ι) (R.ιᴴ *ᵥ F.frameUnit sort) R.α g h * (F.compPi sort R.ι R.α g'')ᴴ =
              (0 : Matrix (Fin k × Fin k) (Fin k) ℂ)) ∧
    -- (iv), strings: `stringPasses_Pn`
    (∀ {n : ℕ} (sort : Fin (n + 2) → σ) {k : ℕ}
        (R : F.SlotResolution sort k) (full : ∀ (s : σ), F.slotCount sort s = Fintype.card (F.X s)) {π' : Equiv.Perm σ}
        {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
        (K : StepsPermuted.PermPasses F π Y) (K' : StepsPermuted.PermPasses F π' Y') (eX : (s : σ) → F.X s ≃ F.X (π s))
        (eX' : (s : σ) → F.X s ≃ F.X (π' s)) (eXs : (s : σ) → F.X s ≃ F.X ((π' * π) s)),
        (StepsPermuted.stringPasses K K').Pn sort R full eXs =
          SymPlGH.CopyPartition.successiveCarrierPassage (K.Pn sort R full eX) (K'.Pn sort R full eX')) ∧
    -- (iv), duals: `dualPasses_Pn`
    (∀ {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
        (R : F.SlotResolution sort k) {Y : Type} [Fintype Y] [DecidableEq Y]
        (K : StepsPermuted.PermPasses F π Y) (full : ∀ (s : σ), F.slotCount sort s = Fintype.card (F.X s))
        (eX : (s : σ) → F.X s ≃ F.X (π s)) (eX' : (s : σ) → F.X s ≃ F.X (π⁻¹ s)) (j : Y) (h t : Fin k) (i : Y),
        (StepsPermuted.dualPasses K).Pn sort R full eX' (j, h) (t, i) = star (K.Pn sort R full eX (j, t) (h, i))) ∧
    -- (iv), the cup: `cup_commutes`
    (∀ {Y : Type} [Fintype Y]
        [DecidableEq Y] (K : StepsPermuted.PermPasses F π Y) {n : ℕ} (sort : Fin (n + 2) → σ) {k : ℕ}
        (R : F.SlotResolution sort k) (full : ∀ (s : σ), F.slotCount sort s = Fintype.card (F.X s))
        (eX2 : (s : σ) → F.X s ≃ F.X ((π⁻¹ * π) s)) (w : Fin k → ℂ),
        (StepsPermuted.stringPasses K (StepsPermuted.dualPasses K)).Pn sort R full eX2 *
              ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ StepsPermuted.stringCupY (Y := Y)) =
            (StepsPermuted.stringCupY (Y := Y) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *
              StepsPermuted.trivialPass.Pn sort R full eX2 ∧
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ StepsPermuted.stringCupY (Y := Y)) *
                (StepsFamilyNumbering.famAlg R).lact w =
              (StepsFamilyNumbering.famAlg R).lact w *
                ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ StepsPermuted.stringCupY (Y := Y)) ∧
            ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ StepsPermuted.stringCupY (Y := Y)) *
                (StepsFamilyNumbering.famAlg R).ract (StepsPermuted.trivialPass.Pn sort R full eX2) w =
              (StepsFamilyNumbering.famAlg R).ract
                  ((StepsPermuted.stringPasses K (StepsPermuted.dualPasses K)).Pn sort R full eX2) w *
                ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ StepsPermuted.stringCupY (Y := Y))) ∧
    -- (iv), the pairing: `pairing_commutes`
    (∀ {Y : Type} [Fintype Y]
        [DecidableEq Y] (K : StepsPermuted.PermPasses F π Y) {n : ℕ} (sort : Fin (n + 2) → σ) {k : ℕ}
        (R : F.SlotResolution sort k) (full : ∀ (s : σ), F.slotCount sort s = Fintype.card (F.X s))
        (eX2 : (s : σ) → F.X s ≃ F.X ((π⁻¹ * π) s)) (w : Fin k → ℂ),
        StepsPermuted.trivialPass.Pn sort R full eX2 *
              ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (StepsPermuted.stringCupY (Y := Y))ᴴ) =
            ((StepsPermuted.stringCupY (Y := Y))ᴴ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *
              (StepsPermuted.stringPasses K (StepsPermuted.dualPasses K)).Pn sort R full eX2 ∧
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (StepsPermuted.stringCupY (Y := Y))ᴴ) *
                (StepsFamilyNumbering.famAlg R).lact w =
              (StepsFamilyNumbering.famAlg R).lact w *
                ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (StepsPermuted.stringCupY (Y := Y))ᴴ) ∧
            ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (StepsPermuted.stringCupY (Y := Y))ᴴ) *
                (StepsFamilyNumbering.famAlg R).ract
                  ((StepsPermuted.stringPasses K (StepsPermuted.dualPasses K)).Pn sort R full eX2) w =
              (StepsFamilyNumbering.famAlg R).ract (StepsPermuted.trivialPass.Pn sort R full eX2) w *
                ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (StepsPermuted.stringCupY (Y := Y))ᴴ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact StepsPermuted.PermPasses.listCable_read
  · exact StepsPermuted.PermPasses.listCable_famRead
  · exact StepsPermuted.PermPasses.listCable_range
  · exact StepsPermuted.PermPasses.Pn_unitary
  · exact StepsPermuted.PermPasses.Pn_unit
  · exact StepsPermuted.PermPasses.Pn_mul
  · exact StepsPermuted.PermPasses.Pn_Gam
  · exact StepsPermuted.PermPasses.oneF_beta_adjoint
  · exact StepsPermuted.Pn_ren
  · exact StepsPermuted.Pn_map
  · exact StepsPermuted.map_commutes
  · exact StepsPermuted.PermPasses.Pn_unit
  · intros; apply StepsPermutedNumbered.perm_numbered_identities (π := π); assumption
  · intros; apply StepsPermutedNumbered.perm_numberedParts_single (π := π) <;> assumption
  · exact StepsPermutedCriterion.permPass_criterion
  · intros; apply StepsPermutedTree.perm_tree (π := π)
  · intros; apply StepsPermutedTree.perm_renumberings (π := π)
  · intros; apply StepsPermutedTree.perm_restriction (π := π)
  · exact StepsPermuted.PermPasses.P2_Qg
  · exact StepsPermuted.PermPasses.branch_through
  · intros; apply StepsPermutedStrings.stringPasses_Pn (π := π)
  · intros; apply StepsPermutedParts.dualPasses_Pn (π := π)
  · exact StepsPermuted.cup_commutes
  · exact StepsPermuted.pairing_commutes

end SymPlGH.Paper.StepsPermuted

namespace SymPlGH.Paper.StepsBothLegs

open SymPlGH.Paper
open scoped Matrix Kronecker

/-- **Lemma 14.27** (both legs of an edge), all clauses and the consequence. -/
theorem lemma_14_27 :
    -- (i): `carry_mul`
    (∀ {K X : Type} [Fintype K] [DecidableEq K] [Fintype X]
        [DecidableEq X] {pass : Matrix (X × K) (K × X) ℂ},
        SymPlGH.CopyPartition.CheckerboardBlockProjections pass →
          ∀ (Z Z' : Matrix K K ℂ) (x' z' : K),
            StepsBothLegs.carry pass (Z * Z') x' z' =
              ∑ x'' : K, StepsBothLegs.carry pass Z x' x'' * StepsBothLegs.carry pass Z' x'' z') ∧
    -- (ii): `bothLegs_string`
    (∀ {K X X' : Type} [Fintype K] [DecidableEq K] [Fintype X]
        [DecidableEq X] [Fintype X'] [DecidableEq X'] (pass : Matrix (X × K) (K × X) ℂ)
        (pass' : Matrix (X' × K) (K × X') ℂ),
        StepsBothLegs.bothLegs (StepsBothLegs.stringPass pass pass') =
          (((1 : Matrix X X ℂ) ⊗ₖ StepsBothLegs.bothLegs pass') *
                (StepsBothLegs.bothLegs pass ⊗ₖ (1 : Matrix X' X' ℂ)).submatrix
                  (⇑(Equiv.prodAssoc X (K × K) X').symm) id).submatrix
            ⇑(Equiv.prodAssoc X X' (K × K)) ⇑(Equiv.prodAssoc (K × K) X X').symm) ∧
    -- (iii): `bothLegs_map`
    (∀ {K X X' : Type} [Fintype K] [DecidableEq K] [Fintype X]
        [DecidableEq X] [Fintype X'] [DecidableEq X'] {pass : Matrix (X × K) (K × X) ℂ}
        {pass' : Matrix (X' × K) (K × X') ℂ} {f : Matrix X' X ℂ},
        (∀ (x' x : K), SymPlGH.CopyPartition.passageBlock pass' x' x * f = f * SymPlGH.CopyPartition.passageBlock pass x' x) →
          StepsBothLegs.bothLegs pass' * ((1 : Matrix (K × K) (K × K) ℂ) ⊗ₖ f) =
            (f ⊗ₖ (1 : Matrix (K × K) (K × K) ℂ)) * StepsBothLegs.bothLegs pass) ∧
    -- the consequence: `labelPassage_map`
    (∀ {K X X' G : Type} [Fintype K] [DecidableEq K] [Fintype X]
        [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype G] [DecidableEq G]
        {pass : Matrix (X × K) (K × X) ℂ} {pass' : Matrix (X' × K) (K × X') ℂ} {f : Matrix X' X ℂ},
        (∀ (x' x : K), SymPlGH.CopyPartition.passageBlock pass' x' x * f = f * SymPlGH.CopyPartition.passageBlock pass x' x) →
          ∀ {ι : Matrix (K × K) G ℂ},
            ιᴴ * ι = (1 : Matrix G G ℂ) →
              ∀ {P : Matrix (X × G) (G × X) ℂ} {P' : Matrix (X' × G) (G × X') ℂ},
                StepsBothLegs.bothLegs pass * (ι ⊗ₖ (1 : Matrix X X ℂ)) =
                    ((1 : Matrix X X ℂ) ⊗ₖ ι) * P →
                  StepsBothLegs.bothLegs pass' * (ι ⊗ₖ (1 : Matrix X' X' ℂ)) =
                      ((1 : Matrix X' X' ℂ) ⊗ₖ ι) * P' →
                    P' * ((1 : Matrix G G ℂ) ⊗ₖ f) =
                      (f ⊗ₖ (1 : Matrix G G ℂ)) * P) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact StepsBothLegs.carry_mul
  · exact StepsBothLegs.bothLegs_string
  · exact StepsBothLegs.bothLegs_map
  · exact StepsBothLegs.labelPassage_map

end SymPlGH.Paper.StepsBothLegs
