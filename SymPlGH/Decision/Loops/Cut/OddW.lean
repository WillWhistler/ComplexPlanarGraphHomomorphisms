module

public import SymPlGH.Decision.Loops.Cut.Ratios
public import SymPlGH.Decision.Loops.Cut.Odd

/-!
# The letters of the natural category of the odd detector data and the actual loop graph (Section 44)

Theorem 44.3 and Section 44 at the odd detector data (`OddDetectorData`). The natural
category of Section 44 contains the letters `W`, `Wᵛ`, the position projections, the seed and the line maps of
Theorem 44.3 (`OddW`: the cups and caps of `W` and `Wᵛ`, the seed and its
adjoint, the position projections, the charts, and the chains `P` with their passages through `W` are arrows of
`C`; the maps `Ψ` of `z_c U Uᵛ z_c` into two full chains;
the full support of Theorem 15.11). With the full chains of the data, their Frobenius
self-dualities (Section 44) and
(L1) from the position projections being old positions of the data (`OddW.z_pos`, `OddDetectorData.chain_pass`),
these are the letter data of Theorem 44.3 (`OddW.toLetterData`).

At the simple units of the natural category (`exists_unitSplit` with the faithful positive states of the ambient)
the actual loop graph (`LetterData.graph`) passes the checks of the loop graph at every cutoff `ℓ ≥ 4`
(`OddW.checks`), lies among the retained graphs (`OddW.retained`), and its cut setting, the odd setting of
the module `Cut.Odd` (`OddW.setting_eq`), carries the facts of Theorem 44.3 (`OddW.cutFacts`) and the loop-letter
facts (`OddW.loopLetterFacts`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Compile.Bal SymPlGH.Evaluation.Odd.Fine

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

variable (Od : OddDetectorData d)

/-- **The letters, positions, seed and maps in the natural category of the odd detector data** (Section 44). -/
structure OddW (hL hR : ℕ) where
  /-- The letters `W` (`true`) and `Wᵛ` (`false`) as objects of the natural category (Section 44). -/
  U : Bool → NaturalCat Od.Xs
  /-- Section 44: `W ⊣ Wᵛ`, the cups and caps of the letters are arrows of `C`. -/
  pairW : ExactPairing (U true) (U false)
  /-- The position projections `z_c = z^L_l z^R_r` (Section 15). -/
  z : Fin hL × Fin hR → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))
  z_proj : ∀ c, UnitProj (naturalDagger Od.Xs) (z c)
  z_orth : ∀ c c', c ≠ c' → z c ≫ z c' = 0
  z_sum : ∑ c, z c = 𝟙 _
  /-- The position projections are old positions of the detector data (Sections 15 and 44). -/
  z_pos : ∀ c, ∃ c', z c = Od.zN c'
  /-- The seed `v : K → W`, an isometry (Section 15). -/
  seed : 𝟙_ (NaturalCat Od.Xs) ⟶ U true
  seed_iso : IsIsometry (naturalDagger Od.Xs) seed
  /-- The full chains pass the letters (Section 15). -/
  pass : ∀ u p, ∃ f : U u ⊗ (Od.chainTc p).obj.obj ⟶ (Od.chainTc p).obj.obj ⊗ U u,
    IsIsometry (naturalDagger Od.Xs) f
  /-- Section 15: `z_c U Uᵛ z_c` embeds into two full chains. -/
  pair : ∀ (c : Fin hL × Fin hR) (u : Bool), ∃ (p p' : Od.Γ)
    (f : rng (naturalDagger Od.Xs) (U u) (lact (z c) (U u)) (lact_idem (z_proj c) _) (lact_sa (z_proj c) _) ⊗
        rng (naturalDagger Od.Xs) (U (!u)) (ract (z c) (U (!u))) (ract_idem (z_proj c) _)
          (ract_sa (z_proj c) _) ⟶
      rng (naturalDagger Od.Xs) (Od.chainTc p).obj.obj (𝟙 _) (Category.id_comp _)
          ((naturalDagger Od.Xs).adjoint_id _) ⊗
        rng (naturalDagger Od.Xs) (Od.chainTc p').obj.obj (𝟙 _) (Category.id_comp _)
          ((naturalDagger Od.Xs).adjoint_id _)),
    IsIsometry (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)) f
  /-- Theorem 15.11 and Section 44: `z_c U b ≠ 0` for every nonzero unit projection `b`. -/
  full_right : ∀ u c (b : 𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ _), UnitProj (naturalDagger Od.Xs) b → b ≠ 0 →
    lact (z c) (U u) ≫ ract b (U u) ≠ 0
  /-- Theorem 15.11 and Section 44: `b U z_c ≠ 0` for every nonzero unit projection `b`. -/
  full_left : ∀ u c (b : 𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ _), UnitProj (naturalDagger Od.Xs) b → b ≠ 0 →
    lact b (U u) ≫ ract (z c) (U u) ≠ 0
  /-- The corner embeddings along the horizontal lines (Theorem 44.3). -/
  hline : ChartLine (naturalDagger Od.Xs) U z z_proj (Fin hL × Fin hR × Fin hR) (Fin hL) (Fin hR)
    (fun b => (b.1, b.2.2)) (fun b => (b.1, b.2.1)) (fun _ i j => (i, j))
  /-- The corner embeddings along the vertical lines (Theorem 44.3). -/
  vline : ChartLine (naturalDagger Od.Xs) U z z_proj (Fin hL × Fin hL × Fin hR) (Fin hR) (Fin hL)
    (fun b => (b.2.1, b.2.2)) (fun b => (b.1, b.2.2)) (fun _ j i => (i, j))

variable {Od}

namespace OddW

variable {hL hR : ℕ} (W : OddW Od hL hR)

/-- **The letter data of Theorem 44.3 in the natural category of the odd detector data**: the full chains with their
Frobenius self-dualities, and (L1) because the position projections are old positions, at which every
chain is diagonal (Sections 15 and 44). -/
def toLetterData : LetterData (naturalDagger Od.Xs) hL hR where
  U := W.U
  pairW := W.pairW
  Γ := Od.Γ
  chain p := (Od.chainTc p).obj.obj
  pairP p := frobeniusPairing (frobeniusToNatural (Od.chain p) (Od.hm p) (Od.hu p))
  z := W.z
  z_proj := W.z_proj
  z_orth := W.z_orth
  z_sum := W.z_sum
  seed := W.seed
  seed_iso := W.seed_iso
  diag c p := by
    obtain ⟨c', hc⟩ := W.z_pos c
    rw [hc]
    exact NaturalCat.val_injective (Od.chain_pass p c')
  pass := W.pass
  pair := W.pair
  full_right := W.full_right
  full_left := W.full_left
  hline := W.hline
  vline := W.vline

variable (Us : UnitSplit (naturalDagger Od.Xs)) (ℓ : ℕ)

/-- **The facts of Theorem 44.3 and Section 44 at the odd setting of the actual graph**. -/
theorem cutFacts (τ : (naturalDagger Od.Xs).toComplexDagger.RowState (𝟙_ (NaturalCat Od.Xs))) {k : ℕ}
    (hk : Us.m ≤ k) (hℓ : 2 ≤ ℓ) :
    CutFacts (oddSetting (g := W.toLetterData.graph Us ℓ) Od Us.m Us.o (fun i => (Us.simple i).proj) Us.orth Us.sum
      (W.toLetterData.cls Us) W.z W.z_proj (W.toLetterData.o_le Us) W.U) k ℓ :=
  W.toLetterData.cutFacts Us ℓ τ hk hℓ

/-- **The dualities of the letters and of the full chains at the odd setting** (Section 44). -/
def letterDuals : LetterDuals (oddSetting (g := W.toLetterData.graph Us ℓ) Od Us.m Us.o
    (fun i => (Us.simple i).proj) Us.orth Us.sum (W.toLetterData.cls Us) W.z W.z_proj (W.toLetterData.o_le Us) W.U) :=
  W.toLetterData.duals Us ℓ

/-- **The actual graph passes the checks of the loop graph** (Theorem 44.3) at every cutoff `ℓ ≥ 4`. -/
theorem checks (τ : (naturalDagger Od.Xs).toComplexDagger.RowState (𝟙_ (NaturalCat Od.Xs))) (hm : 0 < Us.m)
    (hℓ : 4 ≤ ℓ) : (W.toLetterData.graph Us ℓ).Checks :=
  W.toLetterData.checks Us ℓ τ hm hℓ

/-- **The bounds of the actual graph**: at most `k` vertices, a nonempty vertex set, relators of length at most
`ℓ` (Section 44). -/
theorem bounds (hm : 0 < Us.m) {k : ℕ} (hk : Us.m ≤ k) :
    (W.toLetterData.graph Us ℓ).nv ≤ k ∧ 0 < (W.toLetterData.graph Us ℓ).nv ∧
      ∀ r ∈ (W.toLetterData.graph Us ℓ).rels, r.length ≤ ℓ :=
  ⟨(W.toLetterData.nv_le Us).trans hk, W.toLetterData.nv_pos Us hm,
    fun _ hr => ((W.toLetterData.mem_rels Us ℓ).1 hr).1⟩

/-- **The actual graph is among the retained graphs** (Section 44; `LoopsBounds`). -/
theorem retained (τ : (naturalDagger Od.Xs).toComplexDagger.RowState (𝟙_ (NaturalCat Od.Xs))) (hm : 0 < Us.m)
    (hℓ : 4 ≤ ℓ) {k : ℕ} (hk : Us.m ≤ k) :
    ∃ g' ∈ retainedGraphs k ℓ, g'.Equiv (W.toLetterData.graph Us ℓ) :=
  W.toLetterData.graph_retained Us ℓ τ hm hℓ hk

/-- **The loop-letter facts at the odd setting** (Section 44 and Theorem 44.3). -/
theorem loopLetterFacts (τ : (naturalDagger Od.Xs).toComplexDagger.RowState (𝟙_ (NaturalCat Od.Xs))) {k : ℕ}
    (hk : Us.m ≤ k) (hℓ : 2 ≤ ℓ) :
    LoopLetterFacts (oddSetting (g := W.toLetterData.graph Us ℓ) Od Us.m Us.o (fun i => (Us.simple i).proj) Us.orth
      Us.sum (W.toLetterData.cls Us) W.z W.z_proj (W.toLetterData.o_le Us) W.U) k :=
  LoopLetterFacts.ofDuals (W.cutFacts Us ℓ τ hk hℓ) (W.letterDuals Us ℓ) Us.o_min Us.o_ne τ

end OddW

end SymPlGH.Decision.Loops.Cut
