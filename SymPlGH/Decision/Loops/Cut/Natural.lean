module

public import SymPlGH.Decision.Loops.Cut.Insert
public import SymPlGH.Decision.Spaces.Pair.NaturalCategory

/-!
# Chain lengths at the cut paths of the natural category (Section 44)

Chain lengths at the natural category of Section 44. The cut letters and chains at simple units
(`CutSetting`) with the facts of Theorem 44.3 and Section 44 (`CutFacts`) give tokens with the corner exchange
(`exchTok`) and
the insertion and deletion of loops (`ins_tok`, `del_tok`), hence chain lengths at the cut paths
(`CutFacts.chainLengths`), in the self-adjoint ranges of any `ℂ`-linear monoidal dagger category with orthogonal
sums; at the natural category of a family of detectors, the sums are the ambient sums whose inclusions satisfy
the relations of Section 44 (`naturalChainLengths`). The bound of Theorem 44.4 for a cut path of
trivial label is an isometric embedding
into an orthogonal sum of uncut chain words, the form used by the pair comparisons
(`CutFacts.cutPath_uncut`).

Example (`unitSetting`, `unitFacts`): for any family of simple units, the letters and the chain equal to the unit,
one position, one vertex per simple unit, and the diagonal relators.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {g : LoopGraph}

namespace CutFacts

variable {S : CutSetting g d} {k ℓ : ℕ}

/-- The tokens of the cut paths, with the corner exchange and the insertion and deletion of loops. -/
def toTokenData (F : CutFacts S k ℓ) (sums : HasOrthSums d) :
    TokenData (DaggerKaroubi.monoidalDagger d) g k ℓ where
  sums := range_has_orth_sums sums
  Tok := Tok S.m S.Γ
  lab := S.lab
  obj := S.obj
  dual := Tok.dual
  lab_dual _ h := S.lab_dual_none h
  exch := CutSetting.exchTok F
  ins := CutSetting.ins_tok F
  del := CutSetting.del_tok F

/-- **Chain lengths at the cut paths** (Section 44). -/
def chainLengths (F : CutFacts S k ℓ) (sums : HasOrthSums d) : ChainLengths g k ℓ :=
  (F.toTokenData sums).toChainLengths

/-- The chain lengths of the cut facts have the tokens of the setting. -/
@[simp] theorem chainLengths_Tok (F : CutFacts S k ℓ) (sums : HasOrthSums d) :
    (F.chainLengths sums).Tok = Tok S.m S.Γ := rfl

/-- The chain lengths of the cut facts have the labels of the setting. -/
@[simp] theorem chainLengths_lab (F : CutFacts S k ℓ) (sums : HasOrthSums d) :
    (F.chainLengths sums).lab = S.lab := rfl

/-- The chain length at the cut paths: an isometric embedding into an orthogonal sum of cut chain words. -/
theorem CL_iff (F : CutFacts S k ℓ) (sums : HasOrthSums d) {A : TargetRanges d} {a : ℕ} :
    (F.chainLengths sums).CL A a ↔ ∃ Ws : List (List (Tok S.m S.Γ)),
      (∀ W ∈ Ws, W.length ≤ a ∧ ∀ w ∈ W, S.lab w = none) ∧ RowIso (DaggerKaroubi.monoidalDagger d) A S.path Ws :=
  (F.toTokenData sums).CL_iff

/-- **Chain length at most `a` gives an isometric embedding into an orthogonal sum of uncut chain words of length
at most `a`** (Section 44: the pair comparisons are applied to the uncut chain words). -/
theorem CL_uncut (F : CutFacts S k ℓ) (sums : HasOrthSums d) {A : TargetRanges d} {a : ℕ}
    (h : (F.chainLengths sums).CL A a) :
    ∃ ws : List (List S.Γ), (∀ w ∈ ws, w.length ≤ a) ∧ RowIso (DaggerKaroubi.monoidalDagger d) A S.uncut ws := by
  obtain ⟨Ws, hW, hR⟩ := (F.CL_iff sums).1 h
  have hR' := hR.map (G := S.uncut) S.chainsOf
    (fun W => if hc : ∀ w ∈ W, S.lab w = none then (S.path_incl_uncut W hc).choose else 0)
    (fun W hW' => by
      split
      · rename_i hc
        exact (S.path_incl_uncut W hc).choose_spec
      · rename_i hc
        exact absurd (hW W hW').2 hc)
  refine ⟨Ws.map S.chainsOf, ?_, hR'⟩
  intro w hw
  obtain ⟨W, hW', rfl⟩ := List.mem_map.1 hw
  rw [S.chainsOf_length W (hW W hW').2]
  exact (hW W hW').1

end CutFacts

/-! ### Example: the unit setting -/

end SymPlGH.Decision.Loops.Cut
