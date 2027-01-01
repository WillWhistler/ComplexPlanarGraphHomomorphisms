module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapBand
public import SymPlGH.Paper.Section14PlusWrapPosition

/-!
# The bands at a compressed subexpression (Lemma 14.36)

The first variable (`wireBaseV`) and the right lift (`wireLift`) of the subexpression at a compressed path, and the
bands of the root at that subexpression (`WireBands.subAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

open SymPlGH.Paper.Section14Composite

variable {n : ℕ} {S : CouponSignature n}

/-- First variable of a compressed subexpression. -/
def wireBaseV : CExpr S → List Step → ℕ → ℕ
  | _, [], o => o
  | .comp f _, .compL :: p, o => wireBaseV f p o
  | .comp f g, .compR :: p, o => wireBaseV g p (o + nVars f)
  | .tensor f _, .tens_l :: p, o => wireBaseV f p o
  | .tensor f g, .tens_r :: p, o => wireBaseV g p (o + nVars f)
  | _, _ :: _, o => o


/-- Right lift at a compressed subexpression. -/
def wireLift {H : Type} [Group H] (outP : CExpr S → H) : CExpr S → List Step → H → H
  | _, [], l => l
  | .comp f _, .compL :: p, l => wireLift outP f p l
  | .comp _ g, .compR :: p, l => wireLift outP g p l
  | .tensor f g, .tens_l :: p, l => wireLift outP f p (permLift (outP g) l)
  | .tensor _ g, .tens_r :: p, l => wireLift outP g p l
  | _, _ :: _, l => l

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d))


variable {T code act inProgram outP X ws passes ρ c y}

theorem WireBands.subAt {f g : CExpr R₀.signature} {l : H} {o vb : ℕ} {p : List Step}
    (h : WireBands T code act inProgram outP X ws passes ρ c y l f o vb)
    (hp : compressedSub f p = some g) :
    WireBands T code act inProgram outP X ws passes ρ c y (wireLift outP f p l)
      g (compressedBase f p o) (wireBaseV f p vb) := by
  induction p generalizing f l o vb with
  | nil =>
    simp only [compressedSub, Option.some.injEq] at hp
    subst g
    simpa only [wireLift, compressedBase, wireBaseV] using h
  | cons s p ih =>
    cases f <;> cases s <;> simp only [compressedSub, reduceCtorEq] at hp
    all_goals simp only [wireLift, compressedBase, wireBaseV]
    all_goals first
      | exact ih h.comp_left hp
      | exact ih h.comp_right hp
      | exact ih h.tensor_left hp
      | exact ih h.tensor_right hp

end SymPlGH.Paper.Section14Record
