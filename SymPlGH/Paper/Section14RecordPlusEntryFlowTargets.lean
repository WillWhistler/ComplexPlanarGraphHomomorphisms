module

public import SymPlGH.Evaluation.Odd.Record.LiftedLiveZ
public import SymPlGH.Evaluation.Odd.Record.Even.EvenOracleTurns

/-!
# The flow of the turn slots and the oracle of `D⁺` (Section 14.10,
Lemmas 14.47 and 14.46; Lemma 14.37)

The field `hlive` of an entry (`TurnsForced`) follows from `hlive_of_turnsLinked` once the turn tuple of the oracle is
strand-compatible with every text tuple in range of `Z_*` (`OracleCompatZ`). This is split in two statements:

* `FlowTurns F`: the turn tuple `F y` (the slot at every turn coordinate is the start slot of its run, moved by the
  top lists of the tensor products whose first arms the run enters) is strand-compatible with every text tuple `y` in
  range of `Z_*`;
* the turn tuple of the oracle is `F y` (`oracleTurns hr (A y) (tw y) c 0 = F y`), which the values of the decorations
  and the members of the oracle table realise (Lemma 14.47).

`oracleCompatZ_of_flow` puts them together.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (A : List (Fin d) → SelAlg RT)

/-- **The turn tuple of the oracle is strand-compatible on `Z_*`** (the hypothesis `hcompatZ` of
`hlive_of_turnsLinked` at the turn tuple of the oracle `tw y` of the text tuple `y`, for the text tuples in range,
which are those that a labelling reads). -/
def OracleCompatZ (tw : (y : List (Fin d)) → ℕ → (A y).Sel) (ρ : H) (c : CExpr R₀.signature) : Prop :=
  ∀ y, ReadsRange c y → T.ZStarCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y →
    T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y
      (oracleTurns hr (A y) (tw y) c 0) []

/-- **The flow of the turn slots** (Lemma 14.46): the turn tuple `F y` is strand-compatible with
every text tuple `y` in range of `Z_*`. For `D⁺`, `F y` is the tuple whose entry at a turn coordinate is the start
slot of the run of its letter (the slot that `y` names at the reader of the run) moved by the top lists of the tensor
products whose first arms the run enters on its way. -/
def FlowTurns (F : List (Fin d) → List (Fin d)) (ρ : H) (c : CExpr R₀.signature) : Prop :=
  ∀ y, ReadsRange c y → T.ZStarCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y →
    T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y (F y) []

/-- **The oracle is compatible when it reads the flow** of the turn slots. -/
theorem oracleCompatZ_of_flow (tw : (y : List (Fin d)) → ℕ → (A y).Sel) (F : List (Fin d) → List (Fin d)) (ρ : H)
    (c : CExpr R₀.signature)
    (hF : FlowTurns T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF F ρ c)
    (hO : ∀ y, oracleTurns hr (A y) (tw y) c 0 = F y) :
    OracleCompatZ T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF A tw ρ c := by
  intro y hr hy
  rw [hO y]
  exact hF y hr hy

end SymPlGH.Paper.Section14Record
