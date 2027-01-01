module

public import SymPlGH.Paper.Section44WithinVB1CutLayout

/-!
# The palette slots of the completion with the declarations of the generators (Theorem 44.4)

The completion of a skeleton lists, before its palette, the declarations of the odd generators: its slots number at
least the declarations `oddGensC` and the two palettes `2 · 2^{t+1}` (`palette_le_full`). The literal identities of
the branch read their palette slots at these indices.
-/


@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents Matrix
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Compile.Bal.Cols
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat PObj
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Branch SymPlGH.Decision.Run
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Paper.PrintedRows

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-! ### The layout of a column table -/

section Completion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (Od : OddDetectorData d) (G₀ : BimFunctor d F)
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (gc : GradedChecks (d := DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) e.hom))
    (symMoveGens e R D (listedGens Gs)))
  (inp : GradedInputs (symMoveGens e R D (listedGens Gs)) gc) [Fintype inp.ι]
  {x : OddInts} {c : SheetCode} {w : PrimCert} (I : OddColumnInputs x c w Od G₀)
  (UB : UnitBridges (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs))
    (𝟙 (𝟙_ (TargetRanges (naturalDagger Od.Xs)))))
  (hz : 𝟙 z = 0)
  (hO2 : 2 ≤ (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))).length)
  (RT : I.RealTable)
  (T : GradTab (tcSymReal Od G₀ e) R D z
    (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))) Gs)
  (hci : T.CutIns)
  (hk : 0 < F.k) (N₀ : ℕ) {prm : PairInts} {bnd : SkelInts → ℕ} (s₀ : Shape) (A₀ : ℕ → FM)
  (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀)

include hF

local notation "OO" => natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))
local notation "LL" => ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl
local notation "CT" => CarrierLetters.flatTab RT (LL) hk
local notation "TL" => tlOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
local notation "EX" => exOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
local notation "CP" => colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀
local notation "GP" => GradTab.gpartOf T hz F.k N₀ []
local notation "LAY" => colLayOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀ s₀

/-- **The declarations and the palettes are among the slots of the completion.** -/
theorem palette_le_full :
    (oddGensC I.cc).length + 2 * 2 ^ (I.cc.1 + 1) ≤ (s₀.extend (TL) (EX)).mats.length := by
  have hne : oddDecl I.cc I.iota ≠ [] := List.ne_nil_of_length_pos (by rw [length_oddDecl]; positivity)
  have hent : ∀ x ∈ oddDecl I.cc I.iota, x.entry ≠ (0, 0, none) := by
    intro x hx
    unfold oddDecl at hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
      simp [DSlot.entry]
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      simp only [DSlot.entry, ne_eq, Prod.mk.injEq, not_and]
      intro _ h
      exact absurd h (NeZero.ne _)
  have hd0 : s₀.SlotsAt A₀ 0 (oddDecl I.cc I.iota) := fun j hj => by simpa using hF.head j hj
  have h1 := slotsAt_len hd0 hne hent
  rw [length_oddDecl, ← length_oddGensC] at h1
  have h2 := mats_length_ge_colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
  omega

end Completion

end SymPlGH.Decision.Compile.Bal.OddCol
