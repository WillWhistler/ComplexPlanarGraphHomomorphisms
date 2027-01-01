module

public import SymPlGH.Paper.Section14PlusDiscFamilyWireChiEnds
public import SymPlGH.Paper.Section14PlusDiscFamilyWireSlice

/-!
# The wires through a wrap of a rotation (Section 14.10, Lemma 14.47)

The wraps of a rotation (`wrapItems`) are wraps `.wrap [] X 1_X Δ` with the empty port and the identity as their
composite of crossings. Written out, such a wrap is the cup of `X`, the identities of `X` and `X^∨`, and the identity of
`X` beside the written-out term of `Δ` and the identity of `X^∨`. The letter `j` of the cup reaches the letter `j` of the
left identity with the move of the arm `Δ ⊗ 1_{X^∨}`, and the letter `|X| - 1 - j` of the right identity with move `1`
(`plainWrap_wirePoints`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {ρ : H} {c : CExpr P.R.signature} {y : List (Fin d)}
  {l : H} {o i vb j : ℕ} {Xw : Word} {Δ : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐰" => WireMove T code act inProgram outP X 𝐖 passes ρ c y
local notation "𝐯𝐩" => Section14Composite.leafPorts Cat ws Xw
local notation "𝐢₀" => Cat.idPorts ws (Section14Composite.leafPorts Cat ws ([] : Word))
local notation "𝐢₁" => Cat.idPorts ws (𝐯𝐩)
local notation "𝐢₂" => Cat.idPorts ws (Section14Composite.leafPorts Cat ws (dualStr 𝐊 Xw))
local notation "𝐛" => flatten Cat ws (Disc.term 𝐊 Δ)
local notation "𝐂" => CExpr.tensor 𝐢₀ (Cat.cupPorts ws (𝐯𝐩))
local notation "𝐈" => CExpr.tensor 𝐢₁ 𝐢₂
local notation "𝐭" => CExpr.tensor 𝐢₁ (.tensor 𝐛 𝐢₂)
local notation "𝐄" => flatten Cat ws (Disc.term 𝐊 (.wrap [] Xw (.ident Xw) Δ))
local notation "𝐚" => o + leafCount (𝐂) + leafCount (𝐈)
local notation "𝐯" => vb + nVars (𝐂) + nVars (𝐈)
local notation "𝐟" => o + leafCount 𝐢₀ + 2 * j
local notation "𝐦" => armMove T code act inProgram outP X 𝐖 𝐢₁ (.tensor 𝐛 𝐢₂) l y (𝐯) j

/-- A wrap with the empty port and the identity as its crossings, written out. -/
theorem flatten_plainWrap : 𝐄 = CExpr.comp (𝐂) (.comp (𝐈) (𝐭)) := rfl

/-- The letters of the target of the identities of the letters of a listed word. -/
theorem idLeaf_tgt_at {w : Word} (h : Cat.Listed w) (o' : ℕ) {k : ℕ} (hk : k < w.length) :
    ((runTgt 𝐖 (Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)) o').map Prod.fst)[k]? =
      some (o' + k, 0) := by
  rw [← rotPos_ends, List.getElem?_map, wireIdent_src Cat ws _ (bandIds_single Cat ws w h) o' k
    (by simpa [Section14Composite.leafPorts] using hk)]
  rfl

/-- **The two wires from a letter of the cup of a plain wrap**: to the left identity with the move of the arm, to the
right identity with move `1`. -/
theorem plainWrap_wirePoints (hact : ∀ t, act t 1 = 1) (hX : Cat.Listed Xw)
    (hpos : PosAtL outP ρ c 𝐄 o i vb l) (hb : inLen 𝐖 𝐛 = 0) (hj : j < Xw.length) :
    𝐰 (𝐟, 0) ((𝐚) + j, 0) 𝐦 ∧
      𝐰 (𝐟, 0) ((𝐚) + leafCount 𝐢₁ + leafCount 𝐛 + (Xw.length - 1 - j), 0) 1 := by
  change PosAtL outP ρ c (.comp (𝐂) (.comp (𝐈) (𝐭))) o i vb l at hpos
  have h := hpos.wireBands (T := T) (code := code) (act := act) (inProgram := inProgram)
    (X := X) (ws := 𝐖) (passes := passes) (y := y)
  have hdual : Cat.Listed (dualStr 𝐊 Xw) := by rw [dualStr_eq, PlusCatalogue.listed_dual]; exact hX
  have hn : (𝐯𝐩).length = Xw.length := by simp [Section14Composite.leafPorts]
  have hp := bandIds_single Cat ws Xw hX
  have hp₀ : (runTgt 𝐖 𝐢₀ o).length = 0 := bandIds_tgt Cat ws [] (fun _ h => by cases h) o
  have hi₁ := IsIdTree.idPorts Cat ws (𝐯𝐩)
  have hi₂ := IsIdTree.idPorts Cat ws (Section14Composite.leafPorts Cat ws (dualStr 𝐊 Xw))
  have hs₁ : inLen 𝐖 𝐢₁ = (𝐯𝐩).length := by
    rw [bandIds_inLen Cat ws _ hX, hn]
  have hs₂ : inLen 𝐖 𝐢₂ = (𝐯𝐩).length := by
    rw [bandIds_inLen Cat ws _ hdual, dualStr_eq, hn]
    simp [WordNode.dualWord]
  have ht₁ : ∀ o', (runTgt 𝐖 𝐢₁ o').length = (𝐯𝐩).length := fun o' => by
    rw [bandIds_tgt Cat ws _ hX, hn]
  have hχ : WireSlice T code act inProgram outP X 𝐖 passes ρ c y 𝐢₁ (o + leafCount (𝐂)) 0 0 (𝐯𝐩).length :=
    WireSlice.of_ends (hi₁.ends 𝐖 _) (by rw [ht₁])
  have hj' : j < (𝐯𝐩).length := by rwa [hn]
  obtain ⟨v, hv, hv'⟩ := h.rotWrapLeft hact hp hp₀ hi₁ hi₂ hi₁.occFree hχ hs₁ hj'
  obtain ⟨w, hw, hw'⟩ := h.rotWrapRight hact hp hp₀ hi₁ hi₂ hi₁.occFree
    (by rw [hi₁.ends 𝐖, ht₁]; omega) (by rw [ht₁]; omega) hs₁ hs₂ hb hj'
  rw [idLeaf_tgt_at hX _ hj, Option.some.injEq] at hv
  have hr : (𝐯𝐩).length - 1 - j < (dualStr 𝐊 Xw).length := by
    rw [dualStr_eq, hn]; simp only [WordNode.dualWord, List.length_map, List.length_reverse]; omega
  rw [idLeaf_tgt_at hdual _ hr, Option.some.injEq, hn] at hw
  subst v w
  exact ⟨hv', hw'⟩

end SymPlGH.Paper.Section14Record
