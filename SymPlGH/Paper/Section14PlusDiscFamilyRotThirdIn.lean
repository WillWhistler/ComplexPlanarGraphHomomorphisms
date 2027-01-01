module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotBand
public import SymPlGH.Paper.Section14PlusDiscFamilyCapGroupSrc

/-!
# The three target intervals immediately before the last pairing of a rotation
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
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {cT cD : CExpr P.R.signature} {yT yD : List (Fin d)}
  {l : H} {o i vb : ℕ} {ps : List (ℕ × Bool)}
  {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐰" => WireMove T code act inProgram outP X (𝐖) passes 1 cD yD
variable {J F dJ : CExpr P.R.signature} {oD oJ vbJ vbD : ℕ} {lJ lD : H}

local notation "𝐐" => Cat.idPorts ws (dualPorts ps)
local notation "𝐏" => Cat.idPorts ws ps
local notation "𝐋" => (CExpr.tensor 𝐐 (.tensor J 𝐏))
local notation "𝐧" => (portLens (𝐖) ps).sum
local notation "𝐦" => (runTgt (𝐖) J (o + leafCount 𝐐)).length

/-- The child uses its target simulation between the two lists of identities of the wraps. -/
theorem rotThird_input
    (hJ : NodeSim T code act inProgram outP X (𝐖) passes lm U cT cD yT yD
      J dJ (o + leafCount 𝐐) oJ vbJ vbD lJ lD)
    (key left : ℕ → ℕ × ℕ)
    (hQ : ∀ (x : ℕ × ℕ) (j : ℕ), o ≤ x.1 →
      identsLetter (portLens (𝐖) (dualPorts ps)) (x.1 - o) x.2 = some j → U x → lm x = left j)
    (hP : ∀ (x : ℕ × ℕ) (i : ℕ), o + leafCount (𝐐) + leafCount J ≤ x.1 →
      identsLetter (portLens (𝐖) ps) (x.1 - (o + leafCount (𝐐) + leafCount J)) x.2 = some i →
      U x → lm x = key (𝐧 - 1 - i))

    (hleft : ∀ j < 𝐧, ((runTgt (𝐖) F oD).map Prod.fst)[j]? = some (left j))
    (hmid : ∀ j z, ((runTgt (𝐖) dJ oJ)[j]?).map Prod.fst = some z →
      ((runTgt (𝐖) F oD).map Prod.fst)[𝐧 + j]? = some z)
    (hright : ∀ j < 𝐧, ∃ z, ((runTgt (𝐖) F oD).map Prod.fst)[𝐧 + 𝐦 + j]? = some z ∧
      𝐰 (key (𝐧 - 1 - j)) z 1)
    (k : ℕ) (a : ℕ × ℕ) (ha : ((runTgt (𝐖) 𝐋 o).map Prod.fst)[k]? = some a) (hu : U a) :
    ∃ z, ((runTgt (𝐖) F oD).map Prod.fst)[k]? = some z ∧ 𝐰 (lm a) z 1 := by
  have hq : (runTgt (𝐖) 𝐐 o).length = 𝐧 := by
    rw [← runSrc_idPortsR, wireIdents_length, portLens_dualPorts, List.sum_reverse]
  have hp : (runTgt (𝐖) 𝐏 (o + leafCount 𝐐 + leafCount J)).length = 𝐧 := by
    rw [← runSrc_idPortsR, wireIdents_length]
  rw [List.getElem?_map] at ha
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ha
  rw [runTgt, runTgt] at hx
  by_cases h₁ : k < 𝐧
  · rw [List.getElem?_append_left (by omega)] at hx
    obtain ⟨ho, hi⟩ := identsLetter_tgt Cat ws _ _ _ _ hx
    exact ⟨_, hleft k h₁, WireMove.of_eq (hQ _ _ ho hi hu)⟩
  rw [List.getElem?_append_right (by omega), hq] at hx
  by_cases h₂ : k - 𝐧 < 𝐦
  · rw [List.getElem?_append_left h₂] at hx
    obtain ⟨z, hz, hw⟩ := hJ.tgt _ _ hx hu
    refine ⟨z, ?_, hw⟩
    simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt h₁)] using hmid _ z hz
  rw [List.getElem?_append_right (Nat.le_of_not_gt h₂)] at hx
  obtain ⟨ho, hi⟩ := identsLetter_tgt Cat ws _ _ _ _ hx
  have hlt := (List.getElem?_eq_some_iff.mp hx).1
  rw [hp] at hlt
  obtain ⟨z, hz, hw⟩ := hright _ hlt
  rw [show 𝐧 + 𝐦 + (k - 𝐧 - 𝐦) = k by omega] at hz
  rw [hP _ _ ho hi hu]
  exact ⟨z, hz, hw⟩

end SymPlGH.Paper.Section14Record
