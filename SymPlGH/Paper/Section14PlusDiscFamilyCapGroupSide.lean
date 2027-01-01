module

public import SymPlGH.Paper.Section14PlusDiscFamilyGroupSide
public import SymPlGH.Paper.Section14PlusDiscFamilyCapGroupPairs
public import SymPlGH.Paper.Section14PlusDiscFamilyWireCap

/-! # The steps through nested caps in a rotation (Lemma 14.47) -/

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
local notation "𝐓" => TSideSim T code act inProgram outP X (𝐖) passes lm U cT cD yT yD

theorem TSideSim.wireCaps (hp : PosAt cT (Cat.capPorts ws ps) o i vb)
    (hact : ∀ t, act t 1 = 1) (key : ℕ → ℕ × ℕ)
    (hmap : ∀ x j, capGroupIndex (portLens (𝐖) ps) o x = some j → U x → lm x = key j) :
    𝐓 (Cat.capPorts ws ps) o vb l where
  bands i A B k a b hi ha hb hua hub := by
    obtain ⟨j, h₁, h₂⟩ := capGroup_pairs Cat ws ps o hi ha hb
    rw [movesPerm_compMoves_occFree T code act inProgram outP X (𝐖) hact _
      (rotPos_capFree Cat ws ps) l vb yT i k, hmap _ _ h₁ hua, hmap _ _ h₂ hub]
    exact WireMove.refl _
  leaves _ _ _ hs hn hl hh _ _ := (noLeafStepAt hp (capGroup_leaves Cat ws ps o) hs hn hl hh).elim

/-- The final tensor of a rotation has no other steps than its cap arm. -/
theorem TSideSim.wireCapTensor {ts : List (ℕ × Bool)}
    (hp : PosAt cT (.tensor (Cat.capPorts ws ps) (Cat.idPorts ws ts)) o i vb)
    (hact : ∀ t, act t 1 = 1) (key : ℕ → ℕ × ℕ)
    (hmap : ∀ x j, capGroupIndex (portLens (𝐖) ps) o x = some j → U x → lm x = key j) :
    𝐓 (.tensor (Cat.capPorts ws ps) (Cat.idPorts ws ts)) o vb l :=
  .tensor (.wireCaps hp.tens_l hact key hmap) (.wireIds hp.tens_r)

end SymPlGH.Paper.Section14Record
