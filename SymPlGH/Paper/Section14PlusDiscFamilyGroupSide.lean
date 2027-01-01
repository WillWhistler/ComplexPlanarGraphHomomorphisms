module

public import SymPlGH.Paper.Section14PlusDiscTSide
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupTree
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupNode

/-!
# The port steps of the map of a rotated form (Lemma 14.47)

In an identity tree there are no steps. In a nested cup every band
joins two leaves with the same index into the flattened word.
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
local notation "𝐓" => TSideSim T code act inProgram outP X (𝐖) passes lm U cT cD yT yD

theorem TSideSim.wireIdTree {c : CExpr P.R.signature} {W : WordProgram}
    (hp : PosAt cT c o i vb) (h : IsIdTree c) :
    TSideSim T code act inProgram outP X W passes lm U cT cD yT yD c o vb l where
  bands _ _ _ _ _ _ hi := by rw [h.compPairs_nil] at hi; simp at hi
  leaves _ _ _ hs hn hl hh _ _ := (noLeafStepAt hp (h.leaves _) hs hn hl hh).elim

theorem TSideSim.wireIds (hp : PosAt cT (Cat.idPorts ws ps) o i vb) :
    𝐓 (Cat.idPorts ws ps) o vb l :=
  .wireIdTree hp (.idPorts Cat ws ps)

theorem TSideSim.wireCups (hp : PosAt cT (Cat.cupPorts ws ps) o i vb)
    (hact : ∀ t, act t 1 = 1) (key : ℕ → ℕ × ℕ)
    (hmap : ∀ x j, cupGroupIndex (cupGroupLens (𝐖) ps) o x = some j → U x → lm x = key j) :
    𝐓 (Cat.cupPorts ws ps) o vb l where
  bands i A B k a b hi ha hb hua hub := by
    obtain ⟨j, h₁, h₂⟩ := cupGroup_pairs Cat ws ps o hi ha hb
    rw [movesPerm_compMoves_occFree T code act inProgram outP X (𝐖) hact _
      (bandCup_free Cat ws ps) l vb yT i k, hmap _ _ h₁ hua, hmap _ _ h₂ hub]
    exact WireMove.refl _
  leaves _ _ _ hs hn hl hh _ _ := (noLeafStepAt hp (cupGroup_leaves Cat ws ps o) hs hn hl hh).elim

theorem capGroup_leaves (Cat : PlusCatalogue P) (ws : WordProgram) :
    ∀ (ps : List (ℕ × Bool)) (o : ℕ), ∀ e ∈ leavesFrom (Cat.capPorts ws ps) o,
      (∀ a s t, e.2 ≠ .table a s t) ∧ (∀ a, e.2 ≠ .read a) ∧ (∀ a, e.2 ≠ .select [a])
  | [], _ => by simp [PlusCatalogue.capPorts, leavesFrom]
  | [_], _ => by simp [PlusCatalogue.capPorts, leavesFrom]
  | p :: q :: qs, o => by
    intro e he
    simp only [PlusCatalogue.capPorts, leavesFrom, List.mem_append, List.mem_singleton] at he
    rcases he with (ha | hc | hb) | hr
    · exact (IsIdTree.idPorts Cat ws _).leaves _ e ha
    · subst e; simp
    · exact (IsIdTree.idPorts Cat ws _).leaves _ e hb
    · exact capGroup_leaves Cat ws (q::qs) _ e hr

end SymPlGH.Paper.Section14Record
