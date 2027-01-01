module

public import SymPlGH.Paper.Section14PlusDiscFamilyNodeBands
public import SymPlGH.Paper.Section14PlusDiscFamilyNodeLeaves
public import SymPlGH.Paper.Section14PlusDiscFamilyWireCup
public import SymPlGH.Paper.Section14PlusDiscFamilyBandIds
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupPairs
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupTgt
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupFree

/-!
# Splitting a grouped cup into single-letter cups (Lemma 14.47)

The two ends, and all intervening identities, of each text letter go
to a single turning leaf, with the two required boundary paths.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {cT cD : CExpr P.R.signature} {yT yD : List (Fin d)}
  {lT lD : H} {oT oD iT iD vbT vbD : ℕ} {p : ℕ × Bool} {ps : List (ℕ × Bool)}
  {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐍" => NodeSim T code act inProgram outP X (𝐖) passes lm U cT cD yT yD

theorem cupGroup_leaves (Cat : PlusCatalogue P) (ws : WordProgram) :
    ∀ (ps : List (ℕ × Bool)) (o : ℕ), ∀ e ∈ leavesFrom (Cat.cupPorts ws ps) o,
      (∀ a s t, e.2 ≠ .table a s t) ∧ (∀ a, e.2 ≠ .read a) ∧ (∀ a, e.2 ≠ .select [a])
  | [], _ => by simp [PlusCatalogue.cupPorts, leavesFrom]
  | [_], _ => by simp [PlusCatalogue.cupPorts, leavesFrom]
  | p :: q :: qs, o => by
    intro e he
    simp [PlusCatalogue.cupPorts, leavesFrom, leafCount] at he
    rcases he with rfl | rfl | ht | rfl
    · simp
    · simp
    · exact cupGroup_leaves Cat ws (q :: qs) _ e ht
    · simp

theorem NodeSim.wireCups {qs : List (ℕ × Bool)} (ht : PosAt cT (Cat.cupPorts ws ps) oT iT vbT)
    (hd : PosAtL outP 1 cD (Cat.cupPorts ws qs) oD iD vbD lD)
    (hact : ∀ t, act t 1 = 1) (hp : ∀ q ∈ qs, (portWordAt (𝐖) q).length = 1)
    (hn : (cupGroupLens (𝐖) ps).sum = qs.length)
    (hlm : ∀ x i, cupGroupIndex (cupGroupLens (𝐖) ps) oT x = some i → U x → lm x = (oD + 2*i,0)) :
    𝐍 (Cat.cupPorts ws ps) (Cat.cupPorts ws qs) oT oD vbT vbD lT lD where
  src j x hx := by
    rw [bandCup_src Cat ws (𝐖) ps oT (bandIds_empty Cat ws)] at hx
    simp at hx
  tgt k x hx hu := by
    obtain ⟨i, hi, hm, hk⟩ := cupGroup_tgt Cat ws ps oT k x hx
    rw [hn] at hi hk
    rw [hlm _ _ hm hu]
    have hb := hd.wireBands (T := T) (code := code) (act := act) (inProgram := inProgram)
      (X := X) (ws := 𝐖) (passes := passes) (y := yD)
    obtain ⟨a, b, ha, hb', h₁, h₂⟩ := hb.bandCup hact hp i hi
    rw [List.getElem?_map] at ha hb'
    rcases hk with rfl | rfl
    · exact ⟨_, ha, h₁⟩
    · exact ⟨_, hb', h₂⟩
  top := by
    rw [topCL_occFree code act inProgram outP hact _ (bandCup_free Cat ws ps),
        topCL_occFree code act inProgram outP hact _ (bandCup_free Cat ws qs)]
  bands i A B k a b hi ha hb hua hub := by
    obtain ⟨j, h₁, h₂⟩ := cupGroup_pairs Cat ws ps oT hi ha hb
    rw [movesPerm_compMoves_occFree T code act inProgram outP X (𝐖) hact _
      (bandCup_free Cat ws ps) lT vbT yT i k, hlm _ _ h₁ hua, hlm _ _ h₂ hub]
    exact WireMove.refl _
  leaves _ _ _ hs hnb hlo hhi _ _ :=
    False.elim (noLeafStepAt ht (cupGroup_leaves Cat ws ps oT) hs hnb hlo hhi)

end SymPlGH.Paper.Section14Record
