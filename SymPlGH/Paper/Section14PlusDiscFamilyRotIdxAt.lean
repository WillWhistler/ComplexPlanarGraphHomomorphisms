module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotReads
public import SymPlGH.Paper.Section14PlusDiscFamilyRotReadId

/-! # Reading indexed letters of an inserted rotation from the entries actually used -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {α β : Type} {oR : Option α} {oL : Option β} {ss : List (Option (RotSide P) × Option (RotSide P))}
  {ps rest : List (ℕ × Bool)} {oCq oP₁ oQ oP oZ oR' oD : ℕ}
  {D : CExpr P.R.signature} {U : ℕ × ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ}
  {key : ℕ → ℕ × ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐥" => cupGroupLens 𝐖 (dualPorts ps)
local notation "𝐧" => (portLens 𝐖 ps).sum
local notation "𝐊" => rotCupKey oR oL ss 𝐥
local notation "𝐄" => rotPortEntries Cat ws oR oL ss (dualPorts ps) ps rest oCq oP₁ oQ oP oZ oR'
local notation "𝐡" => ∀ j < (𝐥).sum, ∀ (x : ℕ × ℕ),
    partL (𝐊 j).1 x.1 (.ext rotOneTag [x.2, (𝐊 j).2.1, (𝐊 j).2.2]) ∈ 𝐄 → U x →
    lm x = (compressedBase D (𝐊 j).1 oD + (𝐊 j).2.1, 0)
local notation "𝐤" => ∀ j < 𝐧, key j = (compressedBase D (𝐊 j).1 oD + (𝐊 j).2.1, 0)

private theorem rotReadAt_sum (Cat : PlusCatalogue P) (ws : WordProgram) (ps : List (ℕ × Bool)) :
    (𝐥).sum = 𝐧 := by
  change (portLens 𝐖 (dualPorts ps)).sum = _
  rw [portLens_dualPorts, List.sum_reverse]

private theorem rotReadAt_cup_count (Cat : PlusCatalogue P) (ws : WordProgram) (qs : List (ℕ × Bool)) :
    3 * (cupGroupLens 𝐖 qs).length - 2 ≤ leafCount (Cat.cupPorts ws qs) := by
  cases qs with
  | nil => exact Nat.zero_le _
  | cons p qs =>
    rw [cupGroup_count]
    simp only [cupGroupLens, List.length_map, List.length_cons]
    omega

/-- The grouped cups use the cup key of the corresponding dual port. -/
theorem rotRead_cupAt (hread : 𝐡) (hkey : 𝐤) :
    ∀ x j, cupGroupIndex 𝐥 oCq x = some j → U x → lm x = key j := by
  intro x j hj hu
  obtain ⟨hlo,hhi,hj'⟩ := cupGroupIndex_bounds hj
  rw [hkey j (by simpa only [rotReadAt_sum] using hj')]
  refine hread j hj' x ?_ hu
  have he := idxEntries_mem (tgt := 𝐊) hj hlo
    (lt_of_lt_of_le hhi (Nat.add_le_add_left (rotReadAt_cup_count Cat ws _) _))
    (Nat.lt_succ_of_lt (cupGroupIndex_lt_sum hj))
  simp only [rotPortEntries, List.mem_append]
  exact .inl (.inl (.inl (.inl (.inl he))))

private theorem rotReadAt_ident (hread : 𝐡) (hkey : 𝐤) {o : ℕ}
    (hmem : ∀ e ∈ idxEntries o (leafCount (Cat.idPorts ws ps)) ((𝐥).sum + 1)
      (fun x => identsLetter (portLens 𝐖 ps) (x.1 - o) x.2)
      (fun j => 𝐊 ((𝐥).sum - 1 - j)), e ∈ 𝐄) :
    ∀ (x : ℕ × ℕ) j, o ≤ x.1 →
      identsLetter (portLens 𝐖 ps) (x.1 - o) x.2 = some j →
      U x → lm x = key (𝐧 - 1 - j) := by
  intro x j hlo hj hu
  obtain ⟨hhi,hlt⟩ := identsLetter_at_bounds (x := x) (o := o) hj
  have he : ps ≠ [] := by
    intro hh
    simp only [hh, portLens, List.map_nil, List.sum_nil] at hlt
    omega
  have hleaf : x.1 < o + leafCount (Cat.idPorts ws ps) := by
    rw [capGroup_idcount Cat ws ps he]
    simpa only [portLens, List.length_map] using hhi
  have hb : x.2 < (𝐥).sum + 1 := by
    rw [rotReadAt_sum]
    exact Nat.lt_succ_of_lt (identsLetter_lt_sum hj)
  have he' := hmem _ (idxEntries_mem (x := x) (j := j) hj hlo hleaf hb)
  have hlt' : (𝐥).sum - 1 - j < (𝐥).sum := by rw [rotReadAt_sum]; omega
  rw [hkey _ (by omega), ← rotReadAt_sum Cat ws ps]
  exact hread _ hlt' x he' hu

/-- The first identity list on the right of the sides. -/
theorem rotRead_P₁At (hread : 𝐡) (hkey : 𝐤) :
    ∀ (x : ℕ × ℕ) j, oP₁ ≤ x.1 →
      identsLetter (portLens 𝐖 ps) (x.1 - oP₁) x.2 = some j →
      U x → lm x = key (𝐧 - 1 - j) := by
  apply rotReadAt_ident hread hkey
  intro e he
  simp only [rotPortEntries, List.mem_append]
  exact .inl (.inl (.inl (.inl (.inr he))))

/-- The second identity list on the right of the middle map. -/
theorem rotRead_PAt (hread : 𝐡) (hkey : 𝐤) :
    ∀ (x : ℕ × ℕ) j, oP ≤ x.1 →
      identsLetter (portLens 𝐖 ps) (x.1 - oP) x.2 = some j →
      U x → lm x = key (𝐧 - 1 - j) := by
  apply rotReadAt_ident hread hkey
  intro e he
  simp only [rotPortEntries, List.mem_append]
  exact .inl (.inl (.inr he))

local notation "𝐪" => Section14Composite.leafPorts Cat ws (Cat.pws ws ps)

/-- The cap table reads the individual caps of the final pairing. -/
theorem rotRead_capAt {F : CExpr P.R.signature}
    (hread : ∀ j < 𝐧, ∀ x : ℕ × ℕ,
      partL [Step.compR, Step.tens_r, Step.tens_l] x.1 (.ext rotOneTag [x.2, capSlotBase Cat ws 𝐪 j, 0]) ∈ 𝐄 →
      U x → lm x = (oD + leafCount F + 1 + capSlotBase Cat ws 𝐪 j, 0)) :
    ∀ x j, capGroupIndex (portLens 𝐖 ps) oZ x = some j → U x →
      lm x = (oD + leafCount F + 1 + capSlotBase Cat ws 𝐪 j, 0) := by
  intro x j hj hu
  obtain ⟨hlo,hhi,hlt⟩ := capGroupIndex_bounds Cat ws hj
  have hb : x.2 < (𝐥).sum + 1 := by
    rw [rotReadAt_sum]
    exact Nat.lt_succ_of_lt (capGroupIndex_lt_sum hj)
  have hmem : ∀ e ∈ idxEntries oZ (leafCount (Cat.capPorts ws ps)) ((𝐥).sum + 1)
      (capGroupIndex (portLens 𝐖 ps) oZ) (rotCapKey Cat ws 𝐪), e ∈ 𝐄 := by
    intro e he
    simp only [rotPortEntries, List.mem_append]
    exact .inl (.inr he)
  exact hread j hlt x (hmem _ (idxEntries_mem hj hlo hhi hb)) hu


end SymPlGH.Paper.Section14Record
