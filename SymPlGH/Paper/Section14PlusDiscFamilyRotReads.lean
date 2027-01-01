module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotEntries
public import SymPlGH.Paper.Section14PlusDiscFamilyRotFront
public import SymPlGH.Paper.Section14PlusDiscFamilyRotHalf
public import SymPlGH.Paper.Section14PlusWrapShift

/-!
# Reading the indexed port entries of a rotation (Lemma 14.47)

The table at the cups and the two identity lists is read at the
same wrap key. The two identity lists use the reversed port position.
The cap table refers directly to the cap slots of the final pairing.
-/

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
local notation "𝐡" t:arg => ∀ e ∈ 𝐄, ∀ x y, letterAtEntry 𝐖 t extMapOne e x = some y → U x →
    lm x = (oD + y.1, y.2)
local notation "𝐤" => ∀ j < 𝐧, key j = (compressedBase D (𝐊 j).1 oD + (𝐊 j).2.1, 0)

private theorem rotRead_idx {W : WordProgram} {es : List LetterEntry}
    (hread : ∀ e ∈ es, ∀ x y, letterAtEntry W D extMapOne e x = some y → U x →
      lm x = (oD + y.1, y.2))
    {o n b : ℕ} {idx : ℕ × ℕ → Option ℕ} {tgt : ℕ → List Step × ℕ × ℕ}
    (hmem : ∀ e ∈ idxEntries o n b idx tgt, e ∈ es)
    {x : ℕ × ℕ} {j : ℕ} (hj : idx x = some j)
    (hlo : o ≤ x.1) (hhi : x.1 < o + n) (hb : x.2 < b) (hu : U x) :
    lm x = (compressedBase D (tgt j).1 oD + (tgt j).2.1, (tgt j).2.2) := by
  have he := hmem _ (idxEntries_mem (tgt := tgt) hj hlo hhi hb)
  have hy := hread _ he x (compressedBase D (tgt j).1 0 + (tgt j).2.1, (tgt j).2.2)
    (by rw [partL, letterAtEntry_one]; simp) hu
  simpa only [← Nat.add_assoc, ← compressedBase_add, Nat.add_zero] using hy

private theorem rotRead_sum (Cat : PlusCatalogue P) (ws : WordProgram) (ps : List (ℕ × Bool)) :
    (𝐥).sum = 𝐧 := by
  change (portLens 𝐖 (dualPorts ps)).sum = _
  rw [portLens_dualPorts, List.sum_reverse]

private theorem rotRead_cup_count (Cat : PlusCatalogue P) (ws : WordProgram) (qs : List (ℕ × Bool)) :
    3 * (cupGroupLens 𝐖 qs).length - 2 ≤ leafCount (Cat.cupPorts ws qs) := by
  cases qs with
  | nil => exact Nat.zero_le _
  | cons p qs =>
    rw [cupGroup_count]
    simp only [cupGroupLens, List.length_map, List.length_cons]
    omega

/-- The grouped cups use the cup key of the corresponding dual port. -/
theorem rotRead_cup (hread : 𝐡 D) (hkey : 𝐤) :
    ∀ x j, cupGroupIndex 𝐥 oCq x = some j → U x → lm x = key j := by
  intro x j hj hu
  obtain ⟨hlo,hhi,hj'⟩ := cupGroupIndex_bounds hj
  rw [rotRead_sum] at hj'
  rw [hkey j hj']
  refine rotRead_idx hread (o := oCq) (n := leafCount (Cat.cupPorts ws (dualPorts ps)))
    (b := (𝐥).sum + 1) (idx := cupGroupIndex 𝐥 oCq) (tgt := 𝐊) ?_ hj hlo
    (lt_of_lt_of_le hhi (Nat.add_le_add_left (rotRead_cup_count Cat ws _) _))
    (Nat.lt_succ_of_lt (cupGroupIndex_lt_sum hj)) hu
  intro e he
  simp only [rotPortEntries, List.mem_append]
  exact .inl (.inl (.inl (.inl (.inl he))))

private theorem rotRead_ident (hread : 𝐡 D) (hkey : 𝐤) {o : ℕ}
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
    rw [rotRead_sum]
    exact Nat.lt_succ_of_lt (identsLetter_lt_sum hj)
  rw [hkey _ (by omega), ← rotRead_sum Cat ws ps]
  exact rotRead_idx hread hmem (x := x) (j := j) hj hlo hleaf hb hu

/-- The first identity list on the right of the sides. -/
theorem rotRead_P₁ (hread : 𝐡 D) (hkey : 𝐤) :
    ∀ (x : ℕ × ℕ) j, oP₁ ≤ x.1 →
      identsLetter (portLens 𝐖 ps) (x.1 - oP₁) x.2 = some j →
      U x → lm x = key (𝐧 - 1 - j) := by
  apply rotRead_ident hread hkey
  intro e he
  simp only [rotPortEntries, List.mem_append]
  exact .inl (.inl (.inl (.inl (.inr he))))

/-- The second identity list on the right of the middle map. -/
theorem rotRead_P (hread : 𝐡 D) (hkey : 𝐤) :
    ∀ (x : ℕ × ℕ) j, oP ≤ x.1 →
      identsLetter (portLens 𝐖 ps) (x.1 - oP) x.2 = some j →
      U x → lm x = key (𝐧 - 1 - j) := by
  apply rotRead_ident hread hkey
  intro e he
  simp only [rotPortEntries, List.mem_append]
  exact .inl (.inl (.inr he))

local notation "𝐪" => Section14Composite.leafPorts Cat ws (Cat.pws ws ps)

/-- The cap table reads the individual caps of the final pairing. -/
theorem rotRead_cap {F : CExpr P.R.signature} {rs : List (ℕ × Bool)}
    (hread : 𝐡 (CExpr.comp F (.tensor (Cat.idPorts ws []) (.tensor (Cat.capPorts ws 𝐪) (Cat.idPorts ws rs))))) :
    ∀ x j, capGroupIndex (portLens 𝐖 ps) oZ x = some j → U x →
      lm x = (oD + leafCount F + 1 + capSlotBase Cat ws 𝐪 j, 0) := by
  intro x j hj hu
  obtain ⟨hlo,hhi,_⟩ := capGroupIndex_bounds Cat ws hj
  have hb : x.2 < (𝐥).sum + 1 := by
    rw [rotRead_sum]
    exact Nat.lt_succ_of_lt (capGroupIndex_lt_sum hj)
  have hmem : ∀ e ∈ idxEntries oZ (leafCount (Cat.capPorts ws ps)) ((𝐥).sum + 1)
      (capGroupIndex (portLens 𝐖 ps) oZ) (rotCapKey Cat ws 𝐪), e ∈ 𝐄 := by
    intro e he
    simp only [rotPortEntries, List.mem_append]
    exact .inl (.inr he)
  simpa only [rotCapKey, compressedBase, PlusCatalogue.idPorts, leafCount] using
    rotRead_idx hread hmem hj hlo hhi hb hu


end SymPlGH.Paper.Section14Record
