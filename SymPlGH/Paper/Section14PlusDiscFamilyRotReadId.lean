module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotFront
public import SymPlGH.Paper.Section14PlusDiscFamilyRotEntries
public import SymPlGH.Paper.Section14PlusWrapShift
public import SymPlGH.Paper.Section14PlusDiscFamilyRotKeys

/-!
# Reading the windowed and target identities of the rotation
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
    {α β : Type} {oR : Option α} {oL : Option β} {ss : List (Option (RotSide P) × Option (RotSide P))}
    {ps rest qs rs : List (ℕ × Bool)} {oCq oP₁ oQ oP oZ oR' oD : ℕ} {D F : CExpr P.R.signature}
    {U : ℕ × ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {left : ℕ → ℕ × ℕ}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐥" => cupGroupLens 𝐖 (dualPorts ps)
local notation "𝐄" => rotPortEntries Cat ws oR oL ss (dualPorts ps) ps rest oCq oP₁ oQ oP oZ oR'
local notation "𝐃" => CExpr.comp F (.tensor (Cat.idPorts ws [])
    (.tensor (Cat.capPorts ws qs) (Cat.idPorts ws rs)))

theorem rotRead_Q
    (hread : ∀ e ∈ 𝐄, ∀ x y, letterAtEntry 𝐖 D extMapOne e x = some y → U x → lm x = (oD + y.1, y.2))
    (hleft : ∀ j < 𝐥.sum, left j = (compressedBase D (rotWrapPath oR oL ss (lensSplit 𝐥 j).1 ++
      [Step.compR, Step.compR, Step.tens_l]) oD + (lensSplit 𝐥 j).2, 0)) :
    ∀ (x : ℕ × ℕ) (j : ℕ), oQ ≤ x.1 →
      identsLetter (portLens 𝐖 (dualPorts ps)) (x.1 - oQ) x.2 = some j → U x → lm x = left j := by
  intro x j ho hj hu
  have hlt : j < 𝐥.sum := (identsLetter_bounds hj).2
  obtain ⟨hi, ha, hb, hv⟩ := lensSplit_active hlt
  let t := (lensSplit 𝐥 j).1
  let p := rotWrapPath oR oL ss t ++ [Step.compR, Step.compR, Step.tens_l]
  let a := (𝐥.take t).sum
  have ht : t < (dualPorts ps).length := by simpa only [t, cupGroupLens, List.length_map] using hi
  change a ≤ j at ha
  change j < a + 𝐥.getD t 0 at hb
  change (lensSplit 𝐥 j).2 = j - a at hv
  simp only [List.getD] at hb
  let e := partL p oQ (.idents 𝐥 a (some (a + 𝐥.getD t 0)))
  have hmem : e ∈ 𝐄 := by
    simp only [rotPortEntries, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩))))
  have heq : letterAtEntry 𝐖 D extMapOne e x = some (compressedBase D p 0 + (j - a),0) := by
    change identsLetter 𝐥 (x.1 - oQ) x.2 = some j at hj
    simp [letterAtEntry, e, partL, ho, hj, winOK, ha, hb]
  rw [hread _ hmem _ _ heq hu, hleft j hlt]
  have hf : compressedBase D p oD = oD + compressedBase D p 0 := compressedBase_add D p oD 0
  change (oD + (compressedBase D p 0 + (j - a)), 0) = (compressedBase D p oD + (lensSplit 𝐥 j).2, 0)
  rw [hf, Nat.add_assoc, hv]

theorem rotRead_idR
    (hread : ∀ e ∈ 𝐄, ∀ x y, letterAtEntry 𝐖 𝐃 extMapOne e x = some y → U x → lm x = (oD + y.1, y.2))
    (hr : ∀ r ∈ rs, (portWordAt 𝐖 r).length = 1)
    (ht : rs.length = (portLens 𝐖 (rest ++ ps)).sum) :
    ∀ (x : ℕ × ℕ) (j : ℕ), oR' ≤ x.1 →
      identsLetter (portLens 𝐖 (rest ++ ps)) (x.1 - oR') x.2 = some j → U x →
      lm x = (oD + leafCount F + 1 + leafCount (Cat.capPorts ws qs) + j, 0) := by
  intro x j ho hj hu
  have hlt := (identsLetter_bounds hj).2
  rw [← ht] at hlt
  have hz := rotPair_tgt F 0 qs hr j hlt
  rw [List.getElem?_map] at hz
  let e := partL [] oR' (.front (portLens 𝐖 (rest ++ ps)) 0 0 none)
  have hmem : e ∈ 𝐄 := List.mem_append_right _ (List.mem_singleton_self _)
  have ha : letterAtEntry 𝐖 𝐃 extMapOne e x =
      some (0 + leafCount F + 1 + leafCount (Cat.capPorts ws qs) + j, 0) := by
    simpa [letterAtEntry, e, partL, ho, hj, compressedSub, compressedBase, winOK] using hz
  rw [hread _ hmem _ _ ha hu]
  simp only [Nat.add_assoc, Nat.zero_add]

end SymPlGH.Paper.Section14Composite
