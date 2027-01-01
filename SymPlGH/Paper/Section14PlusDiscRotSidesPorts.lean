module

public import SymPlGH.Paper.Section14PlusDiscRotSidesNode
public import SymPlGH.Paper.Section14PlusDiscFamilyRotKeys

/-!
# The port letters of the layer of the sides (Section 14.10, Lemma 14.47)

The layer of the sides of the expansion of the map of a rotated form reads the port letters of the dual ports after
the sources of the sides and before their targets. Its facts for the half of the ports: it has no occurrence
(`occless_layerE`), its widths (`layerE_src_length`, `layerE_tgt_length`), and, where the letter map reads the entries
of the sides and the seams, its port letters go to the cup letters of the wraps (`layerE_src_ports`,
`layerE_tgt_ports`), the images `rotCupImage` read by the ports half.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

set_option quotPrecheck false
set_option hygiene false
local notation "𝑊" => Cat.plusProgram ws

theorem occless_of_occFree {n : ℕ} {S : SymPlGH.Evaluation.Odd.Record.CouponSignature n} :
    ∀ c : CExpr S, OccFree c = true → Occless c
  | .comp f g, h => by
      simp only [OccFree, Bool.and_eq_true] at h
      exact ⟨occless_of_occFree f h.1, occless_of_occFree g h.2⟩
  | .tensor f g, h => by
      simp only [OccFree, Bool.and_eq_true] at h
      exact ⟨occless_of_occFree f h.1, occless_of_occFree g h.2⟩
  | .occ _, h => by simp [OccFree] at h
  | .read _, _ | .select _, _ | .identity _, _ | .cup _, _ | .cap _, _ | .table _ _ _, _ => trivial

/-- **The layer of the sides has no occurrence.** -/
theorem occless_layerE (D : List (ℕ × Bool)) (sR sL : Option (ℕ × ℕ)) : Occless (layerE Cat ws D sR sL) :=
  occless_of_occFree _ (occFree_layerE Cat ws D sR sL)

theorem sidePortW_get {α : Type} (pI : ℕ → ℕ → α) :
    ∀ (ps : List (ℕ × Bool)) (t j : ℕ), j < (cupGroupLens (𝑊) ps).sum →
      (sidePortW Cat ws pI t ps)[j]? =
        some (pI (t + (lensSplit (cupGroupLens (𝑊) ps) j).1) (lensSplit (cupGroupLens (𝑊) ps) j).2)
  | [], t, j, hj => by simp [cupGroupLens] at hj
  | p :: ps, t, j, hj => by
      simp only [cupGroupLens, List.map_cons, List.sum_cons] at hj ⊢
      simp only [sidePortW]
      by_cases hp : j < (portWordAt (𝑊) p).length
      · rw [List.getElem?_append_left (by simpa using hp)]
        simp [lensSplit, hp]
      · rw [List.getElem?_append_right (by simp; omega)]
        have := sidePortW_get pI ps (t + 1) (j - (portWordAt (𝑊) p).length)
          (by simp only [cupGroupLens] at *; omega)
        simp only [List.length_map, List.length_range] at this ⊢
        rw [this]
        simp only [cupGroupLens, lensSplit, hp, ↓reduceIte]
        congr 2
        omega

theorem length_sidePortW {α : Type} (pI : ℕ → ℕ → α) :
    ∀ (ps : List (ℕ × Bool)) (t : ℕ), (sidePortW Cat ws pI t ps).length = (cupGroupLens (𝑊) ps).sum
  | [], _ => rfl
  | p :: ps, t => by
      simp only [sidePortW]
      rw [List.length_append, length_sidePortW pI ps (t + 1)]
      simp [cupGroupLens]

theorem cupGroupLens_dual_sum (ps : List (ℕ × Bool)) :
    (cupGroupLens (𝑊) (dualPorts ps)).sum = (portLens (𝑊) ps).sum := by
  simp only [cupGroupLens, portLens, dualPorts, List.map_map, List.map_reverse, List.sum_reverse]
  congr 1
  apply List.map_congr_left
  intro q _
  simp only [Function.comp_apply, portWordAt_length]

variable (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P)))

theorem rotSidesPI_key {D : List (ℕ × Bool)} {j : ℕ} (hj : j < (cupGroupLens (𝑊) D).sum) :
    rotSidesPI oR oL ss D.length (lensSplit (cupGroupLens (𝑊) D) j).1 (lensSplit (cupGroupLens (𝑊) D) j).2 =
      rotCupKey oR oL ss (cupGroupLens (𝑊) D) j := by
  have ht := (lensSplit_active hj).1
  have hlen : (cupGroupLens (𝑊) D).length = D.length := by simp [cupGroupLens]
  rw [hlen] at ht
  simp only [rotSidesPI, rotCupKey]
  rw [Nat.min_eq_left (by omega)]

variable {ws}

/-- **The images of the port letters of the layer of the sides are the cup letters of the wraps.** -/
theorem rotSidesPorts_img (c : CExpr P.R.signature) (oD : ℕ) {D : List (ℕ × Bool)} {j : ℕ}
    (hj : j < (cupGroupLens (𝑊) D).sum) :
    (sidePortW Cat ws (fun t u => readTarget c oD (rotSidesPI oR oL ss D.length t u)) 0 D)[j]? =
      some (readTarget c oD (rotCupKey oR oL ss (cupGroupLens (𝑊) D) j)) := by
  rw [sidePortW_get Cat ws _ D 0 j hj, Nat.zero_add, rotSidesPI_key Cat ws oR oL ss hj]

end SymPlGH.Paper.Section14Composite
