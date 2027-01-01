module

public import SymPlGH.Paper.Section14PlusC1CapLetters
public import SymPlGH.Paper.Section14PlusDiscFamilyRotKeys

/-! # Selecting a cap leaf of the text for a letter of a grouped cap -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws

/-- The actual cap leaf and the position in its word, skipping identity leaves. -/
def c1CapGroupLetter (ps : List (ℕ × Bool)) (o j : ℕ) : ℕ × ℕ :=
  let ij := lensSplit (portLens 𝐖 ps) j
  (o + capSlotBase Cat ws ps ij.1, ij.2)

set_option maxHeartbeats 1000000 in
theorem c1Cap_group_leaf (ps : List (ℕ × Bool)) (o j : ℕ) (hj : j < (Cat.pws ws ps).length) :
    let ℓ := c1CapGroupLetter Cat ws ps o j
    capGroupIndex (portLens 𝐖 ps) o ℓ = some j ∧
      ∃ qp a, (ℓ.1, CExpr.cap qp) ∈ leavesFrom (Cat.capPorts ws ps) o ∧
        (portWordAt 𝐖 qp)[ℓ.2]? = some a ∧ (Cat.pws ws ps)[j]? = some a := by
  induction ps generalizing o j with
  | nil => simp [PlusCatalogue.pws] at hj
  | cons p ps ih =>
    rw [pws_cons, List.length_append] at hj
    cases ps with
    | nil =>
      simp only [PlusCatalogue.pws, List.flatMap_nil, List.length_nil, Nat.add_zero] at hj
      have he : c1CapGroupLetter Cat ws [p] o j = (o,j) := by
        simp [c1CapGroupLetter, portLens, lensSplit, hj, capSlotBase]
      rw [he]
      refine ⟨by simp [portLens, capGroupIndex, hj], p, _, ?_, List.getElem?_eq_getElem hj, ?_⟩
      · simp [PlusCatalogue.capPorts, leavesFrom]
      · simp [PlusCatalogue.pws]
    | cons q qs =>
      let ls := portLens 𝐖 (q::qs)
      have hl : ls.length = (q::qs).length := by simp [ls, portLens]
      have hl' : leafCount (Cat.idPorts ws (dualPorts (q::qs))) = ls.length := by
        rw [hl, capGroup_idcount Cat ws _ (by simp [dualPorts])]
        simp [dualPorts]
      have hhead : leafCount (capSlotHead Cat ws p (q::qs)) = ls.length + (1 + ls.length) := by
        simp only [capSlotHead, leafCount, hl', capGroup_idcount Cat ws (q::qs) (by simp), hl]
      by_cases hn : j < (portWordAt 𝐖 p).length
      · have he : c1CapGroupLetter Cat ws (p::q::qs) o j = (o + ls.length,j) := by
          simp [c1CapGroupLetter, portLens, lensSplit, hn, capSlotBase, hl']
        dsimp only
        rw [he]
        refine ⟨?_, p, _, ?_, List.getElem?_eq_getElem hn, ?_⟩
        · simp only [portLens, List.map_cons, capGroupIndex]
          change (if o + ls.length < o then none else if o + ls.length < o + ls.length then _
            else if o + ls.length = o + ls.length then if j < (portWordAt 𝐖 p).length then some j else none
            else _) = some j
          simp [hn]
        · rw [capSlotHead_eq]
          simp [leavesFrom, capSlotHead, hl']
        · rw [pws_cons, List.getElem?_append_left hn, List.getElem?_eq_getElem hn]
      · let n := (portWordAt 𝐖 p).length
        let o' := o + leafCount (capSlotHead Cat ws p (q::qs))
        let ℓ := c1CapGroupLetter Cat ws (q::qs) o' (j - n)
        have hh : j - n < (Cat.pws ws (q::qs)).length := by unfold n; omega
        obtain ⟨hc, qp, a, hqp, ha, he⟩ := ih o' (j-n) hh
        have heq : c1CapGroupLetter Cat ws (p::q::qs) o j = ℓ := by
          simp only [ℓ, c1CapGroupLetter, portLens, List.map_cons, lensSplit, hn,
            ↓reduceIte, capSlotBase, o', n, Nat.add_assoc]
        dsimp only
        rw [heq]
        refine ⟨?_, qp, a, ?_, ha, ?_⟩
        · have ho : o + ls.length + 1 + ls.length ≤ ℓ.1 := by
            have : o' ≤ ℓ.1 := (capGroupIndex_bounds Cat ws hc).1
            unfold o' at this
            rw [hhead] at this
            omega
          have hu := capGroup_inner n (portWordAt 𝐖 q).length (portLens 𝐖 qs) o ℓ ho
          have ho' : o + ls.length + 1 + ls.length = o' := by unfold o'; rw [hhead]; omega
          change capGroupIndex (n::ls) o ℓ =
            (capGroupIndex ls (o + ls.length + 1 + ls.length) ℓ).map (n + ·) at hu
          rw [ho'] at hu
          change capGroupIndex (n::ls) o ℓ = some j
          change capGroupIndex ls o' ℓ = some (j-n) at hc
          rw [hu, hc, Option.map_some, Nat.add_sub_of_le (Nat.le_of_not_lt hn)]
        · rw [capSlotHead_eq, leavesFrom]
          exact List.mem_append_right _ hqp
        · rw [pws_cons, List.getElem?_append_right (Nat.le_of_not_lt hn)]
          exact he


end SymPlGH.Paper.Section14Record
