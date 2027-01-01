module

public import SymPlGH.Paper.Section14RecordProgramOpsM2SizePos

/-!
# The numbers written by the contraction (proof of Lemma 14.23)

From a record of numbers at most `Y`, with at most `T` nodes of trees, `I` items, `D` darts in the readings and a
program of at most `Lr` nodes, the contraction (`m2Op`) writes a record of numbers at most `m2OpBound`, when the new
record has at most `Tn` nodes of trees and `Ib` items, and the wires and scalars of the rotations of the kit are at
most `Wb` (`m2Op_allLe`): the rotation, the contraction with its cups and the closing, one after the other.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- The bound of the numbers after the rotation stage. -/
def m2Y₁ (Y I Lr Wb : ℕ) : ℕ := 4 * Y + 4 * I + 2 ^ (Lr + 2 * I) + Wb + 30

/-- The bound of the letter of the cups. -/
def m2Pb (T I D Lr : ℕ) : ℕ := (D + 1) * (3 * I + 6 * T + 4) * 2 ^ m2Lf T (Lr + 2 * I)

/-- **The bound of the numbers after the contraction.** -/
def m2OpBound (Y T I D Lr Tn Ib Wb : ℕ) : ℕ :=
  m2CoreBound (m2Y₁ Y I Lr Wb) T (Lr + 2 * I) Tn Ib (m2Pb T I D Lr) + (m2Y₁ Y I Lr Wb + 9 * T + 3) +
    (m2Pb T I D Lr + 2 ^ m2Lf T (Lr + 2 * I)) + m2Q₁ (m2Y₁ Y I Lr Wb) T + 20

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem items_lists_le (r : Record) : ∀ f ∈ r.faces, ∀ l ∈ f.2.1, l.length ≤ r.items := by
  intro f hf l hl
  have h1 : l.length ≤ f.2.1.flatten.length := by
    rw [List.length_flatten]; exact List.le_sum_of_mem (List.mem_map_of_mem hl)
  have h2 : f.2.1.flatten.length ≤ r.items := by
    unfold Record.items
    exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun f : M2Face => f.2.1.flatten.length) hf)
  omega

/-- **The contraction writes numbers at most `m2OpBound`.** -/
theorem m2Op_allLe (ops : KitFormOps K Kt letters bank Gen) {Wb : ℕ} (hW : ∀ s Q b, ops.rotWire s Q b ≤ Wb)
    (hR : ∀ R L Q, ops.rotConst R L Q ≤ Wb) {Y : ℕ} (hY : 4 ≤ Y) {r r' : Record} {d : ℕ}
    (hop : m2Op ops r d = some r') (ht : AllLe Y r.tokens) {T I D Lr Tn Ib : ℕ} (hT : r.treeNodes ≤ T)
    (hI : r.items ≤ I) (hD : r.faceDarts ≤ D) (hLr : r.program.length ≤ Lr) (hTn : r'.treeNodes ≤ Tn)
    (hIb : r'.items ≤ Ib) : AllLe (m2OpBound Y T I D Lr Tn Ib Wb) r'.tokens := by
  unfold m2Op at hop
  obtain ⟨r₂, hc, rfl⟩ := Option.map_eq_some_iff.mp hop
  set r₁ := m2RotStage ops r d with hr₁
  have hA : M2RotAgree r r₁ := m2RotStage_agree ops r d
  have hn := m2RotItems_length_le r d
  have hp₁ : r₁.program.length ≤ Lr + 2 * I := by
    have := m2RotStage_programNodes_le ops r d
    rw [← hr₁] at this
    unfold Record.programNodes at this; omega
  have t₁ : AllLe (m2Y₁ Y I Lr Wb) r₁.tokens := by
    have := m2RotStage_allLe ops hW hR hY r d ht
    rw [← hr₁] at this
    refine this.mono ?_
    have : 2 ^ (r.program.length + 2 * (r.m2RotItems d).length) ≤ 2 ^ (Lr + 2 * I) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    unfold m2Y₁; omega
  have hY₁ : 4 ≤ m2Y₁ Y I Lr Wb := by unfold m2Y₁; generalize 2 ^ (Lr + 2 * I) = P; omega
  have O₁ := old_of_tokens t₁
  have hT₁ : r₁.treeNodes ≤ T := by rw [hA.treeNodes_eq]; exact hT
  have hC := m2CloseStage_agree (r₁.m2Dead d) (r₁.m2CupTop d) (r₁.m2CloseAt d) (r₁.m2Wy d).2 r₂
  obtain ⟨-, -, -, hplen⟩ := O₁.m2Nf_bounds hT₁ hp₁ d
  have hPos : r₁.m2Pos d ≤ m2Pb T I D Lr := by
    refine (m2Pos_le_letters r₁ d).trans ?_
    rw [hA.faceDarts_eq, hA.items_eq, hA.treeNodes_eq]
    unfold m2Pb
    have : 2 ^ (r₁.m2Nf d).2.1.1.length ≤ 2 ^ m2Lf T (Lr + 2 * I) := Nat.pow_le_pow_right (by norm_num) hplen
    gcongr <;> omega
  have hTn₂ : r₂.treeNodes ≤ Tn := by rw [← hC.treeNodes_eq]; exact hTn
  have hIb₂ : ∀ f ∈ r₂.faces, ∀ l ∈ f.2.1, l.length ≤ Ib := by
    intro f hf l hl
    have := items_lists_le r₂ f hf l hl
    rw [← hC.items_eq] at this; omega
  have t₂ := O₁.m2Core_allLe hT₁ hp₁ hY₁ d hc hTn₂ hIb₂ hPos
  have hcf := O₁.cupFace_le d
  obtain ⟨-, hpl⟩ := O₁.m2Pieces_bounds hT₁ d
  obtain ⟨-, hy, -⟩ := O₁.m2Wy_bounds hT₁ d
  have hpnl : (r₁.m2Pn d).length ≤ 9 * T + 3 := by
    unfold Record.m2Pn; rw [length_pieceNodes_counts]; exact hpl
  have htop : r₁.m2CupTop d ≤ m2Y₁ Y I Lr Wb + 9 * T + 3 := by
    unfold Record.m2CupTop cupChainTop
    have := O₁.elen
    split_ifs <;> omega
  have hcl : r₁.m2CloseAt d ≤ m2Pb T I D Lr + 2 ^ m2Lf T (Lr + 2 * I) := by
    unfold Record.m2CloseAt
    have := Record.Old.word_le_of_length hplen (r₁.m2Wy d).2
    omega
  refine (m2CloseStage_allLe (by unfold m2CoreBound; omega) _ _ _ _ _ t₂).mono ?_
  unfold m2OpBound
  omega

end SymPlGH.Paper.Section14Record
