module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2PieceOccs
public import SymPlGH.Paper.Section14RecordMoveM2FacesY
public import SymPlGH.Paper.Section14RecordMoveM2InvRunTyped
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Relab

/-!
# The occurrences in the string `Y` of the contraction (Lemma 14.8, Lemma 14.40, the occurrences at `K₀`)

In the program of the normal form of the contraction, the node `Y` of the string of the pieces of the moved interval
is written by `writePieces` (`m2Pn_foldInv`). So an occurrence of a node in a piece port is one in `Y`, moved by the
pieces before it (`m2_ycatL`); an occurrence of an old node in `Y` is one in a piece port (`m2_ycatR`); and a node
written for the string occurs in `Y` at most once (`m2_newY`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem ports_fwdItems_piecePorts (ws : WordProgram) (ps : List ℕ) :
    Cat.ports ws (fwdItems ps) = piecePorts Cat ws ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [fwdItems, List.map_cons, piecePorts] at ih ⊢
    simp only [PlusCatalogue.ports, List.flatMap_cons] at ih ⊢
    rw [ih]; rfl

section M2

variable (hF : Cat.FlatCat) {v : Record} {d : ℕ} (hI : RunInvCore K v)
  (hB : Backward (v.m2Nf d).2.1.1) (hps : intervalPieces (v.m2Fz d) ≠ [])
include hF hI hB hps

/-- **The node `Y` of the contraction is the string of its piece nodes.** -/
theorem m2Pn_foldInv : ∃ C, FoldInv Cat (v.m2Nf d).2.1.1 v.program.length (v.m2Wy d) (v.m2Pn d) C ∧
    (v.m2Wy d).1.length ≤ (v.m2Nf d).2.1.1.length := by
  have hwy : v.m2Wy d = writePieces v.program (intervalPieces (v.m2Fz d)) := by
    unfold Record.m2Wy m2Write; rw [if_neg hps]
  obtain ⟨m₂, h₂⟩ := RTree.norm_grow
    (m2Merge (intervalPieces (v.m2Fz d)) (2 * v.keyBound) (v.m2Wy d).2 (v.m2Tx d) (v.m2Tx' d))
    ((v.m2Wy d).1, 2 * v.keyBound + 1)
  have hext : (v.m2Nf d).2.1.1 = (v.m2Wy d).1 ++ m₂ := by unfold Record.m2Nf; exact h₂
  obtain ⟨C, hC⟩ := writePieces_foldInv hF hB hps hI.backward (m2Pieces_below hI) ⟨m₂, by rw [hext, hwy]⟩
  refine ⟨C, ?_, by rw [hext]; simp⟩
  rw [hwy]; exact hC

/-- **An occurrence in a piece port is one in `Y`**, moved by the letters of the pieces before it. -/
theorem m2_ycatL {q : ℕ} (hq : q < (v.m2Nf d).2.1.1.length) {L₀ : List (ℕ × Bool)} {w : ℕ × Bool}
    {R₀ : List (ℕ × Bool)} {kd' : ℕ × Bool}
    (hW : Cat.ports (v.m2Nf d).2.1.1 (fwdItems (v.m2Pn d)) = L₀ ++ w :: R₀)
    (hk : kd' ∈ portOccs (Cat.plusProgram (v.m2Nf d).2.1.1) (Cat.flatAddr (v.m2Nf d).2.1.1 q) w) :
    (Cat.pLen (v.m2Nf d).2.1.1 L₀ + kd'.1, kd'.2) ∈ portOccs (Cat.plusProgram (v.m2Nf d).2.1.1)
      (Cat.flatAddr (v.m2Nf d).2.1.1 q) (Cat.flatAddr (v.m2Nf d).2.1.1 (v.m2Wy d).2, false) := by
  obtain ⟨C, I, -⟩ := m2Pn_foldInv hF hI hB hps
  rw [ports_fwdItems_piecePorts] at hW
  exact I.occ_Y hq hW hk

/-- **An occurrence of an old node in `Y` is one in a piece port.** -/
theorem m2_ycatR {q : ℕ} (hq : q < v.program.length) {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram (v.m2Nf d).2.1.1) (Cat.flatAddr (v.m2Nf d).2.1.1 q)
      (Cat.flatAddr (v.m2Nf d).2.1.1 (v.m2Wy d).2, false)) :
    ∃ L₀ w R₀ kd', Cat.ports (v.m2Nf d).2.1.1 (fwdItems (v.m2Pn d)) = L₀ ++ w :: R₀ ∧
      kd' ∈ portOccs (Cat.plusProgram (v.m2Nf d).2.1.1) (Cat.flatAddr (v.m2Nf d).2.1.1 q) w ∧
      kd = (Cat.pLen (v.m2Nf d).2.1.1 L₀ + kd'.1, kd'.2) := by
  obtain ⟨C, I, -⟩ := m2Pn_foldInv hF hI hB hps
  obtain ⟨m, hm⟩ := m2Nf_grow v d
  have hq' : q < (v.m2Nf d).2.1.1.length := by rw [hm]; simp; omega
  rw [ports_fwdItems_piecePorts]
  exact I.occ_pieces hq' hq hk

/-- **A node written for the string occurs in `Y` at most once.** -/
theorem m2_newY {q : ℕ} (hnew : v.program.length ≤ q) (hq : q < (v.m2Nf d).2.1.1.length) {kd kd' : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram (v.m2Nf d).2.1.1) (Cat.flatAddr (v.m2Nf d).2.1.1 q)
      (Cat.flatAddr (v.m2Nf d).2.1.1 (v.m2Wy d).2, false))
    (hk' : kd' ∈ portOccs (Cat.plusProgram (v.m2Nf d).2.1.1) (Cat.flatAddr (v.m2Nf d).2.1.1 q)
      (Cat.flatAddr (v.m2Nf d).2.1.1 (v.m2Wy d).2, false)) : kd = kd' := by
  obtain ⟨C, I, hle⟩ := m2Pn_foldInv hF hI hB hps
  exact I.occ_new_unique hF hB hle hq hnew hk hk'

/-- `Y` is a node of the program of the normal form. -/
theorem m2_hY : (v.m2Wy d).2 < (v.m2Nf d).2.1.1.length := by
  obtain ⟨C, I, hle⟩ := m2Pn_foldInv hF hI hB hps
  have := I.acc; omega

end M2



end SymPlGH.Paper.Section14Record
