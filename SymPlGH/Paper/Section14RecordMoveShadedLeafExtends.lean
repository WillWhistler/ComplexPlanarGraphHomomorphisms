module

public import SymPlGH.Paper.Section14RecordMoveShadedLeaf
public import SymPlGH.Paper.Section14RecordMoveShadedExtends

/-!
# The new trees of the shaded doubled leaf are fine for their normal forms (proof of Lemma 14.23)

The trees of the two ends of the bigon before their normal forms, closed by their grafts at an end of degree two
(`closedWith`) or with the graft in place of the corner leaf otherwise, refer to the program written so far, have keys
below the next fresh key, and have fitting readout leaves (`Record.sl_pre_x`, `Record.sl_pre_y`), so that their normal
forms are steps of the normal form (`Record.sl_norm_x`, `Record.sl_norm_y`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- A tree closed by its graft is fine when both are. -/
theorem closedWith_fine {ws : WordProgram} {B : ℕ} {t g : RTree} (ht : t.Fine ws B) (hg : g.Fine ws B) :
    (closedWith t g).Fine ws B := by
  refine ⟨⟨ht.1, hg.1, trivial⟩, fun κ hκ => ?_, ⟨ht.2.2, hg.2.2, trivial⟩⟩
  simp only [closedWith, RTree.keys, RForest.keys, List.append_nil, List.mem_append] at hκ
  rcases hκ with h | h
  · exact ht.2.1 κ h
  · exact hg.2.1 κ h

/-- The tree of the end `x` before its normal form. -/
def Record.slTx (r : Record) (d : ℕ) : RTree :=
  if r.graph.slClosedX d then closedWith (r.sbParts d).vx.1.2 (r.sbParts d).xg
  else RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2

/-- The tree of the end `y` before its normal form. -/
def Record.slTy (r : Record) (d : ℕ) : RTree :=
  if r.graph.slClosedY d then closedWith (r.sbParts d).vy.1.2 (r.sbParts d).yg
  else RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2

theorem Record.slParts_nx (r : Record) (d : ℕ) :
    (r.slParts d).nx = (r.slTx d).norm ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) := rfl

theorem Record.slParts_ny (r : Record) (d : ℕ) : (r.slParts d).ny = (r.slTy d).norm (r.slParts d).nx.2.1 := rfl

section Parts

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ)
include hI

/-- **The tree of the end `x` is fine** for its normal form. -/
theorem Record.sl_pre_x :
    (r.slTx d).Fine (r.sbParts d).sLL.2 (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) := by
  unfold Record.slTx
  split
  · obtain ⟨hext, -, hextI, -⟩ := Record.sb_sLL_spec hI d
    obtain ⟨⟨m₁, e₁⟩, hBI, hP⟩ := Record.sb_sI_spec hI d
    have hv : (r.sbParts d).vx.1.2.Fine r.program (r.sbKeyBound + r.sbKeyBound) :=
      rerootAt_fine r.graph _ _ (Record.fine_vertex hI _)
    have hx : (r.sbParts d).xg.Fine (r.sbParts d).sI.2 (2 * r.sbKeyBound + 1) := by
      refine xgR_fine (2 * r.sbKeyBound) (r.sbParts d).sI.1 _ (by omega) hP fun f hf => ?_
      rw [e₁]
      exact (Record.sb_JI_fine hI d f hf).mono hI.backward (by omega)
    exact closedWith_fine (hv.mono' hI.backward hext (by omega)) (hx.mono' hBI hextI (by omega))
  · exact Record.sb_pre_x hI d

/-- The normal form at `x`. -/
theorem Record.sl_norm_x (Kt : OpenKit) (sd : Bool) :
    NormOK ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) (r.slParts d).nx.2.1
      (r.slParts d).nx.2.2 := by
  have h := Record.sl_pre_x hI d
  rw [Record.slParts_nx]
  exact (RTree.norm_spec Kt sd _ _ (Record.sb_sLL_spec hI d).2.1 h.1 h.2.1 h.2.2).1

/-- **The tree of the end `y` is fine** for its normal form. -/
theorem Record.sl_pre_y : (r.slTy d).Fine (r.slParts d).nx.2.1.1 (r.slParts d).nx.2.1.2 := by
  have hok := Record.sl_norm_x hI d shadedKit₀ false
  obtain ⟨hextP, hBLL, -, hextL⟩ := Record.sb_sLL_spec hI d
  obtain ⟨⟨m₁, e₁⟩, -, -⟩ := Record.sb_sI_spec hI d
  obtain ⟨⟨m₂, e₂⟩, hBL, hLn⟩ := Record.sb_sL_spec hI d
  have hextLn : ∃ more, (r.slParts d).nx.2.1.1 = (r.sbParts d).sL.2 ++ more := by
    obtain ⟨a, ea⟩ := hok.grow
    obtain ⟨b', eb⟩ := hextL
    exact ⟨b' ++ a, by rw [ea, eb, List.append_assoc]⟩
  have hextPn : ∃ more, (r.slParts d).nx.2.1.1 = r.program ++ more := by
    obtain ⟨a, ea⟩ := hok.grow
    obtain ⟨b', eb⟩ := hextP
    exact ⟨b' ++ a, by rw [ea, eb, List.append_assoc]⟩
  have hkey : 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length ≤ (r.slParts d).nx.2.1.2 := hok.keys
  have hv : (r.sbParts d).vy.1.2.Fine r.program (r.sbKeyBound + r.sbKeyBound) :=
    rerootAt_fine r.graph _ _ (Record.fine_vertex hI _)
  have hy : (r.sbParts d).yg.Fine (r.sbParts d).sL.2 (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) := by
    refine ygR_fine (by omega) _ _ _ ?_ hLn fun f hf => ?_
    · intro κ hκ
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hκ
      have : i < (r.sbParts d).sL.1.length := List.mem_range.mp hi
      omega
    · exact (Record.sb_JI_fine hI d f hf).mono' hI.backward ⟨m₁ ++ m₂, by rw [e₂, e₁, List.append_assoc]⟩
        (by omega)
  have hy' := hy.mono' hBL hextLn hkey
  have hv' := hv.mono' (B' := (r.slParts d).nx.2.1.2) hI.backward hextPn (by omega)
  unfold Record.slTy
  split
  · exact closedWith_fine hv' hy'
  · exact RTree.fine_substCorner _ _ hy' _ hv'

/-- The normal form at `y`. -/
theorem Record.sl_norm_y (Kt : OpenKit) (sd : Bool) :
    NormOK (r.slParts d).nx.2.1 (r.slParts d).ny.2.1 (r.slParts d).ny.2.2 := by
  have h := Record.sl_pre_y hI d
  rw [Record.slParts_ny]
  exact (RTree.norm_spec Kt sd _ _ (Record.sl_norm_x hI d Kt sd).backward h.1 h.2.1 h.2.2).1

end Parts

end SymPlGH.Paper.Section14Record
