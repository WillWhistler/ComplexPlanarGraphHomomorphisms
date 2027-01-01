module

public import SymPlGH.Paper.Section14RecordMoveM2InvRunExprs
public import SymPlGH.Paper.Section14RecordRotSidesContraction
public import SymPlGH.Paper.Section14RecordRotSidesRun
public import SymPlGH.Paper.Section14RecordRotSidesSteps

/-!
# The contraction keeps the sides of the maps of the rotations (Lemma 14.8 on records)

The contraction (`m2Op`) rotates the content of the white face
(`m2RotStage_rotSides`), then appends chains of cups and closings: it keeps the sides of the maps of the rotations
(`m2Op_rotSides`, `m2_moveSpecRotSides`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem cupChain_not_rotMap (ws : WordProgram) (ps : List ℕ) (a i n : ℕ) :
    ∀ e ∈ cupChain ws ps a i n, ∀ tR tL j k, e ≠ .rotMap tR tL j k := by
  intro e he tR tL j k
  obtain ⟨p, b, c, rfl⟩ := mem_cupChain ws ps a i n e he
  simp

/-- **The closing of the contraction keeps the sides of the maps of the rotations.** -/
theorem m2CloseStage_rotSides (dead : Bool) (top pos y : ℕ) {r : Record} (h : r.RotSides) :
    (m2CloseStage dead top pos y r).RotSides := by
  unfold m2CloseStage
  split
  · exact rotSides_extend_plain h rfl rfl (by simp)
  · exact h

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The contraction keeps the sides of the maps of the rotations** (Lemma 14.8 on records), at a record of the
run. -/
theorem m2Op_rotSides (ops : KitFormOps K Kt letters bank Gen) (hinv : ops.rotInv = true) {r : Record}
    (hI : RunInv K r) (h : r.RotSides) (d : ℕ) {r' : Record} (hop : m2Op ops r d = some r') : r'.RotSides := by
  unfold m2Op at hop
  obtain ⟨r₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp hop
  have h₁ := m2RotStage_rotSides ops hinv hI h d
  obtain ⟨more, hmore⟩ := m2Core_program h₂
  have hc : r₂.RotSides := rotSides_extend_plain h₁ hmore
    (by rw [m2Core_exprs h₂, List.append_assoc]) (by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact cupChain_not_rotMap _ _ _ _ _ e he
      · exact cupChain_not_rotMap _ _ _ _ _ e he)
  exact m2CloseStage_rotSides _ _ _ _ hc

section Move

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The contraction keeps the sides of the maps of the rotations** (Lemma 14.8 on records). -/
theorem m2_moveSpecRotSides (ops : KitFormOps K Kt letters bank Gen) (hinv : ops.rotInv = true) :
    MoveSpecRotSides D K Kt letters decs PM .contraction (m2Op ops) :=
  fun _ _ d hH _ hs _ hop => m2Op_rotSides ops hinv hH.1 hs d hop

end Move

end SymPlGH.Paper.Section14Record
