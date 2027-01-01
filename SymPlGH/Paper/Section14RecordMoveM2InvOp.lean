module

public import SymPlGH.Paper.Section14RecordMoveM2InvCloseStage
public import SymPlGH.Paper.Section14RecordMoveM2InvRunAll

/-!
# The invariants of the run after the contraction (Lemma 14.8 on records, proof of Lemma 14.23)

The contraction is the rotation of the content of the white face around `z` (`m2RotStage`), the contraction with its
cups (`m2Core`) and the closing of the cups (`m2CloseStage`). Each keeps the invariants of the run but those of the
contents and the soundness of the forms (`m2RotStage_runInvCore`, `m2Core_runInvCore`, `m2CloseStage_runInvCore`);
with the three facts of the contents after the move they give the invariants of the run (`m2Op_runInv_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {r r'' : Record} {d : ℕ}

/-- **The record after the contraction** is the closing of the contraction with its cups of the rotated record. -/
theorem m2Op_eq {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (h : m2Op ops r d = some r'') :
    ∃ r₂, m2Core (m2RotStage ops r d) d = some r₂ ∧
      r'' = m2CloseStage ((m2RotStage ops r d).m2Dead d) ((m2RotStage ops r d).m2CupTop d)
        ((m2RotStage ops r d).m2CloseAt d) ((m2RotStage ops r d).m2Wy d).2 r₂ := by
  unfold m2Op at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨r₂, h₂, rfl⟩ := h
  exact ⟨r₂, h₂, rfl⟩

theorem m2CloseStage_program (dead : Bool) (top pos y : ℕ) (r : Record) :
    ∃ more, (m2CloseStage dead top pos y r).program = r.program ++ more := by
  cases dead
  · exact ⟨[], by simp [m2CloseStage]⟩
  · exact ⟨[.dual y], rfl⟩

theorem m2CloseStage_allItems (dead : Bool) (top pos y : ℕ) (r : Record) :
    (m2CloseStage dead top pos y r).allItems = r.allItems ∧
      (m2CloseStage dead top pos y r).rtrees = r.rtrees := by
  cases dead
  · exact ⟨rfl, rfl⟩
  · refine ⟨?_, rfl⟩
    show (r.faces.map _).flatMap _ = _
    rw [List.flatMap_map]
    refine List.flatMap_congr fun f _ => ?_
    split <;> rfl

theorem onWord_of_prefix {letters : List ℕ} {ws more : WordProgram}
    (h : ∀ p < (ws ++ more).length, MagicBlocks.OnWord letters ((ws ++ more).word p)) :
    ∀ p < ws.length, MagicBlocks.OnWord letters (ws.word p) := fun p hp => by
  have := h p (by rw [List.length_append]; omega)
  rwa [WordProgram.word_append _ _ hp] at this

/-- **The invariants of the run after the contraction**, from those before it, the soundness of the forms, the laws
of the kit, the letters of the program after the move, the facts of the graph at the contraction for the rotated
record `r₁` (as in `m2Core_runInvCore`), the cut of the closing (`hclose`), and the facts of the items and of the
contents after the move. -/
theorem m2Op_runInv_of {Kt : OpenKit} {letters : List ℕ}
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (hI : RunInv K r) (hFS : r.FormsSound K Kt) (h : m2Op ops r d = some r'')
    (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hon : ∀ p < r''.program.length, MagicBlocks.OnWord letters (r''.program.word p))
    (hface : ∃ f ∈ (m2RotStage ops r d).faces, (m2RotStage ops r d).m2Ra d ∈ f.1)
    (hform : ∃ fm ∈ (m2RotStage ops r d).forms, fm.node = ((m2RotStage ops r d).m2CupFace d).2.2)
    (hcut : ∀ tgt, (m2RotStage ops r d).exprLegs K ((m2RotStage ops r d).m2CupFace d).2.2 = some ([], tgt) →
      ∃ s, splitItems (m2RotStage ops r d).program ((m2RotStage ops r d).m2Pos d) tgt = some s)
    (hx : ∃ v ∈ (m2RotStage ops r d).vertexTrees,
      (m2RotStage ops r d).atVertex v.1 ((m2RotStage ops r d).m2Ra d) = true)
    (hx' : ∃ v ∈ (m2RotStage ops r d).vertexTrees, (m2RotStage ops r d).atVertex v.1
      ((m2RotStage ops r d).graph.R ((m2RotStage ops r d).graph.L ((m2RotStage ops r d).m2z d))) = true)
    (hz : (m2RotStage ops r d).treeAt ((m2RotStage ops r d).m2z d) ∈ (m2RotStage ops r d).vertexTrees)
    (hdist : (m2RotStage ops r d).treeAt ((m2RotStage ops r d).m2z d) ≠
        (m2RotStage ops r d).treeAt ((m2RotStage ops r d).m2Ra d) ∧
      (m2RotStage ops r d).treeAt ((m2RotStage ops r d).m2z d) ≠ (m2RotStage ops r d).treeAt
        ((m2RotStage ops r d).graph.R ((m2RotStage ops r d).graph.L ((m2RotStage ops r d).m2z d))))
    (hxx : (m2RotStage ops r d).treeAt ((m2RotStage ops r d).m2Ra d) ≠ (m2RotStage ops r d).treeAt
      ((m2RotStage ops r d).graph.R ((m2RotStage ops r d).graph.L ((m2RotStage ops r d).m2z d))))
    (hrest : ∀ v ∈ (m2RotStage ops r d).m2Rest d,
      v ≠ (m2RotStage ops r d).treeAt ((m2RotStage ops r d).m2Ra d) ∧
      v ≠ (m2RotStage ops r d).treeAt
        ((m2RotStage ops r d).graph.R ((m2RotStage ops r d).graph.L ((m2RotStage ops r d).m2z d))) ∧
      v ≠ (m2RotStage ops r d).treeAt ((m2RotStage ops r d).m2z d))
    (hbc : (m2RotStage ops r d).graph.R ((m2RotStage ops r d).m2z d) ≠
      (m2RotStage ops r d).graph.L ((m2RotStage ops r d).m2z d))
    (hRR : ∀ x < (m2RotStage ops r d).graph.count, (m2RotStage ops r d).graph.R x < (m2RotStage ops r d).graph.count ∧
      (m2RotStage ops r d).graph.R ((m2RotStage ops r d).graph.R x) = x)
    (hzc : (m2RotStage ops r d).m2z d < (m2RotStage ops r d).graph.count)
    (hLz : (m2RotStage ops r d).graph.L ((m2RotStage ops r d).m2z d) < (m2RotStage ops r d).graph.count)
    (hra : (m2RotStage ops r d).m2Ra d < (m2RotStage ops r d).graph.count)
    (hclose : ∀ r₂, m2Core (m2RotStage ops r d) d = some r₂ → (m2RotStage ops r d).m2Dead d = true →
      ∀ T, r₂.exprLegs K ((m2RotStage ops r d).m2CupTop d) = some ([], T) → ∃ c e,
        splitItems r₂.program ((m2RotStage ops r d).m2CloseAt d) T = some c ∧
        splitItems r₂.program (2 * (r₂.program.word ((m2RotStage ops r d).m2Wy d).2).length) c.2 = some e ∧
        itemsWord r₂.program e.1 =
          WordNode.dualWord (r₂.program.word ((m2RotStage ops r d).m2Wy d).2) ++
            r₂.program.word ((m2RotStage ops r d).m2Wy d).2)
    (hkeyed : r''.ItemsKeyed) (hitems : ∀ it ∈ r''.allItems, it ∈ r''.rtrees.flatMap RTree.ritems)
    (hcItems : r''.ContentItems K)
    (hcLetters : ∀ f ∈ r''.faces, (nodeValue K r'' f.2.2).tgt.map (fun a => K.A.dim a.1) =
      (Record.faceReading f).flatMap fun it => (r''.itemWord it).map fun a => K.A.dim a.1)
    (hcWord : ∀ f ∈ r''.faces, (nodeValue K r'' f.2.2).tgt = (Record.faceReading f).flatMap r''.itemWord) :
    RunInv K r'' := by
  obtain ⟨r₂, h₂, rfl⟩ := m2Op_eq ops h
  set r₁ := m2RotStage ops r d with hr₁
  obtain ⟨m₂, hm₂⟩ := m2Core_program h₂
  obtain ⟨m₃, hm₃⟩ := m2CloseStage_program (r₁.m2Dead d) (r₁.m2CupTop d) (r₁.m2CloseAt d) (r₁.m2Wy d).2 r₂
  have hon₂ : ∀ p < r₂.program.length, MagicBlocks.OnWord letters (r₂.program.word p) :=
    onWord_of_prefix (more := m₃) (by rw [← hm₃]; exact hon)
  have hon₁ : ∀ p < r₁.program.length, MagicBlocks.OnWord letters (r₁.program.word p) :=
    onWord_of_prefix (more := m₂) (by rw [← hm₂]; exact hon₂)
  obtain ⟨hC₁, hFS₁⟩ := m2RotStage_runInvCore ops hrot hI hFS hK hdim PL MC hbank hon₁
  obtain ⟨eI, eT⟩ := m2CloseStage_allItems (r₁.m2Dead d) (r₁.m2CupTop d) (r₁.m2CloseAt d) (r₁.m2Wy d).2 r₂
  have hkeyed₂ : r₂.ItemsKeyed := by
    obtain ⟨h1, h2⟩ := hkeyed
    rw [eI] at h1 h2
    refine ⟨h1, fun i hi => ?_⟩
    have e1 : (m2CloseStage (r₁.m2Dead d) (r₁.m2CupTop d) (r₁.m2CloseAt d) (r₁.m2Wy d).2 r₂).crossingKeys =
        r₂.crossingKeys := by
      unfold Record.crossingKeys Record.trees
      cases r₁.m2Dead d <;> rfl
    have e2 : (m2CloseStage (r₁.m2Dead d) (r₁.m2CupTop d) (r₁.m2CloseAt d) (r₁.m2Wy d).2 r₂).readoutKeys =
        r₂.readoutKeys := by
      unfold Record.readoutKeys Record.trees
      cases r₁.m2Dead d <;> rfl
    rw [← e1, ← e2]; exact h2 i hi
  have hitems₂ : ∀ it ∈ r₂.allItems, it ∈ r₂.rtrees.flatMap RTree.ritems := fun it hit => by
    have := hitems it (by rw [eI]; exact hit)
    rwa [eT] at this
  have hC₂ := m2Core_runInvCore hC₁ h₂ hFS₁ hK hdim PL MC hon₂ hface hform hcut hx hx' hz hdist hxx hrest hbc hRR
    hzc hLz hra hkeyed₂ hitems₂
  have hFS₂ := m2Core_formsSound hC₁ h₂ hface hform hcut hdim PL hK hFS₁
    (fun p hp => hon₂ p (m2Pn_below hC₁ h₂ p hp))
  have hy : r₁.m2Dead d = true → (r₁.m2Wy d).2 < r₂.program.length := by
    intro hd
    have hpn : r₁.m2Pn d ≠ [] := by
      simp only [Record.m2Dead, Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.2
    have hps : intervalPieces (r₁.m2Fz d) ≠ [] := by
      intro e; apply hpn; simp [Record.m2Pn, e, pieceNodes]
    obtain ⟨-, -, h3⟩ := m2Wy_facts (r := r₁) (d := d) hC₁
    have hlt := h3 hps
    obtain ⟨more, hm⟩ := RTree.norm_grow
      (m2Merge (intervalPieces (r₁.m2Fz d)) (2 * r₁.keyBound) (r₁.m2Wy d).2 (r₁.m2Tx d) (r₁.m2Tx' d))
      ((r₁.m2Wy d).1, 2 * r₁.keyBound + 1)
    rw [m2Core_program_eq h₂]
    show _ < (r₁.m2Nf d).2.1.1.length
    unfold Record.m2Nf
    simp only at hm
    rw [hm, List.length_append]; omega
  have htop : r₁.m2Dead d = true → ∃ f ∈ r₂.faces, f.2.2 = r₁.m2CupTop d := by
    intro _
    obtain ⟨hc0, hra0⟩ := m2CupFace_mem hface
    have hmem : cupChainTop (r₁.m2Pn d) (r₁.m2CupFace d).2.2 r₁.exprs.length ∈ r₂.faces.map (fun f => f.2.2) := by
      rw [m2Core_contents h₂, List.mem_map]
      exact ⟨_, hc0, by rw [if_pos hra0]⟩
    obtain ⟨f, hf, e⟩ := List.mem_map.mp hmem
    exact ⟨f, hf, e⟩
  obtain ⟨hC'', -⟩ := m2CloseStage_runInvCore (r₁.m2Dead d) (r₁.m2CupTop d) (r₁.m2CloseAt d) (r₁.m2Wy d).2
    hC₂ hFS₂ hK hdim PL MC hy htop hon (hclose r₂ h₂)
  exact hC''.toRunInv hcItems hcLetters hcWord

end SymPlGH.Paper.Section14Record
