module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacAddChainsDisk
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitCodes

/-!
# The codes of the markers after the addition (Theorem 14.10, Lemma 14.40)

The emitted vector `β ; ((h ⊗ C) ; (J ⊗ I))` of the disk carries the codes of the legs of the base vector `β` (node
`nb`) and of the gathering map `h` (node `n < nb`), each on its own leaf, and the codes of the map `J`, which name
nodes before `n` (`vacL_codes_inj`); without the right wire the unit carries no marker (`vacN_codes_inj`). Beside the
content of the face beyond, the base vector of `N` carries one marker, with a code that the content does not carry
(`vacB_codes_inj`). The markers of two faces carry distinct codes when the codes of the markers of each face name
nodes below a content of a record whose contents have disjoint sets of nodes below them (`vac_codes_faces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The codes of the emitted vector of the disk with the right wire are distinct**, given those of the map of the
disk, which name nodes before the gathering map. -/
theorem vacL_codes_inj {ws : WordProgram} {n nb : ℕ} (hnb : n < nb) {kG kH : Fin P.R.signature.coupons} {v : Word}
    {J : CExpr P.R.signature} {pc pd : ℕ × Bool}
    (hJinj : ∀ e ∈ markers J, ∀ e' ∈ markers J, e.2.1 = e'.2.1 → e = e')
    (hJlt : ∀ e ∈ markers J, (legOfCode e.2.1).1 < n) :
    ∀ e ∈ markers (emitLE (Cat.wrapOcc ws (Cat.legTag ws nb 0) kG [] v) (Cat.wrapOcc ws (Cat.legTag ws n 0) kH v v)
        J pc pd),
      ∀ e' ∈ markers (emitLE (Cat.wrapOcc ws (Cat.legTag ws nb 0) kG [] v)
        (Cat.wrapOcc ws (Cat.legTag ws n 0) kH v v) J pc pd),
      e.2.1 = e'.2.1 → e = e' := by
  -- the node and the leaf of each marker
  have cls : ∀ e ∈ markers (emitLE (Cat.wrapOcc ws (Cat.legTag ws nb 0) kG [] v)
      (Cat.wrapOcc ws (Cat.legTag ws n 0) kH v v) J pc pd),
      (∃ j < v.length, e.1 = 2 + j ∧ e.2.1 = legCode nb 0 j ∧
          e ∈ markers (Cat.wrapOcc ws (Cat.legTag ws nb 0) kG [] v)) ∨
        (∃ j < v.length + v.length, e.1 = leafCount (Cat.wrapOcc ws (Cat.legTag ws nb 0) kG [] v) +
            (if j < v.length then j else j + 2) ∧ e.2.1 = legCode n 0 j ∧
          ∃ e₀ ∈ markers (Cat.wrapOcc ws (Cat.legTag ws n 0) kH v v),
            e = (e₀.1 + leafCount (Cat.wrapOcc ws (Cat.legTag ws nb 0) kG [] v), e₀.2)) ∨
        (∃ e₀ ∈ markers J, e = (e₀.1 + (leafCount (Cat.wrapOcc ws (Cat.legTag ws nb 0) kG [] v) +
            leafCount (Cat.wrapOcc ws (Cat.legTag ws n 0) kH v v) + 1), e₀.2)) := by
    intro e he
    rcases emitL_markers he with he' | ⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩
    · rcases wrapOcc_marker_code ws nb kG [] v he' with ⟨j, hj, -⟩ | ⟨j, hj, h1, h2⟩
      · simp at hj
      · simp only [List.length_nil, Nat.zero_add] at h1 h2
        exact .inl ⟨j, hj, h1, h2, he'⟩
    · rcases wrapOcc_marker_code ws n kH v v he₀ with ⟨j, hj, h1, h2⟩ | ⟨j, hj, h1, h2⟩
      · refine .inr (.inl ⟨j, by omega, ?_, h2, e₀, he₀, rfl⟩)
        simp only [hj, if_true, h1]; omega
      · refine .inr (.inl ⟨v.length + j, by omega, ?_, h2, e₀, he₀, rfl⟩)
        simp only [show ¬ v.length + j < v.length by omega, if_false, h1]; omega
    · exact .inr (.inr ⟨e₀, he₀, rfl⟩)
  intro e he e' he' hcode
  have lc := fun i j o => legOfCode_legCode i j o
  rcases cls e he with ⟨j, hj, h1, h2, hm⟩ | ⟨j, hj, h1, h2, e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩ <;>
    rcases cls e' he' with ⟨j', hj', h1', h2', hm'⟩ | ⟨j', hj', h1', h2', e₀', he₀', rfl⟩ | ⟨e₀', he₀', rfl⟩
  · rw [h2, h2'] at hcode
    have := congrArg legOfCode hcode
    rw [lc, lc] at this
    simp only [Prod.mk.injEq] at this
    obtain ⟨-, -, rfl⟩ := this
    exact markers_eq_of_fst hm hm' (by rw [h1, h1'])
  · rw [h2, h2'] at hcode
    have := congrArg legOfCode hcode; rw [lc, lc] at this; simp only [Prod.mk.injEq] at this; omega
  · exfalso
    have := hJlt e₀' he₀'
    have h3 : e₀'.2.1 = legCode nb 0 j := hcode.symm.trans h2
    rw [h3, lc] at this; simp only at this; omega
  · rw [h2, h2'] at hcode
    have := congrArg legOfCode hcode; rw [lc, lc] at this; simp only [Prod.mk.injEq] at this; omega
  · rw [h2, h2'] at hcode
    have := congrArg legOfCode hcode
    rw [lc, lc] at this
    simp only [Prod.mk.injEq] at this
    obtain ⟨-, -, rfl⟩ := this
    have : e₀ = e₀' := markers_eq_of_fst he₀ he₀' (by simp only at h1 h1'; omega)
    rw [this]
  · exfalso
    have := hJlt e₀' he₀'
    have h3 : e₀'.2.1 = legCode n 0 j := hcode.symm.trans h2
    rw [h3, lc] at this; simp only at this; omega
  · exfalso
    have := hJlt e₀ he₀
    have h3 : e₀.2.1 = legCode nb 0 j' := hcode.trans h2'
    rw [h3, lc] at this; simp only at this; omega
  · exfalso
    have := hJlt e₀ he₀
    have h3 : e₀.2.1 = legCode n 0 j' := hcode.trans h2'
    rw [h3, lc] at this; simp only at this; omega
  · rw [hJinj e₀ he₀ e₀' he₀' hcode]

/-- **The codes of the emitted vector of the disk without the right wire are distinct**, given those of the map of
the disk: the unit carries no marker. -/
theorem vacN_codes_inj {U J : CExpr P.R.signature} {pc pd : ℕ × Bool} (hU : markers U = [])
    (hJinj : ∀ e ∈ markers J, ∀ e' ∈ markers J, e.2.1 = e'.2.1 → e = e') :
    ∀ e ∈ markers (CExpr.comp U (.comp (.cup pc) (.tensor J (.identity pd)))),
      ∀ e' ∈ markers (CExpr.comp U (.comp (.cup pc) (.tensor J (.identity pd)))), e.2.1 = e'.2.1 → e = e' := by
  have cls : ∀ e ∈ markers (CExpr.comp U (.comp (.cup pc) (.tensor J (.identity pd)))),
      ∃ e₀ ∈ markers J, e = (e₀.1 + (leafCount U + 1), e₀.2) := by
    intro e he
    rcases mem_markers_comp.mp he with he | ⟨e₁, he₁, rfl⟩
    · rw [hU] at he; exact absurd he List.not_mem_nil
    rcases mem_markers_comp.mp he₁ with he₂ | ⟨e₂, he₂, rfl⟩
    · simp [markers, leavesFrom] at he₂
    rw [markers_tensor] at he₂
    rcases List.mem_append.mp he₂ with he₃ | he₃
    · refine ⟨e₂, he₃, ?_⟩
      simp only [leafCount, Prod.mk.injEq, and_true]; omega
    · obtain ⟨e₃, he₃, -⟩ := List.mem_map.mp he₃
      simp [markers, leavesFrom] at he₃
  intro e he e' he' hc
  obtain ⟨e₀, he₀, rfl⟩ := cls e he
  obtain ⟨e₀', he₀', rfl⟩ := cls e' he'
  rw [hJinj e₀ he₀ e₀' he₀' hc]

/-- **The codes beside the content of the face beyond are distinct**: the box has its markers on one leaf, with a
code that the content does not carry. -/
theorem vacB_codes_inj {Y Bx : CExpr P.R.signature} {o c : ℕ}
    (hY : ∀ e ∈ markers Y, ∀ e' ∈ markers Y, e.2.1 = e'.2.1 → e = e')
    (hBx : ∀ e ∈ markers Bx, e.1 = o ∧ e.2.1 = c) (hYc : ∀ e ∈ markers Y, e.2.1 ≠ c) :
    ∀ e ∈ markers (CExpr.tensor Y Bx), ∀ e' ∈ markers (CExpr.tensor Y Bx), e.2.1 = e'.2.1 → e = e' := by
  intro e he e' he' hc
  rw [markers_tensor] at he he'
  rcases List.mem_append.mp he with he | he <;> rcases List.mem_append.mp he' with he' | he'
  · exact hY e he e' he' hc
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp he'
    exact absurd (hc.trans (hBx b hb).2) (hYc e he)
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp he
    exact absurd (hc.symm.trans (hBx b hb).2) (hYc e' he')
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp he
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp he'
    rw [markers_eq_of_fst hb hb' ((hBx b hb).1.trans (hBx b' hb').1.symm)]

/-- **The markers of two faces carry distinct codes** when the code of every marker of a face names a node below
the content of that face in a record `F` whose contents have pairwise disjoint sets of nodes below them. -/
theorem vac_codes_faces {R F : Record} {L : ℕ} (hlen : R.faces.length = F.faces.length)
    (hNd : ((F.faces.map fun f => f.2.2).flatMap (F.below L)).Nodup)
    (hsub : ∀ f < R.faces.length, ∀ e ∈ markers (Record.nodeTagged Cat K R (Record.faceContent R f)),
      (legOfCode e.2.1).1 ∈ F.below L (Record.faceContent F f)) :
    ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K R (Record.faceContent R f)) →
      e' ∈ markers (Record.nodeTagged Cat K R (Record.faceContent R f')) → f < R.faces.length →
      f' < R.faces.length → e.2.1 = e'.2.1 → f = f' := by
  intro f f' e e' he he' hf hf' hc
  by_contra hne
  have h1 := hsub f hf e he
  have h2 := hsub f' hf' e' he'
  rw [hc] at h1
  rw [List.nodup_flatMap] at hNd
  have hP := hNd.2
  rw [List.pairwise_iff_getElem] at hP
  have hfF : f < F.faces.length := hlen ▸ hf
  have hf'F : f' < F.faces.length := hlen ▸ hf'
  unfold Record.faceContent at h1 h2
  rw [List.getD_eq_getElem _ _ hfF] at h1
  rw [List.getD_eq_getElem _ _ hf'F] at h2
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact hP f f' (by simpa using hfF) (by simpa using hf'F) hlt (by simpa using h1) (by simpa using h2)
  · exact hP f' f (by simpa using hf'F) (by simpa using hfF) hlt (by simpa using h2) (by simpa using h1)

end SymPlGH.Paper.Section14Record
