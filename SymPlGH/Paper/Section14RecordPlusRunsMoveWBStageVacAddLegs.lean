module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacAddInst
public import SymPlGH.Paper.Section14RecordPlusRunsMoveAddCrossSrc

/-!
# The legs of the boxes of the addition (Theorem 14.10, Lemma 14.40)

The markers of a box of the kit with a marker on each leg name its legs in order (`wrapOcc_marker_codeAdd`); the leg
`o` of a fixed node carries the letter `o` of its two words, leaves its tensor at a source leg read as a dual and at a
target leg read forwards, and is auxiliary when its letter is no colour letter (`Record.fixed_legAux`,
`Record.fixed_legLeaving`). A marker of a content is auxiliary, resp. a start, exactly when its leg is
(`Record.auxAt_marker_iff`, `Record.startAt_marker_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The markers of a box name its legs in order.** -/
theorem wrapOcc_marker_codeAdd (ws : WordProgram) (i : ℕ) (k : Fin P.R.signature.coupons) (u v : Word)
    {e : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers (Cat.wrapOcc ws (Cat.legTag ws i 0) k u v)) :
    (e.1 < u.length ∧ e.2.1 = legCode i 0 e.1) ∨ (u.length + 2 ≤ e.1 ∧ e.2.1 = legCode i 0 (e.1 - 2)) := by
  have hG : Cat.wrapOcc ws (Cat.legTag ws i 0) k u v =
      .comp (markersOn Cat ws i 0 u) (.comp (.occ k) (markersOn Cat ws i u.length v)) := rfl
  rw [hG] at he
  rcases mem_markers_comp.mp he with he | ⟨e', he', rfl⟩
  · obtain ⟨j, hj, h1, h2⟩ := mem_markers_markersOn (Cat := Cat) (ws := ws) (i := i) u 0 he
    left; refine ⟨by omega, ?_⟩; rw [h2, h1]; simp
  · rcases mem_markers_comp.mp he' with he'' | ⟨e'', he'', rfl⟩
    · simp [markers, leavesFrom] at he''
    · obtain ⟨j, hj, h1, h2⟩ := mem_markers_markersOn (Cat := Cat) (ws := ws) (i := i) v u.length he''
      right
      have l0 : leafCount (markersOn Cat ws i 0 u) = u.length + 1 := leafCount_markersOn i 0 u
      have l1 : leafCount (CExpr.occ (S := P.R.signature) k) = 1 := rfl
      simp only [l0, l1]
      refine ⟨by omega, ?_⟩
      rw [h2]; congr 1; omega

/-- The legs of a fixed node: its two flattened words. -/
theorem Record.fixed_legWords {R : Record} {i t : ℕ} {s g : List ℕ} {k : Fin P.R.signature.coupons}
    (he : R.exprs[i]? = some (.fixed t s g) ∨ R.exprs[i]? = some (.fixedMap t s g))
    (hk : Cat.fixed t (legWord R.program s) (legWord R.program g) = some k) :
    Record.legWords Cat K R i 0 = some (Cat.flatW (legWord R.program s), Cat.flatW (legWord R.program g)) := by
  unfold Record.legWords
  rcases he with he | he <;>
  · rw [List.getD_eq_getElem?_getD, he]; simp [hk]

theorem Record.fixed_legAux {R : Record} {i : ℕ} {u v : Word} (hl : Record.legWords Cat K R i 0 = some (u, v))
    {o : ℕ} {a : Letter} (ha : (u ++ v)[o]? = some a) : Record.legAux Cat K R i 0 o = !Cat.isColour a := by
  unfold Record.legAux Record.legLetter; rw [hl]; simp [ha]

theorem Record.fixed_legLeaving {R : Record} {i : ℕ} {u v : Word} (hl : Record.legWords Cat K R i 0 = some (u, v))
    {o : ℕ} {a : Letter} (ha : (u ++ v)[o]? = some a) :
    Record.legLeaving Cat K R i 0 o = if o < u.length then a.2 else !a.2 := by
  unfold Record.legLeaving; rw [hl]
  simp only
  rw [List.getD_eq_getElem?_getD, ha]; rfl

/-- **An auxiliary end at a marker of a content.** -/
theorem Record.auxAt_marker_iff {R : Record} {f : ℕ} (hf : f < R.faces.length) {e : ℕ × ℕ × (ℕ × Bool)}
    (he : e ∈ markers (Record.nodeTagged Cat K R (Record.faceContent R f))) :
    Record.AuxAt Cat K R (.content f (e.1, 0)) ↔ Record.markerAux Cat K R e = true := by
  constructor
  · rintro (⟨f', y, hfy, -, e', he', hy, hax⟩ | ⟨_, _, h, -⟩)
    · simp only [WPos.content.injEq] at hfy
      obtain ⟨rfl, rfl⟩ := hfy
      have : e' = e := markers_eq_of_fst he' he (by simpa using hy.symm)
      rw [← this]; exact hax
    · cases h
  · intro hax; exact .inl ⟨f, _, rfl, hf, e, he, rfl, hax⟩

/-- **A start at a marker of a content.** -/
theorem Record.startAt_marker_iff {R : Record} {f : ℕ} (hf : f < R.faces.length) {e : ℕ × ℕ × (ℕ × Bool)}
    (he : e ∈ markers (Record.nodeTagged Cat K R (Record.faceContent R f))) :
    Record.StartAt Cat K R (.content f (e.1, 0)) ↔
      Record.runStarts Cat K R (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = true := by
  constructor
  · rintro (⟨f', y, hfy, -, e', he', hy, hst⟩ | ⟨_, _, h, -⟩)
    · simp only [WPos.content.injEq] at hfy
      obtain ⟨rfl, rfl⟩ := hfy
      have : e' = e := markers_eq_of_fst he' he (by simpa using hy.symm)
      rw [← this]; exact hst
    · cases h
  · intro hst; exact .inl ⟨f, _, rfl, hf, e, he, rfl, hst⟩

end SymPlGH.Paper.Section14Record
