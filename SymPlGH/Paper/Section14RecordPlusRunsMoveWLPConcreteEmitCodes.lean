module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitSomeL

/-!
# The codes of the markers after the emission (Lemma 14.40)

After a face is replaced (`Record.swapRec`), the markers of all the faces carry distinct codes when the markers of
the new content carry distinct codes, none of them the code of a marker of another face, and the faces of the record
before had distinct codes (`Record.swapRec_codes`). The emitted vector on the left side of the hub
`G ; ((H ⊗ cup) ; (J ⊗ I))` carries the codes of the legs of the base vector (node `n + 7`) and of the gathering map
(node `n`), each on its own leaf, and the codes of the aligned map, which name nodes before `n`
(`emitL_codes_inj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The codes after a face replaced** (see the head of the file). -/
theorem Record.swapRec_codes {s : Record} {fi : ℕ} {R : List RItem} {c' h : ℕ} {tf : RTree → RTree}
    (hfi : fi < s.faces.length)
    (hold : ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K s (Record.faceContent s f)) →
      e' ∈ markers (Record.nodeTagged Cat K s (Record.faceContent s f')) → f < s.faces.length →
      f' < s.faces.length → e.2.1 = e'.2.1 → f = f' ∧ e = e')
    (hinj : ∀ e ∈ markers (Record.nodeTagged Cat K s c'), ∀ e' ∈ markers (Record.nodeTagged Cat K s c'),
      e.2.1 = e'.2.1 → e = e')
    (hoth : ∀ e ∈ markers (Record.nodeTagged Cat K s c'), ∀ f < s.faces.length, f ≠ fi →
      ∀ e' ∈ markers (Record.nodeTagged Cat K s (Record.faceContent s f)), e.2.1 ≠ e'.2.1) :
    ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K (s.swapRec fi R c' h tf) (Record.faceContent (s.swapRec fi R c' h tf) f)) →
      e' ∈ markers (Record.nodeTagged Cat K (s.swapRec fi R c' h tf) (Record.faceContent (s.swapRec fi R c' h tf) f')) →
      f < (s.swapRec fi R c' h tf).faces.length → f' < (s.swapRec fi R c' h tf).faces.length → e.2.1 = e'.2.1 →
      f = f' ∧ e = e' := by
  have ht : Record.nodeTagged Cat K (s.swapRec fi R c' h tf) = Record.nodeTagged Cat K s := nodeTagged_congr rfl rfl
  have hc : ∀ f, f ≠ fi → Record.faceContent (s.swapRec fi R c' h tf) f = Record.faceContent s f := by
    intro f hf; unfold Record.faceContent; rw [Record.swapRec_other hf]
  intro f f' e e' he he' hf hf' hcode
  rw [ht] at he he'
  rw [Record.swapRec_length] at hf hf'
  by_cases h1 : f = fi
  · subst h1
    rw [Record.swapRec_content_fi hfi] at he
    by_cases h2 : f' = f
    · subst h2
      rw [Record.swapRec_content_fi hfi] at he'
      exact ⟨rfl, hinj e he e' he' hcode⟩
    · rw [hc f' h2] at he'
      exact absurd hcode (hoth e he f' hf' h2 e' he')
  · rw [hc f h1] at he
    by_cases h2 : f' = fi
    · subst h2
      rw [Record.swapRec_content_fi hfi] at he'
      exact absurd hcode.symm (hoth e' he' f hf h1 e he)
    · rw [hc f' h2] at he'
      exact hold f f' e e' he he' hf hf' hcode

/-- **The codes of the emitted vector on the left side of the hub are distinct**, given those of the aligned map,
which name nodes before the gathering map. -/
theorem emitL_codes_inj {ws : WordProgram} {n : ℕ} {kG kH : Fin P.R.signature.coupons} {v : Word}
    {J : CExpr P.R.signature} {pc pd : ℕ × Bool}
    (hJinj : ∀ e ∈ markers J, ∀ e' ∈ markers J, e.2.1 = e'.2.1 → e = e')
    (hJlt : ∀ e ∈ markers J, (legOfCode e.2.1).1 < n) :
    ∀ e ∈ markers (emitLE (Cat.wrapOcc ws (Cat.legTag ws (n + 7) 0) kG [] v) (Cat.wrapOcc ws (Cat.legTag ws n 0) kH v v)
        J pc pd),
      ∀ e' ∈ markers (emitLE (Cat.wrapOcc ws (Cat.legTag ws (n + 7) 0) kG [] v)
        (Cat.wrapOcc ws (Cat.legTag ws n 0) kH v v) J pc pd),
      e.2.1 = e'.2.1 → e = e' := by
  -- the node and the leaf of each marker
  have cls : ∀ e ∈ markers (emitLE (Cat.wrapOcc ws (Cat.legTag ws (n + 7) 0) kG [] v)
      (Cat.wrapOcc ws (Cat.legTag ws n 0) kH v v) J pc pd),
      (∃ j < v.length, e.1 = 2 + j ∧ e.2.1 = legCode (n + 7) 0 j ∧
          e ∈ markers (Cat.wrapOcc ws (Cat.legTag ws (n + 7) 0) kG [] v)) ∨
        (∃ j < v.length + v.length, e.1 = leafCount (Cat.wrapOcc ws (Cat.legTag ws (n + 7) 0) kG [] v) +
            (if j < v.length then j else j + 2) ∧ e.2.1 = legCode n 0 j ∧
          ∃ e₀ ∈ markers (Cat.wrapOcc ws (Cat.legTag ws n 0) kH v v),
            e = (e₀.1 + leafCount (Cat.wrapOcc ws (Cat.legTag ws (n + 7) 0) kG [] v), e₀.2)) ∨
        (∃ e₀ ∈ markers J, e = (e₀.1 + (leafCount (Cat.wrapOcc ws (Cat.legTag ws (n + 7) 0) kG [] v) +
            leafCount (Cat.wrapOcc ws (Cat.legTag ws n 0) kH v v) + 1), e₀.2)) := by
    intro e he
    rcases emitL_markers he with he' | ⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩
    · rcases wrapOcc_marker_code ws (n + 7) kG [] v he' with ⟨j, hj, -⟩ | ⟨j, hj, h1, h2⟩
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
    have := congrArg legOfCode hcode; rw [lc, lc] at this; simp at this
  · exfalso
    have := hJlt e₀' he₀'
    have h3 : e₀'.2.1 = legCode (n + 7) 0 j := hcode.symm.trans h2
    rw [h3, lc] at this; simp only at this; omega
  · rw [h2, h2'] at hcode
    have := congrArg legOfCode hcode; rw [lc, lc] at this; simp at this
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
    have h3 : e₀.2.1 = legCode (n + 7) 0 j' := hcode.trans h2'
    rw [h3, lc] at this; simp only at this; omega
  · exfalso
    have := hJlt e₀ he₀
    have h3 : e₀.2.1 = legCode n 0 j' := hcode.trans h2'
    rw [h3, lc] at this; simp only at this; omega
  · rw [hJinj e₀ he₀ e₀' he₀' hcode]

/-- **The codes of the emitted vector differ from those of the other faces**, when the codes of the aligned map do and
the other faces carry no code of the gathering map or of the base vector. -/
theorem emitL_codes_other {s : Record} {fi n : ℕ} {kG kH : Fin P.R.signature.coupons} {v : Word}
    {J : CExpr P.R.signature} {pc pd : ℕ × Bool}
    (hJo : ∀ e ∈ markers J, ∀ f < s.faces.length, f ≠ fi →
      ∀ e' ∈ markers (Record.nodeTagged Cat K s (Record.faceContent s f)), e.2.1 ≠ e'.2.1)
    (hlow : ∀ f < s.faces.length, f ≠ fi → ∀ e' ∈ markers (Record.nodeTagged Cat K s (Record.faceContent s f)),
      (legOfCode e'.2.1).1 ≠ n ∧ (legOfCode e'.2.1).1 ≠ n + 7) :
    ∀ e ∈ markers (emitLE (Cat.wrapOcc s.program (Cat.legTag s.program (n + 7) 0) kG [] v)
        (Cat.wrapOcc s.program (Cat.legTag s.program n 0) kH v v) J pc pd),
      ∀ f < s.faces.length, f ≠ fi →
      ∀ e' ∈ markers (Record.nodeTagged Cat K s (Record.faceContent s f)), e.2.1 ≠ e'.2.1 := by
  intro e he f hf hfi e' he' hcode
  obtain ⟨l1, l2⟩ := hlow f hf hfi e' he'
  rcases emitL_markers he with hm | ⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩
  · rcases wrapOcc_marker_code s.program (n + 7) kG [] v hm with ⟨j, hj, -⟩ | ⟨j, -, -, h2⟩
    · simp at hj
    · rw [← hcode, h2, legOfCode_legCode] at l2; exact l2 rfl
  · rcases wrapOcc_marker_code s.program n kH v v he₀ with ⟨j, -, -, h2⟩ | ⟨j, -, -, h2⟩
    · have h3 : e'.2.1 = legCode n 0 j := hcode.symm.trans h2
      rw [h3, legOfCode_legCode] at l1; exact l1 rfl
    · have h3 : e'.2.1 = legCode n 0 (v.length + j) := hcode.symm.trans h2
      rw [h3, legOfCode_legCode] at l1; exact l1 rfl
  · exact hJo e₀ he₀ f hf hfi e' he' hcode

end SymPlGH.Paper.Section14Record
