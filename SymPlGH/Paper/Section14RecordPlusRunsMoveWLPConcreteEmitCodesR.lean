module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitCodes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitSomeRJoins

/-!
# The codes of the emitted vector on the right side of the hub (Lemma 14.40)

The emitted vector on the right side of the hub `G ; ((cup ⊗ H) ; (I ⊗ J))` carries the codes of the legs of the base
vector (node `n + 7`) and of the gathering map (node `n`), each on its own leaf, and the codes of the aligned map,
which name nodes before `n` (`emitR_codes_inj`); none of them is the code of a marker of another face when the codes
of the aligned map are not and the other faces carry no code of the nodes `n` and `n + 7` (`emitR_codes_other`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The codes of the emitted vector on the right side of the hub are distinct**, given those of the aligned map,
which name nodes before the gathering map. -/
theorem emitR_codes_inj {ws : WordProgram} {n : ℕ} {kG kH : Fin P.R.signature.coupons} {v : Word}
    {J : CExpr P.R.signature} {pc pd : ℕ × Bool}
    (hJinj : ∀ e ∈ markers J, ∀ e' ∈ markers J, e.2.1 = e'.2.1 → e = e')
    (hJlt : ∀ e ∈ markers J, (legOfCode e.2.1).1 < n) :
    ∀ e ∈ markers (emitRE (Cat.wrapOcc ws (Cat.legTag ws (n + 7) 0) kG [] v) (Cat.wrapOcc ws (Cat.legTag ws n 0) kH v v)
        J pc pd),
      ∀ e' ∈ markers (emitRE (Cat.wrapOcc ws (Cat.legTag ws (n + 7) 0) kG [] v)
        (Cat.wrapOcc ws (Cat.legTag ws n 0) kH v v) J pc pd),
      e.2.1 = e'.2.1 → e = e' := by
  -- the node and the leaf of each marker
  have cls : ∀ e ∈ markers (emitRE (Cat.wrapOcc ws (Cat.legTag ws (n + 7) 0) kG [] v)
      (Cat.wrapOcc ws (Cat.legTag ws n 0) kH v v) J pc pd),
      (∃ j < v.length, e.1 = 2 + j ∧ e.2.1 = legCode (n + 7) 0 j ∧
          e ∈ markers (Cat.wrapOcc ws (Cat.legTag ws (n + 7) 0) kG [] v)) ∨
        (∃ j < v.length + v.length, e.1 = leafCount (Cat.wrapOcc ws (Cat.legTag ws (n + 7) 0) kG [] v) +
            (1 + if j < v.length then j else j + 2) ∧ e.2.1 = legCode n 0 j ∧
          ∃ e₀ ∈ markers (Cat.wrapOcc ws (Cat.legTag ws n 0) kH v v),
            e = (e₀.1 + (leafCount (Cat.wrapOcc ws (Cat.legTag ws (n + 7) 0) kG [] v) + 1), e₀.2)) ∨
        (∃ e₀ ∈ markers J, e = (e₀.1 + (leafCount (Cat.wrapOcc ws (Cat.legTag ws (n + 7) 0) kG [] v) +
            leafCount (Cat.wrapOcc ws (Cat.legTag ws n 0) kH v v) + 2), e₀.2)) := by
    intro e he
    rcases emitR_markers he with he' | ⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩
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
theorem emitR_codes_other {s : Record} {fi n : ℕ} {kG kH : Fin P.R.signature.coupons} {v : Word}
    {J : CExpr P.R.signature} {pc pd : ℕ × Bool}
    (hJo : ∀ e ∈ markers J, ∀ f < s.faces.length, f ≠ fi →
      ∀ e' ∈ markers (Record.nodeTagged Cat K s (Record.faceContent s f)), e.2.1 ≠ e'.2.1)
    (hlow : ∀ f < s.faces.length, f ≠ fi → ∀ e' ∈ markers (Record.nodeTagged Cat K s (Record.faceContent s f)),
      (legOfCode e'.2.1).1 ≠ n ∧ (legOfCode e'.2.1).1 ≠ n + 7) :
    ∀ e ∈ markers (emitRE (Cat.wrapOcc s.program (Cat.legTag s.program (n + 7) 0) kG [] v)
        (Cat.wrapOcc s.program (Cat.legTag s.program n 0) kH v v) J pc pd),
      ∀ f < s.faces.length, f ≠ fi →
      ∀ e' ∈ markers (Record.nodeTagged Cat K s (Record.faceContent s f)), e.2.1 ≠ e'.2.1 := by
  intro e he f hf hfi e' he' hcode
  obtain ⟨l1, l2⟩ := hlow f hf hfi e' he'
  rcases emitR_markers he with hm | ⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩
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
