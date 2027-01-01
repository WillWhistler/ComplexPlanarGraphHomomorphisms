module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveAddCross
public import SymPlGH.Paper.Section14RecordPlusRunsFormCompRuns

/-!
# A content juxtaposed with a box of one target, as a local addition (Lemma 14.39(d))

The juxtaposition `X ⊗ B` of a content `X` with a box `B` whose target is one letter corresponds to `X`
(`localAdd_tensor`): the letters of `X` stay, the letters of `B` are new, and the target of `X ⊗ B` is that of `X`
followed by the target letter of `B`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData}

/-- **A content juxtaposed with a box of one target corresponds to the content.** -/
theorem localAdd_tensor {W : WordProgram} {X B : CExpr P.R.signature} {u : ℕ × ℕ} {bu : Bool}
    (hB : runTgt W B (leafCount X) = [(u, bu)]) :
    LocalAdd W X (.tensor X B) id id (fun x => leafCount X ≤ x.1) (fun _ => False) u Eq := by
  have hT : runTgt W (.tensor X B) 0 = runTgt W X 0 ++ [(u, bu)] := by
    show runTgt W X 0 ++ runTgt W B (0 + leafCount X) = _
    rw [Nat.zero_add, hB]
  have hXlt : ∀ p ∈ runTgt W X 0, p.1.1 < leafCount X := fun p hp =>
    by have := letterAt_range (runTgt_letter X 0 p hp); omega
  have huB : leafCount X ≤ u.1 := by
    have := letterAt_range (runTgt_letter B (leafCount X) (u, bu) (by rw [hB]; simp)); simp only at this; omega
  refine ⟨by rw [hT]; simp, fun j y' b' hj h => ?_, fun j y b h => ?_, ⟨bu, ?_⟩, huB, fun a b hab => ?_,
    fun _ _ _ => Iff.rfl, fun x hx hn => ?_, fun a b hab hn => ?_, fun a b hab _ => ?_,
    fun x _ _ => Relation.EqvGen.refl _, fun e he hn => ?_, fun e₀ he₀ _ => ?_⟩
  · rw [hT, List.getElem?_append_left hj] at h
    exact ⟨fun hn => by have := hXlt _ (List.mem_of_getElem? h); simp at this; omega, b', h⟩
  · refine ⟨id, y, b, ?_, Relation.EqvGen.refl _⟩
    rw [hT, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
  · rw [hT, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
  · rcases joinsAt_tensor0 X B hab with ⟨ha, hb, -⟩ | ⟨ha, hb, -⟩
    · exact iff_of_false (by omega) (by omega)
    · exact iff_of_true ha hb
  · rcases letterAt_tensor.mp hx with h | h
    · exact ⟨h, id⟩
    · have := letterAt_range h; exact absurd (by omega) hn
  · rcases joinsAt_tensor0 X B hab with ⟨-, -, hj⟩ | ⟨ha, -, -⟩
    · exact Relation.EqvGen.rel _ _ hj
    · exact absurd ha hn
  · exact LinkedAt.tensor_left (Relation.EqvGen.rel _ _ hab)
  · rcases markers_tensor_mem he with ⟨he', -⟩ | ⟨e', -, rfl⟩
    · exact ⟨e, he', rfl, rfl, rfl⟩
    · exact absurd (by simp) hn
  · have hlt : e₀.1 < leafCount X := by
      exact markers_lt he₀
    refine ⟨e₀, ?_, fun h' => by simp only at h'; omega, rfl, rfl⟩
    rw [markers_tensor]; exact List.mem_append_left _ he₀

end SymPlGH.Paper.Section14Record
