module

public import SymPlGH.Paper.Section14RecordMoveWBClearRelistFix
public import SymPlGH.Paper.Section14RecordMoveWBClearWrapCount

/-!
# The cost of listing a face from another dart (proof of Lemma 14.23)

The face listed from another dart with its content kept writes nothing (`Record.relistKeep`); with its content
rotated (`Record.relistFix`) it writes the pieces of the dual of the string of the items read first, at most two for
each such item, and five expression nodes. In both cases the trees are kept (`relistAuto_cost`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {fi j : ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

theorem writePieces_length_le (ws : WordProgram) : ∀ ps : List (ℕ × Bool),
    (writePieces ws ps).1.length ≤ ws.length + 2 * ps.length + 1
  | [] => by simp [writePieces]
  | x :: ps => by
    have h := foldl_writePiece_length_le ps (firstPiece ws x)
    have h' : (firstPiece ws x).1.length ≤ ws.length + 1 := by
      unfold firstPiece; split <;> simp
    simp only [writePieces, List.length_cons]
    omega

/-- **The cost of listing the face `fi` from its `j`-th dart.** -/
theorem relistAuto_cost (hS : StageInv K letters r) (hfi : fi < r.faces.length) :
    r.PassCost (r.relistAuto ops fi j) := by
  unfold Record.relistAuto
  split
  · have hc : (r.relistKeep fi j).treeCrossings = r.treeCrossings := rfl
    have hp : (r.relistKeep fi j).programNodes = r.programNodes := rfl
    have he : (r.relistKeep fi j).exprNodes = r.exprNodes := rfl
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by rw [hc], by rw [hc]; omega, by rw [hc, hp]; omega, by rw [he]; omega,
      fun hr => hr⟩
  · have hx : (r.relistXs fi j).length = (r.relistFront fi j).length := by
      simp [Record.relistXs, wlpDualPairs]
    have hF := relistFront_length_le hS hfi j
    have hw := writePieces_length_le r.program (r.relistXs fi j)
    have hpl : (r.relistFix ops fi j).program.length ≤ r.program.length + 2 * (r.relistFront fi j).length + 1 := by
      show ((r.relistPlain fi j).program ++
        (writePieces r.program (r.relistXs fi j)).1.drop r.program.length).length ≤ _
      rw [List.length_append, List.length_drop]
      have : (r.relistPlain fi j).program.length = r.program.length := rfl
      omega
    have hel : (r.relistFix ops fi j).exprs.length = r.exprs.length + 5 := by
      simp [Record.relistFix, Record.wrapFix, Record.pushWords, wrapNodes, rotateNodes, Record.relistPlain]
    have hc : (r.relistFix ops fi j).treeCrossings = r.treeCrossings := rfl
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by rw [hc], by rw [hc]; omega, ?_, ?_, fun hr => ?_⟩
    · unfold Record.programNodes; rw [hc]; omega
    · unfold Record.exprNodes; rw [hel]; omega
    · exact Record.readoutsSplit_of_leaves hr ⟨_, rfl⟩ fun t ht o ho => ⟨t, ht, ho⟩

end SymPlGH.Paper.Section14Record
