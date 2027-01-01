module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxStart

/-!
# The runs of the shaded doubled leaf: the record of the move with the cups (Lemma
14.39(d))

The target items of the content of `W` after the two rotations are cut after the blocks of `S_u B`
(`Record.slRf₂_cut`). Written at item boundaries of the content and of the content with the cup of `I`, the
expressions of the cups keep the record of the move typed (`Record.slCupR_oldExprs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {r : Record} {d : ℕ}
  {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The target items of the rotated content of `W`, cut after the blocks of `S_u B`.** -/
theorem Record.slRf₂_cut (hK : K.DetachedLocal) (hI : RunInv K r) (hWE : SLWEnds r d) {R : Record}
    (hT : R.WellTyped K) (hWN : ∀ p < R.program.length, R.program.word p ≠ [])
    (hR₂ : (r.slRf₂ ops d).1.Extends R) :
    ∃ T₁ T₂, R.exprLegs K (r.slRf₂ ops d).2.node = some ([], T₁ ++ T₂) ∧
      (itemsWord R.program T₁).length = sbItemsLen R.program (r.slSegU d ++ r.slBs d) ∧
      (itemsWord R.program T₂).length = sbItemsLen R.program (r.slSegR d ++ r.slRho d ++ r.slA d) ∧
      ∀ it ∈ T₁ ++ T₂, it.InProgram r.program := by
  obtain ⟨ta, hl, ha, hin⟩ := Record.slRf₂_aligned ops hK hI hWE hT hWN hR₂
  have ha' : SlLegsAligned R.program ta ((r.slSegU d ++ r.slBs d) ++ (r.slSegR d ++ r.slRho d ++ r.slA d)) := by
    simpa [List.append_assoc] using ha
  obtain ⟨bs, rfl, hf⟩ := ha'
  obtain ⟨T₁, T₂, he, h₁⟩ := SlLegsAligned.cut (ws := R.program) (rd₂ := r.slSegR d ++ r.slRho d ++ r.slA d)
    ⟨bs, rfl, hf⟩
  have htot : ∀ (rd : List RItem) (cs : List (List Item)), List.Forall₂ (fun (it : RItem) (b : List Item) =>
      (itemsWord R.program b).length = (R.program.word it.node).length) rd cs →
      (itemsWord R.program cs.flatten).length = sbItemsLen R.program rd := by
    intro rd cs h'
    induction h' with
    | nil => simp [itemsWord, sbItemsLen]
    | cons hab _ ih =>
      rw [List.flatten_cons, itemsWord_append_cc, List.length_append, hab, ih]; simp [sbItemsLen]
  have htot' := htot _ _ hf
  refine ⟨T₁, T₂, by rw [hl, he], by rw [h₁]; rfl, ?_, by rw [← he]; exact hin⟩
  have := htot'
  rw [he, itemsWord_append_cc, List.length_append, h₁] at this
  simp only [sbItemsLen, List.map_append, List.sum_append] at this ⊢
  omega

theorem item_word_ne_of {ws : WordProgram} (hWN : ∀ p < ws.length, ws.word p ≠ []) {it : Item}
    (h : it.InProgram ws) : it.word ws ≠ [] := by
  cases it with
  | node i b =>
    have hi : i < ws.length := h
    cases b
    · exact hWN i hi
    · intro h'
      have := congrArg List.length h'
      rw [show Item.word ws (.node i true) = WordNode.dualWord (ws.word i) from rfl, dualWord_length] at this
      exact hWN i hi (List.length_eq_zero_iff.mp this)
  | wire a => simp [Item.word]

/-- **The expressions of the cups keep the record of the move typed**, written at item boundaries `AI BI` of the
content and `AL BL` of the content with the cup of `I`. -/
theorem Record.slCupR_oldExprs {R : Record} (hO : OldExprs K R)
    (hWN : ∀ p < R.program.length, R.program.word p ≠ [])
    (hc₀ : (r.slRf₂ ops d).2.node < R.exprs.length)
    {AI BI AL BL : List Item} (hl : R.exprLegs K (r.slRf₂ ops d).2.node = some ([], AI ++ BI))
    (hpI : (itemsWord R.program AI).length = r.slPosI R d)
    (hLL : AL ++ BL = AI ++ fwdItems (r.sbIPieces d) ++ dualRevItems (r.sbIPieces d) ++ BI)
    (hpL : (itemsWord R.program AL).length = r.slPosL R d)
    (hinA : ∀ it ∈ AL ++ BL, it.InProgram R.program)
    (hpcs : ∀ q ∈ r.sbIPieces d ++ r.sbLeftPieces d, q < R.program.length) :
    OldExprs K (r.slCupR ops R d) ∧
      R.exprs.length + (r.sbIPieces d).length ≤ (r.slCupR ops R d).exprs.length ∧
      (r.slCupR ops R d).program = R.program ∧
      (r.slCupR ops R d).exprs = R.exprs ++
        slNestCups R.program (r.sbIPieces d) R.exprs.length (r.slRf₂ ops d).2.node (r.slPosI R d) ++
        slNestCups R.program (r.sbLeftPieces d) (R.exprs.length + (r.sbIPieces d).length)
          (if r.sbIPieces d = [] then (r.slRf₂ ops d).2.node else R.exprs.length + (r.sbIPieces d).length - 1)
          (r.slPosL R d) := by
  set c₀ := (r.slRf₂ ops d).2.node with hc₀def
  have hinI : ∀ it ∈ AI ++ BI, it.InProgram R.program := by
    intro it hit
    apply hinA
    rw [hLL]
    simp only [List.mem_append] at hit ⊢
    tauto
  have hpsI : ∀ q ∈ r.sbIPieces d, q < R.program.length ∧ R.program.word q ≠ [] := fun q hq =>
    ⟨hpcs q (List.mem_append_left _ hq), hWN q (hpcs q (List.mem_append_left _ hq))⟩
  obtain ⟨hO₁, hl₁⟩ := slNestCups_typed (K := K) (r.sbIPieces d) R c₀ AI BI hO hc₀ hl
    (fun it hit => item_word_ne_of hWN (hinI it (List.mem_append_left _ hit))) hpsI
  rw [hpI] at hO₁ hl₁
  set R₁ := R.pushExprs (slNestCups R.program (r.sbIPieces d) R.exprs.length c₀ (r.slPosI R d)) with hR₁
  have hp₁ : R₁.program = R.program := Record.pushExprs_program R _
  have hlen₁ : R₁.exprs.length = R.exprs.length + (r.sbIPieces d).length := by
    rw [Record.pushExprs_exprs, List.length_append, length_slNestCups]
  set c₁ := (if r.sbIPieces d = [] then c₀ else R.exprs.length + (r.sbIPieces d).length - 1) with hc₁
  have hc₁lt : c₁ < R₁.exprs.length := by
    rw [hlen₁, hc₁]; split
    · omega
    · rename_i hne; have := List.length_pos_of_ne_nil hne; omega
  have hlegs₁ : R₁.exprLegs K c₁ = some ([], AL ++ BL) := by rw [hLL]; exact hl₁
  obtain ⟨hO₂, -⟩ := slNestCups_typed (K := K) (r.sbLeftPieces d) R₁ c₁ AL BL hO₁ hc₁lt hlegs₁
    (fun it hit => item_word_ne_of (by rw [hp₁]; exact hWN) (by rw [hp₁]; exact hinA it (List.mem_append_left _ hit)))
    (fun q hq => by rw [hp₁]; exact ⟨hpcs q (List.mem_append_right _ hq), hWN q (hpcs q (List.mem_append_right _ hq))⟩)
  rw [hp₁, hlen₁, hpL] at hO₂
  have heq : r.slCupR ops R d = R₁.pushExprs (slNestCups R.program (r.sbLeftPieces d)
      (R.exprs.length + (r.sbIPieces d).length) c₁ (r.slPosL R d)) := by
    rw [Record.pushExprs_eq_with', hR₁, Record.pushExprs_eq_with']
    simp only [Record.slCupR, Record.slCupExprs, slCupWrite, List.length_append, length_slNestCups, hc₁, hc₀def,
      List.append_assoc]
  refine ⟨by rw [heq]; exact hO₂, ?_, rfl, ?_⟩
  · rw [heq, Record.pushExprs_exprs, List.length_append, hlen₁]; omega
  · rw [heq, Record.pushExprs_exprs, hR₁, Record.pushExprs_exprs]

end SymPlGH.Paper.Section14Record
