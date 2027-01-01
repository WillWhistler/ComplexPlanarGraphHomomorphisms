module

public import SymPlGH.Paper.Section14RecordMoveSizeForms

/-!
# The numbers written by the merged content of the shaded bigon (proof of Lemma 14.23)

The cups placed in a content (`Record.cupFace`, nested along a contour: `Record.sbCupsP`), the juxtaposition of two
contents (`Record.sbJuxt`) and the closings of the removed crossings (`Record.sbClose`, `Record.sbCloses`) grow the
record (`Grows`), their new nodes within the bounds of Lemma 14.23 when `X` bounds the labels and the scalars of the
gathering maps and the letters at which they act: at most `2^L` letters for each item before the place. So does the
merged content with its form of the shaded bigon (`sbPipe_grows`), when `X` bounds `2^L` times the items of the
two contours of the cups and of the reading of the merged face.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {X A L : ℕ}

theorem cupFace_program_eq (s : Record) (P fi pos : ℕ) : (s.cupFace P fi pos).program = s.program := by
  unfold Record.cupFace
  split
  · rfl
  · simp [Record.setForm, Record.setContent, Record.pushExprs_program]

theorem cupFace_grows (s : Record) (P fi pos : ℕ) (hpos : s.program.length ≤ L → pos ≤ X) :
    Grows L (ENode.SizeOK X A) s (s.cupFace P fi pos) := by
  unfold Record.cupFace
  split
  · exact Grows.refl L _ s
  · next fm _ =>
      refine Grows.trans (s₂ := s.pushExprs [.placeCup P fm.map pos, .placeCup P fm.node pos])
        (Grows.pushExprs s fun hL e he => ?_) (Grows.of_eq rfl rfl (by simp [Record.setForm, Record.setContent]))
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl <;> exact ⟨hpos hL, fun t w h => by simp at h⟩

theorem crossWord_length_le (ws : WordProgram) (p : ℕ) (inv : Bool) : (crossWord ws p inv).length ≤ 2 ^ ws.length := by
  unfold crossWord
  split
  · rw [dualWord_length]; exact word_length_le_pow ws p
  · exact word_length_le_pow ws p

theorem sbCupsP_grows (fi : ℕ) (ws : WordProgram) :
    ∀ (l : List ℕ) (pos : ℕ) (s : Record), ws.length ≤ s.program.length →
      (ws.length ≤ L → pos + l.length * 2 ^ L ≤ X) → Grows L (ENode.SizeOK X A) s (Record.sbCupsP fi ws l pos s)
  | [], _, s, _, _ => Grows.refl L _ s
  | x :: l, pos, s, hws, hX => by
      have hc := word_length_le_pow ws x
      have hp : ws.length ≤ L → (ws.word x).length ≤ 2 ^ L := fun h =>
        hc.trans (Nat.pow_le_pow_right (by norm_num) h)
      refine (cupFace_grows s _ fi pos fun hL => ?_).trans (sbCupsP_grows fi ws l _ _ ?_ fun h => ?_)
      · have := hX (hws.trans hL); exact le_trans (Nat.le_add_right _ _) this
      · rw [cupFace_program_eq]; exact hws
      · have := hX h; have := hp h; simp only [List.length_cons] at *; nlinarith

theorem sbCupsP_program (fi : ℕ) (ws : WordProgram) :
    ∀ (l : List ℕ) (pos : ℕ) (s : Record), (Record.sbCupsP fi ws l pos s).program = s.program
  | [], _, _ => rfl
  | _ :: l, _, _ => (sbCupsP_program fi ws l _ _).trans (cupFace_program_eq _ _ _ _)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem sbWrapF_grows (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (h2 : 2 ^ L ≤ X) (fi : ℕ) (l : List ℕ) (hl : l.length * 2 ^ L ≤ X) :
    ∀ (o : Option ℕ) (r : Record), Grows L (ENode.SizeOK X A) r (Record.sbWrapF ops fi l o r)
  | none, r => Grows.refl L _ r
  | some _, r => (sbCupsP_grows fi r.program l 0 r le_rfl fun _ => by omega).trans
      (rotItems_grows ops hW hR h2 fi _ _)

theorem sbCupsP_formsWiresLe {Z : ℕ} (fi : ℕ) (ws : WordProgram) :
    ∀ (l : List ℕ) (pos : ℕ) (s : Record), s.FormsWiresLe Z → (Record.sbCupsP fi ws l pos s).FormsWiresLe Z
  | [], _, _, h => h
  | _ :: l, _, _, h => sbCupsP_formsWiresLe fi ws l _ _ (cupFace_formsWiresLe h _ _ _)

theorem sbWrapF_formsWiresLe {Z : ℕ} (hWZ : ∀ s Q b, ops.rotWire s Q b ≤ Z) (fi : ℕ) (l : List ℕ) :
    ∀ (o : Option ℕ) (r : Record), r.FormsWiresLe Z → (Record.sbWrapF ops fi l o r).FormsWiresLe Z
  | none, _, h => h
  | some _, _, h => rotItems_formsWiresLe ops hWZ fi _ _ (sbCupsP_formsWiresLe fi _ l 0 _ h)

theorem juxtNodes_sizeOK (n : ℕ) (f₁ f₂ : BVForm) (g ci : ℕ) (h : ci ≤ X) :
    ∀ e ∈ juxtNodes n f₁ f₂ g ci, e.SizeOK X A := by
  intro e he
  simp only [juxtNodes, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> exact ⟨by simp [ENode.FreeLe, h], fun t w h => by simp at h⟩

theorem sbJuxt_grows {Z : ℕ}
    (hT : ∀ R₁ L₁ R₂ L₂, (∀ w ∈ R₁, w ≤ Z) → (∀ w ∈ L₁, w ≤ Z) → (∀ w ∈ R₂, w ≤ Z) → (∀ w ∈ L₂, w ≤ Z) →
      ops.gatherTag R₁ L₁ R₂ L₂ ≤ X)
    (hG : ∀ R₁ L₁ R₂ L₂, ops.gatherConst R₁ L₁ R₂ L₂ ≤ X) (r : Record) (hF : r.FormsWiresLe Z) (fB fD : ℕ) :
    Grows L (ENode.SizeOK X A) r (r.sbJuxt ops fB fD) := by
  unfold Record.sbJuxt
  split
  · next f₁ f₂ h₁ h₂ =>
      have w₁ := formOfNode_wiresLe hF h₁
      have w₂ := formOfNode_wiresLe hF h₂
      refine Grows.trans (Grows.push_program r _) (Grows.trans (Grows.pushExprs _ fun _ e he => ?_)
        (Grows.of_eq rfl rfl ?_))
      · rcases List.mem_append.1 he with he | he
        · simp only [List.mem_singleton] at he
          subst he
          exact ⟨hT _ _ _ _ w₁.1 w₁.2 w₂.1 w₂.2, fun t w h => by simp at h⟩
        · exact juxtNodes_sizeOK _ _ _ _ _ (hG _ _ _ _) e he
      · simp only [Record.pushExprs_eq, List.length_map]
        exact List.length_filter_le _ _
  · exact Grows.refl L _ r

theorem sbClose_grows (r : Record) (fi pos p : ℕ) (dual : Bool) (hpos : pos ≤ X) :
    Grows L (ENode.SizeOK X A) r (r.sbClose fi pos p dual) := by
  have h₀ : Grows L (ENode.SizeOK X A) r
      (if dual then ({ r with program := r.program ++ [.dual p] } : Record) else r) := by
    split
    · exact Grows.push_program r _
    · exact Grows.refl L _ r
  unfold Record.sbClose
  dsimp only
  split
  · refine h₀.trans (Grows.trans (Grows.pushExprs _ fun _ e he => ?_)
      (Grows.of_eq rfl rfl (by simp [Record.setForm, Record.setContent])))
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> exact ⟨hpos, fun t w h => by simp at h⟩
  · exact h₀

theorem sbItemsLen_le (ws : WordProgram) : ∀ its : List RItem, sbItemsLen ws its ≤ its.length * 2 ^ ws.length
  | [] => by simp [sbItemsLen]
  | it :: its => by
      have := sbItemsLen_le ws its
      have := word_length_le_pow ws it.node
      simp only [sbItemsLen, List.map_cons, List.sum_cons, List.length_cons] at *
      nlinarith

theorem sbCloses_grows (ws : WordProgram) (fi : ℕ) :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (r : Record), ws.length ≤ L →
      its.length * 2 ^ L ≤ X → Grows L (ENode.SizeOK X A) r (Record.sbCloses ws fi l its r)
  | [], _, r, _, _ => Grows.refl L _ r
  | (key, p, inv) :: rest, its, r, hws, hX => by
      have h₁ : sbItemsLen ws (its.takeWhile fun it => decide (it.key ≠ key)) ≤ X := by
        refine (sbItemsLen_le ws _).trans (le_trans (Nat.mul_le_mul (List.takeWhile_prefix _).length_le
          (Nat.pow_le_pow_right (by norm_num) hws)) hX)
      exact (sbClose_grows r fi _ p _ h₁).trans (sbCloses_grows ws fi rest _ _ hws
        (le_trans (Nat.mul_le_mul_right _ (List.length_filter_le _ _)) hX))

/-! ## The merged content -/

theorem sbScratch_grows (r : Record) (d : ℕ) (hp : ∃ m, (r.sb d).program = r.program ++ m) :
    Grows L (ENode.SizeOK X A) r (r.sbScratch d) := by
  obtain ⟨m, hm⟩ := hp
  exact ⟨⟨m, hm⟩, le_rfl, [], by simp [Record.sbScratch], fun _ e he => by simp at he⟩

/-- **The merged content of the shaded bigon grows the record** within the bounds of Lemma 14.23, when `X` bounds the
wires and scalars of the kit and `2^L` times the items of the contours of the cups and of the reading of the
merged face, and the program of the move has at most `L` nodes. -/
theorem sbPipe_grows {Z : ℕ} (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (hWZ : ∀ s Q b, ops.rotWire s Q b ≤ Z)
    (hT : ∀ R₁ L₁ R₂ L₂, (∀ w ∈ R₁, w ≤ Z) → (∀ w ∈ L₁, w ≤ Z) → (∀ w ∈ R₂, w ≤ Z) → (∀ w ∈ L₂, w ≤ Z) →
      ops.gatherTag R₁ L₁ R₂ L₂ ≤ X) (hG : ∀ R₁ L₁ R₂ L₂, ops.gatherConst R₁ L₁ R₂ L₂ ≤ X)
    (h2 : 2 ^ L ≤ X) (r : Record) (hF : r.FormsWiresLe Z) (d : ℕ) (hp : ∃ m, (r.sb d).program = r.program ++ m)
    (hsb : (r.sb d).program.length ≤ L)
    (hc₁ : (stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1)).length * 2 ^ L ≤ X)
    (hc₂ : (stretchContour (r.sbParts d).I).length * 2 ^ L ≤ X) (hrd : (r.sbReading₀ d).length * 2 ^ L ≤ X) :
    Grows L (ENode.SizeOK X A) r (r.sbPipe d ops) := by
  unfold Record.sbPipe
  dsimp only
  refine Grows.back (sbCloses_grows _ 0 _ _ _ hsb hrd) ?_
  refine Grows.back (rotItems_grows ops hW hR h2 0 _ _) ?_
  refine Grows.back (Grows.of_eq rfl rfl (by simp [Record.dropFace])) ?_
  refine Grows.back (sbJuxt_grows ops hT hG _ ?_ 1 0) ?_
  · exact sbWrapF_formsWiresLe ops hWZ _ _ _ _ (sbWrapF_formsWiresLe ops hWZ _ _ _ _
      (rotItems_formsWiresLe ops hWZ _ _ _ (rotItems_formsWiresLe ops hWZ _ _ _
        (formsWiresLe_of_forms rfl hF))))
  refine Grows.back (sbWrapF_grows ops hW hR h2 1 _ (by rw [Record.length_sbIPieces]; exact hc₂) _ _) ?_
  refine Grows.back (sbWrapF_grows ops hW hR h2 0 _ (by rw [Record.length_sbLeftPieces]; exact hc₁) _ _) ?_
  refine Grows.back (rotItems_grows ops hW hR h2 1 _ _) ?_
  refine Grows.back (rotItems_grows ops hW hR h2 0 _ _) ?_
  exact sbScratch_grows r d hp

end SymPlGH.Paper.Section14Record
