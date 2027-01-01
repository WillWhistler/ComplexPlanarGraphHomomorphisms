module

public import SymPlGH.Paper.Section14RecordMoveShadedPipeHyps
public import SymPlGH.Paper.Section14RecordMoveShadedFacesContent

/-!
# The merged content of the shaded bigon without forms, as a value (proof of Lemma 14.23, `Boxes`)

The eight nodes of the merged content of `Record.sb` agree with the two contents rotated, wrapped in their cups,
juxtaposed and rotated to the reading (`Record.sb_merged_agree`), and the closings of the removed crossings close it
(`stubCloses_nodeValue`), so the content of the merged face of `Record.sb` is that value closed
(`Record.sb_content_agree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem NVal.AgreeL.rotateOut_zero (x : NVal) : NVal.AgreeL (NVal.rotateOut 0 x) x := by
  refine ⟨by simp [NVal.rotateOut], fun o ho => ?_⟩
  have ho' : o.length = x.tgt.length := by simpa [NVal.rotateOut] using ho
  exact rotateOut_zero_f x o [] ho'

/-- **A content wrapped by two nodes** agrees with the content wrapped in the cup of the word. -/
theorem wrapNodes_agree {K : RecordKit} {s : Record} {i a : ℕ} (ha : a < i) (pO : Option ℕ) (l : ℕ)
    (h₁ : s.exprs[i]? = some (wrapFirst pO a)) (h₂ : s.exprs[i + 1]? = some (wrapSecond pO i l))
    (hl : ∀ p, pO = some p → (s.program.word p).length = l) :
    NVal.AgreeL (nodeValue K s (i + 1)) (wrapVal (pO.map s.program.word) (nodeValue K s a)) := by
  cases pO with
  | none =>
    rw [nodeValue_rotate_of h₂ (by omega), nodeValue_rotate_of h₁ ha]
    exact (NVal.AgreeL.rotateOut_zero _).trans (NVal.AgreeL.rotateOut_zero _)
  | some p =>
    rw [nodeValue_rotate_of h₂ (by omega), nodeValue_placeCup_of h₁ ha, ← hl p rfl]
    exact NVal.AgreeL.refl _

/-- **The closings of the removed crossings as a value**: the last node of `stubCloses` is its first node closed in
turn at each removed crossing. -/
theorem stubCloses_nodeValue (K : RecordKit) (s : Record) :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (a n : ℕ), a < n →
      (∃ post, s.exprs.drop n = (stubCloses s.program l its a n).1 ++ post) →
      nodeValue K s (stubCloses s.program l its a n).2.2 = sbCloseVal K.A.dim s.program l its (nodeValue K s a)
  | [], _, _, _, _, _ => rfl
  | (key, p, inv) :: rest, its, a, n, ha, ⟨post, hex⟩ => by
    have hn : s.exprs[n]? = some (.close a (sbItemsLen s.program (its.takeWhile fun it => decide (it.key ≠ key)))
        p) := by
      have := congrArg (fun L => L[0]?) hex
      simp only [List.getElem?_drop, Nat.add_zero] at this
      rw [this]
      rfl
    have hex₁ : s.exprs.drop (n + 1) =
        (stubCloses s.program rest (its.filter fun it => decide (it.key ≠ key)) n (n + 1)).1 ++ post := by
      have := congrArg List.tail hex
      rw [List.tail_drop] at this
      rw [this]
      rfl
    have ih := stubCloses_nodeValue K s rest (its.filter fun it => decide (it.key ≠ key)) n (n + 1) (by omega)
      ⟨post, hex₁⟩
    show nodeValue K s (stubCloses s.program rest _ n (n + 1)).2.2 = _
    rw [ih, nodeValue_close_of hn ha]
    rfl

namespace Record

variable {K : RecordKit} {r : Record} (hK : K.DetachedLocal) (hI : RunInv K r) (d : ℕ)
include hK hI

/-- **The eight nodes of the merged content of `Record.sb`** agree with the two contents rotated by `k₁` and `k₂`
letters, wrapped in the cups of `pL` and `pI`, juxtaposed (the second first) and rotated by `m` letters. -/
theorem sb_merged_agree (h₁ : r.sbF₁ d ∈ r.faces) (h₂ : r.sbF₂ d ∈ r.faces) :
    NVal.AgreeL (nodeValue K (r.sb d) (r.exprs.length + 7))
      (sbMergedVal (r.sb d).program (r.sbParts d).sLL.1 (r.sbParts d).sI.1 (r.sbK₁ d) (r.sbK₂ d) (r.sbMr d)
        (nodeValue K r (r.sbF₁ d).2.2) (nodeValue K r (r.sbF₂ d).2.2)) := by
  set n := r.exprs.length with hn
  set s := r.sb d
  have hc₁ := content_lt hI h₁
  have hc₂ := content_lt hI h₂
  have hext := Record.sb_extends hI d
  have v₁ : nodeValue K s (r.sbF₁ d).2.2 = nodeValue K r (r.sbF₁ d).2.2 :=
    nodeValue_extend hK hext hI.backward hI.exprsBelow _ hc₁
  have v₂ : nodeValue K s (r.sbF₂ d).2.2 = nodeValue K r (r.sbF₂ d).2.2 :=
    nodeValue_extend hK hext hI.backward hI.exprsBelow _ hc₂
  have hM := mergedNodes_length n (r.sbF₁ d).2.2 (r.sbK₁ d) (r.sbF₂ d).2.2 (r.sbK₂ d) (r.sbParts d).sLL.1
    (r.sbParts d).sI.1 (r.sbLL d) (r.sbLI d) (r.sbMr d)
  have g : ∀ k, k < 8 → s.exprs[n + k]? = (r.sbNodes d)[k]? := fun k hk => by
    show (r.sb d).exprs[n + k]? = _
    rw [sb_exprs]; exact getElem?_mergedNodes_offset rfl _ hM k hk
  have hlL : ∀ p, (r.sbParts d).sLL.1 = some p → (s.program.word p).length = r.sbLL d := by
    intro p hp
    have := sb_word_sLL hI d
    rw [hp] at this
    simp only [accWordS] at this
    show ((r.sb d).program.word p).length = _
    rw [this]; rfl
  have hlI : ∀ p, (r.sbParts d).sI.1 = some p → (s.program.word p).length = r.sbLI d := by
    intro p hp
    have := sb_word_sI hI d
    rw [hp] at this
    simp only [accWordS] at this
    show ((r.sb d).program.word p).length = _
    rw [this]; rfl
  have g0 : s.exprs[n]? = some (.rotate (r.sbF₁ d).2.2 (r.sbK₁ d)) := by
    have := g 0 (by omega); rw [Nat.add_zero] at this; rw [this]
    unfold sbNodes mergedNodes; cases (r.sbParts d).sLL.1 <;> cases (r.sbParts d).sI.1 <;> rfl
  have g1 : s.exprs[n + 1]? = some (wrapFirst (r.sbParts d).sLL.1 n) := by
    rw [g 1 (by omega)]; unfold sbNodes mergedNodes; cases (r.sbParts d).sLL.1 <;> cases (r.sbParts d).sI.1 <;> rfl
  have g2 : s.exprs[n + 1 + 1]? = some (wrapSecond (r.sbParts d).sLL.1 (n + 1) (r.sbLL d)) := by
    rw [g 2 (by omega)]; unfold sbNodes mergedNodes; cases (r.sbParts d).sLL.1 <;> cases (r.sbParts d).sI.1 <;> rfl
  have g3 : s.exprs[n + 3]? = some (.rotate (r.sbF₂ d).2.2 (r.sbK₂ d)) := by
    rw [g 3 (by omega)]; unfold sbNodes mergedNodes; cases (r.sbParts d).sLL.1 <;> cases (r.sbParts d).sI.1 <;> rfl
  have g4 : s.exprs[n + 4]? = some (wrapFirst (r.sbParts d).sI.1 (n + 3)) := by
    rw [g 4 (by omega)]; unfold sbNodes mergedNodes; cases (r.sbParts d).sLL.1 <;> cases (r.sbParts d).sI.1 <;> rfl
  have g5 : s.exprs[n + 4 + 1]? = some (wrapSecond (r.sbParts d).sI.1 (n + 4) (r.sbLI d)) := by
    rw [g 5 (by omega)]; unfold sbNodes mergedNodes; cases (r.sbParts d).sLL.1 <;> cases (r.sbParts d).sI.1 <;> rfl
  have g6 : s.exprs[n + 6]? = some (.juxt (n + 5) (n + 2)) := by
    rw [g 6 (by omega)]; unfold sbNodes mergedNodes; cases (r.sbParts d).sLL.1 <;> cases (r.sbParts d).sI.1 <;> rfl
  have g7 : s.exprs[n + 7]? = some (.rotate (n + 6) (r.sbMr d)) := by
    rw [g 7 (by omega)]; unfold sbNodes mergedNodes; cases (r.sbParts d).sLL.1 <;> cases (r.sbParts d).sI.1 <;> rfl
  have w₁ := wrapNodes_agree (K := K) (i := n + 1) (a := n) (by omega) _ _ g1 g2 hlL
  have w₂ := wrapNodes_agree (K := K) (i := n + 4) (a := n + 3) (by omega) _ _ g4 g5 hlI
  rw [nodeValue_rotate_of g0 (by omega), v₁] at w₁
  rw [nodeValue_rotate_of g3 (by omega), v₂] at w₂
  rw [nodeValue_rotate_of g7 (by omega), nodeValue_juxt_of g6 (by omega) (by omega)]
  exact (w₂.tensor w₁).rotateOut _

/-- **The content of the merged face of `Record.sb`** is the merged value closed at the removed crossings. -/
theorem sb_content_eq :
    nodeValue K (r.sb d) (r.sbCl d).2.2 = sbCloseVal K.A.dim (r.sb d).program (NormStep.stubs (r.sbParts d).steps)
      (r.sbReading₀ d) (nodeValue K (r.sb d) (r.exprs.length + 7)) := by
  have hp : (r.sb d).program = (r.sbParts d).ny.2.1.1 := sb_program r d
  have e : r.sbCl d = stubCloses (r.sb d).program (NormStep.stubs (r.sbParts d).steps) (r.sbReading₀ d)
      (r.exprs.length + 7) (r.exprs.length + 8) := by rw [hp]; rfl
  rw [e]
  refine stubCloses_nodeValue K (r.sb d) _ _ _ _ (by omega) ⟨[], ?_⟩
  rw [sb_exprs, ← e]
  have hM := mergedNodes_length r.exprs.length (r.sbF₁ d).2.2 (r.sbK₁ d) (r.sbF₂ d).2.2 (r.sbK₂ d)
    (r.sbParts d).sLL.1 (r.sbParts d).sI.1 (r.sbLL d) (r.sbLI d) (r.sbMr d)
  have hM' : (r.sbNodes d).length = 8 := hM
  rw [List.append_nil, List.append_assoc, List.drop_append, List.drop_append]
  rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
  rw [show r.exprs.length + 8 - r.exprs.length - (r.sbNodes d).length = 0 by omega]
  simp

end Record

end SymPlGH.Paper.Section14Record
