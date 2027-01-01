module

public import SymPlGH.Paper.Section14PlusDiscLetterMap
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupIdent
public import SymPlGH.Paper.Section14RecordPlusRunsOffset

/-! # Indexed letters in a tensor tree of identities

Leaf offsets advance by the number of leaves, while boundary indices advance
by the sum of their widths. A port of width zero still contributes one leaf.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Composite

variable {n : ℕ} {S : CouponSignature n} {f g : CExpr S}

/-- A tensor tree whose leaves are identities. -/
inductive IsIdTree : CExpr S → Prop
  | identity (p : ℕ × Bool) : IsIdTree (.identity p)
  | tensor {f g : CExpr S} : IsIdTree f → IsIdTree g → IsIdTree (.tensor f g)

theorem IsIdTree.idPorts {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) :
    ∀ ps, IsIdTree (Cat.idPorts ws ps)
  | [] => .identity _
  | [_] => .identity _
  | p :: q :: ps => .tensor (.identity p) (idPorts Cat ws (q :: ps))

/-- The width list used in an entry describing a tree of identities. -/
abbrev idTreeLens (W : WordProgram) (g : CExpr S) : List ℕ :=
  (leavesFrom g 0).filterMap fun e => match e.2 with
    | .identity q => some (portWordAt W q).length
    | _ => none

theorem idTreeLens_at (W : WordProgram) (g : CExpr S) (o : ℕ) :
    ((leavesFrom g o).filterMap fun e => match e.2 with
      | .identity q => some (portWordAt W q).length
      | _ => none) = idTreeLens W g := by
  rw [leavesFrom_offset, List.filterMap_map]
  rfl

theorem idTreeLens_tensor (W : WordProgram) (f g : CExpr S) :
    idTreeLens W (.tensor f g) = idTreeLens W f ++ idTreeLens W g := by
  unfold idTreeLens
  rw [leavesFrom, List.filterMap_append]
  exact congrArg (_ ++ ·) (idTreeLens_at W g _)


theorem IsIdTree.occFree (h : IsIdTree g) : OccFree g = true := by
  induction h with
  | identity => rfl
  | tensor _ _ ih ig => simp only [OccFree, ih, ig, Bool.and_self]

theorem IsIdTree.compPairs_nil (h : IsIdTree g) (W : WordProgram) (o : ℕ) :
    compPairs W g o = [] := by
  induction h generalizing o with
  | identity => rfl
  | tensor _ _ ih ig => simp only [compPairs, ih, ig, List.nil_append]

theorem IsIdTree.ends (h : IsIdTree g) (W : WordProgram) (o : ℕ) :
    runSrc W g o = runTgt W g o := by
  induction h generalizing o with
  | identity => rfl
  | tensor _ _ ih ig => simp only [runSrc, runTgt, ih, ig]

theorem IsIdTree.leaves (h : IsIdTree g) (o : ℕ) :
    ∀ e ∈ leavesFrom g o, (∀ a s t, e.2 ≠ .table a s t) ∧ (∀ a, e.2 ≠ .read a) ∧
      (∀ a, e.2 ≠ .select [a]) := by
  induction h generalizing o with
  | identity => simp [leavesFrom]
  | tensor _ _ ih ig =>
    intro e he
    rw [leavesFrom, List.mem_append] at he
    exact he.elim (ih _ e) (ig _ e)

theorem IsIdTree.length (h : IsIdTree g) (W : WordProgram) :
    (idTreeLens W g).length = leafCount g := by
  induction h with
  | identity => rfl
  | tensor _ _ ih ig => rw [idTreeLens_tensor, List.length_append, ih, ig, leafCount]

theorem IsIdTree.sum (h : IsIdTree g) (W : WordProgram) (o : ℕ) :
    (idTreeLens W g).sum = (runTgt W g o).length := by
  induction h generalizing o with
  | identity => simp [idTreeLens, leavesFrom, runTgt, lettersAt]
  | tensor _ _ ih ig =>
    rw [idTreeLens_tensor, List.sum_append, runTgt, List.length_append, ih o, ig _]

private theorem idents_left {a b : List ℕ} {r t j : ℕ} (h : identsLetter a r t = some j) :
    identsLetter (a ++ b) r t = some j := by
  unfold identsLetter at h ⊢
  split at h
  · rename_i hv
    rw [List.getD_append _ _ _ _ hv.1, List.take_append_of_le_length hv.1.le, ite_eq_left]
    · exact h
    · rw [List.length_append]
      exact ⟨by omega, hv.2⟩
  · contradiction

private theorem idents_right {a b : List ℕ} {r t j : ℕ} (h : identsLetter b r t = some j) :
    identsLetter (a ++ b) (a.length+r) t = some (a.sum+j) := by
  unfold identsLetter at h ⊢
  split at h
  · rename_i hv
    rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
      List.take_length_add_append, List.sum_append, Nat.add_assoc, ite_eq_left]
    · exact congrArg (Option.map (a.sum + ·)) h
    · rw [List.length_append]
      exact ⟨by omega, hv.2⟩
  · contradiction

/-- The absolute position of a boundary letter in the width list. -/
theorem IsIdTree.identsLetter_tgt (h : IsIdTree g) {W : WordProgram} {o k : ℕ} {x : (ℕ × ℕ) × Bool}
    (hx : (runTgt W g o)[k]? = some x) :
    o ≤ x.1.1 ∧ identsLetter (idTreeLens W g) (x.1.1 - o) x.1.2 = some k := by
  induction h generalizing o k with
  | identity p =>
    have hk : k < (portWordAt W p).length := by
      simpa [runTgt, lettersAt] using (List.getElem?_eq_some_iff.mp hx).1
    rw [runTgt, lettersAt, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.some.injEq] at hx
    subst x
    simp [idTreeLens, leavesFrom, identsLetter, hk]
  | @tensor f g hf hg ih ig =>
    rw [runTgt] at hx
    rw [idTreeLens_tensor]
    by_cases hk : k < (runTgt W f o).length
    · rw [List.getElem?_append_left hk] at hx
      obtain ⟨ho,hi⟩ := ih hx
      exact ⟨ho, idents_left hi⟩
    · rw [List.getElem?_append_right (not_lt.mp hk)] at hx
      obtain ⟨ho,hi⟩ := ig hx
      have hshift : x.1.1 - o = (idTreeLens W f).length + (x.1.1 - (o + leafCount f)) := by
        rw [hf.length]
        omega
      refine ⟨by omega, ?_⟩
      rw [hshift]
      have he := idents_right (a := idTreeLens W f) hi
      rwa [hf.sum W o, Nat.add_sub_of_le (not_lt.mp hk)] at he

theorem IsIdTree.identsLetter_src (h : IsIdTree g) {W : WordProgram} {o k : ℕ} {x : (ℕ × ℕ) × Bool}
    (hx : (runSrc W g o)[k]? = some x) :
    o ≤ x.1.1 ∧ identsLetter (idTreeLens W g) (x.1.1 - o) x.1.2 = some k := by
  rw [h.ends] at hx
  exact h.identsLetter_tgt hx


end SymPlGH.Paper.Section14Record
