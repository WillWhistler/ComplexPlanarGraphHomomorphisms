module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerInvariant
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerSwaps

/-!
# The typing of the compiled expression

See Section 17. The groups of the compiled expression of a plane tree code run
the word `[A]` to the empty word (`compiledGroupsOf_run`): the blocks create the collected lines,
the swaps sort them into reversed consumption order, the scan consumes them along the walk
(`scan_fold`), the root centre closes, and the caps close the done legs (`run_caps`) when the
cap order pairs adjacent legs with opposite letters (`CapsClose`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Geometry

variable {N : ℕ} {W : Type} (words : W → List (LineLetter N))

/-- **The caps close the done legs**: each cap names an edge whose first done leg is followed by
a done leg with the opposite letter; after both are removed the remaining caps close the rest. -/
def CapsClose : List (ℕ × Bool) → List ℕ → Prop
  | done, [] => done = []
  | done, e :: rest =>
      done.findIdx (fun x => x.1 = e) + 1 < done.length ∧
      (done.getD (done.findIdx (fun x => x.1 = e) + 1) (0, false)).2 =
        !(done.getD (done.findIdx (fun x => x.1 = e)) (0, false)).2 ∧
      CapsClose ((done.eraseIdx (done.findIdx (fun x => x.1 = e))).eraseIdx
        (done.findIdx (fun x => x.1 = e))) rest

/-- Erasing index `i` twice removes the two entries at positions `i` and `i + 1`. -/
theorem eraseIdx_eraseIdx {α : Type} (l : List α) (i : ℕ) :
    (l.eraseIdx i).eraseIdx i = l.take i ++ l.drop (i + 2) := by
  apply List.ext_getElem?
  intro n
  rw [List.getElem?_eraseIdx, List.getElem?_eraseIdx, List.getElem?_eraseIdx]
  by_cases h : n < i
  · by_cases hl : n < l.length
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take]
      simp [h]
    · rw [List.getElem?_eq_none (by simpa using hl)]
      simp only [h, ↓reduceIte]
      have hlen : (l.take i ++ l.drop (i + 2)).length ≤ n := by
        simp only [List.length_append, List.length_take, List.length_drop]; omega
      rw [List.getElem?_eq_none hlen]
  · by_cases hl : i ≤ l.length
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
      simp only [h, ↓reduceIte, show ¬ n + 1 < i by omega, List.length_take,
        show min i l.length = i by omega]
      congr 1; omega
    · simp only [h, ↓reduceIte, show ¬ n + 1 < i by omega]
      rw [List.getElem?_eq_none (show l.length ≤ n + 1 + 1 by omega),
        List.getElem?_eq_none (by simp only [List.length_append, List.length_take, List.length_drop]; omega)]

/-- **The caps run the done legs to the empty word.** -/
theorem run_caps : ∀ (caps : List ℕ) (done : List (ℕ × Bool)), CapsClose done caps →
    runLayers words (done.map fun d => CompiledLetter.odd d.2)
      ((capGroups (N := N) (W := W) done caps).flatMap (Group.layers words)) = some []
  | [], done, h => by
    have : done = [] := h
    subst this; rfl
  | e :: rest, done, ⟨hlt, hopp, hrest⟩ => by
    set i := done.findIdx (fun x => x.1 = e) with hi
    have hd : done.drop i = done[i] :: done[i + 1] :: done.drop (i + 2) := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
    have ha : done.getD i (0, false) = done[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < done.length by omega)]
    have hb : done.getD (i + 1) (0, false) = done[i + 1] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rw [ha, hb] at hopp
    have hw : (done.map fun d => CompiledLetter.odd (N := N) d.2) =
        (done.take i).map (fun d => CompiledLetter.odd d.2) ++ (CompiledRole.cap (W := W) done[i].2).input ++
          (done.drop (i + 2)).map (fun d => CompiledLetter.odd d.2) := by
      have hsplit : done = done.take i ++ done[i] :: done[i + 1] :: done.drop (i + 2) := by
        rw [← hd, List.take_append_drop]
      conv_lhs => rw [hsplit]
      simp only [List.map_append, List.map_cons, CompiledRole.input, hopp, List.append_assoc,
        List.cons_append, List.nil_append]
    have hlen : ((done.take i).map (fun d => CompiledLetter.odd (N := N) d.2)).length = i := by
      simp; omega
    simp only [capGroups, List.flatMap_cons]
    rw [runLayers_append, ← hi, ha, hw]
    have hr := run_guarded words ((done.take i).map (fun d => CompiledLetter.odd (N := N) d.2))
      ((done.drop (i + 2)).map (fun d => CompiledLetter.odd d.2)) (CompiledRole.cap (W := W) done[i].2)
    rw [hlen] at hr
    rw [hr, Option.bind_some]
    have := run_caps rest _ hrest
    rw [show (done.take i).map (fun d => CompiledLetter.odd (N := N) d.2) ++
        (CompiledRole.cap (W := W) done[i].2).output words ++
          (done.drop (i + 2)).map (fun d => CompiledLetter.odd d.2) =
        ((done.eraseIdx i).eraseIdx i).map (fun d => CompiledLetter.odd d.2) by
      rw [eraseIdx_eraseIdx]; simp [CompiledRole.output]]
    exact this

section Build

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W)

/-- If the layers run on a word, building the expression along them succeeds. -/
theorem buildLayers_foldl_of_run : ∀ (layers : List (Layer N W)) (w₀ w w' : List (CompiledLetter N))
    (e : SymPlGH.Evaluation.Odd.Record.Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter)),
    runLayers ρ.words w layers = some w' →
      ∃ e', layers.foldl (buildStep ρ w₀) (some ⟨w, e⟩) = some ⟨w', e'⟩
  | [], _, w, w', e, h => by
    simp only [runLayers, Option.some.injEq] at h
    subst h; exact ⟨e, rfl⟩
  | ℓ :: rest, w₀, w, w', e, h => by
    simp only [runLayers] at h
    split_ifs at h with hf
    simp only [List.foldl_cons, buildStep, hf, ↓reduceDIte]
    exact buildLayers_foldl_of_run rest w₀ _ w' _ h

/-- **A run of the layers builds their expression.** -/
theorem buildLayers_of_run (w₀ w : List (CompiledLetter N)) (layers : List (Layer N W))
    (h : runLayers ρ.words w₀ layers = some w) :
    ∃ e, buildLayers ρ w₀ layers = some ⟨w, e⟩ :=
  buildLayers_foldl_of_run ρ layers w₀ w₀ w _ h

end Build

variable (hN : 0 < N) {steps : List WalkStep} (hv : ValidWalk steps) (hl : LegsPaired steps)
include hv hl

/-- **The groups of the compiled expression run `[A]` to the empty word** for a valid walk
with paired legs, collected blocks whose lines are a permutation of the consumed lines, and caps
closing the done legs. -/
theorem compiledGroups_run (hm : 0 < steps.length) (caps : List ℕ) (blocks : List W)
    (hperm : (blocks.flatMap words).Perm (consumedLines hN steps))
    (hcaps : CapsClose (doneAt steps steps.length) caps) :
    runLayers words [CompiledLetter.even]
      ((compiledGroups hN steps words caps blocks).flatMap (Group.layers words)) = some [] := by
  unfold compiledGroups
  dsimp only
  have hsort := sortSwaps_spec (consumedLines hN steps).reverse 0 (blocks.flatMap words)
    (Nat.zero_le _) (by simpa using hperm.trans (List.reverse_perm _).symm)
  rw [List.take_zero, List.nil_append] at hsort
  let st0 : ScanState N W :=
    { lines := (consumedLines hN steps).reverse, done := [], items := [Item.centre 0], groups := [] }
  have hI0 : ScanInv hN steps 0 st0 := by
    refine ⟨(linesFrom_zero hN).symm, rfl, ?_⟩
    simp [st0, renderItems, stackState_zero, headItems, legsBefore]
  obtain ⟨hw, hI⟩ := scan_fold words hN hv hl st0 hI0 steps.length le_rfl
  generalize (List.range steps.length).foldl (scanStep hN steps) st0 = st1 at hw hI ⊢
  -- the root at the end
  have h0leg : isLegAt steps 0 = true := by
    have := vertexAt_up_ne_zero hv hm
    rcases tag_cases hv hm with h | h | h
    · simp [isLegAt, h]
    · exact absurd (vertexAt_zero hm) (this h)
    · simp [isLegAt, h]
  have hK : 1 ≤ legCount steps 0 := by
    have := legIndex_lt_legCount hm h0leg
    rw [vertexAt_zero hm] at this; omega
  have hdeg : degreeAt steps 0 = legCount steps 0 := by
    simpa using degreeAt_eq hv (u := 0) (Or.inl rfl)
  have hrend : renderItems steps steps.length =
      if degreeAt steps 0 % 2 = 0 then [Item.centre 0] else [] := by
    unfold renderItems
    rw [hv.returns]
    simp only [List.flatMap_nil, List.append_nil, ← legCount_eq]
    have hfp : ¬ FirstOfPair steps 0 (legCount steps 0 - 1) := fun h => by have := h.2; omega
    by_cases hev : degreeAt steps 0 % 2 = 0
    · have hcp : CentrePresent steps 0 (legCount steps 0 - 1) := ⟨hK, Or.inl hev⟩
      simp [headItems, show legCount steps 0 ≠ 0 by omega, frameItems, hfp, hcp, hev]
    · have hcp : ¬ CentrePresent steps 0 (legCount steps 0 - 1) :=
        fun h => by rcases h.2 with h | h <;> omega
      simp [headItems, show legCount steps 0 ≠ 0 by omega, frameItems, hfp, hcp, hev]
  have hlines1 : st1.lines = [] := by rw [hI.lines]; exact linesFrom_end hv hN hm
  obtain ⟨hw2, hl2, hd2, hi2⟩ : WordStep words st1
        (if degreeAt steps 0 % 2 = 0 then centreEvent hN steps 0 0 true st1 else st1) ∧
      (if degreeAt steps 0 % 2 = 0 then centreEvent hN steps 0 0 true st1 else st1).lines = [] ∧
      (if degreeAt steps 0 % 2 = 0 then centreEvent hN steps 0 0 true st1 else st1).done =
        doneAt steps steps.length ∧
      (if degreeAt steps 0 % 2 = 0 then centreEvent hN steps 0 0 true st1 else st1).items = [] := by
    by_cases hev : degreeAt steps 0 % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hitems : st1.items = Item.centre 0 :: [] := by rw [hI.items, hrend]; simp [hev]
      have hnd : ¬ EvenDue steps 0 0 true := by
        rintro ⟨-, h⟩; simp only [↓reduceIte] at h; omega
      obtain ⟨a, b, c, d⟩ := centreEvent_close words hN steps st1 0 [] [] hitems
        (by simp [hlines1, hnd])
      exact ⟨a, b, c.trans hI.done, d⟩
    · simp only [hev, ↓reduceIte]
      exact ⟨wordStep_refl words st1, hlines1, hI.done, by rw [hI.items, hrend]; simp [hev]⟩
  generalize (if degreeAt steps 0 % 2 = 0 then centreEvent hN steps 0 0 true st1 else st1) = st2
    at hw2 hl2 hd2 hi2 ⊢
  obtain ⟨gs, hgs, hrun⟩ := wordStep_trans words hw hw2
  rw [hgs, hd2]
  simp only [st0, List.nil_append]
  rw [List.flatMap_append, List.flatMap_append, List.flatMap_append, runLayers_append,
    runLayers_append, runLayers_append, run_blocks, Option.bind_some,
    run_swaps words _ _ _ _ hsort.1, hsort.2, Option.bind_some]
  have hw0 : st0.word = (consumedLines hN steps).reverse.map CompiledLetter.ofLine ++
      [CompiledLetter.even] := by simp [st0, ScanState.word, itemLetter]
  rw [← hw0, hrun, Option.bind_some]
  have hw2' : st2.word = (doneAt steps steps.length).map fun d => CompiledLetter.odd d.2 := by
    simp [ScanState.word, hl2, hd2, hi2]
  rw [hw2']
  exact run_caps words caps _ hcaps

omit hv hl in
/-- **The groups of the compiled expression of a plane tree code run `[A]` to the empty
word**: the counit for the single vertex and for failed collection, the compiled groups
otherwise. -/
theorem compiledGroupsOf_run (collect : List (LineLetter N) → Option (List W))
    (hcollect : ∀ occ bs, collect occ = some bs → (bs.flatMap words).Perm occ)
    (code : PlaneTreeCode) (hv : ValidWalk code.2.1) (hl : LegsPaired code.2.1)
    (hcaps : CapsClose (doneAt code.2.1 code.2.1.length) code.2.2) :
    runLayers words [CompiledLetter.even]
      ((compiledGroupsOf hN words collect code).flatMap (Group.layers words)) = some [] := by
  have hcounit : runLayers words [CompiledLetter.even]
      ([Group.guarded (W := W) 0 .counit].flatMap (Group.layers words)) = some [] := by
    simpa [CompiledRole.input, CompiledRole.output] using
      run_guarded words [] [] (CompiledRole.counit (N := N) (W := W))
  unfold compiledGroupsOf
  split_ifs with h0
  · exact hcounit
  · split
    · exact hcounit
    · rename_i bs hbs
      exact compiledGroups_run words hN hv hl (List.length_pos_iff.mpr h0) _ _ (hcollect _ _ hbs) hcaps

end SymPlGH.Evaluation.Ordinary.TypedRecord
