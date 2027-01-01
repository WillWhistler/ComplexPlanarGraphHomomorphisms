module

public import SymPlGH.Even.Direct.PieceShape
public import SymPlGH.Even.Direct.DerivedAddrs
public import SymPlGH.Even.Direct.Even.EvenRouteCircleCuts

/-!
# The pieces of the cuts of the decorated replay by the cuts of the drawing

Lemma 14.37 (at a cut the new pieces get fresh addresses, and a cut descends one path of the current
program). The decorated replay writes every recipe word as a copy of its tree, of the
shape of the word program of the drawing at its address (`copyChains_copyRel`), and its cuts on the copies after the
chains. A cut reads only the shape along its path (`cutStarts_shape_map`), so the pieces of the cuts of the decorated
replay are the pieces of the same cuts on the labelled program of the drawing, moved by the difference of the lengths
(`derivedCuts_shadow`, `length_derivedProg_shadow`). So are the pieces of the cuts at the strand starts: they lie on the
wrappers of the ribbons, of the shape of the replay of the starts with its wrappers (`ribbonShadow`,
`derivedStarts_shadow`). None of the copies has to be written.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.DecoProgram (ShapeRel cutStarts_shape_map shiftCut)

/-! ## Nodes of one shape from copies -/

/-- A plain program has no decoration nodes. -/
theorem node_ne_deco {X : DecoProgram} (hX : X.Plain) (a : ℕ) (g j : ℕ) : X.node a ≠ .deco g j := by
  unfold DecoProgram.node
  by_cases ha : a < X.length
  · rw [List.getD_eq_getElem _ _ ha]
    exact hX _ (List.getElem_mem ha) g j
  · rw [List.getD_eq_default _ _ (by omega)]
    exact fun e => DecoNode.noConfusion e

/-- **Nodes of one shape in two plain programs from nodes of one shape in their word programs.** -/
theorem shapeRel_of_copyRel {X Y : DecoProgram} (hX : X.Plain) (hY : Y.Plain) {a b : ℕ}
    (h : CopyRel (eraseDecorated X) (eraseDecorated Y) a b) : ShapeRel X Y a b := by
  induction h with
  | @empty a b ha hb =>
      rw [getD_eraseDecorated] at ha hb
      refine .empty ?_ ?_
      · cases hn : X.node a <;> rw [hn] at ha <;> simp [DecoNode.eraseAt] at ha
      · cases hn : Y.node b <;> rw [hn] at hb <;> simp [DecoNode.eraseAt] at hb
  | @letter a b x d ha hb =>
      rw [getD_eraseDecorated] at ha hb
      cases hn : X.node a <;> rw [hn] at ha <;> simp [DecoNode.eraseAt] at ha
      · cases hn' : Y.node b <;> rw [hn'] at hb <;> simp [DecoNode.eraseAt] at hb
        · exact .letter hn hn'
  | @cat a b l r l' r' ha hb hl hr _ _ ihl ihr =>
      rw [getD_eraseDecorated] at ha hb
      have e1 : X.node a = .cat l r := by
        cases hn : X.node a <;> rw [hn] at ha <;> simp [DecoNode.eraseAt] at ha
        · rw [ha.1, ha.2]
        · exact absurd hn (node_ne_deco hX a _ _)
      have e2 : Y.node b = .cat l' r' := by
        cases hn : Y.node b <;> rw [hn] at hb <;> simp [DecoNode.eraseAt] at hb
        · rw [hb.1, hb.2]
        · exact absurd hn (node_ne_deco hY b _ _)
      exact .cat e1 e2 hl hr ihl ihr
  | @dual a b x x' ha hb hx _ ihx =>
      rw [getD_eraseDecorated] at ha hb
      have e1 : X.node a = .dual x := by
        cases hn : X.node a <;> rw [hn] at ha <;> simp [DecoNode.eraseAt] at ha
        rw [ha]
      have e2 : Y.node b = .dual x' := by
        cases hn : Y.node b <;> rw [hn] at hb <;> simp [DecoNode.eraseAt] at hb
        rw [hb]
      exact .dual e1 e2 hx ihx

/-- Nodes of one shape keep it when the first word program changes only after them. -/
theorem CopyRel.mono_left {ws ws₂ ws' : WordProgram} {a b : ℕ} (h : CopyRel ws ws' a b)
    (hw : ∀ j ≤ a, ws₂.getD j .empty = ws.getD j .empty) : CopyRel ws₂ ws' a b := by
  induction h with
  | empty ha hb => exact .empty (by rw [hw _ le_rfl, ha]) hb
  | letter ha hb => exact .letter (by rw [hw _ le_rfl, ha]) hb
  | @cat a b l r l' r' ha hb hl hr _ _ ihl ihr =>
      exact .cat (by rw [hw _ le_rfl, ha]) hb hl hr (fun h => ihl h fun j hj => hw j (by omega))
        (fun h => ihr h fun j hj => hw j (by omega))
  | @dual a b x x' ha hb hx _ ihx =>
      exact .dual (by rw [hw _ le_rfl, ha]) hb hx (fun h => ihx h fun j hj => hw j (by omega))

/-! ## The cuts of the recipe words -/

section Recipe

variable (dd : MacroState → RecipeDatum) (p : MacroState)

/-- **The copy of a recipe word has the shape of the labelled program of the drawing at its address.** -/
theorem shapeRel_derivedRa {w : ℕ} (hw : w ∈ recipeAddrs p) :
    ShapeRel (drawingProg p) (derivedChains p (dd p)).1 (drawingRa p w) (derivedRa dd p w) := by
  have hc : CopyRel p.1.1 (eraseDecorated (derivedChains p (dd p)).1) w (derivedRa dd p w) :=
    copyChains_copyRel p.1.1 (ribbonProgram p) _ (recipeAddrs p) w hw _ (Ext.refl _)
  have hX := plain_liftWords (p.1.1 ++ [WordNode.empty])
  have hY := plain_copyChains p.1.1 (plain_ribbonProgram p) (fun w => (recipeLabelled p ((dd p).segs w) w).map
    Prod.snd) (recipeAddrs p)
  apply shapeRel_of_copyRel hX hY
  show CopyRel (eraseDecorated (liftWords (p.1.1 ++ [WordNode.empty]))) _ _ _
  rw [eraseDecorated_liftWords]
  unfold drawingRa
  by_cases hL : w < p.1.1.length
  · rw [Nat.min_eq_left hL.le]
    refine hc.mono_left fun j hj => ?_
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega),
      List.getElem_append_left (by omega)]
  · rw [Nat.min_eq_right (by omega)]
    have he : p.1.1.getD w .empty = .empty := List.getD_eq_default _ _ (by omega)
    cases hc with
    | empty _ hb => exact .empty (by simp) hb
    | letter ha _ => rw [he] at ha; exact absurd ha (by simp)
    | cat ha _ _ _ _ _ => rw [he] at ha; exact absurd ha (by simp)
    | dual ha _ _ _ => rw [he] at ha; exact absurd ha (by simp)

/-- **The pieces of the cuts of the decorated replay are those of the same cuts on the labelled program of the
drawing**, moved by the difference of the lengths, when the cuts lie on recipe words. -/
theorem derivedCuts_shadow (z : ℕ) (hcuts : ∀ s ∈ (dd p).cuts, s.1 ∈ recipeAddrs p) :
    (cutStarts 0 (derivedRa dd p) (derivedChains p (dd p)).1 (dd p).cuts).2 =
      (cutStarts z (drawingRa p) (drawingProg p) (dd p).cuts).2.map
        (shiftCut (drawingProg p).length (derivedChains p (dd p)).1.length) := by
  refine cutStarts_shape_map z 0 (drawingRa p) (derivedRa dd p) _ _ _ fun s hs => ⟨shapeRel_derivedRa dd p (hcuts s hs),
    ?_, (chainsInv_derived p (dd p)).lt s.1⟩
  rw [length_drawingProg]
  unfold drawingRa
  omega

/-- **The length of the decorated replay** by the cuts on the labelled program of the drawing. -/
theorem length_derivedProg_shadow (z : ℕ) (hcuts : ∀ s ∈ (dd p).cuts, s.1 ∈ recipeAddrs p) :
    (derivedProg dd p).length + (drawingProg p).length =
      (cutStarts z (drawingRa p) (drawingProg p) (dd p).cuts).1.length + (derivedChains p (dd p)).1.length := by
  have h := (DecoProgram.cutStarts_shape z 0 (drawingRa p) (derivedRa dd p) (dd p).cuts (drawingProg p)
    (derivedChains p (dd p)).1 fun s hs => ⟨shapeRel_derivedRa dd p (hcuts s hs),
      by rw [length_drawingProg]; unfold drawingRa; omega, (chainsInv_derived p (dd p)).lt s.1⟩).1
  unfold derivedProg
  omega

end Recipe

/-! ## The cuts at the strand starts -/

/-- **The replay of the starts with the wrappers of the ribbons**, of the shape of the ribbon program. -/
def ribbonShadow (p : MacroState) : DecoProgram := (labelTable p).1 ++ ribbonWrappers p

/-- The ribbon shadow has the length of the ribbon program. -/
theorem length_ribbonShadow (p : MacroState) : (ribbonShadow p).length = (ribbonProgram p).length := by
  simp [ribbonShadow, ribbonProgram, length_realProgram]

/-- Nodes are of one shape in a program and a program reading its nodes with their letters changed. -/
theorem shapeRel_of_mapLetter {ps ps' : DecoProgram} (φ : Letter × StrandStart → Letter × StrandStart) (a : ℕ) :
    (∀ j ≤ a, ps'.node j = (ps.node j).mapLetter φ) → (∀ j ≤ a, ∀ g i, ps.node j ≠ .deco g i) →
      ShapeRel ps ps' a a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro h hd
  have ha := h a le_rfl
  cases hn : ps.node a with
  | empty => exact .empty hn (by rw [ha, hn]; rfl)
  | letter t => exact .letter hn (by rw [ha, hn]; rfl)
  | cat l r =>
      exact .cat hn (by rw [ha, hn]; rfl) Iff.rfl Iff.rfl
        (fun hl => ih l hl (fun j hj => h j (by omega)) (fun j hj => hd j (by omega)))
        (fun hr => ih r hr (fun j hj => h j (by omega)) (fun j hj => hd j (by omega)))
  | dual x =>
      exact .dual hn (by rw [ha, hn]; rfl) Iff.rfl
        (fun hx => ih x hx (fun j hj => h j (by omega)) (fun j hj => hd j (by omega)))
  | deco g i => exact absurd hn (hd a le_rfl g i)

/-- **The ribbon program is the replay of the starts with the wrappers, its letters read at the starts.** -/
theorem ribbonProgram_eq_map (p : MacroState) :
    ribbonProgram p = (ribbonShadow p).map (DecoNode.mapLetter (startLetterAt (startLetter p))) := by
  unfold ribbonProgram realProgram ribbonShadow ribbonWrappers
  rw [List.map_append, List.map_map]
  rfl

/-- **The wrapper of a ribbon in the decorated replay has the shape of its wrapper over the replay of the starts.** -/
theorem shapeRel_ribbonShadow (dd : MacroState → RecipeDatum) (p : MacroState) (e : ℕ) :
    ShapeRel (ribbonShadow p) (derivedProg dd p ++ [.empty]) (wrapperAddr p e) (wrapperAddr p e) := by
  obtain ⟨extra, hx⟩ := derivedProg_eq dd p
  have hlt := wrapperAddr_lt p e
  have hplain : (ribbonShadow p).Plain := by
    intro n hn g j h
    rcases List.mem_append.mp hn with hn | hn
    · exact plain_labelTable p n hn g j h
    · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hn
      exact DecoNode.noConfusion h
  refine shapeRel_of_mapLetter (startLetterAt (startLetter p)) _ (fun j hj => ?_) (fun j _ => node_ne_deco hplain j)
  have hj' : j < (ribbonProgram p).length := by omega
  rw [DecoProgram.node_ext (ps := ribbonProgram p) ⟨extra ++ [.empty], by rw [hx, List.append_assoc]⟩ hj',
    ribbonProgram_eq_map, node_map_mapLetter]

/-- **The pieces of the cuts at the strand starts of the decorated replay** are those of the same cuts on the replay
of the starts with its wrappers, moved by the difference of the lengths. -/
theorem derivedStarts_shadow (dd : MacroState → RecipeDatum) (p : MacroState) (z : ℕ) :
    (cutStarts (derivedProg dd p).length (wrapperAddr p) (derivedProg dd p ++ [.empty]) (labelStarts p)).2 =
      (cutStarts z (wrapperAddr p) (ribbonShadow p) (labelStarts p)).2.map
        (shiftCut (ribbonShadow p).length ((derivedProg dd p).length + 1)) := by
  obtain ⟨extra, hx⟩ := derivedProg_eq dd p
  have h := cutStarts_shape_map z (derivedProg dd p).length (wrapperAddr p) (wrapperAddr p) (labelStarts p)
    (ribbonShadow p) (derivedProg dd p ++ [.empty]) fun s _ => ⟨shapeRel_ribbonShadow dd p s.1,
      by rw [length_ribbonShadow]; exact wrapperAddr_lt p s.1, by
        have := wrapperAddr_lt p s.1
        have : (ribbonProgram p).length ≤ (derivedProg dd p).length := by rw [hx]; simp
        simp only [List.length_append, List.length_singleton]
        omega⟩
  rw [h]
  simp only [List.length_append, List.length_singleton]

/-- **The strand starts of the decorated replay with the addresses of their pieces**, by the cuts on the replay of the
starts with its wrappers. -/
theorem startPieces_derived_shadow (dd : MacroState → RecipeDatum) (p : MacroState) (z : ℕ) :
    startPieces (derivedProg dd) wrapperAddr p = (labelStarts p).zip
      ((cutStarts z (wrapperAddr p) (ribbonShadow p) (labelStarts p)).2.map
        (shiftCut (ribbonShadow p).length ((derivedProg dd p).length + 1))) := by
  unfold startPieces
  rw [derivedStarts_shadow dd p z]

end SymPlGH.Record.Direct
