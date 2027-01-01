module

public import SymPlGH.Paper.Section14CompositeBodiesStages
public import SymPlGH.Paper.Section14CompositeSourcesPairs

/-!
# The constructions (C1) along steps on a node with its form (Section 14.10, Lemma 14.43, 'A port is bounded')

A step on a record together with the form of the node being written **grows** the pair for the constructions
(`PBGrow`) when it extends the record, keeps the shape of the maps of the stored forms and carries a form whose map has
the shape to such a form, and, read in every final record, checks its new critical nodes when the earlier nodes are
checked. A step that writes a node with its form from a record (`BNew`), such as a box, gives a map of the shape
outright. The closing, a fixed scalar, the placing of a cup and the rotation of a node with its form grow the pair.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)

variable {P : PlusData} (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
  (Dc Bc Lc c : ℕ)

/-- **A step grows a node with its form** for the constructions (C1). -/
structure PBGrow (rf rf' : Record × BVForm) : Prop where
  ext : rf.1.Extends rf'.1
  forms : Record.FormShape Cat c rf.1 → Record.FormShape Cat c rf'.1
  map : Record.MapShape Cat c rf.1 rf.2.map → Record.MapShape Cat c rf'.1 rf'.2.map
  step : ∀ Rf, rf'.1.Extends Rf → Record.FormShape Cat c rf.1 → Record.MapShape Cat c rf.1 rf.2.map →
    BCritOK Cat leg K Dc Bc Lc Rf rf.1 rf'.1

/-- **A step writes a node with its form from a record**, the map of the form of the shape. -/
structure BNew (r : Record) (rf' : Record × BVForm) : Prop where
  ext : r.Extends rf'.1
  forms : Record.FormShape Cat c r → Record.FormShape Cat c rf'.1
  map : Record.MapShape Cat c rf'.1 rf'.2.map
  step : ∀ Rf, rf'.1.Extends Rf → Record.FormShape Cat c r → BCritOK Cat leg K Dc Bc Lc Rf r rf'.1

variable {Cat leg K Dc Bc Lc c}

theorem bCritOK_trans {Rf s s' s'' : Record} (h : s'.exprs.length ≤ s''.exprs.length)
    (h1 : BCritOK Cat leg K Dc Bc Lc Rf s s') (h2 : BCritOK Cat leg K Dc Bc Lc Rf s' s'') :
    BCritOK Cat leg K Dc Bc Lc Rf s s'' := by
  intro j hj1 hj2 hlt e he hce
  by_cases hj : j < s'.exprs.length
  · exact h1 j hj1 hj hlt e he hce
  · exact h2 j (by omega) hj2 hlt e he hce

theorem PBGrow.refl (rf : Record × BVForm) : PBGrow Cat leg K Dc Bc Lc c rf rf :=
  ⟨extends_refl _, id, id, fun _ _ _ _ _ h1 h2 => absurd h2 (by omega)⟩

theorem PBGrow.trans {rf rf' rf'' : Record × BVForm} (h : PBGrow Cat leg K Dc Bc Lc c rf rf')
    (h' : PBGrow Cat leg K Dc Bc Lc c rf' rf'') : PBGrow Cat leg K Dc Bc Lc c rf rf'' := by
  refine ⟨extends_trans h.ext h'.ext, fun hF => h'.forms (h.forms hF), fun hm => h'.map (h.map hm),
    fun Rf hR hF hm => ?_⟩
  exact bCritOK_trans h'.ext.length_le (h.step Rf (extends_trans h'.ext hR) hF hm)
    (h'.step Rf hR (h.forms hF) (h.map hm))

theorem BNew.then {r : Record} {rf' rf'' : Record × BVForm} (h : BNew Cat leg K Dc Bc Lc c r rf')
    (h' : PBGrow Cat leg K Dc Bc Lc c rf' rf'') : BNew Cat leg K Dc Bc Lc c r rf'' := by
  refine ⟨extends_trans h.ext h'.ext, fun hF => h'.forms (h.forms hF), h'.map h.map, fun Rf hR hF => ?_⟩
  exact bCritOK_trans h'.ext.length_le (h.step Rf (extends_trans h'.ext hR) hF)
    (h'.step Rf hR (h.forms hF) h.map)

/-- A step that only extends the program grows the pair. -/
theorem pBGrow_program (rf : Record × BVForm) (ws : WordProgram) (hws : ∃ more, ws = rf.1.program ++ more) :
    PBGrow Cat leg K Dc Bc Lc c rf ({ rf.1 with program := ws }, rf.2) := by
  obtain ⟨more, hm⟩ := hws
  have hx : rf.1.Extends ({ rf.1 with program := ws } : Record) := ⟨⟨more, hm⟩, ⟨[], by simp⟩⟩
  refine ⟨hx, formShape_of_forms hx fun g hg => Or.inl hg, fun h => h.extend hx, fun _ _ _ _ j h1 h2 => ?_⟩
  exact absurd h2 (by simp; omega)

/-- **Two nodes appended, the map and the node of the new form**, the map with at most one disc. -/
theorem pBGrow_pair (rf : Record × BVForm) (e₁ e₂ : ENode) (h₁ : ENode.OneDisc e₁) (hc₁ : ¬ ENode.BCritical e₁)
    (hc₂ : ¬ ENode.BCritical e₂) :
    PBGrow Cat leg K Dc Bc Lc c rf
      (rf.1.pushExprs [e₁, e₂], ⟨rf.1.exprs.length + 1, rf.2.right, rf.2.left, rf.1.exprs.length⟩) := by
  have hn : (rf.1.pushExprs [e₁, e₂]).exprs = rf.1.exprs ++ [e₁, e₂] := Record.pushExprs_exprs _ _
  have hx : rf.1.Extends (rf.1.pushExprs [e₁, e₂]) := ⟨⟨[], by simp [Record.pushExprs_program]⟩, ⟨_, hn⟩⟩
  refine ⟨hx, formShape_of_forms hx fun g hg => Or.inl (by simpa [Record.pushExprs_forms] using hg),
    fun _ => ?_, fun Rf hR _ _ => bCritOK_of_none hn hR fun e he => ?_⟩
  · have a0 := at_new hn (extends_refl _) (i := 0) (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at a0
    exact .one a0 h₁
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl
    · exact hc₁
    · exact hc₂

theorem pBGrow_closeStep (i p : ℕ) (rf : Record × BVForm) : PBGrow Cat leg K Dc Bc Lc c rf (closeStep i p rf) :=
  pBGrow_pair rf _ _ trivial (by simp [ENode.BCritical]) (by simp [ENode.BCritical])

theorem pBGrow_cupAtStep (k p : ℕ) (rf : Record × BVForm) : PBGrow Cat leg K Dc Bc Lc c rf (cupAtStep k p rf) :=
  pBGrow_pair rf _ _ trivial (by simp [ENode.BCritical]) (by simp [ENode.BCritical])

/-- **A fixed scalar times a node with its form grows the pair.** -/
theorem pBGrow_scalarStep (c₀ : ℕ) (rf : Record × BVForm) : PBGrow Cat leg K Dc Bc Lc c rf (scalarStep c₀ rf) := by
  have hn : (rf.1.pushExprs [.scalar c₀ rf.2.map, .scalar c₀ rf.2.node]).exprs =
      rf.1.exprs ++ [.scalar c₀ rf.2.map, .scalar c₀ rf.2.node] := Record.pushExprs_exprs _ _
  have hx : rf.1.Extends (rf.1.pushExprs [.scalar c₀ rf.2.map, .scalar c₀ rf.2.node]) :=
    ⟨⟨[], by simp [Record.pushExprs_program]⟩, ⟨_, hn⟩⟩
  refine ⟨hx, formShape_of_forms hx fun g hg => Or.inl (by simpa [scalarStep, Record.pushExprs_forms] using hg),
    fun hm => ?_, fun Rf hR _ _ => bCritOK_of_none hn hR fun e he => ?_⟩
  · have a0 := at_new hn (extends_refl _) (i := 0) (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at a0
    have hlt : rf.2.map < rf.1.exprs.length := by
      cases hm with
      | one e _ => exact lt_of_getElem?_some e
      | scalar e _ _ => exact lt_of_getElem?_some e
      | ident e _ _ => exact lt_of_getElem?_some e
    exact .scalar a0 hlt (hm.extend hx)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> simp [ENode.BCritical]

section Rot

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The rotation of a node with its form grows the pair.** -/
theorem pBGrow_rotStep (p k : ℕ) (rf : Record × BVForm) : PBGrow Cat leg K Dc Bc Lc c rf (rotStep ops p k rf) := by
  have hn : (rf.1.pushExprs (rotateNodes ops rf.1 rf.2 p k)).exprs = rf.1.exprs ++ rotateNodes ops rf.1 rf.2 p k :=
    Record.pushExprs_exprs _ _
  have hx : rf.1.Extends (rf.1.pushExprs (rotateNodes ops rf.1 rf.2 p k)) :=
    ⟨⟨[], by simp [Record.pushExprs_program]⟩, ⟨_, hn⟩⟩
  refine ⟨hx, formShape_of_forms hx fun g hg => Or.inl (by simpa [rotStep, Record.pushExprs_forms] using hg),
    fun _ => ?_, fun Rf hR _ _ => bCritOK_of_none hn hR (rotateNodes_not_bcritical ops _ _ _ _)⟩
  have a2 := at_new hn (extends_refl _) (i := 2) (by simp [rotateNodes])
  have a3 := at_new hn (extends_refl _) (i := 3) (by simp [rotateNodes])
  simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero] at a2 a3
  exact show Record.MapShape Cat c _ (rf.1.exprs.length + 3) from .scalar a3 (by omega) (.one a2 trivial)

end Rot

end SymPlGH.Paper.Section14Composite
