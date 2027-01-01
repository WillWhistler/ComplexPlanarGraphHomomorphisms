module

public import SymPlGH.Paper.Section14CompositeBodiesPairs
public import SymPlGH.Paper.Section14RecordMoveShadedLeafOp

/-!
# The constructions (C1) at the juxtaposition of a node with a form (Section 14.10, Lemma 14.43, 'A port is bounded')

The juxtaposition of a node with its form and a further form (`slJuxtStep`, also the juxtaposition of the unshaded
doubled leaf) writes the gathering map, the tensor product of the two maps, its composite with the gathering map, a
fixed scalar and the juxtaposition of the two nodes. The composite is the one critical node: its construction (C1) is
the local tensor of the gathering map with the at most two discs and two strings of the two maps
(`bodyOK_mcomp_mtensor`). So the step grows the pair (`pBGrow_slJuxtStep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)

variable {P : PlusData} {Cat : PlusCatalogue P} {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {K : RecordKit}
  {Dc Bc Lc c : ℕ}
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The juxtaposition of a node with its form and a further form**: the map of the new form is a fixed scalar times a
composite, and the composite is checked when the maps of the two forms have the shape. -/
theorem slJuxtStep_core (hD : 2 + 2 * c ≤ Dc) (hB : 2 + 2 * c ≤ Bc) (hL : 2 * c ≤ Lc) (f₂ : BVForm)
    (rf : Record × BVForm) :
    rf.1.Extends (slJuxtStep ops f₂ rf).1 ∧
      (Record.FormShape Cat c rf.1 → Record.FormShape Cat c (slJuxtStep ops f₂ rf).1) ∧
      Record.MapShape Cat c (slJuxtStep ops f₂ rf).1 (slJuxtStep ops f₂ rf).2.map ∧
      ∀ Rf, (slJuxtStep ops f₂ rf).1.Extends Rf → Record.MapShape Cat c Rf rf.2.map →
        Record.MapShape Cat c Rf f₂.map → BCritOK Cat leg K Dc Bc Lc Rf rf.1 (slJuxtStep ops f₂ rf).1 := by
  unfold slJuxtStep
  dsimp only
  set f₁ := rf.2
  set R := ops.gatherR f₁.right f₁.left f₂.right f₂.left
  set L := ops.gatherL f₁.right f₁.left f₂.right f₂.left
  set src := slOptWires R L
  set tgt := slOptWires f₁.right f₁.left ++ slOptWires f₂.right f₂.left
  set n₀ := rf.1.program.length
  set g := rf.1.exprs.length
  set new : List ENode := [.fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left)
      ((List.range src.length).map (n₀ + ·)) ((List.range tgt.length).map (n₀ + src.length + ·))] ++
      juxtNodes (g + 1) f₁ f₂ g (ops.gatherConst f₁.right f₁.left f₂.right f₂.left) with hnew
  set r₁ : Record := { rf.1 with program := rf.1.program ++ slWireNodes K (src ++ tgt) }
  have hn : (r₁.pushExprs new).exprs = rf.1.exprs ++ new := Record.pushExprs_exprs _ _
  have hp : (r₁.pushExprs new).program = rf.1.program ++ slWireNodes K (src ++ tgt) := by
    simp [r₁, Record.pushExprs_program]
  have hx : rf.1.Extends (r₁.pushExprs new) := ⟨⟨_, hp⟩, ⟨_, hn⟩⟩
  refine ⟨hx, formShape_of_forms hx fun h hh => Or.inl (by simpa [r₁, Record.pushExprs_forms] using hh),
    ?_, fun Rf hR hm hf₂ => ?_⟩
  · have a2 := at_new hn (extends_refl _) (i := 2) (by simp [new, juxtNodes])
    have a3 := at_new hn (extends_refl _) (i := 3) (by simp [new, juxtNodes])
    simp only [new, juxtNodes, List.cons_append, List.nil_append, List.getElem_cons_succ,
      List.getElem_cons_zero] at a2 a3
    exact show Record.MapShape Cat c _ (g + 3) from .scalar a3 (by omega) (.one a2 trivial)
  · have a1 := at_new hn hR (i := 1) (by simp [new, juxtNodes])
    have a2 := at_new hn hR (i := 2) (by simp [new, juxtNodes])
    simp only [new, juxtNodes, List.cons_append, List.nil_append, List.getElem_cons_succ,
      List.getElem_cons_zero] at a1 a2
    intro j hj1 hj2 hlt e he hce
    obtain ⟨i, hi, rfl, rfl⟩ := new_mem hn hR hj1 hj2 he
    simp only [new, juxtNodes, List.length_cons, List.length_nil, List.cons_append, List.nil_append] at hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact absurd hce (by simp [new, ENode.BCritical])
    · exact absurd hce (by simp [new, juxtNodes, ENode.BCritical])
    · exact bodyOK_mcomp_mtensor hD hB hL a2 a1 hm hf₂ hlt
    · exact absurd hce (by simp [new, juxtNodes, ENode.BCritical])
    · exact absurd hce (by simp [new, juxtNodes, ENode.BCritical])

/-- **The juxtaposition of a node with its form and a box grows the pair.** -/
theorem pBGrow_slJuxtStep (hD : 2 + 2 * c ≤ Dc) (hB : 2 + 2 * c ≤ Bc) (hL : 2 * c ≤ Lc) (f₂ : BVForm)
    (rf : Record × BVForm) (hf₂ : Record.MapShape Cat c rf.1 f₂.map) :
    PBGrow Cat leg K Dc Bc Lc c rf (slJuxtStep ops f₂ rf) := by
  obtain ⟨hx, hfo, hm, hst⟩ := slJuxtStep_core (Cat := Cat) (leg := leg) ops hD hB hL f₂ rf
  refine ⟨hx, hfo, fun _ => hm, fun Rf hR _ hm₀ => ?_⟩
  have hR' := extends_trans hx hR
  exact hst Rf hR (hm₀.extend hR') (hf₂.extend hR')

end SymPlGH.Paper.Section14Composite
