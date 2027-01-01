module

public import SymPlGH.Paper.Section14CompositeBodiesPairs
public import SymPlGH.Paper.Section14CompositeSourcesEntranceRun

/-!
# The constructions (C1) of the nodes of the entrance (Lemma 14.15; Section 14.10, Lemma 14.43, 'A port is bounded')

The record of `D₀` with its forms (`entranceWithForms`) is written by boxes with their completed maps, cups, rotations,
closings, fixed scalars and juxtapositions with the gathering maps of the kit. Its one kind of critical node is the
composite of a gathering map with the tensor product of the maps of two forms (`pBGrow_juxtStep`), and the map of every
form is a fixed tensor, a cup, a rotation, a closing, a fixed scalar times such a map or a composite. So the record of
`D₀` with forms has its nodes checked in every record that extends it, and the maps of its stored forms have the shape
of `Record.FormShape` (`entranceWithForms_bodies`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)

variable {P : PlusData} {Cat : PlusCatalogue P} {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {K : RecordKit}
  {Dc Bc Lc c : ℕ}

section Build

variable (banks : List ℕ) (base₀ : ℕ)

/-- **A box with its completed map** writes a form whose map is a fixed tensor. -/
theorem bNew_boxStep (Rw Lw : Option ℕ) (tag t : ℕ) (g : List ℕ) (r : Record) :
    BNew Cat leg K Dc Bc Lc c r (boxStep banks base₀ Rw Lw tag t g r) := by
  have hn : (r.pushExprs [.fixedMap tag (bankNodes banks base₀ Rw Lw) g, .fixed t [] g]).exprs =
      r.exprs ++ [.fixedMap tag (bankNodes banks base₀ Rw Lw) g, .fixed t [] g] := Record.pushExprs_exprs _ _
  have hx : r.Extends (r.pushExprs [.fixedMap tag (bankNodes banks base₀ Rw Lw) g, .fixed t [] g]) :=
    ⟨⟨[], by simp [Record.pushExprs_program]⟩, ⟨_, hn⟩⟩
  have a0 := at_new hn (extends_refl _) (i := 0) (by simp)
  simp only [List.getElem_cons_zero, Nat.add_zero] at a0
  refine ⟨hx, formShape_of_forms hx fun h hh => Or.inl (by simpa [boxStep, Record.pushExprs_forms] using hh),
    show Record.MapShape Cat c _ r.exprs.length from .one a0 trivial, fun Rf hR _ => bCritOK_of_none hn hR ?_⟩
  intro e he
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl <;> simp [ENode.BCritical]

/-- **A cup as its own map.** -/
theorem bNew_cupStep (p : ℕ) (r : Record) : BNew Cat leg K Dc Bc Lc c r (cupStep p r) := by
  have hn : (r.pushExprs [.cup p, .cup p]).exprs = r.exprs ++ [.cup p, .cup p] := Record.pushExprs_exprs _ _
  have hx : r.Extends (r.pushExprs [.cup p, .cup p]) := ⟨⟨[], by simp [Record.pushExprs_program]⟩, ⟨_, hn⟩⟩
  have a0 := at_new hn (extends_refl _) (i := 0) (by simp)
  simp only [List.getElem_cons_zero, Nat.add_zero] at a0
  refine ⟨hx, formShape_of_forms hx fun h hh => Or.inl (by simpa [cupStep, Record.pushExprs_forms] using hh),
    show Record.MapShape Cat c _ r.exprs.length from .one a0 trivial, fun Rf hR _ => bCritOK_of_none hn hR ?_⟩
  intro e he
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl <;> simp [ENode.BCritical]

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The juxtaposition of two nodes with their forms**, by the gathering map: the map of the new form is a fixed
scalar times a composite, and the composite is checked when the maps of the two forms have the shape. -/
theorem juxtStep_core (hD : 2 + 2 * c ≤ Dc) (hB : 2 + 2 * c ≤ Bc) (hL : 2 * c ≤ Lc) (f₁ : BVForm)
    (rf : Record × BVForm) :
    rf.1.Extends (juxtStep banks base₀ ops f₁ rf).1 ∧
      (Record.FormShape Cat c rf.1 → Record.FormShape Cat c (juxtStep banks base₀ ops f₁ rf).1) ∧
      Record.MapShape Cat c (juxtStep banks base₀ ops f₁ rf).1 (juxtStep banks base₀ ops f₁ rf).2.map ∧
      ∀ Rf, (juxtStep banks base₀ ops f₁ rf).1.Extends Rf → Record.MapShape Cat c Rf f₁.map →
        Record.MapShape Cat c Rf rf.2.map → BCritOK Cat leg K Dc Bc Lc Rf rf.1 (juxtStep banks base₀ ops f₁ rf).1 := by
  set f₂ := rf.2
  set gR := ops.gatherR f₁.right f₁.left f₂.right f₂.left
  set gL := ops.gatherL f₁.right f₁.left f₂.right f₂.left
  set new : List ENode := [.fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left) (bankNodes banks base₀ gR gL)
      (bankNodes banks base₀ f₁.right f₁.left ++ bankNodes banks base₀ f₂.right f₂.left)] ++
    juxtNodes (rf.1.exprs.length + 1) f₁ f₂ rf.1.exprs.length (ops.gatherConst f₁.right f₁.left f₂.right f₂.left)
  have hn : (juxtStep banks base₀ ops f₁ rf).1.exprs = rf.1.exprs ++ new := by
    simp [juxtStep, Record.pushExprs_exprs, Record.pushExpr, new, f₂, gR, gL]
  have hp : (juxtStep banks base₀ ops f₁ rf).1.program = rf.1.program := by
    simp [juxtStep, Record.pushExprs_program, Record.pushExpr]
  have hfo : (juxtStep banks base₀ ops f₁ rf).1.forms = rf.1.forms := by
    simp [juxtStep, Record.pushExprs_forms, Record.pushExpr]
  have hf : (juxtStep banks base₀ ops f₁ rf).2 = ⟨rf.1.exprs.length + 4, gR, gL, rf.1.exprs.length + 3⟩ := by
    simp [juxtStep, Record.pushExpr, gR, gL, f₂]
  have hx : rf.1.Extends (juxtStep banks base₀ ops f₁ rf).1 := ⟨⟨[], by simp [hp]⟩, ⟨_, hn⟩⟩
  set g := rf.1.exprs.length
  refine ⟨hx, formShape_of_forms hx fun h hh => Or.inl (by rw [hfo] at hh; exact hh), ?_, fun Rf hR h₁ h₂ => ?_⟩
  · have a2 := at_new hn (extends_refl _) (i := 2) (by simp [new, juxtNodes])
    have a3 := at_new hn (extends_refl _) (i := 3) (by simp [new, juxtNodes])
    simp only [new, juxtNodes, List.cons_append, List.nil_append, List.getElem_cons_succ,
      List.getElem_cons_zero] at a2 a3
    rw [hf]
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
    · exact bodyOK_mcomp_mtensor hD hB hL a2 a1 h₁ h₂ hlt
    · exact absurd hce (by simp [new, juxtNodes, ENode.BCritical])
    · exact absurd hce (by simp [new, juxtNodes, ENode.BCritical])

omit ops in
/-- Two steps that write forms, one after the other: the second form is kept. -/
theorem BNew.seq {r₀ : Record} {a b : Record × BVForm} (ha : BNew Cat leg K Dc Bc Lc c r₀ a)
    (hb : BNew Cat leg K Dc Bc Lc c a.1 b) : BNew Cat leg K Dc Bc Lc c r₀ b := by
  refine ⟨extends_trans ha.ext hb.ext, fun hF => hb.forms (ha.forms hF), hb.map, fun Rf hR hF => ?_⟩
  exact bCritOK_trans hb.ext.length_le (ha.step Rf (extends_trans hb.ext hR) hF) (hb.step Rf hR (ha.forms hF))

variable (hD : 2 + 2 * c ≤ Dc) (hB : 2 + 2 * c ≤ Bc) (hL : 2 * c ≤ Lc)
include hD hB hL

/-- A juxtaposition of a node with its form after a step that writes a form. -/
theorem bNew_juxt {r₀ : Record} {a : Record × BVForm} (ha : BNew Cat leg K Dc Bc Lc c r₀ a) {b : Record × BVForm}
    (hb : BNew Cat leg K Dc Bc Lc c a.1 b) : BNew Cat leg K Dc Bc Lc c r₀ (juxtStep banks base₀ ops a.2 b) := by
  have hab := ha.seq hb
  obtain ⟨hx, hfo, hm, hst⟩ := juxtStep_core (Cat := Cat) (leg := leg) banks base₀ ops hD hB hL a.2 b
  refine ⟨extends_trans hab.ext hx, fun hF => hfo (hab.forms hF), hm, fun Rf hR hF => ?_⟩
  have hR' := extends_trans hx hR
  exact bCritOK_trans hx.length_le (hab.step Rf hR' hF)
    (hst Rf hR ((ha.map.extend hb.ext).extend hR') (hb.map.extend hR'))

/-- The juxtaposition with a node with its form written first. -/
theorem pBGrow_juxt {rf b : Record × BVForm} (hb : BNew Cat leg K Dc Bc Lc c rf.1 b) :
    PBGrow Cat leg K Dc Bc Lc c rf (juxtStep banks base₀ ops rf.2 b) := by
  obtain ⟨hx, hfo, hm, hst⟩ := juxtStep_core (Cat := Cat) (leg := leg) banks base₀ ops hD hB hL rf.2 b
  refine ⟨extends_trans hb.ext hx, fun hF => hfo (hb.forms hF), fun _ => hm, fun Rf hR hF hm₀ => ?_⟩
  have hR' := extends_trans hx hR
  exact bCritOK_trans hx.length_le (hb.step Rf hR' hF)
    (hst Rf hR ((hm₀.extend hb.ext).extend hR') (hb.map.extend hR'))

end Build

end SymPlGH.Paper.Section14Composite
