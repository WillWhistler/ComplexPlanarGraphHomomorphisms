module

public import SymPlGH.Evaluation.Odd.Chains.ChainPassage

/-!
# The structure maps of the descended probe and the chain are actual (Lemma 15.16)

See Lemma 15.16 (actual opened maps: an opened map is actual when it is a composite of
openings of actual maps with their adjoints; the passages are actual unitaries).

Every map built in Chains/ (the product and unit of `P`, the seed gauge, `b`, the corner passage, the
chain `R` and its genuine mate) is a composite of whiskerings, adjoints and coherence isomorphisms
of the inputs, so it is actual once the inputs are (`mulProgram_actual`, `unitP_actual`,
`gauge_actual`, `b_actual`, `cornerPass_actual`, `chain_actual`, `chainMate_actual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- Inverse associators are actual. -/
theorem actual_assocInv (act : ActualClass d) (X Y Z : C) : (α_ X Y Z).inv ∈ act.actual := by
  rw [← d.adjoint_associator]; exact act.adjoint_mem (act.associator_mem _ _ _)

/-- Inverse left unitors are actual. -/
theorem actual_leftUnitorInv (act : ActualClass d) (X : C) : (λ_ X).inv ∈ act.actual := by
  rw [← d.adjoint_leftUnitor]; exact act.adjoint_mem (act.leftUnitor_mem _)

/-- Inverse right unitors are actual. -/
theorem actual_rightUnitorInv (act : ActualClass d) (X : C) : (ρ_ X).inv ∈ act.actual := by
  rw [← d.adjoint_rightUnitor]; exact act.adjoint_mem (act.rightUnitor_mem _)

/-- Close a goal `f ∈ act.actual` for a composite of whiskerings, adjoints and coherence
isomorphisms of maps whose membership is in the context. -/
macro "actual_close " a:term : tactic =>
  `(tactic| repeat (first
    | assumption
    | exact ($a).id_mem _
    | exact ($a).associator_mem _ _ _
    | exact actual_assocInv $a _ _ _
    | exact ($a).leftUnitor_mem _
    | exact actual_leftUnitorInv $a _
    | exact ($a).rightUnitor_mem _
    | exact actual_rightUnitorInv $a _
    | apply ($a).comp_mem
    | apply ($a).whiskerLeft_mem
    | apply ($a).whiskerRight_mem
    | apply ($a).adjoint_mem))

namespace EndAlgebra

namespace FrobeniusProbe

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} {X : A.FrobeniusProbe hl hs}
  (act : ActualClass d)

/-- The map `chiL` of the descended probe is actual when its inputs are. -/
theorem chiL_actual (hc : X.c.map ∈ act.actual) (hev : A.ev ∈ act.actual)
    (hι : X.ι ∈ act.actual) : X.chiL ∈ act.actual := by
  unfold chiL chi descentAction ιT
  simp only [T1, DaggerModule.transport, DaggerModule.transportAct, wireModule, wireAct]
  actual_close act

/-- The multiplication of the descended probe is actual when its inputs are. -/
theorem mulProgram_actual (hc : X.c.map ∈ act.actual) (hev : A.ev ∈ act.actual)
    (hι : X.ι ∈ act.actual) (hm : X.DF.mul ∈ act.actual) : X.mulP ∈ act.actual := by
  have hχ := chiL_actual act hc hev hι
  unfold mulP cancel
  rw [mulPhi_eq]
  unfold mulPhiL
  actual_close act

/-- The unit of the descended probe is actual when its inputs are. -/
theorem unitP_actual (hc : X.c.map ∈ act.actual) (hev : A.ev ∈ act.actual)
    (hι : X.ι ∈ act.actual) (hu : X.DF.unit ∈ act.actual) : X.unitP ∈ act.actual := by
  have hχ := chiL_actual act hc hev hι
  unfold unitP cancel
  rw [unitPhi_eq]
  unfold unitPhiL
  actual_close act

variable {G : X.SeedData} {Rd : X.RightActionData}

/-- The gauge is actual when its inputs are. -/
theorem gauge_actual (hc : X.c.map ∈ act.actual) (hev : A.ev ∈ act.actual)
    (hι : X.ι ∈ act.actual) (hv : G.v ∈ act.actual) : G.gauge ∈ act.actual := by
  have hχ := chiL_actual act hc hev hι
  unfold SeedData.gauge
  actual_close act

/-- The corner passage is actual when its building maps are. -/
theorem cornerPass_actual (hc : X.c.map ∈ act.actual) (hev : A.ev ∈ act.actual)
    (hι : X.ι ∈ act.actual) (hv : G.v ∈ act.actual) : G.cornerPass ∈ act.actual := by
  have hχ := chiL_actual act hc hev hι
  have hg := gauge_actual act hc hev hι hv
  unfold SeedData.cornerPass
  actual_close act

/-- The comparison `b` is actual when its building maps are. -/
theorem b_actual (hc : X.c.map ∈ act.actual) (hev : A.ev ∈ act.actual)
    (hι : X.ι ∈ act.actual) (hr : Rd.r ∈ act.actual) (hφ : Rd.φ ∈ act.actual)
    (hNu : Rd.N.unit ∈ act.actual) : Rd.b ∈ act.actual := by
  have hχ := chiL_actual act hc hev hι
  unfold RightActionData.b RightMorita.cancel RightActionData.psi
  actual_close act

namespace ChainSquares

variable {Wi : WireData d} (CS : ChainSquares G Rd Wi)

/-- The chain is actual when all its building maps are actual (Lemma 15.16). -/
theorem chain_actual (hc : X.c.map ∈ act.actual) (hev : A.ev ∈ act.actual)
    (hι : X.ι ∈ act.actual) (hv : G.v ∈ act.actual) (hr : Rd.r ∈ act.actual)
    (hφ : Rd.φ ∈ act.actual) (hNu : Rd.N.unit ∈ act.actual) (hW : CS.ι ∈ act.actual) :
    CS.chain ∈ act.actual := by
  have hb := b_actual act hc hev hι hr hφ hNu (Rd := Rd)
  have hx := cornerPass_actual act hc hev hι hv (G := G)
  unfold chain chainMap restrictSplit chainPass pass2
  actual_close act

/-- The mate of the chain is actual when its building maps, cup and cap are actual. -/
theorem chainMate_actual (hc : X.c.map ∈ act.actual) (hev : A.ev ∈ act.actual)
    (hι : X.ι ∈ act.actual) (hv : G.v ∈ act.actual) (hr : Rd.r ∈ act.actual)
    (hφ : Rd.φ ∈ act.actual) (hNu : Rd.N.unit ∈ act.actual) (hW : CS.ι ∈ act.actual)
    (hcup : Wi.cup ∈ act.actual) (hcap : Wi.cap ∈ act.actual) :
    wireMate (d := d) Wi.cup Wi.cap CS.chain ∈ act.actual := by
  have hR := CS.chain_actual act hc hev hι hv hr hφ hNu hW
  unfold wireMate
  actual_close act

end ChainSquares

end FrobeniusProbe

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
