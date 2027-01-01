module

public import SymPlGH.Problem.Marked.MarkedTriangleBank
public import SymPlGH.Problem.Marked.MarkedFinTemplate
public import SymPlGH.Problem.Native.NativeNeutralSeries

/-!
# A native neutral return as a literal marked chord template

Number its private vertices and edge occurrences once. Encode the
mark word on the declared shore, and retain both neutral terminals.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeNeutralReturn

open PlanarHom PlanarHom.TwoTerminal
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FixedGadgetNetwork PlanarHom.EdgeSubstitution PlanarHom.PrescribedDomains
open PlanarHom.FixedRealRootRestrictions.Bipartite (domains)
open PlanarHom.TypedGadgetAppend (coloredNaturalTag coloredNaturalTag_zero coloredNaturalTag_one)
open scoped Classical BigOperators Matrix

set_option backward.isDefEq.respectTransparency false

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
variable (g : NativeNeutralReturn P R side)

private abbrev fields (P : Presentation l r) := P.leftFields.length + P.rightFields.length
abbrev NativeNeutralMarkedTemplate.p := @Fintype.card g.Private g.privateFinite
open NativeNeutralMarkedTemplate
private abbrev e := @Fintype.card g.Edges g.edgeFinite
abbrev NativeNeutralMarkedTemplate.pv : g.Private ≃ Fin (p g) := @Fintype.equivFin g.Private g.privateFinite
private abbrev pe : g.Edges ≃ Fin (e g) := @Fintype.equivFin g.Edges g.edgeFinite

def privateTag (i : Fin (p g)) : Fin 2 :=
  boolShoreTag (!g.typed.side (.inr ((pv g).symm i)))

private def privateWord (i : Fin (p g)) : List (Fin (fields P)) :=
  let old := (pv g).symm i
  if g.typed.side (.inr old) then (g.left old).map (Fin.castAdd P.rightFields.length)
  else (g.right old).map (Fin.natAdd P.leftFields.length)

/-- The tag of a vertex of the marked template. -/
def markedTemplateTag : ℕ → Fin 2 :=
  coloredNaturalTag (boolShoreTag (!side)) (boolShoreTag (!side)) (privateTag g)

/-- The first boundary vertex of the marked template is tagged with the opposite shore. -/
@[simp] theorem markedTemplateTag_left : g.markedTemplateTag 0 = boolShoreTag (!side) :=
  coloredNaturalTag_zero _ _ _

/-- The second boundary vertex of the marked template is tagged with the opposite shore. -/
@[simp] theorem markedTemplateTag_right : g.markedTemplateTag 1 = boolShoreTag (!side) :=
  coloredNaturalTag_one _ _ _

def encodedColour : Fin r ⊕ Fin l ≃ Fin (l+r) :=
  (Equiv.sumComm (Fin r) (Fin l)).trans finSumFinEquiv

private theorem privateWeight_read (i : Fin (p g)) (c : Fin r ⊕ Fin l) :
    let U := extendedUnaries P.fieldUnary (domains colourSide)
    let old := (pv g).symm i
    (((g.privateWord i).map (fun mark => U (Fin.castAdd 2 mark) (encodedColour c))).prod) *
      U (Fin.natAdd (fields P) (g.privateTag i)) (encodedColour c) =
      if sumColourShore c = g.typed.side (.inr old) then
        ShoreTyped.privateMarkWeight P g.left g.right old c else 0 := by
  let old := (pv g).symm i
  have bitLeft (a : Fin l) : encodedColour (Sum.inr a : Fin r ⊕ Fin l) = Fin.castAdd r a := rfl
  have bitRight (b : Fin r) : encodedColour (Sum.inl b : Fin r ⊕ Fin l) = Fin.natAdd l b := rfl
  dsimp only
  cases left : g.typed.side (.inr old) <;> cases c <;>
    simp [privateWord, privateTag, ← show old = (pv g).symm i from rfl, left,
      extendedUnaries, indicator, domains, bitLeft, bitRight, boolShoreTag,
      sumColourShore, ShoreTyped.privateMarkWeight, List.map_map] <;>
    simp only [Function.comp_def, Presentation.fieldUnary_right, Presentation.fieldUnary_left] <;> rfl

/-- Numbering the old return's physical boundary colour in the
combined two-sorted carrier. -/
def markedColour (side : Bool) (x : Colours r l side) : Fin (l+r) := encodedColour (colour side x)

theorem left_colour_read (a : domains (colourSide : Fin (l+r) → Bool) (0 : Fin 2)) :
    ∃ x : Fin l, a.val = Fin.castAdd r x := by
  obtain ⟨z,eq⟩ := finSumFinEquiv.surjective a.val
  rcases z with x | y
  · exact ⟨x,eq.symm⟩
  · have h := a.property
    rw [← eq] at h
    simp [domains] at h

/-- The exact numbering of the marked language's left physical domain. -/
def markedLeftColourEquiv (l r : ℕ) :
    Fin l ≃ domains (colourSide : Fin (l+r) → Bool) (0 : Fin 2) :=
  Equiv.ofBijective (fun i => ⟨Fin.castAdd r i, by simp [domains]⟩)
    ⟨fun a b same => Fin.castAdd_injective _ _ (congrArg Subtype.val same),
      fun a => by
        obtain ⟨i,eq⟩ := left_colour_read a
        exact ⟨i,Subtype.ext eq.symm⟩⟩

/-- Left colours are numbered first. -/
@[simp] theorem markedLeftColourEquiv_val (i : Fin l) :
    (markedLeftColourEquiv l r i).val = Fin.castAdd r i := rfl

/-- The numbered physical colours of either shore are exactly the
colours admitted by its marked template tag. -/
def markedColourEquiv (l r : ℕ) (side : Bool) :
    Colours r l side ≃ domains (colourSide : Fin (l+r) → Bool) (boolShoreTag (!side)) := by
  cases side
  · refine Equiv.ofBijective (fun i : Fin r => ⟨Fin.natAdd l i,by simp [domains,boolShoreTag]⟩) ?_
    refine ⟨fun a b same => Fin.natAdd_injective _ _ (congrArg Subtype.val same),?_⟩
    intro a
    obtain ⟨z,eq⟩ := finSumFinEquiv.surjective a.val
    rcases z with z | z
    · have bad := a.property
      rw [← eq] at bad
      simp [domains,boolShoreTag] at bad
    · exact ⟨z,Subtype.ext eq⟩
  · exact markedLeftColourEquiv l r

/-- The marked colour equivalence sends a colour to its marked colour. -/
@[simp] theorem markedColourEquiv_val (side : Bool) (i : Colours r l side) :
    (markedColourEquiv l r side i).val = markedColour side i := by
  cases side <;> rfl

end SymPlGH.TwoSorted.NativeNeutralReturn
