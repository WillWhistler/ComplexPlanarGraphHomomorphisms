module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafScratchChain
public import SymPlGH.Paper.Section14RecordMoveShadedLeafFields
public import SymPlGH.Paper.Section14RecordMoveShadedLeafInvFaces
public import SymPlGH.Paper.Section14RecordMoveShadedLeafWReading

/-!
# The pipeline of the shaded doubled leaf, step by step (proof of Lemma 14.23, `Boxes`)

The node with its form that the operation of the shaded doubled leaf carries through its pipeline, named step by step
(`Record.slRf₀` to `Record.slCl`), and the record after the move away from the final digon in these terms
(`shadedLeafOpAt_nonfinal`): its program and its expressions are those of the closings of the removed crossings of the
hub, its forms the other forms with the form of the merged content, and its faces the old faces carried through the
move, with the merged face of `W`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

section Pipeline

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r : Record) (d N : ℕ)

/-- The number of entries of the contour of the closed tree of the leaf that read the block `S_u B` of `W`: the
contour of the tree of the leaf, then the entries of the graft before the block ends. -/
def Record.slCntU : ℕ :=
  (if r.graph.slSide d then (r.slParts d).vy else (r.slParts d).vx).1.2.contour.length +
    (if r.graph.slSide d then ygNearCount (r.slParts d).J (r.slParts d).sL.1
      else if (r.slParts d).sI.1.isSome then 1 else 0)

/-- The block `V` of the closed tree of the leaf: the entries of its contour that read `S_u B`. -/
def Record.slV : List (ℕ × Bool) := (r.slTu₀ d).contour.take (r.slCntU d)

/-- The letters of the rest `S_h ρ A` of `W`. -/
def Record.slNX : ℕ := slLetters r.program ((r.slSegR d ++ r.slRho d ++ r.slA d).map r.slItemFlag)

/-- The start of the pipeline: the content of `W` with its stored form, on the program of the normal forms. -/
def Record.slRf₀ : Record × BVForm := ({ r with program := r.slProgram d }, r.slFormOf (r.slW d).2.2)

/-- The content of `W` rotated by the items after `L d` and by `A`. -/
def Record.slRf₂ : Record × BVForm :=
  slRotItems ops ((r.slA d).map r.slItemFlag) (slRotItems ops ((r.slY₀ d).map r.slItemFlag) (r.slRf₀ d))

/-- The closed tree of the leaf retired into the content of `W` on the wire `N`. -/
def Record.slRf₃ : Record × BVForm :=
  slRetire ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d) (r.slV d) (r.slNX d)
    (some (r.slCfine d))
    (r.slRf₂ ops d)

/-- The content rotated by the white corner of the hub. -/
def Record.slRf₄ : Record × BVForm := slRotItems ops ((r.slSegR d).map r.slItemFlag) (r.slRf₃ ops scale d N)

/-- The entries of the merged face before the normal forms, re-keyed. -/
def Record.slMents₀ : List (List RItem) :=
  (r.slE₁ d :: ((r.slEn d).drop 1).dropLast.dropLast).map fun e => e.map (r.slRR d)

/-- The reading of the merged face before the normal forms. -/
def Record.slReading₀ : List RItem := Record.faceReading (r.slDarts d, r.slMents₀ d, 0)

/-- The closings of the removed crossings of the hub. -/
def Record.slCl : Record × BVForm × List RItem :=
  slStubCloses (r.slStubsH d) (r.slReading₀ d) (r.slRf₄ ops scale d N)

/-- The other stored forms. -/
def Record.slForms₀ : List BVForm := r.forms.filter fun h => decide (h.node ≠ (r.slW d).2.2)

/-- The merged face. -/
def Record.slMerged : List ℕ × List (List RItem) × ℕ :=
  renumberFace (ubKeep r.graph d) (r.slDarts d, r.slMents' d, (r.slCl ops scale d N).2.1.node)

end Pipeline

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The record after the shaded doubled leaf away from the final digon**, in terms of the pipeline. -/
theorem shadedLeafOpAt_nonfinal (ops : KitFormOps K Kt letters bank Gen)
    (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) {r r' : Record} {d : ℕ}
    (h : shadedLeafOpAt ops test scale r d = some r') (hf : r.graph.slFinal d = false) :
    ∃ N, test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N ∧
      r'.program = (r.slCl ops scale d N).1.program ∧ r'.exprs = (r.slCl ops scale d N).1.exprs ∧
      r'.forms = r.slForms₀ d ++ [(r.slCl ops scale d N).2.1] ∧
      r'.faces = r.faces.mapIdx fun i f => if i = faceOf r (r.graph.L d) then r.slMerged ops scale d N
        else r.slFi d f := by
  unfold shadedLeafOpAt at h
  dsimp only at h
  split at h
  · cases h
  · rename_i N hN
    rw [ite_eq_right (by simp [hf])] at h
    cases h
    exact ⟨N, hN, rfl, rfl, rfl, rfl⟩

end SymPlGH.Paper.Section14Record
