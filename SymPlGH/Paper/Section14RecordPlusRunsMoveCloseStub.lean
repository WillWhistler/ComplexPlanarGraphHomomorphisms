module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveTransfer
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormStub

/-!
# The removal of a crossing on a leg that ends nowhere, with the closing against it (proof of Lemma 14.8)

When the tree of `x` is a leg that ends nowhere, the crossing `K₀` by the string `Y` of the moved interval stands over
a leg that ends nowhere, its near side read just before its far side in the face of `ra`; the content of that face
reads `Y^∨` at the near side and `Y` at the far side. The normal form removes the crossing (`NormStep.stub`) and the
closing caps `Y^∨` against `Y` (`m2CloseStage`). This file gives the record without the crossing
(`Record.StubAt`): the same program, expressions, forms and contents, the two sides of `K₀` taken out of the
readings, and the crossing out of the trees; and the place of the two sides before the removal (`Record.StubSides`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- **The crossing `K₀` by the node `y`, over a leg that ends nowhere, removed** from `r₀`, giving `r₁`: the
program, the expressions, the forms, the darts and the contents stay; the two sides of `K₀` leave the readings and the
crossing leaves the trees. -/
structure Record.StubAt (r₀ r₁ : Record) (K₀ y : ℕ) : Prop where
  program : r₁.program = r₀.program
  exprs : r₁.exprs = r₀.exprs
  forms : r₁.forms = r₀.forms
  facesLen : r₁.faces.length = r₀.faces.length
  darts : ∀ f, (r₁.faces.getD f ([], [], 0)).1 = (r₀.faces.getD f ([], [], 0)).1
  content : ∀ f, Record.faceContent r₁ f = Record.faceContent r₀ f
  items : ∀ f, (r₁.faces.getD f ([], [], 0)).2.1 =
    (r₀.faces.getD f ([], [], 0)).2.1.map (List.filter fun it => !stubTest K₀ it)
  crossings : Record.crossingItems r₁ = (Record.crossingItems r₀).filter fun c => c.1 != K₀
  readouts : Record.readoutItems r₁ = Record.readoutItems r₀
  invs : ∀ κ, κ ≠ K₀ → (Record.crossingInvs r₁).lookup κ = (Record.crossingInvs r₀).lookup κ
  cross : (K₀, y) ∈ Record.crossingItems r₀
  crossUniq : ∀ p, (K₀, p) ∈ Record.crossingItems r₀ → p = y
  noRead : ∀ p d, (K₀, p, d) ∉ Record.readoutItems r₀
  inv : (Record.crossingInvs r₀).lookup K₀ = some false
  sideNodes : ∀ f, ∀ it ∈ (r₀.faces.getD f ([], [], 0)).2.1.flatten, stubTest K₀ it = true → it.node = y

/-- **The two sides of the crossing `K₀` by `y` in the face of the content `top`**, near then far, after the items
of `c₀` letters of the program: the face of `top` is the only face with that content, its reading is `I₁`, the near
side, the far side, then `I₂`, and no other item of the readings is a side of `K₀`. -/
def Record.StubSides (r₀ : Record) (K₀ y top c₀ : ℕ) : Prop :=
  ∃ f₀ < r₀.faces.length, Record.faceContent r₀ f₀ = top ∧
    (∀ f < r₀.faces.length, Record.faceContent r₀ f = top → f = f₀) ∧
    (∀ f, f ≠ f₀ → ∀ it ∈ (r₀.faces.getD f ([], [], 0)).2.1.flatten, stubTest K₀ it = false) ∧
    ∃ I₁ I₂ : List RItem, Record.faceReading (r₀.faces.getD f₀ ([], [], 0)) =
        I₁ ++ [⟨K₀, some false, y⟩, ⟨K₀, some true, y⟩] ++ I₂ ∧
      (∀ it ∈ I₁ ++ I₂, stubTest K₀ it = false) ∧
      (I₁.map fun it => (r₀.program.word it.node).length).sum = c₀

end SymPlGH.Paper.Section14Record
