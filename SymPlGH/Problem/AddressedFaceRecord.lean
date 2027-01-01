module

public import SymPlGH.Problem.Selected.SelectedFaceRecord

/-!
# Entry queries for an addressed face record

The face carries an ordered list of reader addresses at
each of its stencils. All occurrences use the same global
assignment when they carry the same address. The local
reader turns those values into the selected stencil.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Source SymPlGH.Algorithm.Pfaffian
open PlanarCounting.Statement

variable {Tag Colour Letter : Type}

/-- A face stencil: a tag and a list of addresses. -/
abbrev AddressedFaceStencil (Tag : Type) := Tag × List ℕ

/-- The bit encoding of `AddressedFaceStencil Tag`. -/
abbrev addressedFaceStencilBits (tagBits : BitEncoding Tag) : BitEncoding (AddressedFaceStencil Tag) :=
  prodBitEncoding tagBits (listBitEncoding natBitEncoding)

variable (tagBits : BitEncoding Tag) (colourBits : BitEncoding Colour)
  (letterBits : BitEncoding Letter) (fallback : Colour)
  (select : Program (Tag × List Colour) Letter (prodBitEncoding tagBits (listBitEncoding colourBits)) letterBits)

def faceStencilReader :
    Program (List Colour × AddressedFaceStencil Tag) Letter
      (prodBitEncoding (listBitEncoding colourBits) (addressedFaceStencilBits tagBits)) letterBits := by
  let N := natBitEncoding
  let V := listBitEncoding colourBits
  let rowBits := addressedFaceStencilBits tagBits
  let rows := projectSecond V rowBits
  let tags := (projectFirst tagBits (listBitEncoding N)).comp rows
  let addresses := (projectSecond tagBits (listBitEncoding N)).comp rows
  let read := (selectFramedListGetD colourBits fallback).comp ((projectSecond V N).fanout (projectFirst V N))
  let values := (retainedWordRow read).comp ((projectFirst V rowBits).fanout addresses)
  exact select.comp (tags.fanout values)

@[simp] theorem faceStencilReader_run (assignment : List Colour) (row : AddressedFaceStencil Tag) :
    (faceStencilReader tagBits colourBits letterBits fallback select).run (assignment, row) =
      select.run (row.1, row.2.map fun i => assignment[i]?.getD fallback) := by
  rcases row with ⟨tag, addresses⟩
  simp only [faceStencilReader, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, retainedWordRow_run, selectFramedListGetD_run]

variable (fallbackStencil : AddressedFaceStencil Tag)

variable {Label D : Type} [Fintype D] [DecidableEq D] [Fintype Letter] {width : ℕ}
variable (F : ExactFieldPresentation)
  (chart : (Label → Matrix D D F.K) ≃ₗ[F.K] (Fin width → F.K))
  (letter : Letter → Label → Matrix D D F.K)
  (root : (Fin width → F.K) →ₗ[F.K] F.K)

end SymPlGH.Record
