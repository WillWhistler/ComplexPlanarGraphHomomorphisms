module

public import SymPlGH.Problem.FramedInitialDecoderLabels
public import SymPlGH.Problem.Initial.InitialDegreeTwoRootRoster
public import SymPlGH.Problem.Public.PublicComputedCheckerboard

/-!
# The original decoder at a selected degree-two centre

The retired root word names its original site. Indexing the
left-then-right label roster at the same address gives its original
mark product on the correct shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured
open SymPlGH.Source.Permutation SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

abbrev InitialDegreeTwoDecoderLabel.Q := D.presentation
open InitialDegreeTwoDecoderLabel
abbrev InitialDegreeTwoDecoderLabel.Local := D.residuePalette
abbrev Input_initialDegreeTwoDecoderLabel := FieldedNonzeroConnectedInput (Local D)
private abbrev old (x : Input_initialDegreeTwoDecoderLabel D) := x.val.val.val.val
private abbrev graph (x : Input_initialDegreeTwoDecoderLabel D) := (old D x).graph
private abbrev map (x : Input_initialDegreeTwoDecoderLabel D) := publicBlockFaceMap (graph D x)
abbrev I_initialDegreeTwoDecoderLabel := fieldedNonzeroConnectedInputBits (Local D)
abbrev N_initialDegreeTwoDecoderLabel := natBitEncoding
abbrev InitialDegreeTwoDecoderLabel.Tag := prodBitEncoding boolBitEncoding N_initialDegreeTwoDecoderLabel
abbrev InitialDegreeTwoDecoderLabel.Tags := listBitEncoding Tag

/-- Put the existing field labels in original site order with
the shore stored beside each label. -/
def framedInitialDecoderTaggedRowsProgram : Program (Input_initialDegreeTwoDecoderLabel D) (List (Bool × ℕ)) (I_initialDegreeTwoDecoderLabel D) Tags := by
  let numbered (n : ℕ) (right : Bool) :=
    mapFramedList (ofFiniteDomain (finBitEncoding n) Tag (fun i => (right,i.val)))
  exact (appendFramedList Tag).comp
    (((numbered (Q D).leftFields.length false).parallel (numbered (Q D).rightFields.length true)).comp
      (framedInitialDecoderLabelsProgram D))

/-- The original combined site number and its shore-tagged decoder
label. The label roster is indexed without renumbering either shore. -/
def framedInitialDegreeTwoDecoderLabelProgram :
    Program (Input_initialDegreeTwoDecoderLabel D) (ℕ × Option (Bool × ℕ)) (I_initialDegreeTwoDecoderLabel D) (prodBitEncoding N_initialDegreeTwoDecoderLabel (optionBitEncoding Tag)) := by
  let centre := (projectFirst Tags (listBitEncoding Tags)).comp
    (fieldedInitialDegreeTwoRootRosterProgram (Local D))
  let marker := (selectFramedListGetD Tag (false,0)).comp ((constant (I_initialDegreeTwoDecoderLabel D) N_initialDegreeTwoDecoderLabel 0).fanout centre)
  let site := (projectSecond boolBitEncoding N_initialDegreeTwoDecoderLabel).comp marker
  exact site.fanout ((selectOptionalFramedList Tag).comp (site.fanout (framedInitialDecoderTaggedRowsProgram D)))

attribute [local irreducible] publicBoundaryDiscMap fieldedInitialDegreeTwoRootRosterProgram

end SymPlGH.Record
