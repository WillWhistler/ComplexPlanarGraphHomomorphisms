module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedPlainConds
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GradeGauge
public import SymPlGH.Evaluation.Ordinary.Record.Strands.TupleFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ProjectorFamily
public import SymPlGH.Evaluation.Ordinary.Palette.StateLineLeft

/-!
# The fibre facts the blocks read off by keys are built on

At a pair of labels and a transition the frame is fixed by choosing its orthonormal block basis, and a tag is the
grade factor times the centre fibre (Lemma 17.27). The blocks of the atoms read off by keys satisfy their
conditions when the fibre does three things. The families of the tags of every letter are, at every pair of labels,
complete families of orthogonal projections of bounded rank, and on the tagged letters their labels step by the grade
of the tag (`TagFamilies`). A line has one coordinate at each pair of labels
it joins and none elsewhere (`LineDims`): the left-label form of the line field gives it with the right labels of the
lines (`lineDims_of_lineDimLeft`). The entries of the projected families in Kronecker coordinates are images of field
elements (`CoefInclusion`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

/-! ## The families of the tags -/

section Tags

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (R : RegularFibre F J₀)

attribute [local instance] RegularFibre.idxFintype RegularFibre.idxDecEq

/-- **The families of the tags of the letters** (Lemma 17.27): for every letter `y` a family of fibre
matrices indexed by the tags `Gy y` of the letter which at every pair of labels is a complete family of orthogonal
projections of rank at most `M y`; on the tagged letters a projection is supported where the right label is the left
label moved by the grade `grOf y g` of its tag. -/
structure TagFamilies {G : Type} [_root_.Group G] [MulAction G J₀] (Gy : L → Type) [∀ y, Fintype (Gy y)]
    [∀ y, DecidableEq (Gy y)] (Tf : ∀ y, Gy y → ∀ a b, Matrix (R.Idx (.letter y) a b) (R.Idx (.letter y) a b) ℂ)
    (M : L → ℕ) (grOf : ∀ y, Gy y → G) (tagged : L → Prop) : Prop where
  adjoint : ∀ y g a b, (Tf y g a b)ᴴ = Tf y g a b
  idem : ∀ y g a b, Tf y g a b * Tf y g a b = Tf y g a b
  orth : ∀ y g h a b, g ≠ h → Tf y g a b * Tf y h a b = 0
  sum : ∀ y a b, ∑ g, Tf y g a b = 1
  rank : ∀ y g a b, (Tf y g a b).rank ≤ M y
  shift : ∀ y, tagged y → ∀ g a b, Tf y g a b ≠ 0 → b = grOf y g • a

end Tags

/-! ## The lines and the coefficients -/

section Chain

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {d : ℕ} [NeZero d] {Lt : Type} {F : Alphabet Lt} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  (lineR : LineLetter N → Equiv.Perm J₀)
  {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σL : Fin T.letters → Lt) (κ : Lp.K →+* ℂ)
  (Pt Pg : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim Φ σL x)) (Fin (pdim Φ σL x)) ℂ)
  (Fam : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix (Φ.Idx (ofList σL ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList σL ((withReaders T.signature).input a.1)) b c) ℂ)

/-- **The lines have one coordinate at each pair of labels they join** (Lemma 17.27, the line multiplication): a line
`ℓ` from the label `b` has one coordinate at `(b, lineR ℓ b)` and none at the other right labels. -/
def LineDims : Prop :=
  ∀ (ℓ : LineLetter N) (b c : J₀),
    Fintype.card (Φ.Idx (.letter (σL (ρ.letter (CompiledLetter.ofLine ℓ)))) b c) = if c = lineR ℓ b then 1 else 0

/-- **The coefficients of the projected families are field elements** (the field of the record, `extra`): at every
tuple of tags, every entry of the family of an atom between the projectors of its readers (the projectors `Pt` of the
tags, the grade projectors `Pg` at the counit), in Kronecker coordinates at every pair of outer labels, is the image
of an element of the field. -/
def CoefInclusion : Prop :=
  ∀ (a : RefAtom (withReaders T.signature)) (z : List (Fin d)) (b c : J₀)
    (o : WordIdx (pdim Φ σL) ((withReaders T.signature).output a.1))
    (i : WordIdx (pdim Φ σL) ((withReaders T.signature).input a.1)),
    ∃ c', κ c' = (kronAt Φ σL ((withReaders T.signature).output a.1) b c *
      cfgFamily ρ roleOf Φ σL (fun x t => Pt x (z.getD t 0)) (fun x t => Pg x (z.getD t 0)) (Fam z) a b c *
      (kronAt Φ σL ((withReaders T.signature).input a.1) b c)ᴴ) o i

end Chain

section LineLeft

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} (σ' : Fin T.letters → ι)

end LineLeft

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
