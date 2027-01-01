module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreCode

/-!
# The label support of the readers in the fibre

See Lemma 17.27.

A reader `rd : y → κ ⊗ y` of a letter `y` has **label support** `σ` (`ReaderSupport`) when its fibre
block at the outer labels `(a, c)`, paired with the opened point `t` at the left label, vanishes
unless `c = σ t a`: the tag `t` reads the transition from `a` to `σ t a`.

A field line has fibre only between its left label `τ(b)` and its right label `b` (`line_fibre_empty`,
`line_fibre_card`), which fixes the propagation of labels across plain roles.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Ordinary

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {D : ℕ}

/-- **The label support of a reader** (Section 17): the fibre of the reader at the outer
labels `(a, c)`, read at the opened point `t` of the code leg, vanishes unless `c = σ t a`. -/
def ReaderSupport (C : CodeFibre Φ D) {y : ι}
    (rd : F.homSpan (.letter (some y)) (.tensor codeLetter (.letter (some y)))) (σ : Fin D → J₀ → J₀) :
    Prop :=
  ∀ (t : Fin D) (a c : J₀), c ≠ σ t a → ∀ v w : Φ.Idx (.letter (some y)) a c → ℂ,
    ∑ k, star ((Φ.J codeLetter (.letter (some y)) a c *ᵥ
        relTensorVec (I₁ := fun m => Φ.Idx codeLetter a m) (I₂ := fun m => Φ.Idx (.letter (some y)) m c)
          a (C.pv a t) w) k) * (Φ.map rd a c *ᵥ v) k = 0

end SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
