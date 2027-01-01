module

public import SymPlGH.Evaluation.Ordinary.LabelledFibre

/-!
# The opened points of the code letter in the fibre

See Lemmas 17.27 and 17.24.

In the fibre the code letter is neutral: its fibre lies on the diagonal of the labels
(`CodeFibre.neutral`), and its opened points at every label form an orthonormal basis of the
diagonal fibre (`CodeFibre.pv`). The passages of the code past a letter and past the code are
**literal at the opened points** (`CrossKYLiteral`, `CrossKKLiteral`): a point at the left label goes
to the point of the same index at the right label. The opened points are grouplike: the copy sends a
point to two copies of it and the counit sends it to one (`CopyLiteral`, `CounitLiteral`). In the opening the codes are central and their
passages are the braiding (Section 17); naturality of the braiding at the opened points gives these
identities. `CodeFibreLiteral` is the existence of such opened points: the fibre fact the reading
family uses in place of literal crossings in host coordinates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Ordinary

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- The code letter. -/
abbrev codeLetter : Word (Option ι) := .letter none

/-- **The code letter in the fibre**: its fibre lies on the diagonal of the labels, and at every label
the `D` opened points form an orthonormal basis of it, given as vectors of the fibre coordinates. -/
structure CodeFibre (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (D : ℕ) where
  /-- The fibre of the code letter vanishes off the diagonal. -/
  neutral : ∀ a b : J₀, a ≠ b → IsEmpty (Φ.Idx codeLetter a b)
  /-- The opened points at every label. -/
  pv : ∀ a : J₀, Fin D → Φ.Idx codeLetter a a → ℂ
  /-- The opened points are orthonormal. -/
  pv_orthonormal : ∀ (a : J₀) (i j : Fin D),
    ∑ k, star (pv a i k) * pv a j k = if i = j then 1 else 0
  /-- The opened points span the fibre of the code letter. -/
  pv_card : ∀ a : J₀, Fintype.card (Φ.Idx codeLetter a a) = D

variable {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {D : ℕ}

/-- **The passage of the code past a letter is literal at the opened points**: the point `i` at the
left label `a` goes to the point `i` at the right label `c`, the letter's vector unchanged. -/
def CrossKYLiteral (C : CodeFibre Φ D) (y : ι)
    (g : F.homSpan (.tensor codeLetter (.letter (some y))) (.tensor (.letter (some y)) codeLetter)) : Prop :=
  ∀ (a c : J₀) (i : Fin D) (v : Φ.Idx (.letter (some y)) a c → ℂ),
    Φ.map g a c *ᵥ (Φ.J codeLetter (.letter (some y)) a c *ᵥ
        relTensorVec (I₁ := fun m => Φ.Idx codeLetter a m) (I₂ := fun m => Φ.Idx (.letter (some y)) m c)
          a (C.pv a i) v) =
      Φ.J (.letter (some y)) codeLetter a c *ᵥ
        relTensorVec (I₁ := fun m => Φ.Idx (.letter (some y)) a m) (I₂ := fun m => Φ.Idx codeLetter m c)
          c v (C.pv c i)

/-- **The passage of the code past the code is literal at the opened points.** -/
def CrossKKLiteral (C : CodeFibre Φ D)
    (g : F.homSpan (.tensor codeLetter codeLetter) (.tensor codeLetter codeLetter)) : Prop :=
  ∀ (a : J₀) (i j : Fin D),
    Φ.map g a a *ᵥ (Φ.J codeLetter codeLetter a a *ᵥ
        relTensorVec (I₁ := fun m => Φ.Idx codeLetter a m) (I₂ := fun m => Φ.Idx codeLetter m a)
          a (C.pv a i) (C.pv a j)) =
      Φ.J codeLetter codeLetter a a *ᵥ
        relTensorVec (I₁ := fun m => Φ.Idx codeLetter a m) (I₂ := fun m => Φ.Idx codeLetter m a)
          a (C.pv a j) (C.pv a i)

/-- **The copy of the code is literal at the opened points**: it sends the point `i` to the point `i`
on both copies. -/
def CopyLiteral (C : CodeFibre Φ D) (g : F.homSpan codeLetter (.tensor codeLetter codeLetter)) : Prop :=
  ∀ (a : J₀) (i : Fin D),
    Φ.map g a a *ᵥ C.pv a i =
      Φ.J codeLetter codeLetter a a *ᵥ
        relTensorVec (I₁ := fun m => Φ.Idx codeLetter a m) (I₂ := fun m => Φ.Idx codeLetter m a)
          a (C.pv a i) (C.pv a i)

/-- **The counit of the code is one at every opened point.** -/
def CounitLiteral (C : CodeFibre Φ D) (g : F.homSpan codeLetter .empty) : Prop :=
  ∀ (a : J₀) (i : Fin D), Φ.map g a a *ᵥ C.pv a i = Pi.single (Φ.unitPt a) 1

end SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
