module

public import SymPlGH.Problem.Native.NativeOwnerPaidExpansion
public import SymPlGH.Problem.Native.NativeClosedRootTransparency
public import SymPlGH.Problem.OwnerRecipeFieldRead

/-!
# Paid ordered COPY contraction of a detached root

A fringe contributes its literal input word once. The COPY
tree groups the decoders in contour order, using only their
opposite squares. The original counit closes that same map.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedOwnerCut

open SymPlGH SymPlGH.PhysicalPassage SymPlGH.FixedReference
open CategoryTheory MonoidalCategory ExactPairing
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}

local notation "E" => MarkedOwnerCut.Category R embed

/-- One paid decoder on the old root, with the passage of its
whole word and its opposite decoder square. -/
structure PaidRootDecoder {A H : MarkedOwnerCut.Category R embed}
    (root : Passages (fun _ => H) A) (out : PaidObject A) where
  word : E
  wordCut : PaidObject word
  opposite : Passages (fun _ => H) word
  decoder : word ⟶ A
  paid : wordCut.Pay out decoder
  square : Natural opposite root decoder

namespace PaidRootDecoder

variable {A H : MarkedOwnerCut.Category R embed} {root : Passages (fun _ => H) A} {out : PaidObject A}

/-- The empty fringe uses the original COPY unit and its unit
flip at the opposite host. -/
def empty (eta : 𝟙_ E ⟶ A) (pay : PaidObject.empty.Pay out eta)
    (flip : Natural (unit (fun _ => H)) root eta) : PaidRootDecoder root out :=
  ⟨𝟙_ E,PaidObject.empty,unit (fun _ => H),eta,pay,flip⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Join two old words without changing their order. Their
decoder squares tensor before applying the one physical COPY. -/
def join (mul : A ⊗ A ⟶ A) (pay : (out.tensor out).Pay out mul)
    (slide : Natural (PhysicalPassage.pair root root) root mul) (a b : PaidRootDecoder root out) :
    PaidRootDecoder root out where
  word := a.word ⊗ b.word
  wordCut := a.wordCut.tensor b.wordCut
  opposite := PhysicalPassage.pair a.opposite b.opposite
  decoder := (a.decoder ⊗ₘ b.decoder) ≫ mul
  paid := (a.paid.tensor b.paid).comp pay
  square := natural_comp (natural_tensor a.square b.square) slide

/-- Read the contiguous old fringe word with its given order
of original coupon occurrences. -/
def group (base : PaidRootDecoder root out) (mul : A ⊗ A ⟶ A) (pay : (out.tensor out).Pay out mul)
    (slide : Natural (PhysicalPassage.pair root root) root mul) :
    List (PaidRootDecoder root out) → PaidRootDecoder root out
  | [] => base
  | a :: tail => join mul pay slide a (group base mul pay slide tail)

/-- If `eps` makes the root passages natural for the unit, then the decoder followed by `eps` makes
    the opposite passages of the paid root decoder natural for the unit. -/
theorem closedSquare (D : PaidRootDecoder root out) (eps : A ⟶ 𝟙_ E)
    (flip : Natural root (unit (fun _ => H)) eps) :
    Natural D.opposite (unit (fun _ => H)) (D.decoder ≫ eps) :=
  natural_comp D.square flip

end PaidRootDecoder

end SymPlGH.TwoSorted.MarkedOwnerCut
