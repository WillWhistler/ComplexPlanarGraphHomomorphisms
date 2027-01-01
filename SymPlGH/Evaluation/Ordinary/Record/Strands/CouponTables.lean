module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.TemplateRefs
public import SymPlGH.Evaluation.Ordinary.Record.FlattenTaggedStrands
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerTemplate

/-!
# Coupon programs at configurations and the value of an instantiated template

Lemma 17.27: every letter is drawn as several strands (`s a` of them), the local
array of a coupon at the propagated labels is read in transported frames and depends only on the
transitions of its incident wires, i.e. on its configuration of reader tags. The coupon `c` is
given by a program of local entries (`couponL c`), the same moves at every configuration with
letters and shifts read from the table `tab`; at a configuration `τ` it is the strand program
`progAt c τ`. Its ribbon form at every configuration (`RibbonFormAt`) says that the padded array
`matAt c τ` of the coupon at `τ` is the kernel of that program on the strands of its words.

`refMove`, `refTemplateValue`: the moves and the strand value of a template with references at two
tuples of tags; this is the value of a template read at tags.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement
open Strand

variable {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] {m R D : ℕ} [NeZero R] [NeZero D]
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) K) (tab : Fin R → Config D → Fin m × ZMod 2)

/-- The move with parity shift of a local entry at a configuration. -/
def localMove (τ : Config D) (e : LocalEntry m R) : Move K sd × ZMod 2 := codeMove Tab (instLocal tab τ e)

/-- The move of a template entry with references at two tuples. -/
def refMove (z : List (Fin D) × List (Fin D)) (e : RefEntry m R) : Move K sd := (codeMove Tab (instantiateRef tab z e)).1

/-- **The value of a template with references at two tuples of tags.** -/
def refTemplateValue (par : Fin sd → ZMod 2) (z : List (Fin D) × List (Fin D)) (P : List (RefEntry m R)) : K :=
  Strand.value par (P.map (refMove Tab tab z))

section Tables

variable {n : ℕ} (s : Fin n → ℕ) {S : CouponSignature n} (couponL : Fin S.coupons → List (LocalEntry m R))

/-- **The strand program of a coupon at a configuration.** -/
def progAt (c : Fin S.coupons) (τ : Config D) : List (Move K sd × ZMod 2) :=
  (couponL c).map (localMove Tab tab τ)

/-- **Homogeneity at every configuration.** -/
def HomogAt (par : Fin sd → ZMod 2) : Prop :=
  ∀ c τ, ∀ μ ∈ progAt Tab tab couponL c τ, MoveHomog par μ

end Tables

end SymPlGH.Evaluation.Ordinary.TypedRecord
