module

public import SymPlGH.Evaluation.Ordinary.Record.StrandLayout
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerTemplate

@[expose] public section

attribute [local simp] Function.swap

/-!
# Templates of the witness steps

Lemma 17.26 with Lemma 12.7: the code-level versions of the constructions of
`StrandStates`, `StrandCompare` and `StrandLayout` on template entries. Bends and caps use the
identity letter `idLetter`; the mirror of an entry uses the adjoint letter of a matrix and the
conjugate letter of a cup or cap (`mirrorE`), for table letters and tag letters alike. Read at tuples,
every construction is the corresponding construction on strand moves (`inst_*` lemmas).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Strand Matrix

variable {m R D : ℕ} [NeZero R] [NeZero D]
  (idLetter : Fin m) (adjLetter conjLetter : Fin m → Fin m) (adjKind conjKind : Fin R → Fin R)

/-! ## Entries -/

/-- An entry shifted by `k` slots. -/
def shiftE (k : ℕ) (e : TemplateEntry m R) : TemplateEntry m R := ((e.1.1, k + e.1.2.1, e.1.2.2.1, e.1.2.2.2), e.2)

/-- An identity cup at the slot `q`. -/
def idCupE (q : ℕ) : TemplateEntry m R := ((2, q, idLetter, 0), (false, false, 0, 0))

/-- An identity cap at the slot `q`. -/
def idCapE (q : ℕ) : TemplateEntry m R := ((3, q, idLetter, 0), (false, false, 0, 0))

/-- The mirror of an entry. -/
def mirrorE (e : TemplateEntry m R) : TemplateEntry m R :=
  if e.1.1 = 1 then ((1, e.1.2.1, adjLetter e.1.2.2.1, e.1.2.2.2), (e.2.1, e.2.2.1, e.2.2.2.1, adjKind e.2.2.2.2))
  else if e.1.1 = 2 then ((3, e.1.2.1, conjLetter e.1.2.2.1, e.1.2.2.2), (e.2.1, e.2.2.1, e.2.2.2.1, conjKind e.2.2.2.2))
  else if e.1.1 = 3 then ((2, e.1.2.1, conjLetter e.1.2.2.1, e.1.2.2.2), (e.2.1, e.2.2.1, e.2.2.2.1, conjKind e.2.2.2.2))
  else e

/-! ## Templates -/

variable (S : List (TemplateEntry m R))

/-- The mirror of a template. -/
def mirrorT : List (TemplateEntry m R) := (S.map (mirrorE adjLetter conjLetter adjKind conjKind)).reverse

/-- `k` nested identity cups. -/
def cupsAtT (q k : ℕ) : List (TemplateEntry m R) := (List.range k).map fun i => idCupE idLetter (q + i)

/-- `k` identity caps. -/
def capsDownT (q k : ℕ) : List (TemplateEntry m R) := (List.range k).map fun i => idCapE idLetter (q - 1 - i)

/-- **The test template**: the state and its mirror. -/
def testT : List (TemplateEntry m R) := S ++ mirrorT adjLetter conjLetter adjKind conjKind S

/-! ## Reading templates at tuples -/

variable {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] (Tab : Fin m → Matrix (Fin sd) (Fin sd) K)
  (tagLetter : Fin R → Fin D → Fin m)

/-! ## Templates read at tuples -/

/-! ## Widths of templates -/

/-- The width after an entry. -/
def widthAfterE (e : TemplateEntry m R) (n : ℕ) : ℕ :=
  if e.1.1 = 2 then n + 2 else if e.1.1 = 3 then n - 2 else n

/-- The width after a template. -/
def widthOutT : List (TemplateEntry m R) → ℕ → ℕ
  | [], n => n
  | e :: S, n => widthOutT S (widthAfterE e n)

/-! ## The layout of the layers on templates -/

/-- A layer of templates: position, number of input slots, entries. -/
abbrev LayerT (m R : ℕ) := ℕ × ℕ × List (TemplateEntry m R)

/-- The bent template of a layer. -/
def bentT (ℓ : LayerT m R) : List (TemplateEntry m R) := cupsAtT idLetter 0 ℓ.2.1 ++ ℓ.2.2.map (shiftE ℓ.2.1)

/-- The template of inserted templates. -/
def blocksT (bs : List (ℕ × List (TemplateEntry m R))) : List (TemplateEntry m R) :=
  bs.flatMap fun b => b.2.map (shiftE b.1)

/-- `liftBlocks` on templates. -/
def liftBlocksT (k2 : ℕ) : ℕ → List (ℕ × List (TemplateEntry m R)) → List (ℕ × List (TemplateEntry m R)) × ℕ
  | o, [] => ([], o)
  | o, (q, B) :: R =>
      if q ≤ o then ((q, B) :: (liftBlocksT k2 (o + widthOutT B 0) R).1, (liftBlocksT k2 (o + widthOutT B 0) R).2)
      else ((q + k2, B) :: (liftBlocksT k2 o R).1, (liftBlocksT k2 o R).2)

/-- `startBlocks` on templates. -/
def startBlocksT : List (LayerT m R) → List (ℕ × List (TemplateEntry m R))
  | [] => []
  | ℓ :: rest => (ℓ.1 + ℓ.2.1, bentT idLetter ℓ) :: (liftBlocksT (2 * ℓ.2.1) ℓ.1 (startBlocksT rest)).1

/-- `capsProg` on templates. -/
def capsT : List (LayerT m R) → List (TemplateEntry m R)
  | [] => []
  | ℓ :: rest => capsDownT idLetter ((liftBlocksT (2 * ℓ.2.1) ℓ.1 (startBlocksT idLetter rest)).2 + ℓ.2.1) ℓ.2.1 ++ capsT rest

end SymPlGH.Evaluation.Ordinary.TypedRecord
