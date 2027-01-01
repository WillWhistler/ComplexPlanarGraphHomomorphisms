module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CouponTables
public import SymPlGH.Evaluation.Ordinary.Record.StrandLayout
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ScalarCaps

@[expose] public section

attribute [local simp] Function.swap

/-!
# Templates of the witness steps, with tag references

Lemma 17.26 with Lemma 12.7: the code-level versions of the constructions of
`StrandStates`, `StrandCompare` and `StrandLayout` on template entries with tag references. Bends
and caps use the identity letter `idLetter`; the mirror of an entry uses the adjoint letter of a
matrix and the conjugate letter of a cup or cap (`mirrorE`), for plain letters and table letters
alike (the tables `adjTab`, `conjTab`). Read at tuples, every construction is the corresponding
construction on strand moves (`refMove_*`, `refMoves_*`).

A layer carries, besides its entries, the check of its first cap (Lemma 17.27: two readers on one
segment agree or their product vanishes): that cap reads its letter from a check table at the tags
of the two readers (`capE`, `capsOfT`). When every check letter is a scalar multiple of the identity,
the caps read at a tuple are the identity caps of the layered program scaled by the checks
(`capsT_scaled`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand Matrix

variable {m R D : ℕ} [NeZero R] [NeZero D]
  (idLetter : Fin m) (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R)

/-! ## Entries -/

/-- An entry shifted by `k` slots. -/
def shiftE (k : ℕ) (e : RefEntry m R) : RefEntry m R := ((e.1.1, k + e.1.2.1, e.1.2.2.1, e.1.2.2.2), e.2)

/-- An identity cup at the slot `q`. -/
def idCupE (q : ℕ) : RefEntry m R := plainRef (2, q, idLetter, 0)

/-- An identity cap at the slot `q`. -/
def idCapE (q : ℕ) : RefEntry m R := plainRef (3, q, idLetter, 0)

/-- The mirror of an entry. -/
def mirrorE (e : RefEntry m R) : RefEntry m R :=
  if e.1.1 = 1 then ((1, e.1.2.1, adjLetter e.1.2.2.1, e.1.2.2.2), (e.2.1, e.2.2.1, adjTab e.2.2.2))
  else if e.1.1 = 2 then ((3, e.1.2.1, conjLetter e.1.2.2.1, e.1.2.2.2), (e.2.1, e.2.2.1, conjTab e.2.2.2))
  else if e.1.1 = 3 then ((2, e.1.2.1, conjLetter e.1.2.2.1, e.1.2.2.2), (e.2.1, e.2.2.1, conjTab e.2.2.2))
  else e

/-! ## Templates -/

variable (S : List (RefEntry m R))

/-- The mirror of a template. -/
def mirrorT : List (RefEntry m R) := (S.map (mirrorE adjLetter conjLetter adjTab conjTab)).reverse

/-- `k` nested identity cups. -/
def cupsAtT (q k : ℕ) : List (RefEntry m R) := (List.range k).map fun i => idCupE idLetter (q + i)

/-- `k` identity caps. -/
def capsDownT (q k : ℕ) : List (RefEntry m R) := (List.range k).map fun i => idCapE idLetter (q - 1 - i)

/-- **The test template**: the state and its mirror. -/
def testT : List (RefEntry m R) := S ++ mirrorT adjLetter conjLetter adjTab conjTab S

/-! ## Reading templates at tuples -/

variable {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] (Tab : Fin m → Matrix (Fin sd) (Fin sd) K)
  (tab : Fin R → Config D → Fin m × ZMod 2)

/-! ## Templates read at tuples -/

/-! ## Widths of templates -/

/-- The width after an entry. -/
def widthAfterE (e : RefEntry m R) (n : ℕ) : ℕ :=
  if e.1.1 = 2 then n + 2 else if e.1.1 = 3 then n - 2 else n

/-- The width after a template. -/
def widthOutT : List (RefEntry m R) → ℕ → ℕ
  | [], n => n
  | e :: S, n => widthOutT S (widthAfterE e n)

/-! ## The layout of the layers on templates -/

/-- A layer of templates: position, number of input slots, entries, and the check of its first cap
(references and table), if any. -/
abbrev LayerT (m R : ℕ) := ℕ × ℕ × List (RefEntry m R) × Option (TagRefs × Fin R)

/-- A cap at the slot `q`: the identity cap, or the cap whose letter is read from a table at a
configuration. -/
def capE (q : ℕ) : Option (TagRefs × Fin R) → RefEntry m R
  | none => idCapE idLetter q
  | some c => ((3, q, idLetter, 0), (true, c.1, c.2))

/-- The caps of a layer with `k` input slots, innermost first; the first carries the check. -/
def capsOfT (k : ℕ) (chk : Option (TagRefs × Fin R)) : List (RefEntry m R) :=
  (List.range k).map fun i => capE idLetter (k - 1 - i) (if i = 0 then chk else none)

/-- The bent template of a layer. -/
def bentT (ℓ : LayerT m R) : List (RefEntry m R) := cupsAtT idLetter 0 ℓ.2.1 ++ ℓ.2.2.1.map (shiftE ℓ.2.1)

/-- The template of inserted templates. -/
def blocksT (bs : List (ℕ × List (RefEntry m R))) : List (RefEntry m R) :=
  bs.flatMap fun b => b.2.map (shiftE b.1)

/-- `liftBlocks` on templates. -/
def liftBlocksT (k2 : ℕ) : ℕ → List (ℕ × List (RefEntry m R)) → List (ℕ × List (RefEntry m R)) × ℕ
  | o, [] => ([], o)
  | o, (q, B) :: R =>
      if q ≤ o then ((q, B) :: (liftBlocksT k2 (o + widthOutT B 0) R).1, (liftBlocksT k2 (o + widthOutT B 0) R).2)
      else ((q + k2, B) :: (liftBlocksT k2 o R).1, (liftBlocksT k2 o R).2)

/-- `startBlocks` on templates. -/
def startBlocksT : List (LayerT m R) → List (ℕ × List (RefEntry m R))
  | [] => []
  | ℓ :: rest => (ℓ.1 + ℓ.2.1, bentT idLetter ℓ) :: (liftBlocksT (2 * ℓ.2.1) ℓ.1 (startBlocksT rest)).1

/-- `capsProg` on templates. -/
def capsT : List (LayerT m R) → List (RefEntry m R)
  | [] => []
  | ℓ :: rest => (capsOfT idLetter ℓ.2.1 ℓ.2.2.2).map (shiftE (liftBlocksT (2 * ℓ.2.1) ℓ.1 (startBlocksT idLetter rest)).2) ++
      capsT rest

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
