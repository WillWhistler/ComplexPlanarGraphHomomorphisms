module

public import SymPlGH.Evaluation.Odd.Record.LetterZigzag
public import SymPlGH.Even.Direct.CupDiagDatum
public import SymPlGH.Even.Direct.CapDiagDatum
public import SymPlGH.Even.Direct.Even.EvenRouteAdjoints

/-!
# The rows of the read cups and the read caps at the route

For Lemma 14.23 (the transported readers at two different slots kill the genuine cup and cap), Lemmas 14.36 and 14.37
(the cup of `U` at the right block `u(c)` is a nonzero multiple of an isomorphism, and the cap pairs the two inverse
lines nondegenerately) and Lemma 13.23 (the zigzag of the opened cup and cap, restricted to a pair of labels, is the
identity of the corner, and the dual corner is the inverse partial Morita line), read on the even record datum of the
route.

The datum of the route has genuine cups and caps (`EvenDatumCore.cupsGenuine`, `EvenDatumCore.capsGenuine`), duals of
the dimensions of the letters (`EvenDatumCore.dim_dual`), hence the snake identities (`EvenDatumCore.datum_snake`), and
transported readers at two different slots that kill the cups and the caps (`EvenDatumCore.datum_cupOffDiag`,
`EvenDatumCore.datum_capOffDiag`, from `cupDiag_ne` and `capDiag_ne`). When every block is a left block of every line
letter at every slot (`routeTD_exists_multLines`), the zigzags of the letters give the rows of the read cups and the
read caps of the letters (`routeCupVecRows`, `routeCapVecRows`), the transposed lines of the duals
(`routeDualLines`), and the rows of the turns and the cap turns of all words (`routeCupVecRows_words`,
`routeCapVecRows_words`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}
  (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))

namespace EvenDatumCore

include hf in
/-- **The datum of the route satisfies the snake identities**: its cups and caps are genuine and the duals have the
dimensions of the letters. -/
theorem datum_snake : (C.datum f conj).Snake :=
  snake_of_cupsCapsGenuine (fun a => C.dim_dual a) (C.cupsGenuine hf) (C.capsGenuine hf)

include hf hc in
/-- **The transported readers at two different slots kill the cups of the datum of the route** (Section 14). -/
theorem datum_cupOffDiag (laws : (C.datum f conj).Laws) : CupOffDiag laws :=
  fun b i j hij => C.cupDiag_ne hf hc laws b i j hij

include hf hc in
/-- **The caps of the datum of the route kill the transported readers at two different slots** (Section 14). -/
theorem datum_capOffDiag (laws : (C.datum f conj).Laws) : CapOffDiag laws :=
  fun b i j hij => C.capDiag_ne hf hc laws b i j hij

end EvenDatumCore

variable (laws : (C.datum f conj).Laws) {M : MoritaLines (C.datum f conj) laws} (W : WordLines M)
  (hpos : ∀ a, 0 < (C.datum f conj).readerCount a)
  (hrow : ∀ x, M.isLine x → ∀ (j : Fin ((C.datum f conj).readerCount x)) (c : Fin M.blocks), ∃ c', 0 < M.mult x j c c')

include hf hc hpos in
/-- **The rows of the read caps of the letters at the route** (Lemmas 13.23 and 14.36): the genuine cap of `[aᵛ, a]` on
the line of a selected word at its left block is nonzero for some left block exactly when the slots agree and `(a, i)`
has a left block at the column. -/
theorem routeCapVecRows : ∀ a, W.CapVecRows [a] := fun a =>
  W.capVecRows_single laws (fun x => EvenDatumCore.dualAt_dualAt x) a hpos (C.cupsGenuine hf) (C.capsGenuine hf)
    (C.datum_snake hf) (C.datum_cupOffDiag hf hc laws) (C.datum_capOffDiag hf hc laws)

include hf hc W hpos hrow in
/-- **The transposed lines of the duals at the route** (Lemma 13.23: the dual corner is the inverse partial Morita
line). -/
theorem routeDualLines : M.DualLines :=
  MoritaLines.dualLines_of_zig laws (fun x => EvenDatumCore.dualAt_dualAt x) W hpos (C.cupsGenuine hf)
    (C.capsGenuine hf) (C.datum_snake hf) (C.datum_cupOffDiag hf hc laws) (C.datum_capOffDiag hf hc laws) hrow

include hf hc W hpos hrow in
/-- **The rows of the read cups of the turns of all words at the route**. -/
theorem routeCupVecRows_words : ∀ Wd, M.CupVecRows Wd :=
  MoritaLines.cupVecRows_of_zig laws (fun x => EvenDatumCore.dualAt_dualAt x) W hpos (C.cupsGenuine hf)
    (C.capsGenuine hf) (C.datum_snake hf) (C.datum_cupOffDiag hf hc laws) (C.datum_capOffDiag hf hc laws) hrow

include hf hc hpos hrow in
/-- **The rows of the read caps of the cap turns of all words at the route**. -/
theorem routeCapVecRows_words : ∀ Wd, W.CapVecRows Wd :=
  W.capVecRows_of_zig laws (fun x => EvenDatumCore.dualAt_dualAt x) hpos (C.cupsGenuine hf) (C.capsGenuine hf)
    (C.datum_snake hf) (C.datum_cupOffDiag hf hc laws) (C.datum_capOffDiag hf hc laws) hrow

end SymPlGH.Record.Direct
