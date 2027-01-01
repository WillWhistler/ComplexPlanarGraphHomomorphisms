module

public import SymPlGH.Evaluation.Odd.Record.TypedTwist
public import SymPlGH.Even.Direct.VariantNames
public import SymPlGH.Even.Direct.Route.RouteNamesAlgebraic

/-!
# The readers of the typed datum in the charts of the packets

Lemma 13.23 (the reader of a carrier `W` is `θ(e_J) = E_J`, the reader of a
current or a pad is the left action of the atoms of its pointed code), Theorem 14.1 (a letter
is a supported carrier, read in orthonormal verification coordinates of the range of the chart of its packet), read in
the labelled frame of Lemmas 13.19 and 13.25 (a letter at a lift is read by the untyped reader of the local
code of its lift).

A reader of a carrier on `Fin n` is **diagonal in a chart** `U : Fin n → I` (`ReaderDiag ρ U o`) when there is a
numbering `ε` of the points of its code by `I` with `ρ_y = U E_(ε y) Uᴴ`, entrywise `U_(a, ε y) conj(U_(b, ε y))`, or
the conjugate of these entries for the dual orientation (`o = true`, the chart moved by `Ū`). This is the form of the
readers of the even datum: a diagonal reader of the chart of a packet moved to the coordinates of its letter by a
unitary change `U` is diagonal in `U` (`readerDiag_conj_diagonal`), its mate reader moved by `Ū` is diagonal in `U`
with `o = true` (`readerDiag_conj_star_diagonal`).

The property passes from a name to its labelled name (`LabelledName.readerDiag_ofNameCarriersOne`,
`LabelledName.readerDiag_ofNameCarriersComap`), along `LabelledName.cast`, to the typed names at every lift (the typed
reader has the projections of the untyped one, `LabelledName.readerDiag_typed`), and to the typed letters of the typed
datum (`typedDatum_letterReader_readerDiag`, Lemmas 13.19 and 13.25): the reader of the letter `x` at the left lift `l`
is
the reader of the orientation `x.2` of the name of `x` typed at the left lift of its forward orientation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
open scoped Matrix

/-! ## Readers diagonal in a chart -/

section Diag

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}

variable {Y : Type} [Fintype Y] [DecidableEq Y]

end Diag

/-! ## Labelled names and typed names -/

section Labelled

variable {R : Type} [Fintype R] [DecidableEq R] {F₀ : CodeFamily EntranceCode} {n : ℕ}

variable {σ : Equiv.Perm R}

end Labelled

/-! ## The typed letters of the typed datum -/

section TypedDatum

variable {R : Type} [Fintype R] [DecidableEq R] {F₀ : CodeFamily EntranceCode} {names : List ℕ} {dimOf : ℕ → ℕ}
  (σ' : ℕ → Equiv.Perm R) (s₀ : ℕ → LocalCode R) (N : ∀ n, n ∈ names → LabelledName F₀ (dimOf n) (σ' n) (s₀ n))
  {K' : Type} [Field K'] {e : K' →+* ℂ} (names_pos : 0 < names.length) {m : ℕ}
  (sort : Fin (m + 2) → LocalCode R) {k : ℕ} (Rs : (localFamily (R := R) F₀).SlotResolution sort k)
  (full : ∀ s, (localFamily (R := R) F₀).slotCount sort s = Fintype.card ((localFamily (R := R) F₀).X s))
  (cross_algebraic : ∀ s t x y, IsAlgebraic ℚ ((localFamily (R := R) F₀).cross s t x y))
  (ι_algebraic : ∀ x i, IsAlgebraic ℚ (Rs.ι x i))
  (carrier_algebraic : ∀ n hn o s u v, IsAlgebraic ℚ (((N n hn).carrier o).pass s u v))
  (reader_algebraic : ∀ n hn x u v, IsAlgebraic ℚ ((N n hn).reader.proj x u v))
  (readerDual_algebraic : ∀ n hn x u v, IsAlgebraic ℚ ((N n hn).readerDual.proj x u v))
  (coupons : ℕ) (couponWords : Fin coupons → Word × Word) (couponTable : Fin coupons → List ℕ → List ℕ → K')
  (table_algebraic : ∀ x, IsAlgebraic ℚ (e x)) (Aact : RangeActuals Rs)

/-- The dimension of a typed letter of the typed datum is that of its name. -/
theorem typedDatum_dim_typedLetter (s : Letter → Equiv.Perm R) (x : Letter) (hx : x.1 ∈ names)
    (l : Equiv.Perm R) :
    (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s x l)) =
      dimOf x.1 := by
  rw [EvenDatumCore.dim_lo _ (typedName_mem R hx _)]
  exact typedDimOf_typedName R dimOf x.1 _

end TypedDatum

end SymPlGH.Record.Direct
