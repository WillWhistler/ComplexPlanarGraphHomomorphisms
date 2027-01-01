module

public import SymPlGH.Even.Direct.Table.TableProductsR
public import SymPlGH.Even.Direct.Table.TableOldCatalogue

/-!
# The inverse currents of the banks of the replay table

Section 14 (the inverse current of `M` is the saturated current `M^v := M^* = {X^* : X in M} = W^* Q`,
whose vacuum is `omega_(M^v) = P_0 W^* / d_Q^(1/2) = omega_M^*`; pairing `M^v` with `M` by the trace
`(T, X) -> Tr(T X)` is the genuine evaluation exhibiting `M^v` as the dual of `M`, and `M -> M^v` keeps the
bank closed; with this identification, the own passage `p_(L,M)` has as genuine mate the own passage
`p_(L,N)`, while the genuine mate of `p_(R,M)` is the cable restricted to `N`). In the replay table
the genuine dual of the letter of a current `M` is the letter `(n_M, true)` with the mate
passages, and the inverse current `M^*` is a current of the bank with its own letter. `BankDuals` states that the bank
contains the inverse current of each of its currents, identified with the genuine dual by a unitary change of
coordinates `U_M` carrying the mate passages of both strands to the passages of the letter of the inverse current and
the flagged vacuum of `M` to a nonzero multiple of the vacuum of the inverse current, and that this change of
coordinates is, up to a nonzero scale, an actual state of the table on the word of the two letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Record.Direct SymPlGH.TwoSorted
open scoped BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable (E : EvenTableLetters D DL DR C)

/-- The vacuum of a current of a bank, a map from the empty word to the letter of the current (for Lemma 14.3). -/
def bankVacMap : (s : Bool) → TableBank DL DR s → List ℕ → List ℕ → E.K.K
  | false, M => E.vacMapL M
  | true, M => E.vacMapR M

/-- The flagged vacuum of a current of a bank, a state on the dual of its letter (for Lemma 14.3). -/
def bankVacState : (s : Bool) → TableBank DL DR s → List ℕ → E.K.K
  | false, M => E.vacStateL M
  | true, M => E.vacStateR M

/-- **The bank contains the inverse currents** (for Lemma 14.3): for every current `M` of the bank of a
shore, the inverse current `dual s M` of the same dimension and a unitary `U` from the coordinates of the genuine
dual `(n_M, true)` to those of the letter of the inverse current, which carries the mate passages of both strands to
the passages of the inverse current, the flagged vacuum of `M` to a nonzero multiple of the vacuum of the inverse
current, and which is, up to a nonzero scale, an actual state of the table on the word `[(n_M, false), (n_(M^*), false)]`
(the map `(n_M, true) → (n_(M^*), false)` bent along its input). -/
structure BankDuals where
  dual : ∀ s, TableBank DL DR s → TableBank DL DR s
  dim_dual : ∀ s M, E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s (dual s M)) =
    E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M)
  U : ∀ s, TableBank DL DR s → ℕ → ℕ → ℂ
  iso : ∀ s M, ∀ a b, a < E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M) →
    b < E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M) →
    ∑ c : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M)),
      star (U s M c.val a) * U s M c.val b = if a = b then 1 else 0
  coiso : ∀ s M, ∀ a b, a < E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M) →
    b < E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M) →
    ∑ c : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M)),
      U s M a c.val * star (U s M b c.val) = if a = b then 1 else 0
  pass : ∀ s M t, ∀ j i a b, j < q → i < q →
    a < E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M) →
    b < E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M) →
    E.K.complexEmbedding (E.pass t (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s (dual s M),
        false) j i a b) =
      ∑ c : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M)),
        ∑ d : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M)),
          U s M a c.val * E.K.complexEmbedding
            (E.pass t (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M, true) j i c.val d.val) *
            star (U s M b d.val)
  vacuum : ∀ s M, ∃ c : ℂ, c ≠ 0 ∧ ∀ a < E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M),
    ∑ b : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M)),
      U s M a b.val * E.K.complexEmbedding (bankVacState E s M [b.val]) =
        c * E.K.complexEmbedding (bankVacMap E s (dual s M) [a] [])
  actual : ∀ s M, ∃ (e : List ℕ → E.K.K) (c : ℂ), c ≠ 0 ∧
    E.ActualState [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M, false),
      (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s (dual s M), false)] e ∧
    ∀ a b, a < E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M) →
      b < E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M) →
      U s M b a = c * E.K.complexEmbedding (e [a, b])

end SymPlGH.Decision.Even.Exist
