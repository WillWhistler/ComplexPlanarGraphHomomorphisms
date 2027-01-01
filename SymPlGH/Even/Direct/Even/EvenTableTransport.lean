module

public import SymPlGH.Even.Direct.Even.EvenTableInputsOf
public import SymPlGH.Even.Direct.Table.TableTransportActual
public import SymPlGH.Even.Direct.Table.TableWordFolds
public import SymPlGH.Even.Direct.TransportLabel

/-!
# The transport coupon of the replay table of an even datum

Section 14 (the transport `β_(X,M): X ⊗ M → N ⊗ X` of a current
through an old word is the fold of the letter transports, the current passing the last letter first), Theorem 14.1
(Section 14).

The transport coupon of the table is read in two forms on disjoint pairs of words. As a map, on a transport shape
`X ++ [M] → [N] ++ X` with `N` the running current `trW tr X M`, it is the fold of the letter transports through `X`
(`tableTransportFold`), zero on every other pair of words with letters on the input (`tableTransportEntry`); this is
how a recipe of the route reads it. As a state (input word `[]`), the way a node of a drawing reads a coupon on the
word of its ports, it is the same fold bent along its output on the type `transportWord X M N`
(`TransportLabel.transportLabelEntry`), zero on every other word. Over the letters of an even datum the letter
transports are those of the bank currents (`EvenTableLetters.letterTr`, `letterBeta`, `letterTransportEntry`), which
gives the transport entry of the inputs of the table (`EvenTableLetters.tableTransport`, with its two forms
`tableTransport_state`, `tableTransport_of_ne_nil`). Its value on a transport shape is the fold `transportEntry` of
the route, read through any letter map with the same dimensions (`transportEntry_eq_tableTransportFold`), so the
transport label of the replay table reads the fold of the letter transports of the route
(`EvenTableInputs.alphabet_coupon_transport_route`): the transport node of the evaluator expands to the composite of
the letter transport coupons and identities of Section 14.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle
open scoped BigOperators

section Fold

variable {K : Type} [CommRing K] (dimOf : ℕ → ℕ) (tr : Letter → ℕ → ℕ)
  (leaf : Letter → ℕ → List ℕ → List ℕ → K)

/-- **The transport of a current through a word, on index lists** (for Lemma 14.13): output `n :: o` (the new current,
then the letters), input `i` (the letters, then the current); the current passes the last letter first. -/
def tableTransportFold : Word → ℕ → List ℕ → List ℕ → K
  | [], _, o, i => if o = i then 1 else 0
  | x :: X, M, o, i =>
      match o, i with
      | n :: a' :: o', a :: i' =>
          ∑ m : Fin (dimOf (trW tr X M)), leaf x (trW tr X M) [n, a'] [a, m.val] *
            tableTransportFold X M (m.val :: o') i'
      | _, _ => 0

open Classical in
/-- **The transport coupon** (for Lemma 14.13): on a transport shape `X ++ [(M, false)] → (N, false) :: X`
with `N = trW tr X M` the fold of the letter transports through `X`, zero on every other pair of words. -/
def tableTransportEntry (U V : Word) (o i : List ℕ) : K :=
  if h : ∃ p : Word × ℕ, U = p.1 ++ [(p.2, false)] ∧ V = (trW tr p.1 p.2, false) :: p.1 then
    tableTransportFold dimOf tr leaf h.choose.1 h.choose.2 o i
  else 0

/-- Words ending in a letter are equal exactly when the prefixes and letters are. -/
theorem append_singleton_inj {X X' : Word} {M M' : ℕ} (h : X ++ [(M, false)] = X' ++ [(M', false)]) :
    X = X' ∧ M = M' := by
  obtain ⟨hX, hM⟩ := List.append_inj' h rfl
  exact ⟨hX, by simpa using hM⟩

/-- On a transport shape the transport coupon is the fold of the letter transports. -/
theorem tableTransportEntry_shape (X : Word) (M : ℕ) :
    tableTransportEntry dimOf tr leaf (X ++ [(M, false)]) ((trW tr X M, false) :: X) =
      tableTransportFold dimOf tr leaf X M := by
  funext o i
  have h : ∃ p : Word × ℕ, X ++ [(M, false)] = p.1 ++ [(p.2, false)] ∧
      (trW tr X M, false) :: X = (trW tr p.1 p.2, false) :: p.1 := ⟨(X, M), rfl, rfl⟩
  unfold tableTransportEntry
  split
  next h' =>
    obtain ⟨hX, hM⟩ := append_singleton_inj h'.choose_spec.1.symm
    rw [hX, hM]
  next h' => exact absurd h h'

end Fold

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The transport entry of the table of an even datum** (for Lemma 14.13): the fold of the letter
transports of the bank
currents, as a map on the transport shapes `X ++ [(M, false)] → (N, false) :: X` and, read as a state, bent along its
output on the type `transportWord X M N`; zero elsewhere. -/
def tableTransport (U V : Word) (o i : List ℕ) : E.K.K :=
  if U = [] ∧ i = [] then TransportLabel.transportLabelEntry E.dim E.letterTr E.letterBeta V o
  else tableTransportEntry E.dim E.letterTr E.letterTransportEntry U V o i

/-- **The transport entry read as a state** (for Lemma 14.13): on the input word `[]` it is the fold
of the letter transports
bent along its output. -/
theorem tableTransport_state (V : Word) (o : List ℕ) :
    E.tableTransport [] V o [] = TransportLabel.transportLabelEntry E.dim E.letterTr E.letterBeta V o := by
  simp only [tableTransport, and_self, ite_true]

/-- **The transport entry read as a map** (for Lemma 14.13): on an input word with letters it is the fold of the letter
transports on the transport shapes, zero elsewhere. -/
theorem tableTransport_of_ne_nil {U : Word} (hU : U ≠ []) (V : Word) :
    E.tableTransport U V = tableTransportEntry E.dim E.letterTr E.letterTransportEntry U V := by
  funext o i
  simp only [tableTransport, hU, false_and, ite_false]

end EvenTableLetters

namespace EvenTableInputs

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  (I : EvenTableInputs E St Cat)

/-- On a replay table carrying the coupon table, the transport label reads the transport entry of the inputs. -/
theorem alphabet_coupon_transport (R : ReplayTable E.K.K) (fit : I.TableFit R) (hl : R.transportLabel = tableTransportLabel) :
    R.alphabet.coupon R.transportLabel = I.transportEntry := by
  obtain ⟨_, hc, hp, hq, hsd⟩ := R.transportApart
  funext U V o i
  rw [R.alphabet_coupon_physical (hsd false).1 (hsd true).1]
  simp only [physicalAlphabet, hc, hp, hq, ite_false, fit.coupon]
  rw [hl, I.tableCoupon_transport]

end EvenTableInputs

end SymPlGH.Record.Direct
