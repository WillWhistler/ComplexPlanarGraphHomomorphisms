module

public import SymPlGH.Even.Direct.PassageTable
public import SymPlGH.Even.Direct.VariantTable

/-!
# The table data of the folded extraction

Lemmas 14.13 and 14.20:
the data a replay table carries for the folded white petal (Lemma 14.11).

For every vacuum `ω` of the bank of the shore `s` (`T.vacua s`): the old letter of its current `N`
(`vacLetter ω`, the vacuum being a coupon on the one-letter word `[N]`), the decoder `d_{N^v}` of
the inverse current (`vacDecoder ω`, a decoder of the shore `s` with input word `[N^v]`), and the
scale `d_Q^{1/2}` (`vacScale ω`). The law `vacuumFold` is the vacuum reader of Lemma 14.20 read through the
genuine cup of `N` (at `L = I_N`): the diagonal block of the own passage of `A_s` through
`N` applied to the vacuum is the scale times the decoder of `N^v` on the dual leg,

  `Σ_a h^N_{x x}(a', a) ω(a) = d_Q^{1/2} d_{N^v}(a', x)`.

For a map `L : N → Y` natural for the passages this gives Lemma 14.20 by `h^Y_{xx} L = L h^N_{xx}`.
The constant decoder of Lemma 14.20 (`unitDecoder s`, input word empty, value `η = Σ_x e_x`) serves
a petal with no vacuum. The vacua of a petal are gathered at one gate by the transports `β_{X,M}`
of Section 14 (with `β(x ⊗ ω_M) = ω_N ⊗ x`) and combined by the current products
`R₁₂` of Section 14 (`product`, with `R₁₂(ω₁ ⊗ ω₂) = ω₁₂`). The products are old coupons, natural
for both strands by `couponNatural`. The transports are read on the transport label `T.transportLabel` of the table,
outside the old labels (`ReplayTable.transportApart`), at every word: its entry on the type of `X` and `M` is the fold
of the letter transports (`transportFoldLaw`, the current passing the last letter first), and on a word based at the
source one
it is natural for both strands and every code other than the labelled one (`transportNatural`), and for the
packed code of the labelled copies of that code (`variants`, `transportNaturalVariants`,
Lemma 14.24). Read as a map `X ⊗ M → N ⊗ X` on its input and output words it is natural for both strands
(`transportMapNatural`), and feeding its output current with the vacuum gives the inverse of the scale of
`transportVacuum` times the vacuum of the input current (`transportCoVacuum`, Section 14 through the adjoint
`β⁻¹ = β†`).
Its type is the boundary of the box
`β : X ⊗ M → N ⊗ X`, the inputs in order and then the outputs in reverse order, flagged:
`X ++ [(M, false)] ++ dualWord X ++ [(N, true)]` (`transportWord`); along the running current the fold
of two such boxes is a plane gluing of their types. An old label has one type (`ActualFor.offType`), and a finite
list of old labels cannot carry the transports of all the words based at the source one. The tables of the transport
and product coupons and the vacuum reader carry scales, units of the table field: they are ratios of normalisations of
compressions, products of powers of `q^{1/2}`, `d_Q^{1/2}` and the atom lengths, which lie in the table field
(Theorem 14.1) and not in general in the field of the datum; the ledger records them. Coupons read their input ports as
stored and their output ports flagged, the convention of the drawing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- **The type of a transport** (for Lemma 14.13): the boundary of the box `β : X ⊗ M → N ⊗ X`, the inputs `X`, `M`
in order, then the outputs in reverse order, flagged: `X ++ [(M, false)] ++ dualWord X ++ [(N, true)]`. -/
def transportWord (X : Word) (M N : ℕ) : Word := X ++ [(M,false)] ++ WordNode.dualWord X ++ [(N,true)]

/-- **The folded extraction data of a replay table** (for Lemma 14.13). -/
structure ReplayTable.FoldedExtraction {K : Type} [Field K] [StarRing K] (T : ReplayTable K) where
  /-- The old letter `N` of the current of a vacuum; the vacuum is a source on its one port, read
  flagged: it is typed `[(N, true)]`. -/
  vacLetter : ℕ → ℕ
  /-- The decoder `d_{N^v}` of the inverse current of a vacuum: its input word is the one dual
  letter `(N, true)` (the inverse current `N^v` is the dual of `N`, Lemma 14.13), read as stored
  like every decoder input; it is a member of `T.decoders s`, typed `[(N, true)] ++ [strand]`. -/
  vacDecoder : ℕ → ℕ
  /-- The scale `d_Q^{1/2}` of a vacuum, a unit of the table field. -/
  vacScale : ℕ → Kˣ
  /-- The constant decoder `1 ↦ η` of each shore (for Lemma 14.13). -/
  unitDecoder : Bool → ℕ
  letterOld : ∀ s, ∀ ω ∈ T.vacua s, vacLetter ω ∈ T.oldLetters
  decoderMem : ∀ s, ∀ ω ∈ T.vacua s, vacDecoder ω ∈ T.decoders s
  unitMem : ∀ s, unitDecoder s ∈ T.decoders s
  /-- The constant decoder reads `1` at every colour. -/
  unitEntry : ∀ s, ∀ x, x < T.q →
    T.old.coupon (unitDecoder s) [] [((if s then T.L.strandR else T.L.strandL),false)] [x] [] = 1
  /-- The vacuum of the current with a given letter (the inverse of `vacLetter` on the bank). -/
  vacuumOf : ℕ → ℕ
  vacuumOf_letter : ∀ s, ∀ ω ∈ T.vacua s, vacuumOf (vacLetter ω) = ω
  /-- The current of a vacuum is based at the source one (Lemma 14.20: `N` is a current of `Bank_L` based at 1). -/
  vacBased : ∀ s, ∀ ω ∈ T.vacua s, T.letterPath (vacLetter ω) = (1, 1)
  /-- **Transport of a current through a whole old word** (for Lemma 14.13): the coupon `β_{X,M}` from `X ⊗ M`
  to `N ⊗ X`, `N = transported X M`, is the transport label `T.transportLabel` read on the type of `X` and `M`; its
  ports read `X`, `M` as stored (inputs) and then the outputs `N ⊗ X` in reverse order, flagged, so it
  is typed `X ++ [(M, false)] ++ dualWord X ++ [(N, true)]`, its entry at `x ++ [a] ++ x'.reverse ++ [n]`
  belonging to the input `x ⊗ a` and the output `n ⊗ x'`. -/
  transported : Word → ℕ → ℕ
  /-- The scale of the table of a transport coupon, a unit of the table field. -/
  transportScale : Word → ℕ → Kˣ
  transportedOld : ∀ X M, M ∈ T.oldLetters → transported X M ∈ T.oldLetters
  /-- The current after a word is the current after its first letter of the current after the rest. -/
  transportedCons : ∀ y X M, transported (y :: X) M = transported [y] (transported X M)
  /-- **The transport through a word is the fold of the letter transports** (for Lemma 14.13): the current
  passes the rest `X` first, then the first letter `y`,
  `β_{yX,M} = (β_{y,N'} ⊗ I_X)(I_y ⊗ β_{X,M})`, `N' = transported X M`. -/
  transportFoldLaw : ∀ (y : Letter) (X : Word) (M : ℕ) (b : ℕ) (x : List ℕ) (a n b' : ℕ) (x' : List ℕ),
    x.length = X.length → x'.length = X.length →
    T.old.coupon T.transportLabel [] (transportWord (y :: X) M (transported (y :: X) M))
        ((b :: x) ++ [a] ++ (b' :: x').reverse ++ [n]) [] =
      ∑ m : Fin (T.old.dim (transported X M)),
        T.old.coupon T.transportLabel [] (transportWord X M (transported X M)) (x ++ [a] ++ x'.reverse ++ [m.val]) [] *
          T.old.coupon T.transportLabel [] (transportWord [y] (transported X M) (transported (y :: X) M))
            ([b] ++ [m.val] ++ [b'] ++ [n]) []
  /-- **The labelled copies of one code** (for Lemma 14.13): their passages through the letters and the
  permutation of the labels by every letter. -/
  variants : T.VariantCodes
  /-- **The transports are natural** for the passages of both strands and of every code other than the labelled one
  (for Lemma 14.13), read as states on their types, through every word based at the source one. -/
  transportNatural : ∀ X M, (∀ a ∈ X, a.1 ∈ T.oldLetters) → M ∈ T.oldLetters → PathChain T.letterPath 1 X →
    (∀ s, IsNaturalState T.old.dim T.q (T.pass s) (transportWord X M (transported X M))
      (fun y => T.old.coupon T.transportLabel [] (transportWord X M (transported X M)) y [])) ∧
    ∀ c ≤ T.codes, c ≠ variants.code →
      IsNaturalState T.old.dim (T.codeSize c) (T.codePass c) (transportWord X M (transported X M))
        (fun y => T.old.coupon T.transportLabel [] (transportWord X M (transported X M)) y [])
  /-- **The transports are natural for the packed code of the labelled copies** (for Lemma 14.13): the copy
  `r` read before a letter `x` and the copy `σ_x r` after it, through every word based at the source one. -/
  transportNaturalVariants : ∀ X M, (∀ a ∈ X, a.1 ∈ T.oldLetters) → M ∈ T.oldLetters → PathChain T.letterPath 1 X →
    IsNaturalState T.old.dim variants.size variants.packedPass (transportWord X M (transported X M))
      (fun y => T.old.coupon T.transportLabel [] (transportWord X M (transported X M)) y [])
  /-- **The transport is natural as a map** (for Lemma 14.13). -/
  transportMapNatural : ∀ X M, (∀ a ∈ X, a.1 ∈ T.oldLetters) → M ∈ T.oldLetters → PathChain T.letterPath 1 X →
    ∀ s, IsNaturalMap T.old.dim T.q (T.pass s) (X ++ [(M, false)]) ((transported X M, false) :: X)
      (T.old.coupon T.transportLabel (X ++ [(M, false)]) ((transported X M, false) :: X))
  /-- **The vacuum is transported to the vacuum** (for Lemma 14.13): `β(x ⊗ ω_M) = ω_N ⊗ x`. -/
  transportVacuum : ∀ s, ∀ ω ∈ T.vacua s, ∀ X : Word, (∀ a ∈ X, a.1 ∈ T.oldLetters) →
    PathChain T.letterPath 1 X → ∀ x x' : List ℕ, Valid T.old.dim X x → Valid T.old.dim X x' →
    ∀ n, n < T.old.dim (transported X (vacLetter ω)) →
      ∑ a : Fin (T.old.dim (vacLetter ω)),
          T.old.coupon T.transportLabel [] (transportWord X (vacLetter ω) (transported X (vacLetter ω)))
            (x ++ [a.val] ++ x'.reverse ++ [n]) [] * T.old.coupon ω [] [(vacLetter ω,true)] [a.val] [] =
        (transportScale X (vacLetter ω) : K) * (if x' = x then 1 else 0) *
          T.old.coupon (vacuumOf (transported X (vacLetter ω))) [] [(transported X (vacLetter ω),true)] [n] []
  /-- **The vacuum at the output of the transport** (Section 14 read through the adjoint rule `β⁻¹ = β†`): feeding the
output current with its vacuum gives the inverse of the scale of `transportVacuum` times the vacuum of the input
current. -/
  transportCoVacuum : ∀ s, ∀ ω ∈ T.vacua s, ∀ X : Word, (∀ a ∈ X, a.1 ∈ T.oldLetters) →
    PathChain T.letterPath 1 X → ∀ x x' : List ℕ, Valid T.old.dim X x → Valid T.old.dim X x' →
    ∀ a, a < T.old.dim (vacLetter ω) →
      ∑ n : Fin (T.old.dim (transported X (vacLetter ω))),
          T.old.coupon T.transportLabel (X ++ [(vacLetter ω, false)]) ((transported X (vacLetter ω), false) :: X)
            (n.val :: x') (x ++ [a]) *
          T.old.coupon (vacuumOf (transported X (vacLetter ω))) [] [(transported X (vacLetter ω), true)] [n.val] [] =
        (((transportScale X (vacLetter ω))⁻¹ : Kˣ) : K) * (if x' = x then 1 else 0) *
          T.old.coupon ω [] [(vacLetter ω, true)] [a] []
  /-- **The transport through the dual word returns the current** (Section 14 and its finite description: the
  transition of a dual letter is that of its genuine mate with reversed endpoints). -/
  transportedDual : ∀ s, ∀ ω ∈ T.vacua s, ∀ X : Word, (∀ a ∈ X, a.1 ∈ T.oldLetters) → PathChain T.letterPath 1 X →
    transported (WordNode.dualWord X) (transported X (vacLetter ω)) = vacLetter ω
  /-- The transported current of a vacuum of a bank is again a current of that bank (for Lemma 14.13),
  with its vacuum. -/
  transportMem : ∀ s, ∀ ω ∈ T.vacua s, ∀ X : Word, (∀ a ∈ X, a.1 ∈ T.oldLetters) → PathChain T.letterPath 1 X →
    vacuumOf (transported X (vacLetter ω)) ∈ T.vacua s ∧
      vacLetter (vacuumOf (transported X (vacLetter ω))) = transported X (vacLetter ω)
  /-- **Current products** (for Lemma 14.13): the letter of `M₁₂` and the coisometry `R₁₂ : M₁ ⊗ M₂ → M₁₂`
  (`product M₁ M₂`, an old coupon typed `[(M₁, false), (M₂, false), (M₁₂, true)]`). -/
  productLetter : ℕ → ℕ → ℕ
  product : ℕ → ℕ → ℕ
  /-- The scale of the table of a product coupon, a unit of the table field. -/
  productScale : ℕ → ℕ → Kˣ
  productOld : ∀ M₁ M₂, product M₁ M₂ ∈ T.oldLabels ∧ product M₁ M₂ ∉ T.localLabels ∧ ∀ s, product M₁ M₂ ∉ T.vacua s
  productLetterOld : ∀ M₁ M₂, M₁ ∈ T.oldLetters → M₂ ∈ T.oldLetters → productLetter M₁ M₂ ∈ T.oldLetters
  /-- The product current of two vacua of a bank is a current of that bank (for Lemma 14.13), with its
  vacuum. -/
  productMem : ∀ s, ∀ ω₁ ∈ T.vacua s, ∀ ω₂ ∈ T.vacua s,
    vacuumOf (productLetter (vacLetter ω₁) (vacLetter ω₂)) ∈ T.vacua s ∧
      vacLetter (vacuumOf (productLetter (vacLetter ω₁) (vacLetter ω₂))) = productLetter (vacLetter ω₁) (vacLetter ω₂)
  /-- `R₁₂(ω₁ ⊗ ω₂) = ω₁₂` (for Lemma 14.13). -/
  productVacuum : ∀ s, ∀ ω₁ ∈ T.vacua s, ∀ ω₂ ∈ T.vacua s, ∀ n,
    n < T.old.dim (productLetter (vacLetter ω₁) (vacLetter ω₂)) →
      ∑ a : Fin (T.old.dim (vacLetter ω₁)), ∑ b : Fin (T.old.dim (vacLetter ω₂)),
          T.old.coupon (product (vacLetter ω₁) (vacLetter ω₂)) []
            [(vacLetter ω₁,false),(vacLetter ω₂,false),(productLetter (vacLetter ω₁) (vacLetter ω₂),true)]
            [a.val,b.val,n] [] *
          (T.old.coupon ω₁ [] [(vacLetter ω₁,true)] [a.val] [] * T.old.coupon ω₂ [] [(vacLetter ω₂,true)] [b.val] []) =
        (productScale (vacLetter ω₁) (vacLetter ω₂) : K) *
          T.old.coupon (vacuumOf (productLetter (vacLetter ω₁) (vacLetter ω₂))) []
            [(productLetter (vacLetter ω₁) (vacLetter ω₂),true)] [n] []
  /-- The adjoint `R₁₂^* : M₁₂ → M₁ ⊗ M₂` (`productAdjoint M₁ M₂`, an old coupon typed by the plane bend
  along its output, `[(M₁₂, false), (M₂, true), (M₁, true)]`, its entry read at `[n, b, a]` with `b` the index of
  `M₂`), with `R₁₂^* ω₁₂ = ω₁ ⊗ ω₂` (Section 14). -/
  productAdjoint : ℕ → ℕ → ℕ
  /-- The scale of the table of an adjoint product coupon, a unit of the table field. -/
  productAdjointScale : ℕ → ℕ → Kˣ
  productAdjointOld : ∀ M₁ M₂, productAdjoint M₁ M₂ ∈ T.oldLabels ∧ productAdjoint M₁ M₂ ∉ T.localLabels ∧
    ∀ s, productAdjoint M₁ M₂ ∉ T.vacua s
  productAdjointVacuum : ∀ s, ∀ ω₁ ∈ T.vacua s, ∀ ω₂ ∈ T.vacua s, ∀ a b,
    a < T.old.dim (vacLetter ω₁) → b < T.old.dim (vacLetter ω₂) →
      ∑ n : Fin (T.old.dim (productLetter (vacLetter ω₁) (vacLetter ω₂))),
          T.old.coupon (productAdjoint (vacLetter ω₁) (vacLetter ω₂)) []
            [(productLetter (vacLetter ω₁) (vacLetter ω₂),false),(vacLetter ω₂,true),(vacLetter ω₁,true)]
            [n.val,b,a] [] *
          T.old.coupon (vacuumOf (productLetter (vacLetter ω₁) (vacLetter ω₂))) []
            [(productLetter (vacLetter ω₁) (vacLetter ω₂),true)] [n.val] [] =
        (productAdjointScale (vacLetter ω₁) (vacLetter ω₂) : K) * T.old.coupon ω₁ [] [(vacLetter ω₁,true)] [a] [] *
          T.old.coupon ω₂ [] [(vacLetter ω₂,true)] [b] []
  /-- **The vacuum reader through the genuine cup** (Lemma 14.20 at `L = I_N`): the flagged vacuum `ω`
  is the vacuum of the current of the dual letter `(N, true)`; the diagonal block of the own passage of `A_s`
  through that letter applied to `ω` is the scale times the decoder of the inverse current:
  `Σ_a h^(N,true)_{x x}(a', a) ω(a) = d_Q^{1/2} d_N(a', x)`. -/
  vacuumFold : ∀ s, ∀ ω ∈ T.vacua s, ∀ x, x < T.q → ∀ a', a' < T.old.dim (vacLetter ω) →
    ∑ a : Fin (T.old.dim (vacLetter ω)),
        T.pass s (vacLetter ω,true) x x a' a.val * T.old.coupon ω [] [(vacLetter ω,true)] [a.val] [] =
      (vacScale ω : K) *
        T.old.coupon (vacDecoder ω) [] [(vacLetter ω,true),((if s then T.L.strandR else T.L.strandL),false)] [a',x] []
  /-- **The current cup of a vacuum** (for Lemma 14.13): the genuine cup of the current of `ω` and its
  dual as a bounded old coupon, typed `[(N, false), (N, true)]` with `N` the letter of the current, reading `1`
  exactly on equal coordinates; no bounded local map and no vacuum. -/
  currentCup : ℕ → ℕ
  cupOld : ∀ s, ∀ ω ∈ T.vacua s, currentCup ω ∈ T.oldLabels ∧ currentCup ω ∉ T.localLabels ∧
    ∀ s', currentCup ω ∉ T.vacua s'
  cupEntry : ∀ s, ∀ ω ∈ T.vacua s, ∀ a b, a < T.old.dim (vacLetter ω) → b < T.old.dim (vacLetter ω) →
    T.old.coupon (currentCup ω) [] [(vacLetter ω, false), (vacLetter ω, true)] [a, b] [] = if a = b then 1 else 0

end SymPlGH.Record.Direct
