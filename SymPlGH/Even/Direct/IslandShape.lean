module

public import SymPlGH.Even.Direct.Program

/-!
# The shapes of the coupons of an enlarged island core

Lemma 14.37: at a node `t = (t_1 ... t_k) Λ` of kind F the enlarged map applies `Λ` inside the two rails, with one
coevaluation `1 → A_i A_iᵛ` inserted between successive child ports.
At a word subdivision the enlarged map is the strip formula with the child replaced by its enlargement, and the
completed island coefficient is `Ĵ_M = d_Q^(-1/2) u Λ_N` (Lemma 14.37); a node of kind F has boundedly many letters of
local legs (Lemma 14.34).

The enlarged recipe of an island owner has five kinds of coupon of list `1`, each on the strand letter `A` of its shore
(`IslandShape`): the closure of a chart, `[Nᵛ] → [Aᵛ, A]`; the unit of the COPY of the strand inside the two rails,
`[Aᵛ, A] → [Aᵛ, Aᵛ, A]`; the split of an enlarged leg, the duplication of the strand with one coevaluation between the
two legs, `[Aᵛ, Aᵛ, A] → [Aᵛ, Aᵛ, A] [Aᵛ, Aᵛ, A]`; the strip coupon of a word `Y` on the enlarged port,
`[Aᵛ, Aᵛ, A] → Y [Aᵛ, Aᵛ, A] Yᵛ`; and the passage of the rail with the evaluation at a decoder leaf, `[Aᵛ] Z [A] → Z`.
The enlarged COPY of the strand on `n` legs is the unit followed by `n - 1` splits, each a node with two child ports
(Section 14). Their words are `IslandShape.source` and `IslandShape.target`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.NativeOwner

/-- **The shapes of the coupons of an enlarged island core** (for Lemma 14.13), each on the strand letter `a` of its
shore: the closure of the chart `chart` of the current `N`, the unit of the enlarged COPY of the strand, the split of an
enlarged leg, the strip coupon of a word on the enlarged port, and the passage of the rail with the evaluation at a
decoder leaf on the input word of its decoder. -/
inductive IslandShape where
  | cl (a N chart : ℕ)
  | cu (a : ℕ)
  | dp (a : ℕ)
  | sl (a : ℕ) (Y : Word)
  | dl (a : ℕ) (Z : Word)

/-- The enlarged port of a leg, `[Aᵛ, Aᵛ, A]`: the leg between the two rails. -/
def enlargedLegWord (a : ℕ) : Word := [(a, true), (a, true), (a, false)]

/-- The enlarged ports of `n` legs side by side. -/
def enlargedLegsWord (a : ℕ) : ℕ → Word
  | 0 => []
  | n + 1 => enlargedLegWord a ++ enlargedLegsWord a n

/-- **The source word of the coupon of a shape.** -/
def IslandShape.source : IslandShape → Word
  | .cl _ N _ => [(N, true)]
  | .cu a => [(a, true), (a, false)]
  | .dp a => enlargedLegWord a
  | .sl a _ => enlargedLegWord a
  | .dl a Z => [(a, true)] ++ (Z ++ [(a, false)])

/-- **The target word of the coupon of a shape.** -/
def IslandShape.target : IslandShape → Word
  | .cl a _ _ => [(a, true), (a, false)]
  | .cu a => enlargedLegWord a
  | .dp a => enlargedLegWord a ++ enlargedLegWord a
  | .sl a Y => Y ++ (enlargedLegWord a ++ WordNode.dualWord Y)
  | .dl _ Z => Z

end SymPlGH.Record.Direct
