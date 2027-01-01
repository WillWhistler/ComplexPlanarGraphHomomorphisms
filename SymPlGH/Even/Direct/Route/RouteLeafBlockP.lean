module

public import SymPlGH.Even.Direct.Route.RouteTransportTmpl
public import SymPlGH.Evaluation.Odd.Record.Row.RowOkSegmentP
public import SymPlGH.Complexity.Structured.NaturalMultiplication

/-!
# The program of the leaf blocks of the fold at the route

Lemma 14.36 (the leaves of the fold, the transports as nodes of kind F
over their bent strips), Lemma 14.38 (the programs of the walk), with the quotient lemma, Lemma 12.4.

The block of a leaf at the route (`routeLeafBlk`) is the block of a leaf with the word tables after their bases
(`wordLeafBlk`) whose table entries are transports of a fixed shape (`tableLeafBlkT`): the fibres of the slots of the
old current after a base `bA`, the fibres of the directions passing the test of the read table after a base `bO`,
keyed by the column, the slot and the value, and the word table of the output after a base `bW`. Its program
(`routeLeafBlkProgram`) is the program of the blocks of the leaves with the program of the transports placing the two
templates at the bases (`transportTBlockProgram`), and runs the block when its inputs do (`routeLeafBlkProgram_run`). The blocks
have the width of a row and are unions (`length_routeLeafBlk`, `routeLeafBlk_unions`).

The base of the slot fibres is affine in the root token (`slotBaseProgram`: the labels of a token are consecutive and every
label has the same values), and the base of the ok fibres of a transport token is the start `b₀` of their segment
after the fibres of the earlier transport tokens (`okBaseProgram`, with the position `trIdxProgram` of the token among the
transport tokens). At every leaf of the walk the program reads the block of the leaf at these bases
(`routeLeafBlkP_field`, the field `blockL` of the inputs of the fold).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB)

section Blocks

variable {n : ℕ} {S : CouponSignature n} {H : Type} {Context : Type} {r : ℕ} (nb nC dS nP : ℕ)
  (island : CExpr S → Bool) (bF bC : Context → CExpr S → ℕ → ℕ → H → H → FoldDefs r)
  (bA bO bW baseIn baseOut : Context → ℕ → ℕ)

/-- **The block of a leaf at the route** (Section 12): the block of a leaf with the word tables after the bases
`baseIn` and `baseOut`, whose table entries are the transports of a fixed shape with the fibres of the slots after
`bA`, the fibres of the directions passing the test after `bO` and the word table of the output after `bW`. -/
def routeLeafBlk : Context → CExpr S → ℕ → ℕ → H → H → FoldDefs r :=
  wordLeafBlk nb nC island bF
    (tableLeafBlkT nb nC dS nP (fun x t a => bA x t + (a : ℕ))
      (fun x t col a b => bO x t + (((col : ℕ) * dS + (a : ℕ)) * nP + (b : ℕ))) (fun x t => wordKeyAt nb nC (bW x t)))
    bC baseIn baseOut

variable {nb nC dS nP island bF bC}

/-- The blocks of the leaves at the route have the width of a row when those of the leaves of kind F and of the island
cores do. -/
theorem length_routeLeafBlk (hF : ∀ x c t off ρ σ, (bF x c t off ρ σ).length = rowWidth nb nC)
    (hC : ∀ x c t off ρ σ, (bC x c t off ρ σ).length = rowWidth nb nC) (x : Context) (c : CExpr S) (t off : ℕ)
    (ρ σ : H) : (routeLeafBlk nb nC dS nP island bF bC bA bO bW baseIn baseOut x c t off ρ σ).length =
      rowWidth nb nC :=
  length_wordLeafBlk hF (fun _ _ _ _ _ _ => length_tableLeafBlkT nb nC _ _ _ _ _ _ _ _ _ _ _) hC x c t off ρ σ

/-- The blocks of the leaves at the route are unions when those of the leaves of kind F and of the island cores are. -/
theorem routeLeafBlk_unions (hF : ∀ x c t off ρ σ, ∀ df ∈ bF x c t off ρ σ, df.2 = none)
    (hC : ∀ x c t off ρ σ, ∀ df ∈ bC x c t off ρ σ, df.2 = none) (x : Context) (c : CExpr S) (t off : ℕ)
    (ρ σ : H) : ∀ df ∈ routeLeafBlk nb nC dS nP island bF bC bA bO bW baseIn baseOut x c t off ρ σ, df.2 = none :=
  wordLeafBlk_unions hF (fun _ _ _ _ _ _ => tableLeafBlkT_unions nb nC _ _ _ _ _ _ _ _ _ _ _) hC x c t off ρ σ

end Blocks

section Program

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Fintype H] {r : ℕ} {E : Type} {eE : BitEncoding E}
  (nb nC dS nP : ℕ)

/-- The bits of the input of a leaf block: an environment and a site. -/
local notation "IB" => prodBitEncoding eE (EvenProg.siteDBits H)

/-- **The program of the blocks of the leaves at the route**: the program of the blocks of the leaves with the word
tables after the bases read by `baseInP` and `baseOutP`, the transports placing their templates at the bases read by
`bAP`, `bOP` and `bWP`, the island test `islandP` at the composites. -/
def routeLeafBlkProgram (tagP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
    (islandP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
    (pF pC : Program (E × (ℕ × ℕ × H × H)) (FoldDefs r) IB (foldDefsBits r))
    (bAP bOP bWP baseInP baseOutP : Program (E × (ℕ × ℕ × H × H)) ℕ IB NB) :
    Program (E × (ℕ × ℕ × H × H)) (FoldDefs r) IB (foldDefsBits r) :=
  wordLeafBlkP nb nC tagP islandP pF (transportTBlockProgram nb nC dS nP bAP bOP bWP) pC baseInP baseOutP

/-- **The program of the blocks of the leaves at the route runs the block of the leaf** when the tag of the root token
is that of the leaf, the island test is that of the leaf at a composite, the programs of the leaves of kind F and of the
island cores run their blocks, and the base programs read the bases. -/
theorem routeLeafBlkProgram_run {Context : Type} (island : CExpr S → Bool)
    (bF bC : Context → CExpr S → ℕ → ℕ → H → H → FoldDefs r) (bA bO bW baseIn baseOut : Context → ℕ → ℕ)
    (tagP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
    (islandP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
    (pF pC : Program (E × (ℕ × ℕ × H × H)) (FoldDefs r) IB (foldDefsBits r))
    (bAP bOP bWP baseInP baseOutP : Program (E × (ℕ × ℕ × H × H)) ℕ IB NB) (x : Context) (e : E) (c : CExpr S)
    (t off : ℕ) (ρ σ : H) (htag : tagP.run (e, t) = EvenProg.rootTag c)
    (hisl : ∀ f g, c = .comp f g → islandP.run (e, t) = island (.comp f g))
    (hF : pF.run (e, (t, off, ρ, σ)) = bF x c t off ρ σ) (hC : pC.run (e, (t, off, ρ, σ)) = bC x c t off ρ σ)
    (hA : bAP.run (e, (t, off, ρ, σ)) = bA x t) (hO : bOP.run (e, (t, off, ρ, σ)) = bO x t)
    (hW : bWP.run (e, (t, off, ρ, σ)) = bW x t) (hbIn : baseInP.run (e, (t, off, ρ, σ)) = baseIn x t)
    (hbOut : baseOutP.run (e, (t, off, ρ, σ)) = baseOut x t) :
    (routeLeafBlkProgram nb nC dS nP tagP islandP pF pC bAP bOP bWP baseInP baseOutP).run (e, (t, off, ρ, σ)) =
      routeLeafBlk nb nC dS nP island bF bC bA bO bW baseIn baseOut x c t off ρ σ :=
  wordLeafBlkProgram_run nb nC island bF _ bC baseIn baseOut tagP islandP pF _ pC baseInP baseOutP x e c t off ρ σ htag hisl
    hF (transportTBlockProgram_run nb nC dS nP bA bO bW bAP bOP bWP x c e t off ρ σ hA hO hW) hC hbIn hbOut

/-- **The base of the fibres of the slots as a program**: affine in the root token, `A₀ + t κ`, the labels of a token
being consecutive and every label having the same number of values. -/
def slotBaseProgram (A₀P : Program E ℕ eE NB) (κ : ℕ) : Program (E × (ℕ × ℕ × H × H)) ℕ IB NB :=
  EvenProg.addP (A₀P.comp (projectFirst _ _))
    (multiplication.comp (((projectFirst _ _).comp (projectSecond _ _)).fanout (constant _ NB κ)))

/-- Running the program `slotBaseProgram (H := H) A₀P κ` on `(e, (t, off, ρ, σ))` returns `A₀P.run e + t *
κ`. -/
theorem slotBaseProgram_run (A₀P : Program E ℕ eE NB) (κ : ℕ) (e : E) (t off : ℕ) (ρ σ : H) :
    (slotBaseProgram (H := H) A₀P κ).run (e, (t, off, ρ, σ)) = A₀P.run e + t * κ := by
  simp only [slotBaseProgram, EvenProg.addP_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, multiplication_run]

variable {A' : Type} {eA : BitEncoding A'}

/-- **The base of the ok fibres of a transport token as a program**: the start `b₀` of the segment of the ok fibres
after the fibres of the transport tokens below the root token, `w` fibres each. -/
def okBaseProgram (b₀P : Program E ℕ eE NB) (toksP : Program E (List A') eE (listBitEncoding eA))
    (tagP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) (w : ℕ) : Program (E × (ℕ × ℕ × H × H)) ℕ IB NB :=
  EvenProg.addP (b₀P.comp (projectFirst _ _))
    (multiplication.comp
      (((trIdxProgram toksP tagP).comp ((projectFirst _ _).fanout ((projectFirst _ _).comp (projectSecond _ _)))).fanout
        (constant _ NB w)))

/-- Running the program `okBaseProgram (H := H) b₀P toksP tagP w` on `(e, (t, off, ρ, σ))` returns
`b₀P.run e + (trIdxProgram toksP tagP).run (e, t) * w`. -/
theorem okBaseProgram_run (b₀P : Program E ℕ eE NB) (toksP : Program E (List A') eE (listBitEncoding eA))
    (tagP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) (w : ℕ) (e : E) (t off : ℕ) (ρ σ : H) :
    (okBaseProgram (H := H) b₀P toksP tagP w).run (e, (t, off, ρ, σ)) = b₀P.run e + (trIdxProgram toksP tagP).run (e, t) * w := by
  simp only [okBaseProgram, EvenProg.addP_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, multiplication_run]

/-- **The program of the leaf blocks reads the block of every leaf of the walk** (Lemma 14.36; the field
`blockL` of the inputs of the fold): at a leaf `s` at the start `q'`, read at its root token and the offset of its
start, the program of the leaf blocks with the base of the slot fibres `A₀ + t κ` and the base of the ok fibres
`b₀ + i w`, `i` the position of the token among the transport tokens, runs the block of the leaf at these bases, when
the tag and the island test of the root token are those of the leaf, the programs of the leaves of kind F and of the
island cores run their blocks at the leaves, and the word-table base programs read their bases. -/
theorem routeLeafBlkP_field {Context : Type} {bits : BitEncoding Context} (island : CExpr S → Bool)
    (bF bC : Context → CExpr S → ℕ → ℕ → H → H → FoldDefs r) (bW baseIn baseOut : Context → ℕ → ℕ)
    (A₀ b₀ : Context → ℕ) (κ : ℕ) (envProgram : Program Context E bits eE)
    (offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
    (toksP : Program E (List A') eE (listBitEncoding eA)) (tagP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
    (islandP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
    (pF pC : Program (E × (ℕ × ℕ × H × H)) (FoldDefs r) IB (foldDefsBits r)) (A₀P b₀P : Program E ℕ eE NB)
    (bWP baseInP baseOutP : Program (E × (ℕ × ℕ × H × H)) ℕ IB NB)
    (Sub : Context → CExpr S → ℕ → ℕ → Prop) (Leaf : CExpr S → Prop)
    (htag : ∀ x s q' v, Sub x s q' v → Leaf s →
      tagP.run (envProgram.run x, EvenProg.rootAt q' s) = EvenProg.rootTag s)
    (hislC : ∀ x f g q' v, Sub x (.comp f g) q' v →
      islandP.run (envProgram.run x, EvenProg.rootAt q' (.comp f g)) = island (.comp f g))
    (hF : ∀ x s q' v, Sub x s q' v → Leaf s → ∀ ρ σ,
      pF.run (envProgram.run x, (EvenProg.rootAt q' s, offP.run (envProgram.run x, q'), ρ, σ)) =
        bF x s (EvenProg.rootAt q' s) (offP.run (envProgram.run x, q')) ρ σ)
    (hC : ∀ x s q' v, Sub x s q' v → Leaf s → ∀ ρ σ,
      pC.run (envProgram.run x, (EvenProg.rootAt q' s, offP.run (envProgram.run x, q'), ρ, σ)) =
        bC x s (EvenProg.rootAt q' s) (offP.run (envProgram.run x, q')) ρ σ)
    (hA₀ : ∀ x, A₀P.run (envProgram.run x) = A₀ x) (hb₀ : ∀ x, b₀P.run (envProgram.run x) = b₀ x)
    (hW : ∀ x s q' v, Sub x s q' v → Leaf s → ∀ ρ σ,
      bWP.run (envProgram.run x, (EvenProg.rootAt q' s, offP.run (envProgram.run x, q'), ρ, σ)) = bW x (EvenProg.rootAt q' s))
    (hbIn : ∀ x s q' v, Sub x s q' v → Leaf s → ∀ ρ σ,
      baseInP.run (envProgram.run x, (EvenProg.rootAt q' s, offP.run (envProgram.run x, q'), ρ, σ)) =
        baseIn x (EvenProg.rootAt q' s))
    (hbOut : ∀ x s q' v, Sub x s q' v → Leaf s → ∀ ρ σ,
      baseOutP.run (envProgram.run x, (EvenProg.rootAt q' s, offP.run (envProgram.run x, q'), ρ, σ)) =
        baseOut x (EvenProg.rootAt q' s)) :
    ∀ x s q' v, Sub x s q' v → Leaf s → ∀ ρ σ : H,
      (routeLeafBlkProgram nb nC dS nP tagP islandP pF pC (slotBaseProgram A₀P κ) (okBaseProgram b₀P toksP tagP (nb * dS * nP)) bWP
          baseInP baseOutP).run (envProgram.run x, (EvenProg.rootAt q' s, offP.run (envProgram.run x, q'), ρ, σ)) =
        routeLeafBlk nb nC dS nP island bF bC (fun x t => A₀ x + t * κ)
          (fun x t => b₀ x + (trIdxProgram toksP tagP).run (envProgram.run x, t) * (nb * dS * nP)) bW baseIn baseOut x s
          (EvenProg.rootAt q' s) (offP.run (envProgram.run x, q')) ρ σ := by
  intro x s q' v hs hl ρ σ
  refine routeLeafBlkProgram_run nb nC dS nP island bF bC _ _ bW baseIn baseOut tagP islandP pF pC _ _ bWP baseInP baseOutP
    x (envProgram.run x) s _ _ ρ σ (htag x s q' v hs hl) ?_ (hF x s q' v hs hl ρ σ) (hC x s q' v hs hl ρ σ) ?_ ?_
    (hW x s q' v hs hl ρ σ) (hbIn x s q' v hs hl ρ σ) (hbOut x s q' v hs hl ρ σ)
  · rintro f g rfl
    exact hislC x f g q' v hs
  · rw [slotBaseProgram_run, hA₀]
  · rw [okBaseProgram_run, hb₀]

end Program

end SymPlGH.Record.Direct
