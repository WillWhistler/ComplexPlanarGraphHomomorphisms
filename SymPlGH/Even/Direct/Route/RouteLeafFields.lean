module

public import SymPlGH.Even.Direct.Route.RouteLeafKinds

/-!
# The leaf blocks of the fold with the word tables at their bases

Lemma 14.36 (the leaves of the fold), with the quotient lemma (Lemma 12.4).

The block of a leaf of the walk with the word tables of the word nodes after their bases (`wordLeafBlk`): at an
identity, a read cup and a read cap, the block of unions of the keys of the columns and the classes after the bases of
the tables of their input and output; at the other leaves the blocks of their kinds. These blocks have the width of a
row and are unions (`length_wordLeafBlk`, `wordLeafBlk_unions`), and their program places the template of the word
nodes at the bases read by programs (`wordLeafBlkP`, `wordLeafBlkProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB)

section Fields

variable {n : ℕ} {S : CouponSignature n} {H : Type} {Context : Type} {r : ℕ} (nb nC : ℕ) (island : CExpr S → Bool)
  (bF bT bC : Context → CExpr S → ℕ → ℕ → H → H → FoldDefs r) (baseIn baseOut : Context → ℕ → ℕ)

/-- The key of a column and a class after a base. -/
abbrev wordKeyAt (b : ℕ) (col : Fin nb) (K : Fin nC) : ℕ := b + ((col : ℕ) * nC + K)

/-- **The block of a leaf with the word tables after their bases** (Lemma 14.36): at an identity the keys after the
base of the table of its input, at a read cup those after the base of the table of its output, at a read cap those of
its input for its support and of its output for its output classes, and the blocks of their kinds at the other
leaves. -/
def wordLeafBlk : Context → CExpr S → ℕ → ℕ → H → H → FoldDefs r :=
  leafBlk island bF (fun x _ t _ _ _ => idBlock nb nC (wordKeyAt nb nC (baseIn x t)))
    (fun x _ t _ _ _ => wordNodeBlock nb nC (wordKeyAt nb nC (baseOut x t)) (wordKeyAt nb nC (baseOut x t)))
    (fun x _ t _ _ _ => wordNodeBlock nb nC (wordKeyAt nb nC (baseIn x t)) (wordKeyAt nb nC (baseOut x t))) bT bC

variable {nb nC island bF bT bC baseIn baseOut}

/-- The blocks of the leaves have the width of a row when those of the leaves of kind F, of the table entries and of the
island cores do. -/
theorem length_wordLeafBlk (hF : ∀ x c t off ρ σ, (bF x c t off ρ σ).length = rowWidth nb nC)
    (hT : ∀ x c t off ρ σ, (bT x c t off ρ σ).length = rowWidth nb nC)
    (hC : ∀ x c t off ρ σ, (bC x c t off ρ σ).length = rowWidth nb nC) (x : Context) (c : CExpr S) (t off : ℕ)
    (ρ σ : H) : (wordLeafBlk nb nC island bF bT bC baseIn baseOut x c t off ρ σ).length = rowWidth nb nC :=
  length_leafBlk hF (fun _ _ _ _ _ _ => length_unionBlock nb nC _ _) (fun _ _ _ _ _ _ => length_unionBlock nb nC _ _)
    (fun _ _ _ _ _ _ => length_unionBlock nb nC _ _) hT hC x c t off ρ σ

/-- The blocks of the leaves are unions when those of the leaves of kind F, of the table entries and of the island
cores are. -/
theorem wordLeafBlk_unions (hF : ∀ x c t off ρ σ, ∀ df ∈ bF x c t off ρ σ, df.2 = none)
    (hT : ∀ x c t off ρ σ, ∀ df ∈ bT x c t off ρ σ, df.2 = none)
    (hC : ∀ x c t off ρ σ, ∀ df ∈ bC x c t off ρ σ, df.2 = none) (x : Context) (c : CExpr S) (t off : ℕ) (ρ σ : H) :
    ∀ df ∈ wordLeafBlk nb nC island bF bT bC baseIn baseOut x c t off ρ σ, df.2 = none :=
  leafBlk_unions hF (fun _ _ _ _ _ _ => unionBlock_unions nb nC _ _) (fun _ _ _ _ _ _ => unionBlock_unions nb nC _ _)
    (fun _ _ _ _ _ _ => unionBlock_unions nb nC _ _) hT hC x c t off ρ σ

end Fields

section Program

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Fintype H] {r : ℕ} {E : Type} {eE : BitEncoding E} (nb nC : ℕ)

/-- The bits of the input of a leaf block: an environment and a site. -/
local notation "IB" => prodBitEncoding eE (EvenProg.siteDBits H)

/-- The program of the template of the word nodes placed at the bases read by two programs. -/
def wordNodeBlockProgram (bS bO : Bool) (baseInP baseOutP : Program (E × (ℕ × ℕ × H × H)) ℕ IB NB) :
    Program (E × (ℕ × ℕ × H × H)) (FoldDefs r) IB (foldDefsBits r) :=
  EvenProg.placeTemplateProgram baseInP baseOutP (constant _ _ (wordTmpl nb nC bS bO))

/-- **The program of the blocks of the leaves with the word tables after their bases** (Lemma 14.36): the program of
the kind of the leaf (`leafBlkP`), the template of the word nodes placed at the bases read by `baseInP` and `baseOutP`
at the identities, the read cups and the read caps. -/
def wordLeafBlkP (tagP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
    (islP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
    (pF pT pC : Program (E × (ℕ × ℕ × H × H)) (FoldDefs r) IB (foldDefsBits r))
    (baseInP baseOutP : Program (E × (ℕ × ℕ × H × H)) ℕ IB NB) :
    Program (E × (ℕ × ℕ × H × H)) (FoldDefs r) IB (foldDefsBits r) :=
  leafBlkP tagP islP pF (wordNodeBlockProgram nb nC false false baseInP baseOutP)
    (wordNodeBlockProgram nb nC true true baseInP baseOutP) (wordNodeBlockProgram nb nC false true baseInP baseOutP) pT pC

/-- **The program of the blocks of the leaves runs the block of the leaf** when the tag of the root token is that of the
leaf, the island test there is that of the leaf at a composite, the programs of the leaves of kind F, of the table
entries and of the island cores run their blocks, and the base programs read the bases of the tables. -/
theorem wordLeafBlkProgram_run {Context : Type} (island : CExpr S → Bool)
    (bF bT bC : Context → CExpr S → ℕ → ℕ → H → H → FoldDefs r) (baseIn baseOut : Context → ℕ → ℕ)
    (tagP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) (islP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
    (pF pT pC : Program (E × (ℕ × ℕ × H × H)) (FoldDefs r) IB (foldDefsBits r))
    (baseInP baseOutP : Program (E × (ℕ × ℕ × H × H)) ℕ IB NB) (x : Context) (e : E) (c : CExpr S) (t off : ℕ)
    (ρ σ : H) (htag : tagP.run (e, t) = EvenProg.rootTag c)
    (hisl : ∀ f g, c = .comp f g → islP.run (e, t) = island (.comp f g))
    (hF : pF.run (e, (t, off, ρ, σ)) = bF x c t off ρ σ) (hT : pT.run (e, (t, off, ρ, σ)) = bT x c t off ρ σ)
    (hC : pC.run (e, (t, off, ρ, σ)) = bC x c t off ρ σ) (hbIn : baseInP.run (e, (t, off, ρ, σ)) = baseIn x t)
    (hbOut : baseOutP.run (e, (t, off, ρ, σ)) = baseOut x t) :
    (wordLeafBlkP nb nC tagP islP pF pT pC baseInP baseOutP).run (e, (t, off, ρ, σ)) =
      wordLeafBlk nb nC island bF bT bC baseIn baseOut x c t off ρ σ := by
  have hw : ∀ bS bO, (wordNodeBlockProgram (r := r) nb nC bS bO baseInP baseOutP).run (e, (t, off, ρ, σ)) =
      unionBlock nb nC
        (fun col => (List.finRange nC).map fun K : Fin nC =>
          (([] : List ℕ), [(if bS then baseOut x t else baseIn x t) + ((col : ℕ) * nC + (K : ℕ))]))
        (fun col K => [(([] : List ℕ), [(if bO then baseOut x t else baseIn x t) + ((col : ℕ) * nC + (K : ℕ))])]) := by
    intro bS bO
    rw [wordNodeBlockProgram, EvenProg.placeTemplateProgram_run, constant_run, hbIn, hbOut, placeTemplate_wordTmpl]
  refine leafBlkProgram_run island bF _ _ _ bT bC tagP islP pF _ _ _ pT pC x e c t off ρ σ htag hisl hF ?_ ?_ ?_ hT hC
  · rw [hw]
    rfl
  · rw [hw, wordNodeBlock_eq]
    rfl
  · rw [hw, wordNodeBlock_eq]
    rfl

end Program

end SymPlGH.Record.Direct
