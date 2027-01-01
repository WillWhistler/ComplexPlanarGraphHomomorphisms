module

public import SymPlGH.Even.Direct.Route.RouteTokenFields
public import SymPlGH.Even.Direct.Route.RouteLeafBlockP

/-!
# The program of the leaf blocks of the fold at the root tokens of the walk

Lemma 14.36 (the leaves of the fold), Lemma 14.37
(Theorem 14.1: the programs of the walk).

On the environment of the walk at the lifts of an expression (`EvenProg.envLP`), the tag of the root token of every
subterm is the tag of the subterm (`routeTok_tag_root`), and at the root token of every composite the island test of
the tokens is the island test of the composite (`routeTok_island_comp`). So at every context whose environment is read
by a program from the environment of the walk at its expression, the program of the leaf blocks at the route reads
the block of every leaf of the walk at its root token and the offset of its start (`routeFold_blockL`, the field
`blockL` of the inputs of the fold), when the programs of the blocks of the leaves of kind F and of the island cores and
the programs of the bases of the word tables read theirs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Summation (FoldDefs foldDefsBits)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL wenvLBits SubAt)

section Facts

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables M hsize Λ val}
  {LB : LedgerOps Λ} {Gl : List ℕ} {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H] {d : ℕ}
  {T : LiftedLetters RT R₀.letters H} {act : H → RT.Perms → RT.Perms} {X : CompressedExpansion R₀.signature}
  {letterP : Program (ℕ × Bool) ℕ PB NB} {letter_run : ∀ x, letterP.run x = (X.letterOf x).val}
  {code : RT.Perms ↪ Fin d} {d₀ : ℕ} {code₀ : R₀.Perms ↪ Fin d₀}
  {c : CExpr R₀.signature} {P₀ : DecoProgram} {y : List (Fin d)} {b : EvenProg.TDBase Tb Gl}
  {e : WEnvL Tb Gl R₀ H d}

/-- **The tag of the root token of a subterm is the tag of the subterm.** -/
theorem routeTok_tag_root
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {s : CExpr R₀.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v) :
    (EvenProg.tagELP Tb LB Gl R₀ H d).run (e, EvenProg.rootAt q s) = EvenProg.rootTag s := by
  subst he
  rw [EvenProg.tagELP_run, EvenProg.envLP_run]
  exact EvenProg.tag_root c hs

/-- **The island test of the tokens at the root token of a composite is the island test of the composite**, where the
island program computes the island test on tokens. -/
theorem routeTok_island_comp
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB) (isIslandC : CExpr R₀.signature → Bool)
    (hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s)
    (carriesC : Fin R₀.signature.coupons → Bool) {f g : CExpr R₀.signature} {q v : ℕ}
    (hs : SubAt c 0 0 (.comp f g) q v) :
    (EvenProg.islELP Tb LB Gl R₀ H d islandTokProgram).run (e, EvenProg.rootAt q (.comp f g)) = isIslandC (.comp f g) := by
  subst he
  exact (EvenProg.walkLayoutL_envL (T := Tb) (LB := LB) (Gl := Gl) (TL := T) (X := X) (letterP := letterP)
    (letter_run := letter_run) (code := code) (act := act) (code₀ := code₀) c P₀ y b carriesC isIslandC islandTokProgram
    hisl).island_comp f g q v hs

end Facts

section Blocks

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables M hsize Λ val}
  {LB : LedgerOps Λ} {Gl : List ℕ} {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H] {d : ℕ}
  {T : LiftedLetters RT R₀.letters H} {act : H → RT.Perms → RT.Perms} {X : CompressedExpansion R₀.signature}
  {letterP : Program (ℕ × Bool) ℕ PB NB} {letter_run : ∀ x, letterP.run x = (X.letterOf x).val}
  {code : RT.Perms ↪ Fin d} {d₀ : ℕ} {code₀ : R₀.Perms ↪ Fin d₀} {r : ℕ} (nb nC dS nP : ℕ)

/-- **The program of the leaf blocks at the route reads the block of every leaf of the walk at its root token**
(Lemmas 14.36 and 14.37; the field `blockL` of the inputs of the fold): at every context whose environment is
read from the environment of the walk at the lifts of its expression `cOf x` (`heOf`) by the tag program and the island
program (`htagE`, `hislE`), at a leaf `s` of the walk at the start `q'`, read at its root token and the offset of its
start, the program of the leaf blocks with the base of the slot fibres `A₀ + t κ` and the base of the ok fibres
`b₀ + i w` runs the block of the leaf at these bases, when the programs of the blocks of the leaves of kind F and of
the
island cores run their blocks at the leaves and the word-table base programs read their bases. -/
theorem routeFold_blockL {Context : Type} {bits : BitEncoding Context} {E : Type} {eE : BitEncoding E}
    {A' : Type} {eA : BitEncoding A'}
    (cOf : Context → CExpr R₀.signature) (eOf : Context → WEnvL Tb Gl R₀ H d)
    (heOf : ∀ x, ∃ (P₀ : DecoProgram) (b : EvenProg.TDBase Tb Gl),
      (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((cOf x, P₀), []), b) = eOf x)
    (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB) (isIslandC : CExpr R₀.signature → Bool)
    (hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s)
    (carriesC : Fin R₀.signature.coupons → Bool)
    (bF bC : Context → CExpr R₀.signature → ℕ → ℕ → H → H → FoldDefs r) (bW baseIn baseOut : Context → ℕ → ℕ)
    (A₀ b₀ : Context → ℕ) (κ : ℕ) (envProgram : Program Context E bits eE)
    (offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
    (toksP : Program E (List A') eE (listBitEncoding eA)) (tagP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
    (islandP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
    (htagE : ∀ x t, tagP.run (envProgram.run x, t) = (EvenProg.tagELP Tb LB Gl R₀ H d).run (eOf x, t))
    (hislE : ∀ x t, islandP.run (envProgram.run x, t) = (EvenProg.islELP Tb LB Gl R₀ H d islandTokProgram).run (eOf x, t))
    (pF pC : Program (E × (ℕ × ℕ × H × H)) (FoldDefs r) (prodBitEncoding eE (EvenProg.siteDBits H))
      (foldDefsBits r)) (A₀P b₀P : Program E ℕ eE NB)
    (bWP baseInP baseOutP : Program (E × (ℕ × ℕ × H × H)) ℕ (prodBitEncoding eE (EvenProg.siteDBits H)) NB)
    (hF : ∀ x s q' v, SubAt (cOf x) 0 0 s q' v → IsEvalLeaf carriesC isIslandC s → ∀ ρ σ,
      pF.run (envProgram.run x, (EvenProg.rootAt q' s, offP.run (envProgram.run x, q'), ρ, σ)) =
        bF x s (EvenProg.rootAt q' s) (offP.run (envProgram.run x, q')) ρ σ)
    (hC : ∀ x s q' v, SubAt (cOf x) 0 0 s q' v → IsEvalLeaf carriesC isIslandC s → ∀ ρ σ,
      pC.run (envProgram.run x, (EvenProg.rootAt q' s, offP.run (envProgram.run x, q'), ρ, σ)) =
        bC x s (EvenProg.rootAt q' s) (offP.run (envProgram.run x, q')) ρ σ)
    (hA₀ : ∀ x, A₀P.run (envProgram.run x) = A₀ x) (hb₀ : ∀ x, b₀P.run (envProgram.run x) = b₀ x)
    (hW : ∀ x s q' v, SubAt (cOf x) 0 0 s q' v → IsEvalLeaf carriesC isIslandC s → ∀ ρ σ,
      bWP.run (envProgram.run x, (EvenProg.rootAt q' s, offP.run (envProgram.run x, q'), ρ, σ)) = bW x (EvenProg.rootAt q' s))
    (hbIn : ∀ x s q' v, SubAt (cOf x) 0 0 s q' v → IsEvalLeaf carriesC isIslandC s → ∀ ρ σ,
      baseInP.run (envProgram.run x, (EvenProg.rootAt q' s, offP.run (envProgram.run x, q'), ρ, σ)) =
        baseIn x (EvenProg.rootAt q' s))
    (hbOut : ∀ x s q' v, SubAt (cOf x) 0 0 s q' v → IsEvalLeaf carriesC isIslandC s → ∀ ρ σ,
      baseOutP.run (envProgram.run x, (EvenProg.rootAt q' s, offP.run (envProgram.run x, q'), ρ, σ)) =
        baseOut x (EvenProg.rootAt q' s)) :
    ∀ x s q' v, SubAt (cOf x) 0 0 s q' v → IsEvalLeaf carriesC isIslandC s → ∀ ρ σ : H,
      (routeLeafBlkProgram nb nC dS nP tagP islandP pF pC (slotBaseProgram A₀P κ) (okBaseProgram b₀P toksP tagP (nb * dS * nP)) bWP
          baseInP baseOutP).run (envProgram.run x, (EvenProg.rootAt q' s, offP.run (envProgram.run x, q'), ρ, σ)) =
        routeLeafBlk nb nC dS nP isIslandC bF bC (fun x t => A₀ x + t * κ)
          (fun x t => b₀ x + (trIdxProgram toksP tagP).run (envProgram.run x, t) * (nb * dS * nP)) bW baseIn baseOut x s
          (EvenProg.rootAt q' s) (offP.run (envProgram.run x, q')) ρ σ :=
  routeLeafBlkP_field nb nC dS nP isIslandC bF bC bW baseIn baseOut A₀ b₀ κ envProgram offP toksP tagP islandP pF pC A₀P
    b₀P bWP baseInP baseOutP (fun x s q' v => SubAt (cOf x) 0 0 s q' v) (IsEvalLeaf carriesC isIslandC)
    (fun x s q' v hs _ => by
      obtain ⟨P₀, b, he⟩ := heOf x
      rw [htagE]
      exact routeTok_tag_root he hs)
    (fun x f g q' v hs => by
      obtain ⟨P₀, b, he⟩ := heOf x
      rw [hislE]
      exact routeTok_island_comp he islandTokProgram isIslandC hisl carriesC hs)
    hF hC hA₀ hb₀ hW hbIn hbOut

end Blocks

end SymPlGH.Record.Direct
