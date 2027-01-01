module

public import SymPlGH.Evaluation.Odd.Record.BendingDensity

/-!
# The densities of the bent shape from their constructor steps

Lemma 15.23 (the cut at an internal edge; the product of the block
densities), Lemma 15.17 (the density at a completed leaf), Lemma 15.17 (the readers select the pieces).

`DensityAt V K U hU t ℓ`: the conclusion of `FlatTreeDensities` for one tree state `t` on a word `w`
read as the pieces `U` (`hU : U.map base = w`). The statement holds for all tree states without
grows once it holds at a state coupon (`VertexStep`, Lemma 15.17), is kept by a reader
(`ReadStep`), by a state inserted in a gap (`InsertStep`) and by juxtaposition
(`JuxtaposeStep`) — the last two the product of Lemma 15.23: the density of the new state is the
graded product of the two densities, the blocks of the positions before the gap twisted by the label
of the inserted state. `flatTreeDensities_of_steps` is the induction. `CapDensityAt`, the steps
`CapDoneStep`, `CapStep` and `capSystemDensities_of_steps` are the same for cap systems.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum Bend

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  (V : VerificationData R laws)
  (K : (k : Fin R.signature.coupons) → (Fin 6 → R.Perms) →
    (Fin (R.signature.output k).length → Option (Fin V.pieces × R.Perms)) → Fin V.blockCount)

/-- **The block density statement for one tree state**, on a word read as the pieces `U`. -/
def DensityAt {w : List (Fin R.letters)} (U : List (Fin V.pieces)) (hU : U.map V.base = w)
    (t : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount t) : Prop :=
  ∃ c : L.K, (∃ lam : ℝ, 0 ≤ lam ∧ L.complexEmbedding c = lam) ∧
    (∀ kp ∈ treeBlockList R.slotAct (fun x => K x.coupon (vertexLabelSix x.labels)
        fun j => treeOutputKeys U x j.val) t ℓ,
      kp.2.map (fun q => U[q]?) = (V.blockSites kp.1).map some) ∧
    ∃ y ∈ V.diagrams [] U, act laws V.pass U (c • y) = V.stateDensity U (hU ▸ termOf R laws t ℓ) ∧
      V.omega [] U (cplx y) = spinorDensity U fun s =>
        blockProductC V.parity V.blockCoeff U
          (treeBlockList R.slotAct (fun x => K x.coupon (vertexLabelSix x.labels)
            fun j => treeOutputKeys U x j.val) t ℓ) (wordIdxNats s)

/-- The statement for a tree state at every reading of its word as pieces and every labelling. -/
def DensityAll {w : List (Fin R.letters)} (t : Expr R.signature [] w) : Prop :=
  ∀ (U : List (Fin V.pieces)) (hU : U.map V.base = w) ℓ, DensityAt V K U hU t ℓ

/-- **(Lemma 15.17)**: a reader on one letter keeps the statement. -/
def ReadStep : Prop :=
  ∀ {l r : List (Fin R.letters)} {a : Fin R.letters} (s : Expr R.signature [] (l ++ [a] ++ r)),
    IsFlatTreeState s → DensityAll V K s →
      DensityAll V K (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)))

/-- **(Section 15) at an inserted state**: a state coupon inserted in a gap keeps the statement. -/
def InsertStep : Prop :=
  ∀ {l r : List (Fin R.letters)} (s : Expr R.signature [] (l ++ [] ++ r))
    (k : Fin R.signature.coupons) (h : R.signature.input k = []),
    IsFlatTreeState s → DensityAll V K s →
      DensityAll V K (h ▸ Expr.coupon k : Expr R.signature [] (R.signature.output k)) →
      DensityAll V K (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l)
        (h ▸ Expr.coupon k : Expr R.signature [] (R.signature.output k))) (Expr.id r)))

/-- **(Section 15) at a juxtaposition**: juxtaposition keeps the statement. -/
def JuxtaposeStep : Prop :=
  ∀ {w w' : List (Fin R.letters)} (s : Expr R.signature [] w) (s' : Expr R.signature [] w'),
    IsFlatTreeState s → IsFlatTreeState s' → DensityAll V K s → DensityAll V K s' →
      DensityAll V K (Expr.tensor s s')

variable (Kc : (k : Fin R.signature.coupons) → (Fin 6 → R.Perms) →
    (Fin (R.signature.input k).length → Option (Fin V.pieces × R.Perms)) → Fin V.blockCount)

/-- **The block density statement for one cap system**, on a word read as the pieces `U`. -/
def CapDensityAt {w : List (Fin R.letters)} (U : List (Fin V.pieces)) (hU : U.map V.base = w)
    (c : Expr R.signature w []) (ℓ : Expr.Labels R.Perms R.readerCount c) : Prop :=
  ∃ a : L.K, (∃ lam : ℝ, 0 ≤ lam ∧ L.complexEmbedding a = lam) ∧
    (∀ kp ∈ capBlockListTw (capBlockIndexTw R Kc U) c ℓ,
      kp.2.map (fun q => U[q]?) = (V.blockSites kp.1).map some) ∧
    ∃ y ∈ V.diagrams [] U, act laws V.pass U (a • y) = V.costateDensity U (hU ▸ termOf R laws c ℓ) ∧
      V.omega [] U (cplx y) = spinorDensity U fun s =>
        blockProductC V.parity V.blockCoeff U
          (capBlockListTw (capBlockIndexTw R Kc U) c ℓ) (wordIdxNats s)

/-- The statement for a cap system at every reading of its word as pieces and every labelling. -/
def CapDensityAll {w : List (Fin R.letters)} (c : Expr R.signature w []) : Prop :=
  ∀ (U : List (Fin V.pieces)) (hU : U.map V.base = w) ℓ, CapDensityAt V Kc U hU c ℓ

/-- **(Section 15), last sentence, at one cap**: a cap of two adjacent letters followed by a cap
system keeps the statement (the cup density is the two-position density of the cap, times the
density of the rest, the positions before the cap twisted by its label). -/
def CapStep : Prop :=
  ∀ {l r : List (Fin R.letters)} (k : Fin R.signature.coupons) (hk : R.signature.output k = [])
    (rest : Expr R.signature (l ++ [] ++ r) []),
    IsCapSystem rest → CapDensityAll V Kc rest →
      CapDensityAll V Kc (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
        (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) rest)

end SymPlGH.Evaluation.Odd.Record
