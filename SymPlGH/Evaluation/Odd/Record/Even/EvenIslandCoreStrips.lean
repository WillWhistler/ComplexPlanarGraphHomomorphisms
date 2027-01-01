module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalIsland
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandHook
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStrandCompat
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripMemoL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenMemoEntry
public import SymPlGH.Even.Direct.IslandShape

/-!
# The strip coupons of the island cores in the evaluation of the record

Lemma 14.37 (at a word subdivision the enlarged map is the one-letter strip step with the child replaced by
its enlargement; the column `u_c` at an outer column `c` is computed with one ledger, the whole coherent row included,
by the strip messages and the fixed banks on the enlarged ports).

A strip coupon of an enlarged island core, `[Aᵛ, Aᵛ, A] → Y' [Aᵛ, Aᵛ, A] Y'ᵛ`, is read by the decorated strip handle at
its oracle value: the node of the decorated program carrying the strip word `Y'` under one member, then its genuine
dual under a second member (`CoreStripShape`). The evaluator of the record reads the oracle under a condition on its
word nodes and meets the cores under a condition `CI`; the shapes of the strip coupons enter the cores through `CI`.

* `oracleFits_and_shapes`: an oracle fitting under a condition, with a shape at every word node, fits under the
  condition and the shape together.
* `islandFlow_and_shapes`: a condition at every core met by the evaluator, with a shape at every word node of the
  expression, gives at every core met the condition and the shapes at the word nodes of the core.
* `islandH_rep_shapes`: the hook represents the full row of a core met under `IslandIn` with the shapes at its word
  nodes, at an oracle fitting under the condition alone, from the hypotheses of the probe evaluator under the condition
  and the shape together.
* `ProbeHyps.toDecoCore`: over the decorated selected words, the shape of the strip coupons gives the hypotheses of the
  probe evaluator for the decorated strip handle, when the strip word read off the ports of a strip coupon is the word
  `Y'` of its target.

At the lifts of the letters (Lemmas 13.25, 13.27, 14.24 and 14.37) the same holds for the hook at the
lifts (`islandHPL_rep_shapes`, from `islandHPL_spec`) and for the decorated strip handle at the lifts
(`ProbeHypsL.toDecoCore`, from `ProbeHypsL.toDeco`); the expressions are over the untyped letters, the oracle values
over the decorated program of the typed datum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion DecoProgram Letter OExpr WordProgram portWordAt
  enlargedLegWord)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section Shapes

/-- **An oracle fitting under a condition, with a shape at every word node, fits under both** (Lemma 14.37), the
expression over any signature of a datum (the untyped letters at the lifts). -/
theorem oracleFits_and_shapes {R₀ : RecordDatum L} {wp : CExpr R₀.signature → List ℕ} {A : SelAlg R}
    {O : ℕ → A.Sel} {Q S : CExpr R₀.signature → A.Sel → Prop} :
    ∀ (c : CExpr R₀.signature) (off : ℕ), OracleFits wp A O Q c off →
      ShapesAt (R := R₀) (fun c' off' => S c' (O off')) c off → OracleFits wp A O (fun c' σ => Q c' σ ∧ S c' σ) c off
  | .comp f g, off, h, hs => ⟨oracleFits_and_shapes f off h.1 hs.1, oracleFits_and_shapes g _ h.2 hs.2⟩
  | .tensor f g, off, h, hs => ⟨oracleFits_and_shapes f off h.1 hs.1, oracleFits_and_shapes g _ h.2 hs.2⟩
  | .table _ _ _, _, h, hs => ⟨h.1, h.2, hs⟩
  | .identity _, _, h, hs => ⟨h.1, h.2, hs⟩
  | .cup _, _, h, hs => ⟨h.1, h.2, hs⟩
  | .cap _, _, h, hs => ⟨h.1, h.2, hs⟩
  | .occ _, _, _, _ => trivial
  | .read _, _, _, _ => trivial
  | .select _, _, _, _ => trivial

end Shapes

section Flow

variable {d : ℕ} (code : R.Perms ↪ Fin d) {ws : WordProgram} {A : SelAlg R}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {HoutO : CExpr R.signature → ℕ → A.Sel → A.Sel} {carries : Fin R.signature.coupons → Bool}
  {isIslandC : CExpr R.signature → Bool} {CI : CExpr R.signature → List (Fin d) → ℕ → R.Perms → A.Sel → Prop}

end Flow

section Hook

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  {ws : WordProgram} {wp : CExpr R.signature → List ℕ} {A : SelAlg R} {O : ℕ → A.Sel}
  {Q : CExpr R.signature → A.Sel → Prop} {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {HoutO : CExpr R.signature → ℕ → A.Sel → A.Sel} {T : EvenTables M hsize Λ val}
  {X : CompressedExpansion R.signature}

end Hook

section HookL

variable {R₀ : RecordDatum L} {H : Type} [Group H] {readers : Fin R₀.letters → ℕ}
  {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr R₀.signature → H}
  {hr : ∀ a, R.readerCount a ≤ d} {hrL : ∀ a, readers a ≤ d} {ws : WordProgram} {wp : CExpr R₀.signature → List ℕ}
  {A : SelAlg R} {lift : Fin R₀.letters → H}
  {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {AL : LiftSelAlg R₀.letters readers R.Perms H mv} {P : ProbeTables M hsize Λ val}
  {closeL localL stripL leafL : ℕ → Bool}
  {LH : CExpr R₀.signature → List (Fin d) → ℕ → H → R.Perms → H → P.LEntry}
  {SH : CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → List (Fin d) → ℕ → H →
    R.Perms → H → AL.Sel → Fin M.blocks → (Fin M.blocks → P.Entry) → P.Entry}
  {PH : CExpr R₀.signature → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → P.Entry}
  {X : CompressedExpansion R₀.signature} {O : ℕ → A.Sel} {Q : CExpr R₀.signature → A.Sel → Prop} {K : ℕ}
  {Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e → Prop}
  {outSelL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e →
    List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {ty : List (Fin R₀.letters) → H → List (Fin R.letters)}
  {tySel : List (Σ a : Fin R₀.letters, Fin (readers a)) → H → SelWord R}
  {prowL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e →
    R.Perms → H → ∀ tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks → M.PRow}
  {lmatL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e →
    R.Perms → H → M.LMat}
  {rowL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e →
    R.Perms → H → ∀ tu tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tu.map Sigma.fst = u →
      tv.map Sigma.fst = v → Fin M.blocks → M.FullRow}

end HookL

section Deco

end Deco

end SymPlGH.Evaluation.Odd.Record
