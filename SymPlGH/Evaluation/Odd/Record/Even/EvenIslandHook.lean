module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandForm

/-!
# The island hook of the row evaluator

Lemmas 14.22 and 14.37.

The row evaluator reaches the core `J` of an island owner as the second arm of the owner's composite, at the twist `1`,
with the selected input word `[s]` of the dual letter of the current. Its entry at the column `col` is the read-off at
the input lines of `[s]` of the probe entry of the whole core at the output column `col` (`islandH`): the probe
evaluator evaluates the closure as a local map of the core, and the read-off is the closure's last step. `islandH_spec`
proves that the entry represents the full row of the core.

At the lifts of the letters (Lemmas 13.25, 13.27 and 14.24) the core is read at a right lift `ρ`, at the label
and the twist `1`, with the selected input word `[x]` of an untyped letter: the hook at the lifts (`islandHPL`) is the
read-off at the input lines of the typed selected letter of `[x]` at its left lift of the probe entry at the lifts of
the core (`evalPL`), and `islandHPL_spec` proves that it represents the row at the lifts of the core, under the laws of
the probe rows at the lifts (`LiftedProbeLaws`) and the hypotheses `ProbeHypsL`, the core twisted or not.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section Hook

variable {d : ℕ} (code : R.Perms ↪ Fin d) (ws : SymPlGH.Record.Direct.WordProgram) (wp : CExpr R.signature → List ℕ)
  (A : SelAlg R) (P : ProbeTables M hsize Λ val) {T : EvenTables M hsize Λ val} (Rd : ReadTables P T)
  (closeL localL stripL : ℕ → Bool)
  (LH : CExpr R.signature → List (Fin d) → ℕ → R.Perms → P.LEntry)
  (SH : CExpr R.signature → CExpr R.signature → CExpr R.signature → CExpr R.signature → List (Fin d) → ℕ →
    R.Perms → A.Sel → Fin M.blocks → (Fin M.blocks → P.Entry) → P.Entry)
  (PH : CExpr R.signature → List (Fin d) → ℕ → R.Perms → A.Sel → Fin M.blocks → P.Entry)

/-- **The island hook** (Lemma 14.37): at the selected input letter `s` of the core, the read-off at the input lines of
`[s]` of the probe entry of the core at the output column, with the output selected word `sv`. -/
def islandH (J : CExpr R.signature) (ys : List (Fin d)) (off : ℕ) (σ sv : A.Sel) (col : Fin M.blocks) : T.Entry :=
  match A.den σ with
  | [s] => Rd.readE s col
      (evalP code ws A P (isLocalC closeL localL) (isStripC stripL) LH SH PH J ys off 1 sv col)
  | _ => none

end Hook

section Spec

variable {d : ℕ} {code : R.Perms ↪ Fin d} {hr : ∀ a, R.readerCount a ≤ d}
  {ws : SymPlGH.Record.Direct.WordProgram} {wp : CExpr R.signature → List ℕ} {A : SelAlg R}
  {P : ProbeTables M hsize Λ val} {closeL localL stripL leafL : ℕ → Bool}
  {LH : CExpr R.signature → List (Fin d) → ℕ → R.Perms → P.LEntry}
  {SH : CExpr R.signature → CExpr R.signature → CExpr R.signature → CExpr R.signature → List (Fin d) → ℕ →
    R.Perms → A.Sel → Fin M.blocks → (Fin M.blocks → P.Entry) → P.Entry}
  {PH : CExpr R.signature → List (Fin d) → ℕ → R.Perms → A.Sel → Fin M.blocks → P.Entry}
  {X : CompressedExpansion R.signature} {O : ℕ → A.Sel} {Q : CExpr R.signature → A.Sel → Prop} {K : ℕ}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

end Spec

/-! ## The island hook at the lifts -/

section LiftedHook

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ}
variable {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (ws : SymPlGH.Record.Direct.WordProgram) (lift : Fin n → H)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : LiftSelAlg n readers R.Perms H mv) (P : ProbeTables M hsize Λ val) {T : EvenTables M hsize Λ val}
  (Rd : ReadTables P T) (tySel : List (Σ a : Fin n, Fin (readers a)) → H → SelWord R) (closeL localL stripL : ℕ → Bool)
  (LH : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → P.LEntry)
  (SH : CExpr S → CExpr S → CExpr S → CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks →
    (Fin M.blocks → P.Entry) → P.Entry)
  (PH : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → P.Entry)

/-- **The island hook at the lifts** (Lemmas 13.25, 13.27, 14.24 and 14.37): at the right lift `ρ` and the selected
input letter `x` of the core, the read-off at the input lines of the typed selected letter of `[x]` at its left lift of
the probe entry at the lifts of the core at the output column, at the label and the twist `1`, with the output selected
word `sv`. -/
def islandHPL (J : CExpr S) (ys : List (Fin d)) (off : ℕ) (ρ : H) (σ sv : AL.Sel) (col : Fin M.blocks) : T.Entry :=
  match AL.den σ with
  | [x] =>
      match tySel [x] (leftLift lift [x.1] ρ) with
      | [sx] => Rd.readE sx col
          (evalPL code act inProgram outP ws AL P (isLocalC closeL localL) (isStripC stripL) LH SH PH J ys off ρ 1 1 sv col)
      | _ => none
  | _ => none

end LiftedHook

section LiftedSpec

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ}
variable {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr S → H}
  {hr : ∀ a, R.readerCount a ≤ d} {hrL : ∀ a, readers a ≤ d}
  {ws : SymPlGH.Record.Direct.WordProgram} {wp : CExpr S → List ℕ} {A : SelAlg R} {lift : Fin n → H}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {AL : LiftSelAlg n readers R.Perms H mv} {P : ProbeTables M hsize Λ val} {closeL localL stripL leafL : ℕ → Bool}
  {LH : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → P.LEntry}
  {SH : CExpr S → CExpr S → CExpr S → CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks →
    (Fin M.blocks → P.Entry) → P.Entry}
  {PH : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → P.Entry}
  {X : CompressedExpansion S} {O : ℕ → A.Sel} {Q : CExpr S → A.Sel → Prop} {K : ℕ}
  {Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop}
  {outSelL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e →
    List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {ty : List (Fin n) → H → List (Fin R.letters)} {tySel : List (Σ a : Fin n, Fin (readers a)) → H → SelWord R}
  {prowL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
    ∀ tv : List (Σ a : Fin n, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks → M.PRow}
  {lmatL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H → M.LMat}
  {rowL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
    ∀ tu tv : List (Σ a : Fin n, Fin (readers a)), tu.map Sigma.fst = u → tv.map Sigma.fst = v →
      Fin M.blocks → M.FullRow}

/-- **The island hook at the lifts represents the row at the lifts of the island core**
(Lemmas 10.3, 13.25, 14.24 and 14.37) at the label and the twist `1`, at every right lift and every
consistent labelling at the lift whose selected
labels are the tuple and whose labels at the word coordinates are the turn tuple read from the oracle, for the selected
input letter `x` of the core whose typed selected letter is of a line letter, and the output selected word read from
`[x]` whose typed selected word is of line letters: under the laws of the probe rows at the lifts and the hypotheses of
the probe evaluator at the lifts for the tests of the four label classes with a bound `K ≥ 1` of the ports, when the
word subdivisions of the core have their outer words around their source words, and when the lines of the row evaluator
contain the read-offs of the probe representatives. -/
theorem islandHPL_spec (PL : LiftedProbeLaws hsize lift act mv Cons outSelL ty tySel prowL lmatL rowL)
    (HP : ProbeHypsL code hr hrL outP ws wp A lift AL P (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) LH
      SH PH X O Q K Cons outSelL ty tySel prowL lmatL)
    (hinP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      inProgram c = wordPerm lift E.1)
    (houtP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      outP c = wordPerm lift E.2.1)
    (htop : ∀ c : CExpr S, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2),
        Cons ρ E.2.2 ℓ → Expr.top E.2.2 ℓ = 1)
    (hK : 1 ≤ K) {T : EvenTables M hsize Λ val} (Rd : ReadTables P T)
    (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (hreadT : ∀ (z : Σ a : Fin R.letters, Fin (R.readerCount a)) (c' : Fin M.blocks) (r : Fin P.n),
      InLines T.rep (M.readRow hsize [z] rfl c' (P.rep r)))
    (J : CExpr S) (hJ : IslandCoreC closeL localL stripL leafL J)
    (hpw : ProbeWords ws (isLocalC closeL localL) (isStripC stripL) J)
    {E : Σ u v, OExpr S u v} {ps : List ℕ} (hE : CExpr.expandVars X ws J = some (E, ps)) (ρ : H)
    (ℓ : Expr.Labels R.Perms readers E.2.2) (ys : List (Fin d)) (off : ℕ) (hc : Cons ρ E.2.2 ℓ)
    (hy : Agrees code hrL E.2.2 ℓ ps ys) (hfit : OracleFits wp A O Q J off)
    (hw : Agrees code hrL E.2.2 ℓ (wordCoords ws X wp J) (oracleTurns hr A O J off))
    (σ : AL.Sel) (x : Σ a : Fin n, Fin (readers a)) (hσ : AL.den σ = [x])
    (sx : Σ a : Fin R.letters, Fin (R.readerCount a)) (hsx : tySel [x] (leftLift lift E.1 ρ) = [sx])
    (hs : M.isLine sx.1) (eu : [x].map Sigma.fst = E.1) (sv : AL.Sel)
    (svw : List (Σ a : Fin n, Fin (readers a))) (hsv : AL.den sv = svw) (ev : svw.map Sigma.fst = E.2.1)
    (hl : ∀ z ∈ tySel svw (leftLift lift E.2.1 ρ), M.isLine z.1)
    (hgh : svw = outSelL ρ E.2.2 ℓ (mv 1 (leftLift lift E.1 ρ) [x])) (col : Fin M.blocks) :
    T.Represents (islandHPL code act inProgram outP ws lift AL P Rd tySel closeL localL stripL LH SH PH J ys off ρ σ sv col)
      (rowL ρ E.2.2 ℓ 1 1 [x] svw eu ev col) := by
  have hsx' : tySel [x] (leftLift lift [x.1] ρ) = [sx] := by
    have hx : [x.1] = E.1 := eu
    rw [hx]
    exact hsx
  unfold islandHPL
  simp only [hσ, hsx']
  exact readE_evalPL_spec PL HP hinP houtP htop hK Rd J (probeForm_of_islandCoreC hdisj hJ) hpw hE ρ ℓ ys off hc hy
    hfit hw x sx hsx hs eu sv svw hsv ev hl hgh col hreadT

end LiftedSpec

end SymPlGH.Evaluation.Odd.Record
