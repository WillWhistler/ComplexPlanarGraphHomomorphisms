module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeKeyed
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportFamily

/-!
# The keyed probe evaluator at the lifts at the values of the readings of a core

Lemma 14.37 (the transition tables: at every local map, the value of its local multilinear map) and Lemma 14.36 (the
support at an island core), read in the labelled frame of
Section 14.

The keyed handles of the probe evaluator at the lifts (`localHKL`, `leafHKL`) read the oracle only through the turn
tuple of the node (`oracleTurns` at a local map, `oracleTurnsK` at a leaf): they are the entries of least weight at a
turn tuple (`localKeyTL`, `leafKeyTL`) at the turn tuple of the oracle (`localHKL_eq_localKeyTL`,
`leafHKLw_eq_leafKeyTL`). So at a node read at the right lift `ρ`, the label `h` and the twist `s`, the keyed handles
are the tables `coreLTL`, `corePTL` at `(c, off, ρ, s)` of the values of the readings: the codes of the variables
followed by the turn tuple, the code of the label and at a leaf the selected output word (`localHKL_eq_coreLTL`,
`leafHKL_eq_corePTL`), the label read back from its code by `twistOf`. A node of the kind of a leaf is a leaf of the
probe evaluator (`probeLeaf_of_coreKind`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The keyed handles at the lifts at a turn tuple -/

section KeyedT

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ}
variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (ws : WordProgram) (wp : CExpr S → List ℕ) (A : SelAlg R) (P : ProbeTables M hsize Λ val)
  (X : CompressedExpansion S) (wt : Λ → ℕ)
  (Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop) (lift : Fin n → H)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : LiftSelAlg n readers R.Perms H mv) (ty : List (Fin n) → H → List (Fin R.letters))
  (prowL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
    ∀ tv : List (Σ a : Fin n, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks → M.PRow)
  (lmatL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H → M.LMat)

/-- **The entry of a local map at the lifts at a turn tuple** (Lemma 14.37): the entry of least weight representing
its local matrix at the lifts, into the typed output word at its left lift, at every labelling consistent at the
lift reading the tuple `y` and the turn tuple `τ`. -/
def localKeyTL (f : CExpr S) (y τ : List (Fin d)) (ρ : H) (h : R.Perms) (s : H) : P.LEntry :=
  choiceEntryW (P.plw wt) fun x => ∀ (E : Σ u v, OExpr S u v) (ps : List ℕ),
    CExpr.expandVars X ws f = some (E, ps) → ∀ ℓ, Cons ρ E.2.2 ℓ → Agrees code hrL E.2.2 ℓ ps y →
      Agrees code hrL E.2.2 ℓ (wordCoords ws X wp f) τ →
        P.LRepresents x (ty E.2.1 (leftLift lift E.2.1 ρ)) (lmatL ρ E.2.2 ℓ h s)

/-- **The entry of a leaf at the lifts at a turn tuple** (Lemma 14.37): the entry of least weight
representing its probe row at the lifts at the selected word `svw` and the output column, at every labelling
consistent at the lift reading the tuple `y` and the turn tuple `τ`. -/
def leafKeyTL (c : CExpr S) (y τ : List (Fin d)) (ρ : H) (h : R.Perms) (s : H)
    (svw : List (Σ a : Fin n, Fin (readers a))) (col : Fin M.blocks) : P.Entry :=
  choiceEntryW (P.pew wt) fun x => ∀ (E : Σ u v, OExpr S u v) (ps : List ℕ),
    CExpr.expandVars X ws c = some (E, ps) → ∀ ℓ, Cons ρ E.2.2 ℓ → Agrees code hrL E.2.2 ℓ ps y →
      Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) τ →
        ∀ ev : svw.map Sigma.fst = E.2.1, P.Represents x (prowL ρ E.2.2 ℓ h s svw ev col)

/-! ## The tables at the values of the readings -/

/-- **The table of the local maps at the values at the lifts** (Lemmas 14.36 and 14.37): at a node read at the
right lift `ρ` and the twist `s`, at a value, the entry at the codes of its variables, the turn tuple after them and
the label read off its code by `twistOf`. -/
def coreLTL (twistOf : ℕ → R.Perms) (c : CExpr S) (_off : ℕ) (ρ s : H)
    (v : List (Fin d) × ℕ × List (Σ a : Fin n, Fin (readers a))) : P.LEntry :=
  localKeyTL code hrL ws wp P X wt Cons lift ty lmatL c (v.1.take (nVars c)) (v.1.drop (nVars c)) ρ (twistOf v.2.1) s

/-- **The table of the leaves at the values at the lifts** (Lemmas 14.36 and 14.37): at a node read at the
right lift `ρ` and the twist `s`, at a value, the entry at the codes of its variables, the turn tuple after them, the
label read off its code by `twistOf` and the selected output word. -/
def corePTL (twistOf : ℕ → R.Perms) (c : CExpr S) (_off : ℕ) (ρ s : H)
    (v : List (Fin d) × ℕ × List (Σ a : Fin n, Fin (readers a))) (col : Fin M.blocks) : P.Entry :=
  leafKeyTL code hrL ws wp P X wt Cons prowL c (v.1.take (nVars c)) (v.1.drop (nVars c)) ρ (twistOf v.2.1) s v.2.2
    col

/-- **The keyed handle of a local map at the lifts is the table at the value of its reading** (Lemma 14.37): at the
codes `ys` of its variables followed by the turn tuple of the oracle, and the code of the label, when `twistOf` reads
the labels back from their codes. -/
theorem localHKL_eq_coreLTL {twistOf : ℕ → R.Perms} (htw : ∀ h, twistOf (code h) = h) (O : ℕ → A.Sel)
    (c : CExpr S) (ys : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (hys : ys.length = nVars c) :
    localHKL code hr hrL ws wp A P X O wt Cons lift ty lmatL c ys off ρ h s =
      coreLTL code hrL ws wp P X wt Cons lift ty lmatL twistOf c off ρ s
        (ys ++ oracleTurns hr A O c off, (code h : ℕ), []) := by
  show _ = localKeyTL code hrL ws wp P X wt Cons lift ty lmatL c ((ys ++ oracleTurns hr A O c off).take (nVars c))
    ((ys ++ oracleTurns hr A O c off).drop (nVars c)) ρ (twistOf (code h : ℕ)) s
  rw [List.take_left' hys, List.drop_left' hys, htw]
  rfl

omit [Group H] in
/-- **The keyed handle of a leaf at the lifts is the table at the value of its reading** (Lemma 14.37): at the codes
`ys` of its variables followed by the turn tuple of the oracle, the code of the label and the selected output word,
when `twistOf` reads the labels back from their codes. -/
theorem leafHKL_eq_corePTL {twistOf : ℕ → R.Perms} (htw : ∀ h, twistOf (code h) = h) (O : ℕ → A.Sel) (KT : ℕ)
    (c : CExpr S) (ys : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (sv : AL.Sel) (col : Fin M.blocks)
    (hys : ys.length = nVars c) :
    leafHKL code hr hrL ws wp A P X O wt Cons AL prowL KT c ys off ρ h s sv col =
      corePTL code hrL ws wp P X wt Cons prowL twistOf c off ρ s
        (ys ++ oracleTurnsK hr A O KT c off, (code h : ℕ), AL.den sv) col := by
  show _ = leafKeyTL code hrL ws wp P X wt Cons prowL c ((ys ++ oracleTurnsK hr A O KT c off).take (nVars c))
    ((ys ++ oracleTurnsK hr A O KT c off).drop (nVars c)) ρ (twistOf (code h : ℕ)) s (AL.den sv) col
  rw [List.take_left' hys, List.drop_left' hys, htw]
  rfl

end KeyedT

/-! ## The leaves of the probe evaluator -/

/-- **A node of the kind of a leaf is a leaf of the probe evaluator** (Lemma 14.37): a leaf coupon is a table
coupon, and an enlarged leaf is a composite whose first arm is not a table coupon, so not a local map, and which is
not a word subdivision. -/
theorem probeLeaf_of_coreKind {n : ℕ} {S : CouponSignature n} {closeL localL stripL leafL : ℕ → Bool}
    {c : CExpr S} (h : coreKind localL stripL leafL c = .leaf) :
    ProbeLeaf (isLocalC closeL localL) (isStripC stripL) c := by
  cases c with
  | table l s t => trivial
  | comp f g =>
      have hf : ∀ l s t, f ≠ .table l s t := by
        rintro l s t rfl
        revert h
        simp only [coreKind]
        split_ifs <;> simp
      cases f with
      | table l s t => exact absurd rfl (hf l s t)
      | _ => exact ⟨rfl, fun _ _ _ _ => rfl⟩
  | _ =>
      exfalso
      revert h
      simp only [coreKind]
      all_goals (first | (split_ifs <;> simp_all) | (split <;> simp_all) | simp_all)

end SymPlGH.Evaluation.Odd.Record
