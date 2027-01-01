module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalCompressed
public import SymPlGH.Evaluation.Odd.Record.CompatSumBlind

/-!
# The turn tuple read from an oracle

Lemma 14.37.

The turn slots of the word nodes are read from an oracle `O : ℕ → A.Sel` keyed by word node: the word node at offset
`off`, its index among the word nodes of the expression, reads the selected word `O off` (its letters with their
slots, in a representation of selected words), and composites and tensor products pass to their second arm the offset
after the word nodes of the first (`nWord`). Every word node has its own key, a word node without turn slots included.
The expression may be over another signature than the oracle values: at the lifts of the letters the text is over the
untyped letters and the oracle values are selected words of the typed datum.

* `selTurns`: the slots of a selected word as labels; `nWord`: the number of word nodes; `oracleTurns`: the turn
  tuple read from an oracle (the concatenation, word node by word node, of the slots of its values); `OracleFits`:
  the oracle values have the lengths of the turn slots;
* `length_oracleTurns`, `oracleTurns_arms`, `agrees_wordCoords_arms`: the turn tuple of a composite or tensor product
  splits into those of its arms, and so does the agreement of a labelling at the word coordinates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

/-- **The slots of a selected word as labels**: the slot of every letter, in order. -/
def selTurns (s : SelWord R) : List (Fin d) :=
  s.map fun x => ⟨x.2.val, lt_of_lt_of_le x.2.isLt (hr x.1)⟩

/-- The turn tuple of a selected word has its length. -/
@[simp] theorem length_selTurns (s : SelWord R) : (selTurns hr s).length = s.length := by
  simp [selTurns]

/-- The turn tuple of a concatenation is the concatenation of the turn tuples. -/
theorem selTurns_append (s s' : SelWord R) : selTurns hr (s ++ s') = selTurns hr s ++ selTurns hr s' := by
  simp [selTurns]

section Count

variable {n : ℕ} {S : CouponSignature n}

/-- **The number of word nodes of a node**: the oracle is keyed by word node, and a composite or tensor product reads
the oracle of its second arm after the word nodes of the first. -/
def nWord : CExpr S → ℕ
  | .comp f g => nWord f + nWord g
  | .tensor f g => nWord f + nWord g
  | .table _ _ _ => 1
  | .identity _ => 1
  | .cup _ => 1
  | .cap _ => 1
  | _ => 0

end Count

section Turns

variable {n : ℕ} {S : CouponSignature n} (wp : CExpr S → List ℕ) (A : SelAlg R) (O : ℕ → A.Sel)
  (Q : CExpr S → A.Sel → Prop)

/-- **The turn tuple read from an oracle** at an offset: the slots of the oracle value at every word node, in the
order of the word nodes, the second arm of a composite or tensor product read at the offset after the word nodes of the
first. The expression may be over another signature than the oracle values (at the lifts of the letters, the untyped
text and the selected words of the typed datum). -/
def oracleTurns : CExpr S → ℕ → List (Fin d)
  | .comp f g, off => oracleTurns f off ++ oracleTurns g (off + nWord f)
  | .tensor f g, off => oracleTurns f off ++ oracleTurns g (off + nWord f)
  | .table _ _ _, off => selTurns hr (A.den (O off))
  | .identity _, off => selTurns hr (A.den (O off))
  | .cup _, off => selTurns hr (A.den (O off))
  | .cap _, off => selTurns hr (A.den (O off))
  | _, _ => []

/-- **The oracle fits a node** at an offset: at every word node the value at its offset has as many letters
as the node has turn slots and satisfies `Q` (a condition on the oracle values of the word nodes, such as their
letters). -/
def OracleFits : CExpr S → ℕ → Prop
  | .comp f g, off => OracleFits f off ∧ OracleFits g (off + nWord f)
  | .tensor f g, off => OracleFits f off ∧ OracleFits g (off + nWord f)
  | .table l s t, off => (A.den (O off)).length = (wp (.table l s t)).length ∧ Q (.table l s t) (O off)
  | .identity q, off => (A.den (O off)).length = (wp (.identity q)).length ∧ Q (.identity q) (O off)
  | .cup q, off => (A.den (O off)).length = (wp (.cup q)).length ∧ Q (.cup q) (O off)
  | .cap q, off => (A.den (O off)).length = (wp (.cap q)).length ∧ Q (.cap q) (O off)
  | _, _ => True

variable {wp A O Q}

/-- The turn tuple read from a fitting oracle has one label per turn slot. -/
theorem length_oracleTurns : ∀ (c : CExpr S) (off : ℕ), OracleFits wp A O Q c off →
    (oracleTurns hr A O c off).length = turnLen wp c
  | .comp f g, off, h => by
      simp only [oracleTurns, turnLen, List.length_append, length_oracleTurns f off h.1,
        length_oracleTurns g _ h.2]
  | .tensor f g, off, h => by
      simp only [oracleTurns, turnLen, List.length_append, length_oracleTurns f off h.1,
        length_oracleTurns g _ h.2]
  | .table _ _ _, _, h => by simpa [oracleTurns, turnLen, OracleFits] using h.1
  | .identity _, _, h => by simpa [oracleTurns, turnLen, OracleFits] using h.1
  | .cup _, _, h => by simpa [oracleTurns, turnLen, OracleFits] using h.1
  | .cap _, _, h => by simpa [oracleTurns, turnLen, OracleFits] using h.1
  | .occ _, _, _ => rfl
  | .read _, _, _ => rfl
  | .select _, _, _ => rfl

/-- The turn tuples of the two arms of a node read from a fitting oracle. -/
theorem oracleTurns_arms (f : CExpr S) (off : ℕ) (hf : OracleFits wp A O Q f off) (t₂ : List (Fin d)) :
    (oracleTurns hr A O f off ++ t₂).take (turnLen wp f) = oracleTurns hr A O f off ∧
      (oracleTurns hr A O f off ++ t₂).drop (turnLen wp f) = t₂ := by
  have hl := length_oracleTurns hr f off hf
  exact ⟨List.take_left' hl, List.drop_left' hl⟩

variable {hr} in
/-- Splitting the agreement at the word coordinates of a composite or tensor product along a fitting
oracle; the labels of the expansion are read with their own reader counts (at the lifts of the letters, those of the
typed letters). -/
theorem agrees_wordCoords_arms {ws : SymPlGH.Record.Direct.WordProgram} {X : CompressedExpansion S}
    {readers : Fin n → ℕ} (hrL : ∀ a, readers a ≤ d)
    (hwb : ∀ c : CExpr S, IsWordNode c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2)
    {f : CExpr S} {u v u' v' : List (Fin n)} {e : OExpr S u v} {e' : OExpr S u' v'} {pf : List ℕ}
    (hf : CExpr.expandVars X ws f = some (⟨u, v, e⟩, pf)) (gw : CExpr S) {ℓf : Expr.Labels R.Perms readers e}
    {ℓg : Expr.Labels R.Perms readers e'} {k : R.Perms} (off : ℕ) (hfit : OracleFits wp A O Q f off)
    (t₂ : List (Fin d))
    (hw : List.Forall₂ (fun p t => (code k :: (Expr.encode code hrL e ℓf ++ Expr.encode code hrL e' ℓg))[p]? = some t)
      ((wordCoords ws X wp f).map (· + 1) ++ (wordCoords ws X wp gw).map (· + (1 + Expr.arity e)))
      (oracleTurns hr A O f off ++ t₂)) :
    Agrees code hrL e ℓf (wordCoords ws X wp f) (oracleTurns hr A O f off) ∧
      Agrees code hrL e' ℓg (wordCoords ws X wp gw) t₂ := by
  obtain ⟨h1, h2⟩ := agrees_arms code hrL (wordCoords_lt ws hwb f hf) hw
  rw [length_wordCoords ws f, (oracleTurns_arms hr f off hfit t₂).1] at h1
  rw [length_wordCoords ws f, (oracleTurns_arms hr f off hfit t₂).2] at h2
  exact ⟨h1, h2⟩

end Turns

end SymPlGH.Evaluation.Odd.Record
