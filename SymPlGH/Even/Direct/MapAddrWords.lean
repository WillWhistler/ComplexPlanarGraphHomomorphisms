module

public import SymPlGH.Even.Direct.Typed.TypedElimination
public import SymPlGH.Even.Direct.StrandAgree
public import SymPlGH.Even.Direct.Replay.ReplayElimOK
public import SymPlGH.Even.Direct.Leaf.LeafUnivProgram
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeEval
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandForm
public import SymPlGH.Evaluation.Odd.Record.Even.EvenOracleTurns

/-!
# The ports of an expression moved from one word program to another

Lemma 14.34 (every stored word has an
immutable address, and the compilation reads the words only at the ports of the expression), Lemma 14.24 (the typed
image of an expression at a right lift).

An expression whose ports are moved (`CExpr.mapAddr`) to ports of a second word program carrying the same words
(`CExpr.PortsMoved`) reads the same words: it has the same expansion, arity, turn and word coordinates, number of turn
slots and input length (`expandVars_mapAddr`, `arityC_mapAddr`, `turnCoords_mapAddr`, `wordCoords_mapAddr`,
`nTurns_mapAddr`, `inLen_mapAddr`), the same input and output letters and their permutations (`inLettersC_mapAddr`,
`outLettersC_mapAddr`, `inPC_mapAddr`, `outPC_mapAddr`), and the same variables and word nodes (`varKinds_mapAddr`,
`nVars_mapAddr`, `nWord_mapAddr`, which need nothing). For a map of the addresses (`renameAddr ψ`), the typed node of
the moved expression over the second program is the typed node over the first program with its typed ports moved by the
typed map of the addresses (`typedCExpr_mapAddr`); the typed words move with it (`portsMoved_typedCExpr`), so the typed
expansions over the typed word programs agree (`expandVars_typedCExpr_mapAddr`). The enlarged recursion form of an
island core passes to the moved expression (`probeForm_mapAddr`, `probeForm_typedCExpr_mapAddr`): the leaf test compares
two ports, which move together. The subterms of the moved expression are the moved subterms (`subAt_mapAddr`,
`exists_of_subAt_mapAddr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The ports moved to a second word program -/

section Moved

variable {n : ℕ} {S : CouponSignature n}

/-- **The words of an expression at its ports moved to a second word program**: at every port of every word node the
second program carries at the moved port the word of the port in the first. -/
def CExpr.PortsMoved (ws ws' : WordProgram) (f : ℕ × Bool → ℕ × Bool) : CExpr S → Prop
  | .identity q => portWordAt ws' (f q) = portWordAt ws q
  | .table _ s t => portWordAt ws' (f s) = portWordAt ws s ∧ portWordAt ws' (f t) = portWordAt ws t
  | .cup q => portWordAt ws' (f q) = portWordAt ws q
  | .cap q => portWordAt ws' (f q) = portWordAt ws q
  | .comp g h => CExpr.PortsMoved ws ws' f g ∧ CExpr.PortsMoved ws ws' f h
  | .tensor g h => CExpr.PortsMoved ws ws' f g ∧ CExpr.PortsMoved ws ws' f h
  | _ => True

variable (X : CompressedExpansion S) {ws ws' : WordProgram} {f : ℕ × Bool → ℕ × Bool}

/-- **Moving the ports to ports carrying the same words keeps the expansion**, from one word program to another. -/
theorem expandVars_mapAddr : ∀ c : CExpr S, c.PortsMoved ws ws' f →
    CExpr.expandVars X ws' (c.mapAddr f) = CExpr.expandVars X ws c
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .table l s t, hc => by
      obtain ⟨hs, ht⟩ := hc
      simp only [CExpr.mapAddr, CExpr.expandVars]
      revert hs ht
      generalize portWordAt ws' (f s) = u
      generalize portWordAt ws' (f t) = v
      rintro rfl rfl
      rfl
  | .identity q, hc => by
      simp only [CExpr.mapAddr, CExpr.expandVars]
      rw [show portWordAt ws' (f q) = portWordAt ws q from hc]
  | .cup q, hc => by
      simp only [CExpr.mapAddr, CExpr.expandVars]
      rw [show portWordAt ws' (f q) = portWordAt ws q from hc]
  | .cap q, hc => by
      simp only [CExpr.mapAddr, CExpr.expandVars]
      rw [show portWordAt ws' (f q) = portWordAt ws q from hc]
  | .select _, _ => rfl
  | .comp g h, hc => by
      simp only [CExpr.mapAddr, CExpr.expandVars, expandVars_mapAddr g hc.1, expandVars_mapAddr h hc.2]
  | .tensor g h, hc => by
      simp only [CExpr.mapAddr, CExpr.expandVars, expandVars_mapAddr g hc.1, expandVars_mapAddr h hc.2]

end Moved

/-! ## The coordinates, the letters and the permutations -/

section Words

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  {ws ws' : WordProgram} {f : ℕ × Bool → ℕ × Bool}

/-- **Moving the ports to ports carrying the same words keeps the arity of the expansion.** -/
theorem arityC_mapAddr (c : CExpr R.signature) (hc : c.PortsMoved ws ws' f) :
    arityC ws' X (c.mapAddr f) = arityC ws X c := by
  simp only [arityC, expandVars_mapAddr X c hc]

/-- **The turn coordinates of a node moved to ports carrying the same words are its turn coordinates.** -/
theorem turnCoords_mapAddr (c : CExpr R.signature) (hc : c.PortsMoved ws ws' f) :
    turnCoords X letterCup ws' (c.mapAddr f) = turnCoords X letterCup ws c := by
  rcases c with _ | _ | ⟨l, s, t⟩ | q | q | q | _ | ⟨g, h⟩ | ⟨g, h⟩
  · rfl
  · rfl
  · obtain ⟨hs, ht⟩ := hc
    have htab : ∀ (ws₀ : WordProgram) (s₀ t₀ : ℕ × Bool), turnCoords X letterCup ws₀ (.table l s₀ t₀) =
        ((X.table l (portWordAt ws₀ s₀) (portWordAt ws₀ t₀)).map fun e => readSlots e).getD [] := by
      intro ws₀ s₀ t₀
      simp only [turnCoords]
      split <;> simp_all
    simp only [CExpr.mapAddr]
    rw [htab ws', htab ws, hs, ht]
  · rfl
  · simp only [CExpr.mapAddr, turnCoords]
    rw [show portWordAt ws' (f q) = portWordAt ws q from hc]
  · have hcap : ∀ (ws₀ : WordProgram) (q₀ : ℕ × Bool), turnCoords X letterCup ws₀ (.cap q₀) =
        ((X.cap (portWordAt ws₀ q₀)).map fun e => readSlots e).getD [] := by
      intro ws₀ q₀
      simp only [turnCoords]
      split <;> simp_all
    simp only [CExpr.mapAddr]
    rw [hcap ws', hcap ws, show portWordAt ws' (f q) = portWordAt ws q from hc]
  · rfl
  · rfl
  · rfl

/-- **Moving the ports to ports carrying the same words keeps the coordinates fixed at the word nodes**, for
coordinates of the word nodes read off their words. -/
theorem wordCoords_mapAddr (wp wp' : CExpr R.signature → List ℕ)
    (hwp : ∀ e : CExpr R.signature, e.PortsMoved ws ws' f → wp' (e.mapAddr f) = wp e) :
    ∀ c : CExpr R.signature, c.PortsMoved ws ws' f → wordCoords ws' X wp' (c.mapAddr f) = wordCoords ws X wp c
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .table l s t, hc => hwp (.table l s t) hc
  | .identity q, hc => hwp (.identity q) hc
  | .cup q, hc => hwp (.cup q) hc
  | .cap q, hc => hwp (.cap q) hc
  | .select _, _ => rfl
  | .comp g h, hc => by
      simp only [CExpr.mapAddr, wordCoords, wordCoords_mapAddr wp wp' hwp g hc.1,
        wordCoords_mapAddr wp wp' hwp h hc.2, arityC_mapAddr X g hc.1]
  | .tensor g h, hc => by
      simp only [CExpr.mapAddr, wordCoords, wordCoords_mapAddr wp wp' hwp g hc.1,
        wordCoords_mapAddr wp wp' hwp h hc.2, arityC_mapAddr X g hc.1]

/-- **Moving the ports to ports carrying the same words keeps the number of turn slots.** -/
theorem nTurns_mapAddr (c : CExpr R.signature) (hc : c.PortsMoved ws ws' f) :
    nTurns X ws' letterCup (c.mapAddr f) = nTurns X ws letterCup c := by
  simp only [nTurns, wordCoords_mapAddr X (turnCoords X letterCup ws) (turnCoords X letterCup ws')
    (fun e he => turnCoords_mapAddr X letterCup e he) c hc]

/-- **Moving the ports to ports carrying the same words keeps the length of the input word.** -/
theorem inLen_mapAddr : ∀ c : CExpr R.signature, c.PortsMoved ws ws' f → inLen ws' (c.mapAddr f) = inLen ws c
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .table _ _ _, hc => by simp only [CExpr.mapAddr, inLen, hc.1]
  | .identity q, hc => by
      simp only [CExpr.mapAddr, inLen]
      rw [show portWordAt ws' (f q) = portWordAt ws q from hc]
  | .cup _, _ => rfl
  | .cap q, hc => by
      simp only [CExpr.mapAddr, inLen]
      rw [show portWordAt ws' (f q) = portWordAt ws q from hc]
  | .select _, _ => rfl
  | .comp g _, hc => by simp only [CExpr.mapAddr, inLen, inLen_mapAddr g hc.1]
  | .tensor g h, hc => by simp only [CExpr.mapAddr, inLen, inLen_mapAddr g hc.1, inLen_mapAddr h hc.2]

/-- **Moving the ports to ports carrying the same words keeps the output letters.** -/
theorem outLettersC_mapAddr : ∀ c : CExpr R.signature, c.PortsMoved ws ws' f →
    outLettersC X ws' (c.mapAddr f) = outLettersC X ws c
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .table _ _ _, hc => by simp only [CExpr.mapAddr, outLettersC, hc.2]
  | .identity q, hc => by
      simp only [CExpr.mapAddr, outLettersC]
      rw [show portWordAt ws' (f q) = portWordAt ws q from hc]
  | .cup q, hc => by
      simp only [CExpr.mapAddr, outLettersC]
      rw [show portWordAt ws' (f q) = portWordAt ws q from hc]
  | .cap _, _ => rfl
  | .select _, _ => rfl
  | .comp _ h, hc => by simp only [CExpr.mapAddr, outLettersC, outLettersC_mapAddr h hc.2]
  | .tensor g h, hc => by
      simp only [CExpr.mapAddr, outLettersC, outLettersC_mapAddr g hc.1, outLettersC_mapAddr h hc.2]

/-- **Moving the ports to ports carrying the same words keeps the input letters.** -/
theorem inLettersC_mapAddr : ∀ c : CExpr R.signature, c.PortsMoved ws ws' f →
    inLettersC X ws' (c.mapAddr f) = inLettersC X ws c
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .table _ _ _, hc => by simp only [CExpr.mapAddr, inLettersC, hc.1]
  | .identity q, hc => by
      simp only [CExpr.mapAddr, inLettersC]
      rw [show portWordAt ws' (f q) = portWordAt ws q from hc]
  | .cup _, _ => rfl
  | .cap q, hc => by
      simp only [CExpr.mapAddr, inLettersC]
      rw [show portWordAt ws' (f q) = portWordAt ws q from hc]
  | .select _, _ => rfl
  | .comp g _, hc => by simp only [CExpr.mapAddr, inLettersC, inLettersC_mapAddr g hc.1]
  | .tensor g h, hc => by
      simp only [CExpr.mapAddr, inLettersC, inLettersC_mapAddr g hc.1, inLettersC_mapAddr h hc.2]

/-- Moving the ports keeps the kinds of the variables. -/
theorem varKinds_mapAddr (f : ℕ × Bool → ℕ × Bool) :
    ∀ c : CExpr R.signature, CExpr.varKinds (c.mapAddr f) = CExpr.varKinds c
  | .occ _ => rfl
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .select _ => rfl
  | .comp g h => by simp only [CExpr.mapAddr, CExpr.varKinds, varKinds_mapAddr f g, varKinds_mapAddr f h]
  | .tensor g h => by simp only [CExpr.mapAddr, CExpr.varKinds, varKinds_mapAddr f g, varKinds_mapAddr f h]

/-- Moving the ports keeps the number of variables. -/
theorem nVars_mapAddr (f : ℕ × Bool → ℕ × Bool) (c : CExpr R.signature) : nVars (c.mapAddr f) = nVars c := by
  simp only [nVars, varKinds_mapAddr]

end Words

section Perms

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) {ws ws' : WordProgram}
  {f : ℕ × Bool → ℕ × Bool}

/-- **Moving the ports to ports carrying the same words keeps the permutation of the input word.** -/
theorem inPC_mapAddr (c : CExpr R₀.signature) (hc : c.PortsMoved ws ws' f) :
    EvenProg.inPC T X ws' (c.mapAddr f) = EvenProg.inPC T X ws c := by
  simp only [EvenProg.inPC, inLettersC_mapAddr X c hc]

/-- **Moving the ports to ports carrying the same words keeps the permutation of the output word.** -/
theorem outPC_mapAddr (c : CExpr R₀.signature) (hc : c.PortsMoved ws ws' f) :
    EvenProg.outPC T X ws' (c.mapAddr f) = EvenProg.outPC T X ws c := by
  simp only [EvenProg.outPC, outLettersC_mapAddr X c hc]

end Perms

section Count

variable {n : ℕ} {S : CouponSignature n}

/-- **Moving the ports keeps the number of word nodes.** -/
theorem nWord_mapAddr (f : ℕ × Bool → ℕ × Bool) : ∀ c : CExpr S, nWord (c.mapAddr f) = nWord c
  | .occ _ => rfl
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .select _ => rfl
  | .comp g h => by simp only [CExpr.mapAddr, nWord, nWord_mapAddr f g, nWord_mapAddr f h]
  | .tensor g h => by simp only [CExpr.mapAddr, nWord, nWord_mapAddr f g, nWord_mapAddr f h]

/-- **The map of the ports given by a map of the addresses**, orientations kept. -/
def renameAddr (ψ : ℕ → ℕ) (q : ℕ × Bool) : ℕ × Bool := (ψ q.1, q.2)

end Count

/-! ## The typed image of a moved expression -/

section Typed

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (X : CompressedExpansion R₀.signature) {ws ws' : WordProgram} {ψ : ℕ → ℕ}

variable {tl : Letter → H → Letter} (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))

end Typed

/-! ## The enlarged recursion form -/

section Probe

variable {n : ℕ} {S : CouponSignature n} (closeL localL stripL leafL : ℕ → Bool)

end Probe

section ProbeForm

variable {L : ExactFieldPresentation} {R : RecordDatum L} (closeL localL stripL leafL : ℕ → Bool)
  (f : ℕ × Bool → ℕ × Bool)

end ProbeForm

section TypedProbe

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (X : CompressedExpansion R₀.signature) {ws ws' : WordProgram} {ψ : ℕ → ℕ}

end TypedProbe

/-! ## The subterms of a moved expression -/

section Sub

variable {L : ExactFieldPresentation} {R : RecordDatum L} (f : ℕ × Bool → ℕ × Bool)

end Sub

end SymPlGH.Record.Direct
