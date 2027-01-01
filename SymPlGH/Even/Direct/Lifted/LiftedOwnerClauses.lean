module

public import SymPlGH.Even.Direct.Lifted.LiftedOwnerState
public import SymPlGH.Even.Direct.NodeTurnsData
public import SymPlGH.Even.Direct.NodeTurnsKinds

/-!
# The runs, keys and carried variables of a node with its reads

See Lemma 14.34.

A node with its reads has one list of runs per port, distinct keys below its word count and its carried positions on
its variables when the node without its reads has them (`clauses_withReadsL`): the reads add word nodes and variables
after those of the node and carry positions only on their own variables.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Clauses

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (P : DecoProgram) (ws : WordProgram)
  (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (addr : ℕ → ℕ)

/-- **The runs, keys and carried variables of a node with its reads.** -/
theorem clauses_withReadsL (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ)
    (row : List (ℕ × Bool)) (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R₀.signature)
    (mss : List (List AccTerm)) (turns : List (ℕ × DecoSel R₀ AccTerm)) (inner : List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
    (runs : List.Forall₂ (fun q ms => ms.length = (segsAt (addr q.1)).length) row mss)
    (keys : (turns.map Prod.fst).Nodup) (keysLt : ∀ t ∈ turns, t.1 < wordCount c)
    (vars : ∀ e ∈ inner, e.2.2 < nVars c) :
    let x : NodeWG R₀.signature R₀ := (withReads letter endOf e0 addr row pieces c, mss, turns,
      inner ++ readsCarried P (portSegsAt segsAt addr) ws letter endOf e0 addr row mss pieces c)
    List.Forall₂ (fun q ms => ms.length = ((fun e => segPairs (segsAt (addr e))) q.1).length) row x.2.1 ∧
      KeysOK x ∧ ∀ e ∈ x.2.2.2, e.2.2 < nVars x.1 := by
  intro x
  refine ⟨List.Forall₂.imp (fun _ _ h => by rw [h]; simp [segPairs]) runs,
    ⟨keys, fun t ht => lt_of_lt_of_le (keysLt t ht) (wordCount_le_withReads letter endOf e0 addr row pieces c)⟩,
    fun e he => ?_⟩
  rcases List.mem_append.mp he with he | he
  · exact lt_of_lt_of_le (vars e he) (nVars_le_withReads letter endOf e0 addr row pieces c)
  · exact readsCarried_vars P (portSegsAt segsAt addr) ws letter endOf e0 addr row mss pieces c e he

end Clauses

section Owner

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (NT : NodeTables R₀.signature) (ws : WordProgram)
  (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ))
  (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)) (rail : Letter → Bool)
  (P : DecoProgram) (X : CompressedExpansion R₀.signature) (carries : Fin R₀.signature.coupons → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm) → Prop) (addr : ℕ → ℕ)

/-- **The runs, keys and carried variables of an owner with its reads** (Lemma 14.34): its turns and carried positions
are those its recipe passes. -/
theorem clauses_ownerL (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (letter : ℕ × Bool → Fin R₀.letters)
    (endOf : ℕ → Bool) (e0 : ℕ) (row : List (ℕ × Bool)) (pieces : List (StrandStart × (ℕ × ℕ × ℕ)))
    (r : SymPlGH.Record.Direct.Expr) (mss : List (List AccTerm))
    (hW : WordsOK NT ws ra cutsAt segsAt P X carries r)
    (hA : AtomsOK NT ws ra cutsAt segsAt cw cv tabV rail TableOK r 0 0 [])
    (hl0 : ([] : List AccTerm).length = (r.segSrc segsAt ra).length)
    (runs : List.Forall₂ (fun q ms => ms.length = (segsAt (addr q.1)).length) row mss) :
    let x : NodeWG R₀.signature R₀ := (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r), mss,
      passTurns NT ws ra cutsAt segsAt cw cv tabV rail r 0 0 [],
      passCarried NT ws ra cutsAt segsAt cw cv P r 0 0 [] ++
        readsCarried P (portSegsAt segsAt addr) ws letter endOf e0 addr row mss pieces (recipeC NT ws ra cutsAt r))
    List.Forall₂ (fun q ms => ms.length = ((fun e => segPairs (segsAt (addr e))) q.1).length) row x.2.1 ∧
      KeysOK x ∧ ∀ e ∈ x.2.2.2, e.2.2 < nVars x.1 :=
  clauses_withReadsL P ws segsAt addr letter endOf e0 row pieces _ mss _ _ runs
    (passTurns_nodup NT ws ra cutsAt segsAt cw cv tabV rail r 0 0 [])
    (fun t ht => by
      have := passTurns_keys NT ws ra cutsAt segsAt cw cv tabV rail r 0 0 [] t ht
      omega)
    (fun e he => by
      have := passCarried_vars NT ws ra cutsAt segsAt cw cv tabV rail P X carries TableOK hws r 0 0 [] hW hA hl0 e he
      omega)

end Owner

section OwnerState

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (P : DecoProgram) (mr : MemberReading R₀ RT)
  (Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop)
  (wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT)
  (pl : H → ℕ × Bool → mr.Lift) (addr : ℕ → ℕ)
  (Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop)
  (Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)
  {ρ : H}
  (sm : Fin R₀.letters → Bool)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)) (rail : Letter → Bool)
  (carriesR : Fin R₀.signature.coupons → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm) → Prop)

end OwnerState

end SymPlGH.Record.Direct
