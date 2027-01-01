module

public import SymPlGH.Even.Direct.Elim.ElimOwnerState
public import SymPlGH.Even.Direct.Elim.ElimRowLifts

/-!
# The read runs of an owner are typed

Lemmas 14.34 and 14.37 (a read start), at the typed datum
(Lemma 14.37).

An entering run of a node holding the letter of a representative start has the unit as member and is read by the
reader of that start; at a reading at which the start variables read the start readers of their labels, its segment
is typed at its lift (`stRun_readRun`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram) (e0 : ℕ) (addr : ℕ → ℕ)
  (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ))

/-- **A read run of a node is typed** Lemmas 14.34 and 14.37: an entering run holding the letter of
a representative start, with the unit as member, is typed at its lift at every reading of the node at which the start
variables of the marks read the start readers of their labels. -/
theorem stRun_readRun (hmate : ∀ x : Letter, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x : Letter,
      RT.letterSort (T.lo (T.σ (X.letterOf x)) (X.letterOf (dualLetter x))) = RT.letterSort (T.lo 1 (X.letterOf x)))
    (hP : P.Plain) (empty : ws.word e0 = []) (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool)
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (row : List (ℕ × Bool)) (hnd : row.Nodup)
    (ent rd : ℕ × Bool → List Bool) (hrr : ReadRunsRead P segsAt addr ws endOf ent rd pieces row)
    (hpieces : ∀ s ∈ pieces, readPort endOf s ∈ row → ReadCut X ws addr letter endOf s)
    (hseg : ∀ q ∈ row, segsLetters X.letterOf P (portSegsW (fun e => segPairs (segsAt (addr e))) q) =
      portWordLetters X ws addr q)
    (c : CExpr R₀.signature) (mss : List (List AccTerm)) (turns : List (ℕ × DecoSel R₀ AccTerm))
    (carried : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) (mk : StartMarks) (ρ : H) (qL : ℕ × ℕ → Bool)
    (hmk : ∀ m ∈ readsMarks P endOf row (varLifts T X ws c ρ).length pieces, qL m.1 = true → m ∈ mk.1)
    (hrd : ReadsAt T X ws st mk (withReads letter endOf e0 addr row pieces c) ρ)
    {k i : ℕ} (hk : k < row.length) (hi : i < (portSegsAt segsAt addr row[k]).length)
    (hent : (ent row[k]).getD i false = true) (hrdf : (rd row[k]).getD i false = true)
    (hq : ∀ t, decoWordAt P ((portSegsAt segsAt addr row[k])[i]).1 ((portSegsAt segsAt addr row[k])[i]).2.1 = [t] →
      qL t.2.1 = true)
    (hone : (mss.getD k []).getD i .one = .one) (leaf fr : ℕ → H) :
    StRun T X ws st tw P (fun e => segPairs (segsAt (addr e))) addr row
      (withReads letter endOf e0 addr row pieces c, mss, turns, carried) ρ leaf fr k i := by
  have h := typesPort_readRun T X ws st tw P e0 addr segsAt hmate hdual hP empty letter endOf pieces row hnd ent rd
    hrr hpieces hseg c mk ρ qL hmk hrd hk hi hent hrdf hq
  unfold StRun SegTyped
  simp only
  rw [hone, List.getD_eq_getElem _ _ hk]
  unfold runLift at h
  rw [List.getD_eq_getElem _ _ hk] at h
  simpa [AccTerm.eval] using h

end SymPlGH.Record.Direct
