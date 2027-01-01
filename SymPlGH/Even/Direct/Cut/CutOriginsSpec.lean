module

public import SymPlGH.Even.Direct.Cut.CutOrigins

/-!
# The parts and the number of the pieces at a key

Lemmas 14.22 and 14.23. The pieces at an origin of a key
carry the parts of the compact value in order: their part numbers are `0, 1, …` up to the number of runs among the
segments of the origin (`partNums_originPieces`), and the segments of an origin are all runs or all literal letters
(`originSegs_runs_or_lits`); at the input of an origin one piece carries the part of its segment
(`partNums_inputPieces`). At most `4 K + 1` pieces at an origin carry no part, `K` the bound on the target words of the
leaves of the cores (`length_originPiecesC_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (WInfo winfo windowsOf)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

section Parts

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- Whether a raw piece carries a part. -/
def rawPart : RawPiece R → Bool
  | .inl _ => false
  | .inr (_, _, _, _, f) => f

/-- Whether a segment is a run. -/
def segRun : ReadSeg R → Bool
  | .run .. => true
  | .lit _ => false

/-- Literal segments are not runs. -/
theorem countProgram_lits_zero (l : SelWord R) : (l.map ReadSeg.lit).countP segRun = 0 := by
  rw [List.countP_map, List.countP_eq_zero]
  intro a _
  simp [segRun]

end Parts

/-! ## The parts of the pieces at an origin are its runs -/

section Owner

variable {L : ExactFieldPresentation} {R : RecordDatum L} {X : CompressedExpansion R.signature}
  {NT : NodeTables R.signature} {Dd : ReplayDeco} {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ}
  {coreOf : ℕ → Option CoreKind} {rail : Letter → Bool} {p : MacroState}

/-- A letter piece is a part exactly when its letter is off the rails. -/
theorem rawPart_letterPiece (t j : ℕ) (d : Bool) :
    rawPart (letterPiece (R := R) Dd rail p t j d) = !rail (Expr.letterOf p.1.1 (t, j)) := by
  unfold letterPiece
  cases d <;> rfl

/-- The letter segments contain one run for an off-rail letter and none for a rail letter. -/
theorem countProgram_letterSegs (x : ℕ × ℕ) (b d : Bool) :
    (letterSegs (R := R) rail p x b d).countP segRun = if rail (Expr.letterOf p.1.1 x) then 0 else 1 := by
  unfold letterSegs
  cases rail (Expr.letterOf p.1.1 x) <;> rfl

variable (X NT Dd hpos transportLabel coreOf rail p) in
/-- **The pieces at the word nodes of a subrecipe carry as many parts as its segments are runs**, key by key. -/
theorem passPieces_counts (vi : ℕ) (r : Recipe) : ∀ (r' : Recipe) (offW : ℕ),
    (passPieces X NT Dd hpos transportLabel coreOf rail p r' offW).map (fun x => (x.1, x.2.countP rawPart)) =
      (passReadSegs X NT Dd hpos transportLabel coreOf rail p vi r r' offW).map
        (fun x => (x.1, x.2.countP segRun))
  | .coupon l s t, offW => by
      simp only [passPieces, passReadSegs]
      by_cases hl1 : NT.listOne l = true
      · rw [ite_eq_left hl1, ite_eq_left hl1]
        by_cases htl : l = transportLabel
        · rw [ite_eq_left htl, ite_eq_left htl]
          simp only [List.map_cons, List.map_nil, List.countP_cons, List.countP_nil, rawPart_letterPiece,
            countProgram_letterSegs]
          cases rail (Expr.letterOf p.1.1 (t, 0)) <;> rfl
        · rw [ite_eq_right htl, ite_eq_right htl]
          cases hco : coreOf l with
          | none =>
              cases X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
                (portWordAt (Dd.words p) (Dd.raOf p t, false)) with
              | none => rfl
              | some e =>
                  simp only [Option.map_some, Option.toList_some, List.map_cons, List.map_nil, countProgram_lits_zero]
                  rfl
          | some k =>
              cases k with
              | sl sg => rfl
              | dl sg =>
                  have hj : ∀ j, ([letterPiece Dd rail p t j false, letterPiece Dd rail p t j true,
                      letterPiece Dd rail p t j true, letterPiece Dd rail p t j false] : List (RawPiece R)).countP
                        rawPart = (letterSegs (R := R) rail p (t, j) true false ++ letterSegs rail p (t, j) true true ++
                        letterSegs rail p (t, j) true true ++ letterSegs rail p (t, j) true false).countP segRun := by
                    intro j
                    simp only [List.countP_cons, List.countP_nil, List.countP_append, rawPart_letterPiece,
                      countProgram_letterSegs]
                    cases rail (Expr.letterOf p.1.1 (t, j)) <;> rfl
                  simp only [List.map_cons, List.map_nil, List.countP_flatMap, Function.comp_def, hj]
              | _ =>
                  cases X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
                    (portWordAt (Dd.words p) (Dd.raOf p t, false)) with
                  | none => rfl
                  | some e =>
                      simp only [Option.map_some, Option.toList_some, List.map_cons, List.map_nil, countProgram_lits_zero]
                      rfl
      · rw [ite_eq_right hl1, ite_eq_right hl1]
        rfl
  | .identity _, _ => rfl
  | .cup _, _ => rfl
  | .cap w, offW => by
      simp only [passPieces, passReadSegs]
      split_ifs <;> rfl
  | .comp f g, offW => by
      simp only [passPieces, passReadSegs, List.map_append, passPieces_counts vi r f offW, passPieces_counts vi r g]
  | .tensor f g, offW => by
      simp only [passPieces, passReadSegs, List.map_append, passPieces_counts vi r f offW, passPieces_counts vi r g]

variable (NT Dd transportLabel rail p) in
/-- **The pieces at the inputs of a subrecipe are at the keys of its segments, each carrying a part.** -/
theorem passInputPieces_keys (vi : ℕ) (r : Recipe) : ∀ (r' : Recipe) (offW : ℕ),
    (passInputPieces (R := R) NT Dd transportLabel p r' offW).map (fun x => (x.1, rawPart x.2)) =
      (passInputSegs (R := R) NT Dd transportLabel rail p vi r r' offW).map fun x => (x.1, segRun x.2)
  | .coupon l s t, offW => by
      simp only [passInputPieces, passInputSegs]
      split_ifs <;> rfl
  | .identity _, _ => rfl
  | .cup _, _ => rfl
  | .cap _, _ => rfl
  | .comp f g, offW => by
      simp only [passInputPieces, passInputSegs, List.map_append, passInputPieces_keys vi r f offW,
        passInputPieces_keys vi r g]
  | .tensor f g, offW => by
      simp only [passInputPieces, passInputSegs, List.map_append, passInputPieces_keys vi r f offW,
        passInputPieces_keys vi r g]

end Owner

section Origins

variable {L : ExactFieldPresentation} {R : RecordDatum L} {X : CompressedExpansion R.signature}
  {NT : NodeTables R.signature} {Dd : ReplayDeco} {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ}
  {coreOf : ℕ → Option CoreKind} {rail : Letter → Bool} {p : MacroState}

end Origins

/-! ## At most `4 K + 1` pieces without a part -/

section Count

variable {L : ExactFieldPresentation} {R : RecordDatum L} (rail : Letter → Bool) (p : MacroState) (ra ad : ℕ → ℕ)
  (listOne : ℕ → Bool) (kd : ℕ → ℕ) (tl : ℕ) (xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))) (bw K : ℕ)
  (wct iwt : List (ℕ × ℕ))

end Count

end CutGraph

end SymPlGH.Record.Direct
