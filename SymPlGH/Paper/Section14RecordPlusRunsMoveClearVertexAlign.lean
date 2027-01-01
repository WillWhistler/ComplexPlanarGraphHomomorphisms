module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexSideBack
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexGrow
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupTrace

/-!
# The faces of the clearing against the faces before it (Theorem 14.10, Lemma 14.23, Lemma 14.39)

The statement that the clearing of a vertex places cups in the content of every face and, in step, inserts the
letters of their halves into its reading (`ClearFaceAlign`): the content of the face after the clearing is the old
content with a chain of placed cups; every letter of the old target has its place in the new target (`θ`, in order),
where the new letter traces back to it and the reading reads the old letter (through `Record.cvBackSide`); every
other place of the new target carries a letter tracing to a letter of a cup, which stands at the two places where the
reading reads the two halves of the cup at a gap of the cleared tree (`Record.CupGapPair`); and every letter of a cup
is read at such a place.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- **Two letters of the halves of the cup at a gap of the cleared tree**: in the contour with the atoms, an item
whose atoms end with the first half of the cup of `P` (stack `S`), the gap, and an item whose atoms start with the
second half; the letter `o` of the first half (letter `|A| + o` of the first item) and the letter `n - 1 - o` of the
second half (the same letter of the cup). -/
def Record.CupGapPair {Pd : PlusData} (Cat : PlusCatalogue Pd) (r : Record) (x : ℕ) (ws : WordProgram)
    (tA tB : ℕ × ℕ × ℕ) : Prop :=
  ∃ (pre post : List (CTok × List PAtom)) (itA itB : RItem) (A B : List PAtom) (P : ℕ) (S : List CAtom) (o : ℕ),
    r.hubTok x = pre ++ (CTok.item itA, A ++ [PAtom.cupA P S]) :: (CTok.gap (some P), [PAtom.gapM (some P)]) ::
      (CTok.item itB, PAtom.cupB P S :: B) :: post ∧
    o < (Cat.flatW (ws.word P)).length ∧
    tA = (itA.key, itA.sideCode, patomsFlen Cat ws A + o) ∧
    tB = (itB.key, itB.sideCode, (Cat.flatW (ws.word P)).length - 1 - o)

/-- **The face `f` of the clearing at `x` against the face before it** (see the head of the file); `r₀` is the record
with the program of the clearing written first (`Record.clearGrown`), `r'` the cleared record. -/
def ClearFaceAlign {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (r : Record) (x : ℕ) (ws : WordProgram)
    (f : ℕ) : Prop :=
  let r₀ := r.clearGrown x
  let r' := r.clearVertex x
  let W := Cat.plusProgram ws
  let E₀ := Record.nodeTagged Cat K r₀ (Record.faceContent r₀ f)
  ∃ (ss : List PlusCatalogue.CupData) (θ : ℕ → ℕ),
    Record.nodeTagged Cat K r' (Record.faceContent r' f) = Cat.chainE ws E₀ ss ∧
    StrictMono θ ∧
    (∀ j₀ < (runTgt W E₀ 0).length, ∃ vb₀ vb,
      (runTgt W E₀ 0)[j₀]? = some vb₀ ∧ (runTgt W (Cat.chainE ws E₀ ss) 0)[θ j₀]? = some vb ∧
      Cat.traceR ws W E₀ ss.reverse vb.1 = .inl vb₀.1 ∧
      ((Record.readingSlots Cat r' f)[θ j₀]?).map (fun t => r.cvBackSide Cat x ws t.1 t.2.1 t.2.2) =
        ((Record.readingSlots Cat r₀ f)[j₀]?).map (fun t => WPos.side t.1 t.2.1 t.2.2)) ∧
    (∀ j < (runTgt W (Cat.chainE ws E₀ ss) 0).length, (∀ j₀ < (runTgt W E₀ 0).length, θ j₀ ≠ j) →
      ∃ vb u, (runTgt W (Cat.chainE ws E₀ ss) 0)[j]? = some vb ∧ Cat.traceR ws W E₀ ss.reverse vb.1 = .inr u ∧
        ∃ jA jB vbA vbB tA tB, (j = jA ∨ j = jB) ∧
          (∀ j' vb', (runTgt W (Cat.chainE ws E₀ ss) 0)[j']? = some vb' →
            Cat.traceR ws W E₀ ss.reverse vb'.1 = .inr u → j' = jA ∨ j' = jB) ∧
          r.CupGapPair Cat x ws tA tB ∧
          (Record.readingSlots Cat r' f)[jA]? = some tA ∧ (Record.readingSlots Cat r' f)[jB]? = some tB ∧
          (runTgt W (Cat.chainE ws E₀ ss) 0)[jA]? = some vbA ∧ (runTgt W (Cat.chainE ws E₀ ss) 0)[jB]? = some vbB ∧
          Cat.traceR ws W E₀ ss.reverse vbA.1 = .inr u ∧ Cat.traceR ws W E₀ ss.reverse vbB.1 = .inr u) ∧
    (∀ y u, RunLetter W (Cat.chainE ws E₀ ss) y → Cat.traceR ws W E₀ ss.reverse y = .inr u →
      ∃ j vb, (runTgt W (Cat.chainE ws E₀ ss) 0)[j]? = some vb ∧ Cat.traceR ws W E₀ ss.reverse vb.1 = .inr u ∧
        ∀ j₀ < (runTgt W E₀ 0).length, θ j₀ ≠ j)

/-- **The halves of every cup at a gap are read at the places of one cup letter**: for every two letters of the
halves of the cup at a gap of the cleared tree there is a face whose reading reads them at two places of the target of
its content whose letters trace to one letter of a cup. -/
def ClearCupRead {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (r : Record) (x : ℕ) (ws : WordProgram) :
    Prop :=
  ∀ tA tB, r.CupGapPair Cat x ws tA tB → ∃ f < (r.clearVertex x).faces.length, ∃ (ss : List PlusCatalogue.CupData),
    Record.nodeTagged Cat K (r.clearVertex x) (Record.faceContent (r.clearVertex x) f) =
      Cat.chainE ws (Record.nodeTagged Cat K (r.clearGrown x) (Record.faceContent (r.clearGrown x) f)) ss ∧
    ∃ (jA jB : ℕ) (vbA vbB : (ℕ × ℕ) × Bool) (u : ℕ × ℕ),
      (Record.readingSlots Cat (r.clearVertex x) f)[jA]? = some tA ∧
      (Record.readingSlots Cat (r.clearVertex x) f)[jB]? = some tB ∧
      (runTgt (Cat.plusProgram ws) (Record.nodeTagged Cat K (r.clearVertex x)
        (Record.faceContent (r.clearVertex x) f)) 0)[jA]? = some vbA ∧
      (runTgt (Cat.plusProgram ws) (Record.nodeTagged Cat K (r.clearVertex x)
        (Record.faceContent (r.clearVertex x) f)) 0)[jB]? = some vbB ∧
      Cat.traceR ws (Cat.plusProgram ws)
        (Record.nodeTagged Cat K (r.clearGrown x) (Record.faceContent (r.clearGrown x) f)) ss.reverse vbA.1 = .inr u ∧
      Cat.traceR ws (Cat.plusProgram ws)
        (Record.nodeTagged Cat K (r.clearGrown x) (Record.faceContent (r.clearGrown x) f)) ss.reverse vbB.1 = .inr u

end SymPlGH.Paper.Section14Record
