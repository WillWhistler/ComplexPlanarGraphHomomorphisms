module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoTurns
public import SymPlGH.Paper.Section14RecordPlusEntryDecoRuns
public import SymPlGH.Paper.Section14RecordPlusEvalLayout
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoSiteMap

/-!
# The decorated program of the evaluation expression of a closed record (Section 14.10, Lemma 14.47;
Lemma 14.37)

The evaluation expression of a record (`Record.evalWith`) is read over the evaluation program (`Record.evalProgram`),
the program of `D⁺` followed by the words of the island cores (`Record.privIsl`). Its decorated program
(`Record.privP0`) is the decorated program of `D⁺` with its labels read as variables of the evaluation expression
(`Record.privPlusDeco`), the words of the island cores as plain nodes and the leaves of their own of its word nodes; it erases to the evaluation program followed by the leaves
(`eraseDecorated_privP0`).

The leaf of its own of a word node of the evaluation expression is labelled by the start found for its word node of
`D⁺` under the site map (`Record.privSiteMap`, `Record.privExtraLab`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## Relabelled decorated programs -/

/-- **A node with its labels read by `fl`.** -/
def relabelDeco (fl : ℕ × ℕ → ℕ × ℕ) : DecoNode → DecoNode
  | .letter p => .letter (p.1, fl p.2)
  | n => n

/-- **A decorated letter with its label read by `fl`.** -/
def relabelLetterD (fl : ℕ × ℕ → ℕ × ℕ) (t : DecoLetter) : DecoLetter := (t.1, fl t.2.1, t.2.2)

theorem read_relabelDeco (fl : ℕ × ℕ → ℕ × ℕ) (n : DecoNode) (w : ℕ → DecoWord) :
    (relabelDeco fl n).read (fun i => (w i).map (relabelLetterD fl)) = (n.read w).map (relabelLetterD fl) := by
  cases n <;> simp [relabelDeco, DecoNode.read, relabelLetterD, DecoLetter.dual, DecoLetter.decorate, List.map_reverse]

theorem wordsFrom_map_relabelDeco (fl : ℕ × ℕ → ℕ × ℕ) :
    ∀ (ps : DecoProgram) (acc : List DecoWord), DecoProgram.wordsFrom (acc.map (List.map (relabelLetterD fl)))
      (ps.map (relabelDeco fl)) = (DecoProgram.wordsFrom acc ps).map (List.map (relabelLetterD fl))
  | [], _ => rfl
  | n :: ps, acc => by
      simp only [List.map_cons, DecoProgram.wordsFrom]
      have h : (relabelDeco fl n).read (fun i => (acc.map (List.map (relabelLetterD fl))).getD i []) =
          (n.read fun i => acc.getD i []).map (relabelLetterD fl) := by
        rw [← read_relabelDeco]
        congr 1
        funext i
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases acc[i]? <;> rfl
      rw [h, ← List.map_singleton (f := List.map (relabelLetterD fl)), ← List.map_append]
      exact wordsFrom_map_relabelDeco fl ps _

theorem word_map_relabelDeco (fl : ℕ × ℕ → ℕ × ℕ) (ps : DecoProgram) (j : ℕ) :
    DecoProgram.word (ps.map (relabelDeco fl)) j = (DecoProgram.word ps j).map (relabelLetterD fl) := by
  unfold DecoProgram.word
  have h := wordsFrom_map_relabelDeco fl ps []
  rw [List.map_nil] at h
  rw [h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (DecoProgram.wordsFrom [] ps)[j]? <;> rfl

theorem eraseDecorated_map_relabelDeco (fl : ℕ × ℕ → ℕ × ℕ) (ps : DecoProgram) :
    eraseDecorated (ps.map (relabelDeco fl)) = eraseDecorated ps := by
  unfold eraseDecorated
  apply List.ext_getElem (by simp)
  intro k h1 h2
  have hk : k < ps.length := by simpa using h2
  simp only [List.getElem_mapIdx, List.getElem_map]
  cases ps[k]'hk <;> rfl

/-! ## At a record -/

section Record

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool)

/-- **The words of the island cores** of a record: the evaluation program after the program of `D⁺`. -/
def Record.privIsl (r : Record) : WordProgram :=
  (Record.evalProgram Cat Ev K r).drop (Cat.plusProgram r.program).length

theorem plusProgram_append_privIsl (r : Record) :
    Cat.plusProgram r.program ++ Record.privIsl Cat Ev K r = Record.evalProgram Cat Ev K r := by
  obtain ⟨m, hm⟩ := evalWords_prefix Cat Ev K r.program (Cat.plusProgram r.program) r.exprs
  unfold Record.privIsl Record.evalProgram
  rw [hm, List.drop_left]

/-- **The labels of the leaves of their own of the word nodes of the evaluation expression**: the label of the start
found for its word node of `D⁺` (`Record.wordExtraLab`), its variable read as a variable of the evaluation expression
by `varOf`, `(0, 0)` off the site map. -/
def Record.privExtraLab (varOf : ℕ → ℕ) (r : Record) (e : ℕ × ℕ × CExpr P.R.signature) : ℕ × ℕ :=
  match Record.privSiteMap Cat Ev K starts r e with
  | some e' => (varOf (Record.wordExtraLab Cat K r e').1, (Record.wordExtraLab Cat K r e').2)
  | none => (0, 0)

/-- **The decorated program of `D⁺` with its labels read as variables of the evaluation expression**: every label
`(v, k)` of a letter read as `(varOf v, k)`. -/
def Record.privPlusDeco (varOf : ℕ → ℕ) (r : Record) : DecoProgram :=
  (Record.plusDecoProgram Cat wl K r).map (relabelDeco fun p => (varOf p.1, p.2))

theorem eraseDecorated_privPlusDeco (varOf : ℕ → ℕ) (r : Record) (hflat : Cat.flat r.program = flatD wl r.program) :
    eraseDecorated (Record.privPlusDeco Cat wl K varOf r) = Cat.plusProgram r.program := by
  unfold Record.privPlusDeco
  rw [eraseDecorated_map_relabelDeco, eraseDecorated_recordPlusDeco Cat wl K r hflat]

/-- **A word of the decorated program of `D⁺` read at private variables** is the word of `D⁺` with its labels
read by `varOf`. -/
theorem word_privPlusDeco (varOf : ℕ → ℕ) (r : Record) (j : ℕ) :
    (Record.privPlusDeco Cat wl K varOf r).word j =
      ((Record.plusDecoProgram Cat wl K r).word j).map (relabelLetterD fun p => (varOf p.1, p.2)) :=
  word_map_relabelDeco _ _ j

theorem length_privPlusDeco (varOf : ℕ → ℕ) (r : Record) :
    (Record.privPlusDeco Cat wl K varOf r).length = (Record.plusDecoProgram Cat wl K r).length := by
  simp [Record.privPlusDeco]

/-- **The decorations of `D⁺` read at private variables** are those of `D⁺`, node by node. -/
theorem getD_privPlusDeco_deco (varOf : ℕ → ℕ) (r : Record) {h g i : ℕ} :
    (Record.privPlusDeco Cat wl K varOf r).getD h .empty = .deco g i ↔
      (Record.plusDecoProgram Cat wl K r).getD h .empty = .deco g i := by
  unfold Record.privPlusDeco
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (Record.plusDecoProgram Cat wl K r)[h]? with
  | none => simp
  | some n => cases n <;> simp [relabelDeco]

theorem decos_privPlusDeco (varOf : ℕ → ℕ) (r : Record) :
    (Record.privPlusDeco Cat wl K varOf r).decos = (Record.plusDecoProgram Cat wl K r).decos := by
  unfold Record.privPlusDeco DecoProgram.decos
  rw [List.filterMap_map]
  congr 1
  funext n
  cases n <;> rfl

/-- **The decorated program of the evaluation expression of a record**: the decorated program of `D⁺`, the words of
the island cores as plain nodes, then the leaves of their own of the word nodes of the evaluation expression. -/
def Record.privP0 (varOf : ℕ → ℕ) (r : Record) : DecoProgram :=
  privDecoProgram (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r) (Record.evalProgram Cat Ev K r)
    (Record.privExtraLab Cat Ev K starts varOf r) (Record.evalWith Cat Ev K starts r).2

/-- **The decorated program of the evaluation expression erases to the evaluation program followed by the leaves of
their own.** -/
theorem eraseDecorated_privP0 (varOf : ℕ → ℕ) (r : Record) (hflat : Cat.flat r.program = flatD wl r.program) :
    eraseDecorated (Record.privP0 Cat Ev wl K starts varOf r) = Record.evalProgram Cat Ev K r ++
      (wordExtras (Record.evalProgram Cat Ev K r) (Record.privExtraLab Cat Ev K starts varOf r)
        (Record.evalWith Cat Ev K starts r).2).mapIdx fun k n => n.eraseAt (k + (Record.evalProgram Cat Ev K r).length) := by
  have hPd := eraseDecorated_privPlusDeco Cat wl K varOf r hflat
  have hl : (Record.privPlusDeco Cat wl K varOf r).length = (Cat.plusProgram r.program).length := by
    rw [← hPd]; simp [eraseDecorated]
  have hev := plusProgram_append_privIsl Cat Ev K r
  have hlen : (Record.privPlusDeco Cat wl K varOf r).length + (Record.privIsl Cat Ev K r).length =
      (Record.evalProgram Cat Ev K r).length := by
    rw [hl, ← List.length_append, hev]
  unfold Record.privP0
  rw [eraseDecorated_privDecoProgram _ _ _ _ _ (by rw [hPd, hev]), hlen]

end Record

end SymPlGH.Paper.Section14Record
