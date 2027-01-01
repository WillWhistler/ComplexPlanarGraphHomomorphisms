module

public import SymPlGH.Paper.Section14RecordPlusExpand
public import SymPlGH.Paper.Section14RecordPlusEntryDecoFlat
public import SymPlGH.Even.Direct.Route.RouteEnvParts

/-!
# The decorated program of the expansion `D⁺` (Section 14.10, Lemma 14.47)

The expansion `D⁺` is written over the program `Cat.plusProgram ws` of the strings of the closed record. When the
program of the record read in the letters of the datum is the program of the words of the decorated program of the
strings (`Cat.flat = flatD wl`, `Cat.flatAddr = flatAddrD wl`), the expansion is read over a decorated program
(`plusDeco`): the decorated program of the strings, in which the letter `k` of the spelling of the node `i` of the
record carries the label `lab i k`, followed by the further nodes of the program of the expansion without labels.
Without its labels and decorations it is the program of the expansion (`eraseDecorated_plusDeco`), so the expansion
over it is the expansion `D⁺` (`expandVars_plusDeco`).

A label `(v, 0)` names the variable `v` of the expansion, the reader at the start of a run (`varMarks`): the reading of
the decorations at a tuple `y` (`plusReading`) gives the letter of a label `(v, 0)` the slot that `y` names at `v`
(`plusReading_start`), and every decoration its value `vals`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word)

/-! ## The decorated program -/

/-- **The decorated program of the expansion**: the decorated program of the strings with the labels `lab`, then the
nodes of the program of the expansion after the program of the strings, without labels. -/
def plusDeco (lab : ℕ → ℕ → ℕ × ℕ) (ws : WordProgram) : DecoProgram :=
  decoFlat wl lab ws ++ liftWords ((Cat.plusProgram ws).drop (Cat.flat ws).length)

theorem eraseAt_liftWordNode (k : ℕ) (n : WordNode ℕ ℕ) : (liftWordNode n).eraseAt k = n := by
  cases n <;> rfl

theorem eraseDecorated_liftWords_at (ws : WordProgram) (m : ℕ) :
    (liftWords ws).mapIdx (fun k n => n.eraseAt (k + m)) = ws := by
  unfold liftWords
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [eraseAt_liftWordNode]

/-- **Without labels and decorations the decorated program of the expansion is the program of the expansion**, when
the program of the strings is the program of the words of the decorated program of the strings. -/
theorem eraseDecorated_plusDeco (lab : ℕ → ℕ → ℕ × ℕ) (ws : WordProgram) (hflat : Cat.flat ws = flatD wl ws) :
    eraseDecorated (plusDeco Cat wl lab ws) = Cat.plusProgram ws := by
  unfold plusDeco
  rw [eraseDecorated_append, eraseDecorated_liftWords_at, eraseDecorated_decoFlat, ← hflat]
  have h : Cat.plusProgram ws = Cat.flat ws ++
      ([WordNode.empty] ++ Cat.letters.map (fun a => WordNode.letter a.1 a.2) ++
      (List.range (Cat.n1 ws)).map WordNode.dual ++ (List.range (Cat.n1 ws)).flatMap (Cat.catNodes ws) ++
      (List.range (Cat.n1 ws)).flatMap (Cat.transNodes ws)) := by
    simp [PlusCatalogue.plusProgram, PlusCatalogue.plusProgram0, List.append_assoc]
  rw [h, List.drop_left]

/-- **The expansion read over the decorated program of the expansion is the expansion over its program.** -/
theorem expandVars_plusDeco (lab : ℕ → ℕ → ℕ × ℕ) (ws : WordProgram) (hflat : Cat.flat ws = flatD wl ws)
    (c : CExpr P.R.signature) :
    CExpr.expandVars P.X (eraseDecorated (plusDeco Cat wl lab ws)) c = CExpr.expandVars P.X (Cat.plusProgram ws) c := by
  rw [eraseDecorated_plusDeco Cat wl lab ws hflat]

/-- **The expansion `D⁺` read over its decorated program** is the expansion `D⁺` (`plusWithG` is written over
`Cat.plusProgram r.program`). -/
theorem expandVars_plusDeco_plusWithG (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
    (r : Record) (lab : ℕ → ℕ → ℕ × ℕ) (hflat : Cat.flat r.program = flatD wl r.program) :
    CExpr.expandVars P.X (eraseDecorated (plusDeco Cat wl lab r.program)) (Record.plusWithG Cat leg K r).2 =
      CExpr.expandVars P.X (Record.plusWithG Cat leg K r).1 (Record.plusWithG Cat leg K r).2 :=
  expandVars_plusDeco Cat wl lab r.program hflat _

theorem word_plusDeco_flatAddrD (lab : ℕ → ℕ → ℕ × ℕ) (ws : WordProgram) (i : ℕ) :
    ((plusDeco Cat wl lab ws).word (flatAddrD wl ws i)).map Prod.fst = flatWord wl (ws.word i) := by
  unfold plusDeco
  by_cases hi : flatAddrD wl ws i < (decoFlat wl lab ws).length
  · rw [DecoProgram.word_append _ _ hi, word_decoFlat]
  · have hn : ws.length ≤ i := by
      by_contra h
      exact hi (flatAddrD_lt wl lab ws (by omega))
    have h0 : flatAddrD wl ws i = 0 := by
      unfold flatAddrD
      exact getD_of_le _ _ (by rw [length_addrsFrom]; exact hn)
    exfalso
    apply hi
    rw [h0, length_decoFlat]
    omega

/-! ## The reading of the labels -/

/-- **The marks of the variables**: the label `(v, 0)` names the variable `v`, for the first `N` variables. -/
def varMarks (N : ℕ) : List ((ℕ × ℕ) × ℕ) := (List.range N).map fun v => ((v, 0), v)

theorem lookup_varMarks (N v : ℕ) (hv : v < N) : (varMarks N).lookup (v, 0) = some v := by
  unfold varMarks
  induction N with
  | zero => omega
  | succ N ih =>
      rw [List.range_succ, List.map_append, List.lookup_append]
      rcases Nat.lt_or_ge v N with h | h
      · rw [ih h]; rfl
      · have hv' : v = N := by omega
        subst hv'
        have hn : ((List.range v).map fun v => ((v, 0), v)).lookup (v, 0) = none := by
          rw [List.lookup_eq_none_iff]
          intro a ha
          obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
          have : a' ≠ v := by have := List.mem_range.mp ha'; omega
          simp [this.symm]
        rw [hn]
        simp

variable {d : ℕ} (lo : Letter → Fin P.R.letters) (slot0 : (a : Fin P.R.letters) → Fin (P.R.readerCount a))

/-- **The reading of the decorations of the expansion at a tuple** `y` (Lemma 14.47): the letters `lo`, the
start of a label `(v, 0)` the slot that `y` names at the variable `v`, and the values `vals` of the decorations. -/
def plusReading (N : ℕ) (y : List (Fin d)) (vals : ℕ → P.R.Perms) : SymPlGH.Evaluation.Odd.Record.DecoReading P.R :=
  marksReading lo slot0 (varMarks N) y vals

/-- **The start of a label `(v, 0)`** is the slot that the tuple names at the variable `v`. -/
theorem plusReading_start (N : ℕ) (y : List (Fin d)) (vals : ℕ → P.R.Perms) (v : ℕ) (hv : v < N)
    (a : Fin P.R.letters) :
    (plusReading lo slot0 N y vals).start (v, 0) a =
      SymPlGH.Evaluation.Odd.Record.EvenProg.startSlot slot0 y[v]? a := by
  simp only [plusReading, marksReading, lookup_varMarks N v hv, Option.bind_some]

theorem plusReading_decoVal (N : ℕ) (y : List (Fin d)) (vals : ℕ → P.R.Perms) (h : ℕ) :
    (plusReading lo slot0 N y vals).decoVal h = vals h := rfl

theorem plusReading_lo (N : ℕ) (y : List (Fin d)) (vals : ℕ → P.R.Perms) :
    (plusReading lo slot0 N y vals).lo = lo := rfl

end SymPlGH.Paper.Section14Record
