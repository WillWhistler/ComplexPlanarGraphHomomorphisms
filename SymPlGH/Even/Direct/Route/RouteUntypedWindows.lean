module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeKeyedPL
public import SymPlGH.Even.Direct.Typed.TypedWordProgram
public import SymPlGH.Even.Direct.Route.RouteStatePrograms
public import SymPlGH.Even.Direct.Core.CoreListOps

/-!
# The windows of the untyped word program read off the typed windows

Lemma 14.37, at the lifts of the letters (Section 14).
The walk at the lifts reads the port words of the island cores over the untyped word program; its environment holds the
windows of the short port words of the typed word program, whose node `typedAddr j l` carries the word of node `j`
typed at the lift `l` (`word_typedProgram`). Reading the window of the node `typedAddr j 1` with every letter decoded
gives the window of node `j` at every node whose letters the decoder recovers (`uWinLP`, `getD_uWin`).

At the route the typed letters are the typed letters of the canonical letters (`routeTypedLetter`), from which the
name of the typed letter recovers the canonical letter (`routeDecProgram`, `routeDecProgram_run`). So the decoded windows agree
with the windows of the untyped word program at every word node whose letters carry names of the datum
(`TokNamed`, `portsAgree_uWinLP`, `portsAgree_routeUWin`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB RB WInfo WIB wIsB winfo windowsOf windowsOf_getD portBW)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL wenvLBits PortsAgree)

/-! ## Decoded windows -/

section Decode

/-- **A window with every letter decoded.** -/
def decWin (dec : Letter → Letter) (w : WInfo) : WInfo := (w.1.map dec, w.2.1.map dec, w.2.2)

/-- Decoding the window information is the window information of the decoded word. -/
theorem decWin_winfo (dec : Letter → Letter) (b : ℕ) (w : Word) : decWin dec (winfo b w) = winfo b (w.map dec) := by
  simp [decWin, winfo, List.map_take, List.map_reverse]

/-- A window with every letter decoded, as a program. -/
def decWinProgram (decP : Program Letter Letter PB PB) : Program WInfo WInfo WIB WIB :=
  ((mapFramedList decP).comp (projectFirst _ _)).fanout (((mapFramedList decP).comp ((projectFirst _ _).comp
    (projectSecond _ _))).fanout ((projectSecond _ _).comp (projectSecond _ _)))

/-- Running the program `decWinProgram decP` on `w` returns `decWin decP.run w`. -/
@[simp] theorem decWinProgram_run (decP : Program Letter Letter PB PB) (w : WInfo) :
    (decWinProgram decP).run w = decWin decP.run w := by
  simp [decWinProgram, decWin, mapFramedList_run]

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (lo : Letter → Fin n) (tl : Letter → H → Letter)

/-- **A typed word decoded letter by letter** is the word with every letter read by `canon`, when the decoder reads
`canon` off every typed letter. -/
theorem map_typedWordAt_dec {dec canon : Letter → Letter} (hdec : ∀ x l, dec (tl x l) = canon x) :
    ∀ (w : Word) (l : H), (typedWordAt T lo tl w l).map dec = w.map canon
  | [], _ => rfl
  | x :: w, l => by
      simp only [typedWordAt_cons, List.map_cons, hdec, map_typedWordAt_dec hdec w]

end Decode

/-! ## The program -/

section Program

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (decP : Program Letter Letter PB PB) (K : ℕ)

/-- **The decoded windows of the environment at the lifts**: for every node `j` of the untyped word program (one pair
of the table of the permutations of the words for every node), the window of the typed node `typedAddr j 1` of the base
with every letter decoded. -/
def uWin (e : WEnvL Tb Gl R₀ H d) : List WInfo :=
  e.2.1.2.mapIdx fun j _ => decWin decP.run (e.2.2.2.1.getD (typedAddr j (1 : H)) (winfo K []))

/-- **The decoded windows as a program.** -/
def uWinLP : Program (WEnvL Tb Gl R₀ H d) (List WInfo) (wenvLBits Tb LB Gl R₀ H d) wIsB :=
  let EB := wenvLBits Tb LB Gl R₀ H d
  let wins : Program (WEnvL Tb Gl R₀ H d) (List WInfo) EB wIsB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (EvenProg.elBaseProgram Tb LB Gl R₀ H d))
  let idx : Program (WEnvL Tb Gl R₀ H d) (List (ℕ × (H × H))) EB (listBitEncoding (prodBitEncoding NB
      (liftPairBits H))) := (enumerateFramedList _).comp (EvenProg.elTabProgram Tb LB Gl R₀ H d)
  let pairs := (attachRetainedToFramedList (prodBitEncoding NB (liftPairBits H)) wIsB).comp (idx.fanout wins)
  let addr : Program ((ℕ × (H × H)) × List WInfo) ℕ (prodBitEncoding (prodBitEncoding NB (liftPairBits H)) wIsB) NB :=
    EvenProg.addP (constant _ NB (1 + (Fintype.equivFin H (1 : H) : ℕ)))
      (CoreProg.natMulProgram ((projectFirst _ _).comp (projectFirst _ _)) (constant _ NB (Fintype.card H)))
  let win : Program ((ℕ × (H × H)) × List WInfo) WInfo (prodBitEncoding (prodBitEncoding NB (liftPairBits H)) wIsB)
      WIB := EvenProg.getDP addr (projectSecond _ _) (winfo K [])
  (mapFramedList ((decWinProgram decP).comp win)).comp pairs

/-- Running the program `uWinLP Tb LB Gl R₀ H d decP K` on `e` returns `uWin Tb Gl R₀ H d decP K e`. -/
theorem uWinLP_run (e : WEnvL Tb Gl R₀ H d) :
    (uWinLP Tb LB Gl R₀ H d decP K).run e = uWin Tb Gl R₀ H d decP K e := by
  simp only [uWinLP, uWin, Program.comp_run, Program.fanout_run, mapFramedList_run, attachRetainedToFramedList_run,
    enumerateFramedList_run, EvenProg.elTabProgram_run, EvenProg.elBaseProgram_run, projectFirst_run, projectSecond_run]
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_map, List.getElem_mapIdx, Program.comp_run, decWinProgram_run, EvenProg.getDP_run,
      EvenProg.addP_run, CoreProg.natMulProgram_run, constant_run, projectFirst_run, projectSecond_run]
    congr 2
    unfold typedAddr
    ring

variable {Tb Gl R₀ H d decP K}

omit [DecidableEq H] in
/-- **The decoded window of a node is its window** at every node whose letters the decoder recovers: the base holds the
windows of the typed word program, whose node `typedAddr j 1` carries the word of node `j` typed at the lift `1`, and
the table has one pair for every node of the untyped word program. -/
theorem getD_uWin {n : ℕ} (T : LiftedLetters RT n H) (lo : Letter → Fin n) (tl : Letter → H → Letter)
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) {ws₀ wsT : WordProgram}
    {e : WEnvL Tb Gl R₀ H d} (hwins : e.2.2.2.1 = windowsOf K wsT)
    (hwords : ∀ j, wsT.word j = (typedProgram T lo tl ws₀).word j) (hlen : e.2.1.2.length = ws₀.length)
    {canon : Letter → Letter} (hdec : ∀ x l, decP.run (tl x l) = canon x) (j : ℕ)
    (hj : ∀ a ∈ ws₀.word j, canon a = a) :
    (uWin Tb Gl R₀ H d decP K e).getD j (winfo K []) = winfo K (ws₀.word j) := by
  unfold uWin
  by_cases hjl : j < e.2.1.2.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem hjl]
    simp only [Option.map_some, Option.getD_some]
    rw [hwins, windowsOf_getD, hwords, word_typedProgram (T := T) (lo := lo) (tl := tl) hmate hdual ws₀ j 1,
      decWin_winfo,
      map_typedWordAt_dec T lo tl hdec]
    congr 1
    rw [List.map_congr_left hj, List.map_id']
  · have hw : ws₀.word j = [] := by
      unfold WordProgram.word WordProgram.reads
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [WordProgram.length_readsFrom]; simp; omega)]
      rfl
    rw [hw, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    rfl

omit [DecidableEq H] in
/-- **The decoded windows agree with the windows of the untyped word program at a token** whose word nodes read only
letters the decoder recovers. -/
theorem portsAgree_uWin {n : ℕ} (T : LiftedLetters RT n H) (lo : Letter → Fin n) (tl : Letter → H → Letter)
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) {ws₀ wsT : WordProgram}
    {e : WEnvL Tb Gl R₀ H d} (hwins : e.2.2.2.1 = windowsOf K wsT)
    (hwords : ∀ j, wsT.word j = (typedProgram T lo tl ws₀).word j) (hlen : e.2.1.2.length = ws₀.length)
    {canon : Letter → Letter} (hdec : ∀ x l, decP.run (tl x l) = canon x) (t : CToken)
    (ht : 2 ≤ t.1 → t.1 ≤ 5 → (∀ a ∈ ws₀.word t.2.2.1.1, canon a = a) ∧
      (t.1 = 2 → ∀ a ∈ ws₀.word t.2.2.2.1, canon a = a)) :
    PortsAgree K (uWin Tb Gl R₀ H d decP K e) (windowsOf K ws₀) t := by
  intro h1 h2
  obtain ⟨g1, g2⟩ := ht h1 h2
  refine ⟨?_, fun h3 => ?_⟩
  · unfold portBW
    rw [getD_uWin T lo tl hmate hdual hwins hwords hlen hdec _ g1, windowsOf_getD]
  · unfold portBW
    rw [getD_uWin T lo tl hmate hdual hwins hwords hlen hdec _ (g2 h3), windowsOf_getD]

end Program

/-! ## The table of the permutations of the words has one pair per node -/

section Table

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters R' R.letters H) (X : CompressedExpansion R.signature)

/-- Folding the word permutation step adds one entry per node. -/
theorem length_foldl_wordPermStep : ∀ (ws : WordProgram) (acc : List (H × H)),
    (ws.foldl (wordPermStep T X) acc).length = acc.length + ws.length
  | [], acc => by simp
  | n :: ws, acc => by
      rw [List.foldl_cons, length_foldl_wordPermStep ws, wordPermStep]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

/-- **The table of the permutations of the words has one pair for every node of the program.** -/
theorem length_wordPermTable (ws : WordProgram) : (wordPermTable T X ws).length = ws.length := by
  rw [wordPermTable, length_foldl_wordPermStep]
  simp

end Table

/-! ## At the route -/

section Route

/-- **The letters of a token carry names of the datum**: at a word node, the letters of the node of its first port,
and at a table entry also those of the node of its second port. -/
def TokNamed (names : List ℕ) (ws : WordProgram) (t : CToken) : Prop :=
  2 ≤ t.1 → t.1 ≤ 5 → (∀ a ∈ ws.word t.2.2.1.1, a.1 ∈ names) ∧ (t.1 = 2 → ∀ a ∈ ws.word t.2.2.2.1, a.1 ∈ names)

/-- **The canonical letter of a typed letter read off its name**, as a program: the first component of the unpaired
name, in the same orientation. -/
def routeDecProgram : Program Letter Letter PB PB :=
  ((projectFirst _ _).comp (unpairProgram.comp (projectFirst _ _))).fanout (projectSecond _ _)

/-- Running the program `routeDecProgram` on `(routeTypedLetter names s x l)` returns `canonLetter names
x`. -/
theorem routeDecProgram_run {V : Type} [Fintype V] [DecidableEq V] (names : List ℕ) (s : Letter → Equiv.Perm V)
    (x : Letter) (l : Equiv.Perm V) : routeDecProgram.run (routeTypedLetter names s x l) = canonLetter names x := by
  simp [routeDecProgram, routeTypedLetter, typedLetter, canonLetter]

/-- The canonical letter of a letter with a listed name is the letter. -/
theorem canonLetter_of_mem {names : List ℕ} {a : Letter} (ha : a.1 ∈ names) : canonLetter names a = a := by
  simp [canonLetter, canonName_of_mem ha]

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables M hsize Λ val}
  (LB : LedgerOps Λ) {Gl : List ℕ} {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H] {d : ℕ}
  {K : ℕ}

/-- **At the route the decoded windows agree with the windows of the untyped word program** at every token whose word
nodes read letters with names of the datum, when the typed letters give back their canonical letters to the decoder
`routeDecProgram`. -/
theorem portsAgree_routeUWin {n : ℕ} (T : LiftedLetters RT n H) (lo : Letter → Fin n) (tl : Letter → H → Letter)
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) {ws₀ wsT : WordProgram}
    {e : WEnvL Tb Gl R₀ H d} (hwins : e.2.2.2.1 = windowsOf K wsT)
    (hwords : ∀ j, wsT.word j = (typedProgram T lo tl ws₀).word j) (hlen : e.2.1.2.length = ws₀.length)
    {names : List ℕ} (hdec : ∀ x l, routeDecProgram.run (tl x l) = canonLetter names x) (t : CToken)
    (ht : TokNamed names ws₀ t) :
    PortsAgree K ((uWinLP Tb LB Gl R₀ H d routeDecProgram K).run e) (windowsOf K ws₀) t := by
  rw [uWinLP_run]
  refine portsAgree_uWin T lo tl hmate hdual hwins hwords hlen hdec t fun h1 h2 => ?_
  obtain ⟨g1, g2⟩ := ht h1 h2
  exact ⟨fun a ha => canonLetter_of_mem (g1 a ha), fun h3 a ha => canonLetter_of_mem (g2 h3 a ha)⟩

end Route

end SymPlGH.Record.Direct
