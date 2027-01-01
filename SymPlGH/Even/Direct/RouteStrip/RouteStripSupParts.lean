module

public import SymPlGH.Evaluation.Odd.Record.Row.RowRestDefs
public import SymPlGH.Even.Direct.RouteStrip.RouteStripSupport
public import SymPlGH.Even.Direct.Route.RouteOkSegP
public import SymPlGH.Even.Direct.Compile.CompileProgramWindowsFold

/-!
# The supports of the bent strips as a part of the further definitions

See Lemma 14.36 (at a word subdivision, and the direction fibres), with Lemma 12.4.

The further definitions after the fibres of the readings of the labels are parts one after the other. A part that has
the facts of the fold wherever it is placed has them at its start among the parts (`preFacts_part`,
`preFacts_restListP_part`); so the supports of the bent strips, a part on a preserved domain, have the facts of the fold
at their start (`preFacts_stripSupP_part`).

The tokens of the tables are not all transports of the walk: the tables inside the island cores are not visited. So the
support of a key at a token is read through a test `trProgram` of the transports of the walk: at a token passing the test it
is the domain where the column is reached at the right lift of the frame of the token (`frRhoProgram`, `supTrProgram`,
`stripSupFrProgram`), and it is empty at the other tokens; the direction of a column is the last value at the tokens failing
the test (`dirTr`). When the further definitions carry the supports at the base `b₁P`, the support of a key of a table
token is the part of the domain where the direction of its column is not the last value, exactly when on the domain the
direction at a token passing the test is defined at the columns reached at the lift of the token (`stripSupFr_hsupp`,
the hypothesis `hsupp` of the ok fibres); the indices of the supports lie before the end of the supports
(`stripSupFr_jB_lt`), and the supports, the congruences and the labels of the directions need only be shown at the
tokens passing the test (`dirTr_pres`, `dirTr_cong`, `dirTr_lab`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Summation (FoldDefs FoldRel foldDefsBits)
open SymPlGH.Record.Direct.CompileProg (NB BB andP andP_run)

section Parts

variable {r n q : ℕ} {op : Fin q → Fin q → Fin q → Fin q} {dom : (Fin n → Fin q) → Prop}
  {lab : ℕ → (Fin n → Fin q) → Fin r}

variable {I : Type} {eI : BitEncoding I}

end Parts

section Frames

variable {E H : Type} {eE : BitEncoding E} (eH : BitEncoding H)

/-- **The right lift of the frame of a token** as a program. -/
def frRhoProgram (frP : Program (E × ℕ) (ℕ × ℕ × H × H) (prodBitEncoding eE NB) (tokFrameBits eH)) :
    Program (E × ℕ) H (prodBitEncoding eE NB) eH :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp frP))

/-- Running the program `frRhoProgram eH frP` on `(e, t)` returns `(frP.run (e, t)).2.2.1`. -/
theorem frRhoProgram_run (frP : Program (E × ℕ) (ℕ × ℕ × H × H) (prodBitEncoding eE NB) (tokFrameBits eH)) (e : E)
    (t : ℕ) : (frRhoProgram eH frP).run (e, t) = (frP.run (e, t)).2.2.1 := by
  simp only [frRhoProgram, Program.comp_run, projectFirst_run, projectSecond_run]

variable {L : PlanarCounting.Statement.ExactFieldPresentation}
  {Rd : RecordDatum L} {laws : Rd.Laws} {nL : ℕ} [Group H] [Fintype H] (Tl : LiftedLetters Rd nL H)
  (M : MoritaLines Rd laws) {A' : Type} {eA' : BitEncoding A'} (toksP : Program E (List A') eE (listBitEncoding eA'))
  (tagP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) (dS : ℕ)
  (frP : Program (E × ℕ) (ℕ × ℕ × H × H) (prodBitEncoding eE NB) (tokFrameBits eH))
  (trProgram : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)

/-- **The test of the support of a key at a token**: the token passes the test `trProgram` of the transports of the walk
and the column of the key is reached at the right lift of the frame of the token. -/
def supTrProgram : Program (E × (ℕ × (ℕ × ℕ))) Bool (keyInBits eE) BB :=
  andP (trProgram.comp ((projectFirst _ _).fanout ((projectFirst _ _).comp (projectSecond _ _))))
    (supReachedProgram Tl M eH (frRhoProgram eH frP))

/-- The support transport test holds exactly when the token is a transport and the column is
reached. -/
theorem supTrProgram_run (e : E) (t : ℕ) (col : Fin M.blocks) (a : ℕ) :
    (supTrProgram eH Tl M frP trProgram).run (e, (t, (col.val, a))) = true ↔
      trProgram.run (e, t) = true ∧ Tl.Reached M (frP.run (e, t)).2.2.1 col := by
  have e₁ := supReachedProgram_run Tl M eH (frRhoProgram eH frP) e t col a
  rw [frRhoProgram_run] at e₁
  simp only [supTrProgram, andP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, Bool.and_eq_true]
  rw [e₁]

/-- **The supports of the bent strips at the transport tokens**, at the keys of the columns and the slots below `dS`:
at a token passing the test `trProgram` the reached test read at the right lift of the frame of the token, empty at the
others. -/
def stripSupFrProgram {r : ℕ} : Program E (FoldDefs r) eE (foldDefsBits r) :=
  stripSupProgram (trToksProgram toksP tagP) (stripKeys M.blocks dS) (supTrProgram eH Tl M frP trProgram)

/-- **The direction of a column at a token**: the direction `dir` at a token passing the test `trProgram`, the last value at
the others. -/
def dirTr {n q nP : ℕ} (e : E) (dir : ℕ → ℕ → (Fin n → Fin q) → Fin (nP + 1)) (t col : ℕ) (z : Fin n → Fin q) :
    Fin (nP + 1) :=
  if trProgram.run (e, t) = true then dir t col z else Fin.last _

variable {n q r : ℕ} (dom : (Fin n → Fin q) → Prop) (lab : ℕ → (Fin n → Fin q) → Fin r)

/-- **The support at a key of a transport token is the support of the direction of its column** (Lemma 14.36 at
total lines; the hypothesis `hsupp` of the ok fibres at the directions `dirTr`): the supports placed at the base `b₁P`,
when on the domain the direction at a token passing the test is defined exactly at the columns reached at the right lift
of its frame. -/
theorem stripSupFr_hsupp (b₁P : Program E ℕ eE NB) (e : E) (pre₀ rest : FoldDefs r) (hb : b₁P.run e = pre₀.length)
    {nP : ℕ} (dir : ℕ → ℕ → (Fin n → Fin q) → Fin (nP + 1))
    (hdir : ∀ t ∈ (trToksProgram toksP tagP).run e, trProgram.run (e, t) = true → ∀ (col : Fin M.blocks) z, dom z →
      (dir t col z ≠ Fin.last _ ↔ Tl.Reached M (frP.run (e, t)).2.2.1 col)) :
    ∀ t ∈ (trToksProgram toksP tagP).run e, ∀ col < M.blocks, ∀ a < dS, ∀ z,
      FoldRel dom (fun _ _ => False) lab (pre₀ ++ ((stripSupFrProgram eH Tl M toksP tagP dS frP trProgram).run e ++ rest))
          ((jBP toksP tagP M.blocks dS b₁P).run (e, (t, (col, a)))) z ↔
        dom z ∧ dirTr trProgram e dir t col z ≠ Fin.last _ := by
  intro t ht col hc a ha z
  rw [stripSupFrProgram, stripSupProgram_run]
  rw [foldRel_stripSup_tok toksP tagP M.blocks dS dom _ lab (fun t k => (supTrProgram eH Tl M frP trProgram).run
    (e, (t, k))) b₁P e pre₀ rest hb ht hc ha]
  simp only
  rw [supTrProgram_run eH Tl M frP trProgram e t ⟨col, hc⟩ a, dirTr]
  by_cases htr : trProgram.run (e, t) = true
  · simp only [htr, true_and, ↓reduceIte]
    exact ⟨fun h => ⟨h.1, (hdir t ht htr ⟨col, hc⟩ z h.1).mpr h.2⟩,
      fun h => ⟨h.1, (hdir t ht htr ⟨col, hc⟩ z h.1).mp h.2⟩⟩
  · simp [htr]

/-- **The indices of the supports of the transport tokens lie before the end of the supports** placed at the base
`b₁P` (the hypothesis `hjB` of the ok fibres when they follow the supports). -/
theorem stripSupFr_jB_lt (b₁P : Program E ℕ eE NB) (e : E) :
    ∀ t ∈ (trToksProgram toksP tagP).run e, ∀ col < M.blocks, ∀ a < dS,
      (jBP toksP tagP M.blocks dS b₁P).run (e, (t, (col, a))) <
        b₁P.run e + ((stripSupFrProgram (r := r) eH Tl M toksP tagP dS frP trProgram).run e).length := by
  intro t ht col hc a ha
  rw [stripSupFrProgram, stripSupProgram_run]
  exact jB_lt toksP tagP M.blocks dS _ b₁P e ht hc ha

variable (op : Fin q → Fin q → Fin q → Fin q)

/-- **The supports of the directions `dirTr` are preserved** when those of the directions at the tokens passing the
test are (the hypothesis `hpres` of the ok fibres). -/
theorem dirTr_pres {nP : ℕ} (e : E) (dir : ℕ → ℕ → (Fin n → Fin q) → Fin (nP + 1)) (t col : ℕ)
    (h : trProgram.run (e, t) = true → PreservesRelation op (fun z => dom z ∧ dir t col z ≠ Fin.last _)) :
    PreservesRelation op (fun z => dom z ∧ dirTr trProgram e dir t col z ≠ Fin.last _) := by
  by_cases htr : trProgram.run (e, t) = true
  · simpa only [dirTr, htr, ↓reduceIte] using h htr
  · intro a b c ha _ _
    exact absurd ha.2 (by simp [dirTr, htr])

/-- **The directions `dirTr` are congruences of their supports** when the directions at the tokens passing the test
are (the hypothesis `hcong` of the ok fibres). -/
theorem dirTr_cong {nP : ℕ} (e : E) (dir : ℕ → ℕ → (Fin n → Fin q) → Fin (nP + 1)) (t col : ℕ)
    (h : trProgram.run (e, t) = true →
      LabelCongruence op (fun z => dom z ∧ dir t col z ≠ Fin.last _) (dir t col)) :
    LabelCongruence op (fun z => dom z ∧ dirTr trProgram e dir t col z ≠ Fin.last _) (dirTr trProgram e dir t col) := by
  by_cases htr : trProgram.run (e, t) = true
  · have hf : dirTr trProgram e dir t col = dir t col := funext fun z => by simp [dirTr, htr]
    rw [hf]
    exact h htr
  · intro a _ _ _ _ _ ha
    exact absurd ha.2 (by simp [dirTr, htr])

/-- **The labels of the directions `dirTr`**: where the direction is not the last value the token passes the test and
the label reads the direction (the hypothesis `hlab` of the ok fibres). -/
theorem dirTr_lab {nP : ℕ} (e : E) (dir : ℕ → ℕ → (Fin n → Fin q) → Fin (nP + 1)) (enc : Fin (nP + 1) → Fin r)
    (ℓ : ℕ) (t col : ℕ) (z : Fin n → Fin q)
    (h : trProgram.run (e, t) = true → dir t col z ≠ Fin.last _ → lab ℓ z = enc (dir t col z))
    (hne : dirTr trProgram e dir t col z ≠ Fin.last _) : lab ℓ z = enc (dirTr trProgram e dir t col z) := by
  by_cases htr : trProgram.run (e, t) = true
  · simp only [dirTr, htr, ↓reduceIte] at hne ⊢
    exact h htr hne
  · exact absurd (by simp [dirTr, htr]) hne

end Frames

end SymPlGH.Evaluation.Odd.Record
