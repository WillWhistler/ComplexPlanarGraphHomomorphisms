module

public import SymPlGH.Even.Direct.Replay.ReplayLiveMarks

/-!
# The live invariant of the instrumented elimination

See Section 12. The converse of `ElimStateOK`: at every
compatible turn tuple of a state (not only at the tuple of the oracle), the carried positions at the letters of its
ports follow the decorated words of its runs, rank by rank. Every letter of a port carries the tag of its run: entering
or leaving, and the rank of the run. When the entering letters of rank below `n` carry the positions of their runs,
so do the leaving letters of rank at most `n`; when all entering letters do, the carried positions of the state hold
(`LiveStateOK`). The tensor product keeps it (`liveOK_tensorW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## Tags of the letters of a row -/

/-- **The entering read flags of the runs of a port**: a run that enters its node at a read (`rd`, Lemma 14.34). -/
def entRd (ent rd : ℕ × Bool → List Bool) (q : ℕ × Bool) : List Bool :=
  (List.range (ent q).length).map fun i => (ent q).getD i false && (rd q).getD i false

/-- The entering read flags are the conjunction of the entry and read flags. -/
theorem entRd_getD (ent rd : ℕ × Bool → List Bool) (q : ℕ × Bool) (i : ℕ) :
    (entRd ent rd q).getD i false = ((ent q).getD i false && (rd q).getD i false) := by
  unfold entRd
  by_cases hi : i < (ent q).length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  · rw [List.getD_eq_default _ _ (by simpa using hi), List.getD_eq_default _ _ (by omega)]
    rfl

section Tags

variable (P : DecoProgram) (segs : ℕ → List (ℕ × Bool)) (ent : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ)

/-- The tags of the letters of a port: for every letter, the entering flag and the rank of its run. -/
def portTags (q : ℕ × Bool) : List (Bool × ℕ) :=
  (List.zipWith (fun s i => List.replicate (P.len s.1) ((ent q).getD i false, rr q i)) (portSegsW segs q)
    (List.range (portSegsW segs q).length)).flatten

/-- The tags of the letters of a row. -/
def rowTags (row : List (ℕ × Bool)) : List (Bool × ℕ) := row.flatMap (portTags P segs ent rr)

/-- The row tags of a concatenation are the concatenated row tags. -/
theorem rowTags_append (A B : List (ℕ × Bool)) :
    rowTags P segs ent rr (A ++ B) = rowTags P segs ent rr A ++ rowTags P segs ent rr B := by
  simp [rowTags]

/-- The row tags of a row headed by a port start with the port tags. -/
theorem rowTags_cons (q : ℕ × Bool) (row : List (ℕ × Bool)) :
    rowTags P segs ent rr (q :: row) = portTags P segs ent rr q ++ rowTags P segs ent rr row := by
  simp [rowTags]

/-- Flattening zips of lists of matching lengths gives lists of the same length. -/
theorem length_flatten_zipWith {α β γ δ ε : Type} (f : α → β → List δ) (g : α → γ → List ε)
    (hfg : ∀ a b c, (f a b).length = (g a c).length) :
    ∀ (l : List α) (ms : List β) (ns : List γ), ms.length = l.length → ns.length = l.length →
      (List.zipWith f l ms).flatten.length = (List.zipWith g l ns).flatten.length
  | [], _, _, _, _ => by simp
  | _ :: _, [], _, h, _ => absurd h (by simp)
  | _ :: _, _ :: _, [], _, h => absurd h (by simp)
  | a :: l, b :: ms, c :: ns, h1, h2 => by
      simp only [List.zipWith_cons_cons, List.flatten_cons, List.length_append, hfg a b c]
      rw [length_flatten_zipWith f g hfg l ms ns (by simpa using h1) (by simpa using h2)]

/-- The port segments have the length of the ribbon segments. -/
theorem length_portSegsW (q : ℕ × Bool) : (portSegsW segs q).length = (segs q.1).length := by
  unfold portSegsW
  split_ifs <;> simp

end Tags

/-! ## Agreement of two words at the tagged letters -/

section AgreeOn

/-- Two selected words carry the same positions at the letters whose tags satisfy `p`. -/
def AgreeOn (F G : SelWord R) (tags : List (Bool × ℕ)) (p : Bool × ℕ → Prop) : Prop :=
  ∀ k (h : k < tags.length), p tags[k] → R.posOf F k = R.posOf G k

/-- The entering letters of rank below `n`. -/
def EnterLt (n : ℕ) (τ : Bool × ℕ) : Prop := τ.1 = true ∧ τ.2 < n

/-- The leaving letters of rank at most `n`. -/
def LeaveLe (n : ℕ) (τ : Bool × ℕ) : Prop := τ.1 = false ∧ τ.2 ≤ n

/-- The entering letters. -/
def Entering (τ : Bool × ℕ) : Prop := τ.1 = true

end AgreeOn

/-! ## The invariant -/

section Invariant

variable {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws)
  (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (P : DecoProgram) (D : DecoReading R)
  (segs : ℕ → List (ℕ × Bool)) (ent rd : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ)
  (Rd : (ℕ → R.Perms) → CExpr R.signature → List (Fin d) → Prop)
  (Cr : CExpr R.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → R.Perms → Prop)

/-- **A state is live** with the row `row` and the starts `mk`: one list of runs per port, carried positions on its
variables, starts in its expression, and at every reading of its variables (`Rd`) reading every start at its slot,
every value of its frames and every compatible turn tuple: the carried word at
the ports has the length of the decorated words of the runs; when its entering letters of rank below `n` carry the
positions of their runs, so do its leaving letters of rank at most `n`; when all its entering letters do, its
carried positions hold (`Cr`); and the letters entering at a read run (`rd`) carry the positions of their runs (the
read starts the strand at the value it reads, Lemma 14.34). -/
def LiveStateOK (row : List (ℕ × Bool)) (x : NodeW R) (mk : StartMarks) : Prop :=
  List.Forall₂ (fun q ms => ms.length = (segs q.1).length) row x.2.1 ∧ (∀ e ∈ x.2.2.2, e.2.2 < nVars x.1) ∧
  MarksOK X ws letterCup x.1 mk ∧
  ∀ (leaf fr : ℕ → R.Perms) (y t : List (Fin d)), Rd leaf x.1 y → StartPrem X ws letterCup D mk x.1 y t →
    t.length = nTurns X ws letterCup x.1 →
    StrandCompatibleC laws code X ws letterCup couponOut carries isStrip x.1 y t [] →
    (flowC (laws := laws) code X ws letterCup couponOut x.1 y t []).length =
        (DecoSel.den P D ((rowSel segs row x.2.1).map (AccTerm.eval leaf fr))).length ∧
      (∀ n, AgreeOn (flowC (laws := laws) code X ws letterCup couponOut x.1 y t [])
          (DecoSel.den P D ((rowSel segs row x.2.1).map (AccTerm.eval leaf fr))) (rowTags P segs ent rr row)
          (EnterLt n) →
        AgreeOn (flowC (laws := laws) code X ws letterCup couponOut x.1 y t [])
          (DecoSel.den P D ((rowSel segs row x.2.1).map (AccTerm.eval leaf fr))) (rowTags P segs ent rr row)
          (LeaveLe n)) ∧
      (AgreeOn (flowC (laws := laws) code X ws letterCup couponOut x.1 y t [])
          (DecoSel.den P D ((rowSel segs row x.2.1).map (AccTerm.eval leaf fr))) (rowTags P segs ent rr row)
          Entering →
        ∀ e ∈ x.2.2.2, Cr x.1 y e.2.1 e.2.2 (e.1.eval leaf fr)) ∧
      AgreeOn (flowC (laws := laws) code X ws letterCup couponOut x.1 y t [])
        (DecoSel.den P D ((rowSel segs row x.2.1).map (AccTerm.eval leaf fr)))
        (rowTags P segs (entRd ent rd) (fun _ _ => 0) row) Entering

/-- The letters of a selected word have its length. -/
theorem length_letters (A : SelWord R) : (SelWord.letters A).length = A.length := by
  simp [SelWord.letters]

end Invariant

end SymPlGH.Record.Direct
