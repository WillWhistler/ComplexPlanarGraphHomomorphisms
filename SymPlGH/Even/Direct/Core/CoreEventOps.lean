module

public import SymPlGH.Even.Direct.Core.CoreWordLens

/-!
# The events of a bundled wire, a clearing and a corner pass, as programs

Lemma 14.23: a move appends events to the wiring record. A bundled wire on the
crossings of a chain or a path turns the crossed ribbons read as duals onto auxiliary ribbons and joins the pieces one
after the other (`bundleEvents`, `crossSteps`), the bundle continues onto the ribbons after it (`contEvents`), and a
corner pass continues every old ribbon of a passed leaf onto its renamed copy (`passEvents`). The events read the
lengths of the words of the crossed ribbons and name their auxiliary ribbons in the slots of a step above a base.

A run of joins has a closed form, crossing by crossing (`crossSteps_eq`): the crossing at the position `j` joins the
ribbon accumulated before it (`stepAcc`) at the letters of the crossings before it (`prefLen`) with its piece. The
programs read the lengths through the table of the lengths of the words and the ribbon table of the drawing and the
auxiliary ribbons through the base, the step and the first slot (`EvCtx`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run tableAddr tableAddrProgram tableAddrProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run subP subP_run appP appP_run singleProgram
  singleProgram_run consP consP_run notP notP_run)
open SymPlGH.Record.Direct.ReplayTable (leafOld pathCrossings)

/-! ## Closed forms -/

/-- The ribbon accumulated before the crossing at the position `j` of a run of joins from the position `i`. -/
def stepAcc (tmp : ℕ → ℕ) (acc i j : ℕ) : ℕ := if j = 0 then acc else tmp (2 * (i + j - 1) + 1)

/-- The letters of the crossings before the position `j`. -/
def prefLen (len : ℕ → ℕ) (ξ : List (ℕ × Bool)) (j : ℕ) : ℕ := ((ξ.take j).map fun p => len p.1).sum

/-- **The events of the crossing at the position `j`** of a run of joins from the position `i`: its turn, and the
join of the ribbon accumulated before it with its piece. -/
def crossStepAt (len tmp : ℕ → ℕ) (i acc c : ℕ) (ξ : List (ℕ × Bool)) (j : ℕ) (p : ℕ × Bool) : List WiringEvent :=
  turnPart len tmp (i + j) p ++ [(WiringEvent.join, [(stepAcc tmp acc i j, 0, c + prefLen len ξ j),
    (crossPiece tmp (i + j) p, 0, len p.1), (tmp (2 * (i + j) + 1), 0, c + prefLen len ξ (j + 1))])]

/-- The prefix length after a port adds the length of that port. -/
theorem prefLen_cons_succ (len : ℕ → ℕ) (p : ℕ × Bool) (ξ : List (ℕ × Bool)) (j : ℕ) :
    prefLen len (p :: ξ) (j + 1) = len p.1 + prefLen len ξ j := by
  simp [prefLen]

/-- **A run of joins, crossing by crossing.** -/
theorem crossSteps_eq (len tmp : ℕ → ℕ) (B : ℕ) : ∀ (ξ : List (ℕ × Bool)) (i acc c : ℕ),
    crossSteps len tmp B i acc c ξ = (ξ.mapIdx (crossStepAt len tmp i acc c ξ)).flatten ++
      [(WiringEvent.continuation, [(stepAcc tmp acc i ξ.length, 0, c + prefLen len ξ ξ.length),
        (B, 0, c + prefLen len ξ ξ.length)])]
  | [], i, acc, c => by simp [crossSteps, stepAcc, prefLen]
  | p :: ξ, i, acc, c => by
      have hacc : ∀ j, stepAcc tmp (tmp (2 * i + 1)) (i + 1) j = stepAcc tmp acc i (j + 1) := by
        intro j
        rcases j with _ | j
        · simp [stepAcc]
        · simp only [stepAcc, Nat.add_one_ne_zero, ↓reduceIte]
          rw [show i + 1 + (j + 1) - 1 = i + (j + 1 + 1) - 1 by omega]
      have hpre : ∀ j, c + len p.1 + prefLen len ξ j = c + prefLen len (p :: ξ) (j + 1) := fun j => by
        rw [prefLen_cons_succ, Nat.add_assoc]
      have hij : ∀ j, i + 1 + j = i + (j + 1) := fun j => by omega
      have hF : ∀ j q, crossStepAt len tmp (i + 1) (tmp (2 * i + 1)) (c + len p.1) ξ j q =
          crossStepAt len tmp i acc c (p :: ξ) (j + 1) q := by
        intro j q
        simp only [crossStepAt, hacc, hpre, hij]
      have hmap : ξ.mapIdx (crossStepAt len tmp (i + 1) (tmp (2 * i + 1)) (c + len p.1) ξ) =
          ξ.mapIdx (fun j => crossStepAt len tmp i acc c (p :: ξ) (j + 1)) := by
        congr 1
        funext j q
        exact hF j q
      rw [crossSteps, crossSteps_eq len tmp B ξ (i + 1) (tmp (2 * i + 1)) (c + len p.1), hmap, List.mapIdx_cons,
        List.flatten_cons, List.length_cons, hacc, hpre]
      simp [crossStepAt, stepAcc, prefLen]

/-! ## The context of the events -/

/-- **The context of the events of a step**: the lengths of the words of the nodes and the ribbon table of the
drawing, and the base, the step and the first slot of the auxiliary ribbons. -/
abbrev EvCtx := (List ℕ × List (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))

/-- The encoding of the context of the events. -/
abbrev eCB : BitEncoding EvCtx :=
  prodBitEncoding (prodBitEncoding nsB ribB) (prodBitEncoding NB (prodBitEncoding NB NB))

/-- The length of the word of a ribbon in a context. -/
def EvCtx.len (ec : EvCtx) (e : ℕ) : ℕ := ec.1.1.getD (tableAddr ec.1.2 e) 0

/-- The auxiliary ribbon `j` of a context. -/
def EvCtx.tmp (ec : EvCtx) (j : ℕ) : ℕ := sweepName ec.2.1 ec.2.2.1 (ec.2.2.2 + j)

/-- The context of the events on a drawing, with the auxiliary ribbons from the slot `c₀` of the step `kk`. -/
def evCtx (m : Macro) (b kk c₀ : ℕ) : EvCtx := ((wordLens m.1, m.2.1), (b, (kk, c₀)))

/-- The lengths of the context of a drawing are those of the words of its ribbons. -/
theorem evCtx_len (m : Macro) (b kk c₀ : ℕ) : (evCtx m b kk c₀).len = fun e => (macroWord m e).length := by
  funext e
  rw [macroWord_length, address_eq_tableAddr]
  rfl

/-- The temporary names of the event context are consecutive sweep names. -/
theorem evCtx_tmp (m : Macro) (b kk c₀ : ℕ) : (evCtx m b kk c₀).tmp = fun j => sweepName b kk (c₀ + j) := rfl

section Ctx

variable {I : Type} {eI : BitEncoding I} (ec : Program I EvCtx eI eCB)

/-- The length of the word of a ribbon. -/
def lenP (e : Program I ℕ eI NB) : Program I ℕ eI NB :=
  getDP (tableAddrProgram.comp (e.fanout ((projectSecond nsB ribB).comp ((projectFirst _ _).comp ec))))
    ((projectFirst nsB ribB).comp ((projectFirst _ _).comp ec)) 0

/-- Running the program `lenP ec e` on `i` returns `(ec.run i).len (e.run i)`. -/
@[simp] theorem lenP_run (e : Program I ℕ eI NB) (i : I) : (lenP ec e).run i = (ec.run i).len (e.run i) := by
  simp [lenP, EvCtx.len]

/-- The auxiliary ribbon `j`. -/
def tmpProgram (j : Program I ℕ eI NB) : Program I ℕ eI NB :=
  let p := (projectSecond _ _).comp ec
  sweepNameProgram ((projectFirst NB _).comp p) ((projectFirst NB NB).comp ((projectSecond NB _).comp p))
    (addP ((projectSecond NB NB).comp ((projectSecond NB _).comp p)) j)

/-- Running the program `tmpProgram ec j` on `i` returns `(ec.run i).tmp (j.run i)`. -/
@[simp] theorem tmpProgram_run (j : Program I ℕ eI NB) (i : I) : (tmpProgram ec j).run i = (ec.run i).tmp (j.run i) := by
  simp [tmpProgram, EvCtx.tmp]

/-- An interval of a ribbon from its start. -/
def ivProgram (r n : Program I ℕ eI NB) : Program I (ℕ × ℕ × ℕ) eI tripB := r.fanout ((natProgram 0).fanout n)

/-- Running the program `ivProgram r n` on `i` returns `(r.run i, 0, n.run i)`. -/
@[simp] theorem ivProgram_run (r n : Program I ℕ eI NB) (i : I) : (ivProgram r n).run i = (r.run i, 0, n.run i) := rfl

/-- An event of a kind and its intervals. -/
def evP (kind : ℕ) (ivs : Program I (List (ℕ × ℕ × ℕ)) eI tripsB) : Program I WiringEvent eI wiringEventBits :=
  (natProgram kind).fanout ivs

/-- Running the program `evP kind ivs` on `i` returns `(kind, ivs.run i)`. -/
@[simp] theorem evProgram_run (kind : ℕ) (ivs : Program I (List (ℕ × ℕ × ℕ)) eI tripsB) (i : I) :
    (evP kind ivs).run i = (kind, ivs.run i) := rfl

/-- **The turn of a crossed ribbon read as its dual** (`turnPart`). -/
def turnPartProgram (j : Program I ℕ eI NB) (p : Program I (ℕ × Bool) eI PortB) :
    Program I (List WiringEvent) eI (listBitEncoding wiringEventBits) :=
  let e := (projectFirst NB BB).comp p
  ifProgram (notP ((projectSecond NB BB).comp p)) (constant _ _ [])
    (singleProgram (evP WiringEvent.turn (consP (ivProgram e (lenP ec e))
      (singleProgram (ivProgram (tmpProgram ec (natMulProgram (natProgram 2) j)) (lenP ec e))))))

/-- Running the program `turnPartProgram ec j p` on `i` returns `turnPart (ec.run i).len (ec.run i).tmp
(j.run i) (p.run i)`. -/
@[simp] theorem turnPartProgram_run (j : Program I ℕ eI NB) (p : Program I (ℕ × Bool) eI PortB) (i : I) :
    (turnPartProgram ec j p).run i = turnPart (ec.run i).len (ec.run i).tmp (j.run i) (p.run i) := by
  simp [turnPartProgram, turnPart]

/-- **The ribbon holding the piece of a crossed ribbon** (`crossPiece`). -/
def crossPieceProgram (j : Program I ℕ eI NB) (p : Program I (ℕ × Bool) eI PortB) : Program I ℕ eI NB :=
  ifProgram (notP ((projectSecond NB BB).comp p)) ((projectFirst NB BB).comp p) (tmpProgram ec (natMulProgram (natProgram 2) j))

/-- Running the program `crossPieceProgram ec j p` on `i` returns `crossPiece (ec.run i).tmp (j.run i)
(p.run i)`. -/
@[simp] theorem crossPieceProgram_run (j : Program I ℕ eI NB) (p : Program I (ℕ × Bool) eI PortB) (i : I) :
    (crossPieceProgram ec j p).run i = crossPiece (ec.run i).tmp (j.run i) (p.run i) := by
  simp [crossPieceProgram, crossPiece]

/-- The letters of the crossings of a list before a position (`prefLen`). -/
def prefLenProgram (ξ : Program I (List (ℕ × Bool)) eI (listBitEncoding PortB)) (j : Program I ℕ eI NB) :
    Program I ℕ eI NB :=
  naturalListSum.comp (takeP j (mapWithProgram ξ (lenP (inProgram ec) ((projectFirst NB BB).comp (entProgram PortB)))))

/-- Running the program `prefLenProgram ec ξ j` on `i` returns `prefLen (ec.run i).len (ξ.run i) (j.run
i)`. -/
@[simp] theorem prefLenProgram_run (ξ : Program I (List (ℕ × Bool)) eI (listBitEncoding PortB)) (j : Program I ℕ eI NB)
    (i : I) : (prefLenProgram ec ξ j).run i = prefLen (ec.run i).len (ξ.run i) (j.run i) := by
  simp [prefLenProgram, prefLen, List.map_take]

/-- The ribbon accumulated before a crossing (`stepAcc`). -/
def stepAccProgram (acc i₀ j : Program I ℕ eI NB) : Program I ℕ eI NB :=
  ifProgram (eqP j (natProgram 0)) acc (tmpProgram ec (addP (natMulProgram (natProgram 2) (subP (addP i₀ j) (natProgram 1))) (natProgram 1)))

/-- Running the program `stepAccProgram ec acc i₀ j` on `i` returns `stepAcc (ec.run i).tmp (acc.run i)
(i₀.run i) (j.run i)`. -/
@[simp] theorem stepAccProgram_run (acc i₀ j : Program I ℕ eI NB) (i : I) :
    (stepAccProgram ec acc i₀ j).run i = stepAcc (ec.run i).tmp (acc.run i) (i₀.run i) (j.run i) := by
  simp only [stepAccProgram, ifProgram_run, eqP_run, natProgram_run, tmpProgram_run, addP_run, natMulProgram_run, subP_run, stepAcc]
  by_cases h : j.run i = 0 <;> simp [h]

/-- **A run of joins** (`crossSteps`), in its closed form. -/
def crossStepsProgram (B i₀ acc c : Program I ℕ eI NB) (ξ : Program I (List (ℕ × Bool)) eI (listBitEncoding PortB)) :
    Program I (List WiringEvent) eI (listBitEncoding wiringEventBits) :=
  let x : Program ((ℕ × (ℕ × Bool)) × I) (ℕ × (ℕ × Bool)) (prodBitEncoding (prodBitEncoding NB PortB) eI)
    (prodBitEncoding NB PortB) := entProgram _
  let j := (projectFirst NB PortB).comp x
  let p := (projectSecond NB PortB).comp x
  let ecB := inProgram (eA := prodBitEncoding NB PortB) ec
  let body := appP (turnPartProgram ecB (addP (inProgram i₀) j) p) (singleProgram (evP WiringEvent.join
    (consP (ivProgram (stepAccProgram ecB (inProgram acc) (inProgram i₀) j) (addP (inProgram c) (prefLenProgram ecB (inProgram ξ) j)))
      (consP (ivProgram (crossPieceProgram ecB (addP (inProgram i₀) j) p) (lenP ecB ((projectFirst NB BB).comp p)))
        (singleProgram (ivProgram (tmpProgram ecB (addP (natMulProgram (natProgram 2) (addP (inProgram i₀) j)) (natProgram 1)))
          (addP (inProgram c) (prefLenProgram ecB (inProgram ξ) (addP j (natProgram 1))))))))))
  let n := lengthProgram ξ
  let last := addP c (prefLenProgram ec ξ n)
  appP (flatMapWithProgram (enumProgram ξ) body)
    (singleProgram (evP WiringEvent.continuation (consP (ivProgram (stepAccProgram ec acc i₀ n) last) (singleProgram (ivProgram B last)))))

/-- Running the program `crossStepsProgram ec B i₀ acc c ξ` on `i` returns the value of `crossSteps` given
in the statement. -/
theorem crossStepsProgram_run (B i₀ acc c : Program I ℕ eI NB) (ξ : Program I (List (ℕ × Bool)) eI (listBitEncoding PortB))
    (i : I) : (crossStepsProgram ec B i₀ acc c ξ).run i =
      crossSteps (ec.run i).len (ec.run i).tmp (B.run i) (i₀.run i) (acc.run i) (c.run i) (ξ.run i) := by
  rw [crossSteps_eq]
  simp [crossStepsProgram, projectFirst_run, projectSecond_run, List.flatMap_def, map_mapIdx_eq]
  rfl

/-- **The events of a bundled wire on crossings** (`bundleEvents`). -/
def bundleEventsProgram (B : Program I ℕ eI NB) (ξ : Program I (List (ℕ × Bool)) eI (listBitEncoding PortB)) :
    Program I (List WiringEvent) eI (listBitEncoding wiringEventBits) :=
  let p := getDP (natProgram 0) ξ (0, false)
  ifProgram (eqP (lengthProgram ξ) (natProgram 0)) (constant _ _ [])
    (appP (turnPartProgram ec (natProgram 0) p) (crossStepsProgram ec B (natProgram 1) (crossPieceProgram ec (natProgram 0) p)
      (lenP ec ((projectFirst NB BB).comp p)) (dropP (natProgram 1) ξ)))

/-- Running the program `bundleEventsProgram ec B ξ` on `i` returns `bundleEvents (ec.run i).len (ec.run
i).tmp (B.run i) (ξ.run i)`. -/
theorem bundleEventsProgram_run (B : Program I ℕ eI NB) (ξ : Program I (List (ℕ × Bool)) eI (listBitEncoding PortB))
    (i : I) : (bundleEventsProgram ec B ξ).run i = bundleEvents (ec.run i).len (ec.run i).tmp (B.run i) (ξ.run i) := by
  simp only [bundleEventsProgram, ifProgram_run, eqP_run, lengthProgram_run, natProgram_run]
  rcases h : ξ.run i with _ | ⟨p, ξ'⟩
  · simp [bundleEvents]
  · simp [bundleEvents, crossStepsProgram_run, h, getDP_run]

/-- **Continuations of a word onto ribbons** (`contEvents`). -/
def contEventsProgram (src n : Program I ℕ eI NB) (outs : Program I (List ℕ) eI nsB) :
    Program I (List WiringEvent) eI (listBitEncoding wiringEventBits) :=
  mapWithProgram outs (evP WiringEvent.continuation (consP (ivProgram (inProgram src) (inProgram n)) (singleProgram (ivProgram (entProgram NB) (inProgram n)))))

/-- Running the program `contEventsProgram src n outs` on `i` returns `contEvents (src.run i) (n.run i)
(outs.run i)`. -/
@[simp] theorem contEventsProgram_run (src n : Program I ℕ eI NB) (outs : Program I (List ℕ) eI nsB) (i : I) :
    (contEventsProgram src n outs).run i = contEvents (src.run i) (n.run i) (outs.run i) := by
  simp [contEventsProgram, contEvents]

/-- **The letters of crossings** (`crossLength`). -/
def crossLengthProgram (ξ : Program I (List (ℕ × Bool)) eI (listBitEncoding PortB)) : Program I ℕ eI NB :=
  naturalListSum.comp (mapWithProgram ξ (lenP (inProgram ec) ((projectFirst NB BB).comp (entProgram PortB))))

/-- Running the program `crossLengthProgram ec ξ` on `i` returns `crossLength (ec.run i).len (ξ.run i)`. -/
@[simp] theorem crossLengthProgram_run (ξ : Program I (List (ℕ × Bool)) eI (listBitEncoding PortB)) (i : I) :
    (crossLengthProgram ec ξ).run i = crossLength (ec.run i).len (ξ.run i) := by
  simp [crossLengthProgram, crossLength]

/-- **The events of a clearing or a bundling** (`clearEvents`). -/
def clearEventsProgram (links : Program I (List StripLink) eI linksB) (ts : Program I (List (ℕ × ℕ × ℕ)) eI tripsB)
    (B B' : Program I ℕ eI NB) : Program I (List WiringEvent) eI (listBitEncoding wiringEventBits) :=
  appP (bundleEventsProgram ec B (chainCrossProgram links))
    (contEventsProgram B (crossLengthProgram ec (chainCrossProgram links)) (appP (chainMiddlesProgram ts) (singleProgram B')))

/-- Running the program `clearEventsProgram ec links ts B B'` on `i` returns the value of `clearEvents`
given in the statement. -/
theorem clearEventsProgram_run (links : Program I (List StripLink) eI linksB) (ts : Program I (List (ℕ × ℕ × ℕ)) eI tripsB)
    (B B' : Program I ℕ eI NB) (i : I) : (clearEventsProgram ec links ts B B').run i =
      clearEvents (ec.run i).len (ec.run i).tmp (links.run i) (ts.run i) (B.run i) (B'.run i) := by
  simp [clearEventsProgram, clearEvents, bundleEventsProgram_run]

/-- **The events of a corner pass** (`passEvents`), the old ribbons renamed by `σ`. -/
def passEventsProgram (σ : RenProgram I eI) (fs : Program I (List FringeLeaf) eI fLsB) (B B' : Program I ℕ eI NB) :
    Program I (List WiringEvent) eI (listBitEncoding wiringEventBits) :=
  let ξ := pathCrossingsProgram fs
  let e : Program (ℕ × I) ℕ (prodBitEncoding NB eI) NB := entProgram NB
  appP (appP (bundleEventsProgram ec B ξ) (contEventsProgram B (crossLengthProgram ec ξ) (singleProgram B')))
    (mapWithProgram (pathOldProgram fs) (evP WiringEvent.continuation (consP (ivProgram e (lenP (inProgram ec) e))
      (singleProgram (ivProgram (renAtProgram (liftRenP σ) e) (lenP (inProgram ec) e))))))

/-- Running the program `passEventsProgram ec σ fs B B'` on `i` returns the value of `passEvents` given in
the statement. -/
theorem passEventsProgram_run (σ : RenProgram I eI) (fs : Program I (List FringeLeaf) eI fLsB) (B B' : Program I ℕ eI NB) (i : I) :
    (passEventsProgram ec σ fs B B').run i = passEvents (ec.run i).len (ec.run i).tmp (fun e => σ.run (e, i)) (fs.run i)
      (B.run i) (B'.run i) := by
  simp [passEventsProgram, passEvents, bundleEventsProgram_run]

end Ctx

end SymPlGH.Record.Direct.CoreProg
