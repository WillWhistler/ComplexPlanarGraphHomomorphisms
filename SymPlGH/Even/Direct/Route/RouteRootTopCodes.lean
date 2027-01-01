module

public import SymPlGH.Even.Direct.TD.TDVisitFrames
public import SymPlGH.Even.Direct.TupleCodesP
public import SymPlGH.Even.Direct.Route.RouteSupportWalk

/-!
# The top label of the root at a tuple of code legs, as a program

Lemma 14.36 (the label of the root), Lemma 14.37, with Theorem 12.10 (the codes of a tuple of code legs).

The program of the codes of a tuple of code legs decodes every block of the tuple with the kind of its variable
(`routeCodesProgram_run_blocks`, at every tuple). Read after it, the program of the top label of the root on the environment
of the walk at the lifts returns the top label of the expression at the decoded codes and the right lift `1`
(`tdRootTopCodesP`, `tdRootTopCodesProgram_run`), at every tuple of code legs. At a walk of the route whose codes are the
decoded blocks, whose permutations of the port words are those of its word program and whose environment program
reads its expression at every tuple of codes, this is the top label of the root of the walk at the codes of the cast
tuple (`routeTop_run`), at every tuple of the record.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Summation (blocksOf blockStart)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run enumProgram enumProgram_run takeP takeP_run
  dropP dropP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL)

section Codes

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {q d : ℕ}
  (CL : RecordCodeLegs R laws q) (code : R.Perms ↪ Fin d) {C : Type} {bits : BitEncoding C}
  (KDP : Program C (List (Fin (R.letters + 1))) bits (kindListBits R.letters))

/-- **The decoded block of a variable of a tuple of code legs**: the block decoded with the kind of the variable, the
code of `1` at a block of no code. -/
abbrev tupleBlockCode {m : ℕ} (κ : Fin m → Fin (R.letters + 1)) (t : Fin (∑ j, CL.kindWidth (κ j)) → Fin q)
    (j : Fin m) : Fin d :=
  (blockDecodeProgram (kindBlockList CL code) (kindWidthMax CL) (kindBits R.letters) (code 1)).run
    (κ j, List.ofFn (blocksOf (fun j => CL.kindWidth (κ j)) t j))

/-- **The program of the codes of a tuple of code legs decodes every block with the kind of its variable**, at every
tuple, when `KDP` lists the kinds of the variables. -/
theorem routeCodesProgram_run_blocks (x : C) {m : ℕ} (κ : Fin m → Fin (R.letters + 1)) (hKD : KDP.run x = List.ofFn κ)
    (t : Fin (∑ j, CL.kindWidth (κ j)) → Fin q) :
    (routeCodesProgram CL code KDP).run (x, List.ofFn t) = List.ofFn (tupleBlockCode CL code κ t) := by
  simp only [routeCodesProgram, mapWithProgram_run, enumProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, entProgram_run, inProgram_run, takeP_run, dropP_run, naturalListSum_run, ofFiniteDomain_run, hKD]
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    have hj : j < m := by simpa using h₂
    simp only [List.getElem_map, List.getElem_mapIdx, List.getElem_ofFn]
    have hstart : ((List.take j (List.ofFn κ)).map CL.kindWidth).sum =
        blockStart (fun j => CL.kindWidth (κ j)) ⟨j, hj⟩ := by
      rw [blockStart_eq_sum_take, List.map_take, List.map_ofFn]
      rfl
    rw [hstart, take_drop_ofFn (fun j => CL.kindWidth (κ j)) t ⟨j, hj⟩]

end Codes

section Top

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (act : H → RT.Perms → RT.Perms) {I : Type} (eI : BitEncoding I)
  (envInP : Program (I × List (Fin d)) (((CExpr R₀.signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (EvenProg.envLInBits Tb LB Gl (R₀ := R₀) (d := d)))
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d) {d₀ : ℕ}
  (code₀ : R₀.Perms ↪ Fin d₀) {q : ℕ} (CL : RecordCodeLegs RT laws q)
  (KDP : Program I (List (Fin (RT.letters + 1))) eI (kindListBits RT.letters))

/-- **The top label of the root at a tuple of code legs, as a program** (Section 12): the program of the top
label of the root (`tdRootTopP`) at the codes of the tuple (`routeCodesProgram`). -/
def tdRootTopCodesP : Program (I × List (Fin q)) RT.Perms (prodBitEncoding eI (listBitEncoding (finBitEncoding q)))
    EvenProg.permsBits :=
  (tdRootTopP Tb LB Gl R₀ H d T act eI envInP X letterP letter_run code code₀).comp
    ((projectFirst _ _).fanout (routeCodesProgram CL code KDP))

/-- **The program of the top label of the root at a tuple of code legs returns the top label of the expression at the
decoded codes of the tuple and the right lift `1`** (`topCL`), at every tuple, when `KDP` lists the kinds of the
variables and `envInP` reads the expression and the decorated program of the input at the decoded codes. -/
theorem tdRootTopCodesProgram_run (x : I) {m : ℕ} (κ : Fin m → Fin (RT.letters + 1)) (hKD : KDP.run x = List.ofFn κ)
    (t : Fin (∑ j, CL.kindWidth (κ j)) → Fin q) (c : CExpr R₀.signature) (P₀ : DecoProgram)
    (b : EvenProg.TDBase Tb Gl)
    (henv : envInP.run (x, List.ofFn (tupleBlockCode CL code κ t)) =
      (((c, P₀), List.ofFn (tupleBlockCode CL code κ t)), b)) :
    (tdRootTopCodesP Tb LB Gl R₀ H d T act eI envInP X letterP letter_run code code₀ CL KDP).run (x, List.ofFn t) =
      topCL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀)) c
        (List.ofFn (tupleBlockCode CL code κ t)) 1 := by
  rw [tdRootTopCodesP, Program.comp_run, Program.fanout_run, projectFirst_run,
    routeCodesProgram_run_blocks CL code KDP x κ hKD t]
  exact tdRootTopProgram_run Tb LB Gl R₀ H d T act eI envInP X letterP letter_run code code₀ x _ c P₀ b henv

end Top

section Route

attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  {C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)} {L : ExactFieldPresentation} {f : ℂ → L.K}
  {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (C.datum f conj).Laws} {q : ℕ}
  {C₀ : EvenDatumCore K' e names dimOf}
  {A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K}
  {act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms}
  {readers : Fin (C₀.datum f conj).letters → ℕ}
  {hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a}
  {hq : (C.datum f conj).slotWidth ≤ q} {d : ℕ} {code : (C.datum f conj).Perms ↪ Fin d}
  {hrd : ∀ a, (C.datum f conj).readerCount a ≤ d} {hrL : ∀ a, readers a ≤ d}
  {M : MoritaLines (C.datum f conj) laws}
  {τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t))}
  {X : CompressedExpansion (C₀.datum f conj).signature} {Asel : SymPlGH.Evaluation.Odd.Record.SelAlg (C.datum f conj)}
  {Φ : Finset (C.datum f conj).sorts} {words : List GroupWordNode} {op : Fin q → Fin q → Fin q → Fin q}
  {hop : TwistOperation ((C.datum f conj).sortFrame hq Φ) op}
  {couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers}
  {carries : Fin (C₀.datum f conj).signature.coupons → Bool} {island : CExpr (C₀.datum f conj).signature → Bool}
  {Context : Type} (arity : Context → ℕ)
  (RW : Context → RouteWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
    couponOutL carries island)
  (harity : ∀ x, arity x = ∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq (RW x).e₀
    (CExpr.selectOf X (RW x).ws (RW x).hE) j)
  {lawsE : (C.datum f conj).Laws} {ME : MoritaLines (C.datum f conj) lawsE} {hsizeE : ∀ b, 0 < ME.size b}
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables ME hsizeE Λ val) (LB : LedgerOps Λ) (Gl : List ℕ)
  {eI : BitEncoding Context}
  (envInP : Program (Context × List (Fin d))
    (((CExpr (C₀.datum f conj).signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (EvenProg.envLInBits Tb LB Gl (R₀ := C₀.datum f conj)
      (d := d)))
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) {d₀ : ℕ}
  (code₀ : (C₀.datum f conj).Perms ↪ Fin d₀)
  (KDP : Program Context (List (Fin ((C.datum f conj).letters + 1))) eI (kindListBits (C.datum f conj).letters))

/-- **The top label of the root of a walk of the route at the codes of the cast tuple is read by the program**
(Section 12), at every tuple of the record: when `KDP` lists the kinds of the variables of the text of the
walk, the codes of the walk are the decoded blocks, its permutations of the port words are those of its word program
and the environment program reads the expression of the walk and a decorated program over its word program at every
tuple of codes. -/
theorem routeTop_run
    (hKD : ∀ x, KDP.run x = List.ofFn fun j => ((routeLiftedU C f conj s C₀).liftKindAt 1 (RW x).e₀
      (CExpr.selectOf X (RW x).ws (RW x).hE j)).kindIndex)
    (hcz : ∀ x z, (RW x).cz z = tupleBlockCode (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) code
      (fun j => ((routeLiftedU C f conj s C₀).liftKindAt 1 (RW x).e₀
        (CExpr.selectOf X (RW x).ws (RW x).hE j)).kindIndex) z)
    (henvY : ∀ x y, ∃ (P₀ : DecoProgram) (b : EvenProg.TDBase Tb Gl),
      envInP.run (x, y) = ((((RW x).c, P₀), y), b) ∧ eraseDecorated P₀ = (RW x).ws)
    (hin : ∀ x, (RW x).inProgram = EvenProg.inPC (routeLiftedU C f conj s C₀) X (RW x).ws)
    (hout : ∀ x, (RW x).outP = EvenProg.outPC (routeLiftedU C f conj s C₀) X (RW x).ws)
    (x : Context) (a : Fin (arity x) → Fin q) :
    (tdRootTopCodesP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d (routeLiftedU C f conj s C₀) act eI envInP X letterP
        letter_run code code₀ (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) KDP).run (x, List.ofFn a) =
      topCL code act (RW x).inProgram (RW x).outP (RW x).c
        (List.ofFn ((RW x).cz (routeCast C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
          hop couponOutL carries island arity RW harity x a))) 1 := by
  obtain ⟨P₀, b, he, hws⟩ := henvY x (List.ofFn ((RW x).cz (routeCast C f conj s laws C₀ A act readers hreaders hq code
    hrd hrL M τ X Asel Φ words op hop couponOutL carries island arity RW harity x a)))
  rw [hcz] at he ⊢
  have key := tdRootTopCodesProgram_run Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d (routeLiftedU C f conj s C₀) act eI
    envInP X letterP letter_run code code₀ (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) KDP x
    (fun j => ((routeLiftedU C f conj s C₀).liftKindAt 1 (RW x).e₀ (CExpr.selectOf X (RW x).ws (RW x).hE j)).kindIndex)
    (hKD x) (routeCast C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop couponOutL
      carries island arity RW harity x a) (RW x).c P₀ b he
  rw [hws] at key
  rw [hin, hout, List.ofFn_congr (harity x) a]
  exact key

end Route

end SymPlGH.Record.Direct
