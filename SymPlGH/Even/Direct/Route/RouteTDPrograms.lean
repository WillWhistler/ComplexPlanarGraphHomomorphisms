module

public import SymPlGH.Even.Direct.Route.RouteTDReaders
public import SymPlGH.Even.Direct.TD.TDOracleTableP
public import SymPlGH.Even.Direct.Compile.CompileProgramRoute

/-!
# The typed decorated program of the route as a program

Lemma 14.37, at the typed datum of the route (Lemma 14.24). The typed letter of a
letter at a lift (`routeTypedLetter`) depends only on the datum letter of its canonical letter and on the lift, finitely
many pairs: it is read off a fixed table (`routeTypedLetterProgram`, `routeTypedLetterProgram_run`). With it the typed decorated
word program of the route and the nodes of the typed program with their selected letters are computed from the untyped
program (`routeTypedDecoProgramP_run`, `routeTypedXsP_run`): the typed letters read the datum letters of the lifted
letters (`lo_routeTypedLetter`), their duals are the typed duals at the lift after the letter
(`routeTypedLetter_dual`), the typed letters have the readers of their letters (`routeTD_readerCount_lifted`), the
untyped letter of a typed letter has its readers (`routeUntyped_readerCount`) and undoes the lift
(`routeUntyped_lo`), and the two data have the same slot permutations.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB PB nameLetterNat nameLetterProgram nameLetterProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run letterSlots Slot)

/-! ## The typed letters as a program -/

section Letters

variable {V : Type} [Fintype V] [DecidableEq V] (names : List ℕ) (s : Letter → Equiv.Perm V)

/-- **The table of the typed letters**: at a datum letter and the number of a lift, the typed letter of the letter of
the datum letter at the lift. -/
def routeTypedLetterTable : List (List Letter) :=
  (List.finRange (2 * names.length)).map fun j =>
    (List.range (Fintype.card (Equiv.Perm V))).map fun k => typedLetter s (untypedLetter j) (liftOfIdx k)

/-- **The typed letter of the route as a program**: the entry of the table at the datum letter of the letter and the
number of the lift. -/
def routeTypedLetterProgram : Program (Letter × Equiv.Perm V) Letter (prodBitEncoding PB (liftBits (Equiv.Perm V))) PB :=
  getDP ((ofFiniteDomain (liftBits (Equiv.Perm V)) NB
      fun l : Equiv.Perm V => ((Fintype.equivFin (Equiv.Perm V) l : Fin _) : ℕ)).comp (projectSecond _ _))
    (getDP ((nameLetterProgram names).comp (projectFirst _ _))
      (constant _ (listBitEncoding (listBitEncoding PB)) (routeTypedLetterTable names s)) []) (0, false)

/-- **The program gives the typed letter of the route.** -/
theorem routeTypedLetterProgram_run {K' : Type} [Field K'] {e : K' →+* ℂ} {dimOf : ℕ → ℕ}
    (C₀ : EvenDatumCore K' e names dimOf) (x : Letter) (l : Equiv.Perm V) :
    (routeTypedLetterProgram names s).run (x, l) = routeTypedLetter names s x l := by
  simp only [routeTypedLetterProgram, getDP_run, Program.comp_run, projectFirst_run, projectSecond_run, constant_run,
    ofFiniteDomain_run, nameLetterProgram_run]
  rw [← C₀.lo_val x]
  have h1 : (C₀.lo x).val < (routeTypedLetterTable names s).length := by
    simp [routeTypedLetterTable]
  have h2 : ((Fintype.equivFin (Equiv.Perm V) l : Fin _) : ℕ) <
      ((routeTypedLetterTable names s)[(C₀.lo x).val]'h1).length := by
    simp [routeTypedLetterTable]
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
  simp only [routeTypedLetterTable, List.getElem_map, List.getElem_finRange, List.getElem_range,
    liftOfIdx_equivFin]
  unfold routeTypedLetter
  rw [← untypedLetter_lo_canon C₀ x]
  rfl

end Letters

/-! ## The route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (f : ℂ → (routeLetters X).K.K) (conj : (routeLetters X).K.K →+* (routeLetters X).K.K)
  (s : Letter → Equiv.Perm (ClassVariant D DL DR C))
  (Xc : CompressedExpansion ((routeDatumAt X R).datum f conj).signature)
  (hXc : ∀ x, Xc.letterOf x = (routeDatumAt X R).lo x)

include hXc in
/-- The letter program of an expansion with the datum letters of the route. -/
theorem routeLetter_run (x : Letter) :
    (nameLetterProgram (routeKeyData X R).names).run x = (Xc.letterOf x).val := by
  rw [nameLetterProgram_run, hXc, EvenDatumCore.lo_val]

include hXc in
/-- **The typed decorated word program of the route as a program** (`typedDecoProgramProgram` at the route). -/
theorem routeTypedDecoProgramP_run (P : DecoProgram) :
    (typedDecoProgramProgram (routeLifted (routeTD X R) f conj s) Xc (nameLetterProgram (routeKeyData X R).names)
        (routeLetter_run X R f conj Xc hXc) (routeTypedLetter (routeKeyData X R).names s)
        (routeTypedLetterProgram (routeKeyData X R).names s)
        (routeTypedLetterProgram_run (routeKeyData X R).names s (routeDatumAt X R))).run P =
      typedDecoProgram (routeLifted (routeTD X R) f conj s) Xc.letterOf (routeTypedLetter (routeKeyData X R).names s)
        P :=
  typedDecoProgramProgram_run _ _ _ _ _ _ _ P

end Route

end SymPlGH.Record.Direct
