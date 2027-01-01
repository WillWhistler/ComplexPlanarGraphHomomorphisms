module

public import SymPlGH.Even.Direct.Route.RouteStatePrograms
public import SymPlGH.Even.Direct.Route.RouteDatumFacts
public import SymPlGH.Even.Direct.Route.RouteTypedLift
public import SymPlGH.Even.Direct.Typed.TypedProgramLetters
public import SymPlGH.Even.Direct.Typed.TypedCoreTokens
public import SymPlGH.Even.Direct.Route.RouteOpenInputs
public import SymPlGH.Decision.Even.Exist.CertFrameTerms
public import SymPlGH.Evaluation.Odd.Record.Even.EvenBaseTabsSOf

/-!
# The transports of the states of the route at the typed datum, with their programs and their currents

Section 14 (the letter transports keep the currents) and Lemma 14.37, read in the labelled frame of Lemma 14.24 (a
current has permutation one).

The transports of the walk at the typed datum are the transports of the states (`StateTransportTyped`,
`RouteMemoHandle`): a state is a number read through its current and its lift. At the route the currents are the bank
letters (`RouteCurTD`), with a fixed bank letter for the states whose name is no current (`routeM₀`). A bank letter has
permutation one (`routeCur_perm`) and the letter transports keep the bank letters (`routeCur_closed`), so the letter
before a state, the current of a state, the transition and the letter transport of a state (`stateLoT`, `stateCl`,
`stateTrT`, `stateTpT`) are a transport family of the typed datum, the transport of a state having the current of the
state and the letter before it as input and the transported current and that letter as output (`routeTpTD_input`,
`routeTpTD_output`). The current and the transition are programs (`routeClTDP`, `routeTrTDP`, at the membership table
of the bank letters).

The currents read by the walk lie in a fixed list (`routeGlTD`: `0` and the typed names): the transitions are typed
names (`routeGlTD_tr`), and the last current of every port word of a typed decorated program of the route is `0` or
the name of a typed letter (`routeGlTD_last`). So the base program of the route gives a base with the tables of a typed
decorated program of the route, the transports of the states read by these programs on these currents
(`routeBaseTabsS`, from `baseTabsS_envBaseP_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB lensOf)

/-! ## The last current of a port word of a typed decorated program -/

section Last

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R n H} {lo : Letter → Fin n} {tl : Letter → H → Letter}

/-- The last current of a word whose letters have names in a list is `0` or in the list. -/
theorem lastCur_mem_of_forall {w : Word} {Gl : List ℕ} (h : ∀ x ∈ w, x.1 ∈ Gl) : lastCur w ∈ 0 :: Gl := by
  unfold lastCur
  cases hw : w.getLast? with
  | none => exact List.mem_cons_self
  | some x => exact List.mem_cons_of_mem _ (h x (List.mem_of_getLast? hw))

/-- **The last current of a port word of a typed decorated program is `0` or the name of a typed letter**, when the
typed letter of a dual letter at the lift after the letter is the dual of the typed letter. -/
theorem lastCur_pw_typedDecoProgram (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) {Gl : List ℕ}
    (htl : ∀ y l, (tl y l).1 ∈ Gl) (P : DecoProgram) (i : ℕ) (b : Bool) :
    lastCur (pw (eraseDecorated (typedDecoProgram T lo tl P)) i b) ∈ 0 :: Gl := by
  have hw : pw (eraseDecorated (typedDecoProgram T lo tl P)) i b =
      portWordAt (typedProgram T lo tl (eraseDecorated P)) (i, b) := by
    show portWordAt _ (i, b) = _
    unfold portWordAt
    rw [word_eraseDecorated_typed hmate hdual P i]
  rw [hw]
  refine lastCur_mem_of_forall fun x hx => ?_
  obtain ⟨y, l, rfl⟩ := mem_portWordAt_typedProgram hmate hdual _ _ x hx
  exact htl y l

end Last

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
  (R : RouteTyping)

/-- **The currents of the route**: the bank letters. -/
abbrev RouteCurTD (m : ℕ) : Prop := m ∈ (routeLetters X).bankLetterList

/-- **The fixed current of the route**: a bank letter of the shore L. -/
def routeM₀ : ℕ :=
  (routeLetters X).bankN false (Classical.choice (SymPlGH.Decision.Even.Exist.nonempty_labelL
    (DL := DL)))

/-- The base current of the route is a current of the typed datum. -/
theorem routeM₀_mem : RouteCurTD X (routeM₀ X) :=
  (routeLetters X).mem_bankLetterList.mpr ⟨false, _, rfl⟩

/-- **A current of the route has permutation one** (Lemma 14.24). -/
theorem routeCur_perm (m : ℕ) (hm : RouteCurTD X m) :
    tablePerm D DL DR C X.fixed X.finite (canonLetter (routeKeyData X R).names (m, false)) = 1 := by
  have hmn : m ∈ (routeKeyData X R).names := routeNames_old X R _ (routeBankLetter_old X R hm)
  rw [show canonLetter (routeKeyData X R).names (m, false) = (m, false) from Prod.ext (canonName_of_mem hmn) rfl]
  exact (routeLetters X).tablePerm_bankLetter X.fixed X.finite hm

/-- **The letter transports keep the currents of the route** (Section 14). -/
theorem routeCur_tr (x : Letter) (m : ℕ) (hm : RouteCurTD X m) : RouteCurTD X (routeTr (routeKeyData X R) x m) :=
  routeCur_closed X R m hm x

variable (f : ℂ → (routeLetters X).K.K) (conj : (routeLetters X).K.K →+* (routeLetters X).K.K)

/-- **The input of the transport of a state of the route**: the letter before the state and the current of the
state. -/
theorem routeTpTD_input (y : Letter) (M : ℕ) :
    ((routeTD X R).datum f conj).signature.input (stateTpT (routeTD X R) (routeCouponsAt X R)
        (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X R) f conj (RouteCurTD X) (routeM₀ X) y M) =
      [stateLoT (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) M y,
        stateCl (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X) M] :=
  stateTpT_input (routeTD X R) (routeCouponsAt X R) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X R)
    f conj (routeCur_perm X R) (routeM₀_mem X) y M

/-- **The output of the transport of a state of the route**: the transported current and the letter before the
state (Lemmas 14.24 and 14.37: the currents have permutation one). -/
theorem routeTpTD_output (y : Letter) (M : ℕ) :
    ((routeTD X R).datum f conj).signature.output (stateTpT (routeTD X R) (routeCouponsAt X R)
        (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X R) f conj (RouteCurTD X) (routeM₀ X) y M) =
      [stateCl (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)
          (stateTrT (routeKeyData X R) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X) y M),
        stateLoT (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) M y] :=
  stateTpT_output (routeTD X R) (routeCouponsAt X R) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X R)
    f conj (routeCur_perm X R) (routeCur_tr X R) (routeM₀_mem X) y M

/-- The membership program of the currents of the route decides them. -/
theorem routeCurP_run (m : ℕ) : (memNatProgram (routeLetters X).bankLetterList).run m = true ↔ RouteCurTD X m := by
  rw [memNatProgram_run, decide_eq_true_iff]

/-- **The current of a state of the route as a program.** -/
abbrev routeClTDP : Program ℕ (Fin (2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length)) NB
    (finBitEncoding _) :=
  stateClProgram (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) (routeM₀ X) (memNatProgram (routeLetters X).bankLetterList)

/-- Running the program `routeClTDP X R` on `M` returns the value of `stateCl` given in the
statement. -/
theorem routeClTDP_run (M : ℕ) :
    (routeClTDP X R).run M =
      stateCl (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X) M :=
  stateClProgram_run (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) (routeM₀ X) _ (routeCurP_run X) M

/-- **The transition of a state of the route through a typed letter as a program.** -/
abbrev routeTrTDP : Program (Letter × ℕ) ℕ (prodBitEncoding EvenProg.letterBits NB) NB :=
  stateTrTP (routeKeyData X R) (tablePerm D DL DR C X.fixed X.finite) (routeM₀ X)
    (memNatProgram (routeLetters X).bankLetterList)

/-- Running the program `routeTrTDP X R` on `(y, M)` returns the value of `stateTrT` given in the
statement. -/
theorem routeTrTDP_run (y : Letter) (M : ℕ) :
    (routeTrTDP X R).run (y, M) =
      stateTrT (routeKeyData X R) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X) y M :=
  stateTrTP_run (tablePerm D DL DR C X.fixed X.finite) (routeM₀ X) _ (routeCurP_run X) y M

/-- **The currents read by the walk at the typed datum of the route**: `0` and the typed names. -/
abbrev routeGlTD : List ℕ := 0 :: typedNames (ClassVariant D DL DR C) (routeKeyData X R).names

/-- **The transitions of the states of the route are typed names** (Section 14), so the currents of the walk are closed
under them. -/
theorem routeGlTD_tr (y : Letter) (N : ℕ) (_ : N ∈ routeGlTD X R) :
    stateTrT (routeKeyData X R) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X) y N ∈
      routeGlTD X R := by
  refine List.mem_cons_of_mem _ (typedName_mem _ ?_ _)
  exact routeNames_old X R _ (routeBankLetter_old X R (routeCur_tr X R _ _ (cur_stateCur (routeM₀_mem X) N)))

end Route

end SymPlGH.Record.Direct
