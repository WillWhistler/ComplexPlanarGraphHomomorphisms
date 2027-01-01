module

public import SymPlGH.Paper.Section14RecordPlusDatumData
public import SymPlGH.Even.Direct.Route.RouteTDTransportFamily
public import SymPlGH.Even.Direct.Route.RouteLiftedU
public import SymPlGH.Even.Direct.TD.TDFallbackTables

/-!
# The states of the transports of the expansion `D⁺` and their programs (Section 14.10, proof of Lemma 14.37)

The transports of `D⁺` are those of the route, read relative to the state at the typed datum of `D⁺`: a state is a
number, read through its current (a bank letter, `RouteCurTD`, the fixed current `routeM₀` otherwise) and its lift.

* `plusLoS`, `plusClS`, `plusTrS`: the letter before a state, the current of a state and the transition of a state
  through a typed letter, at the typed datum of `D⁺`;
* `plusClP`, `plusClP_run`, `plusTrP`, `plusTrP_run`: their programs (fixed finite tables at the keys of the states);
* `plusGl`, `plusGl_tr`, `plusGl_last`: the currents read by the walk, `0` and the typed names, closed under the
  transitions and holding the last current of every port word of a typed decorated program;
* `plusTrFbP`, `plusFbW`: the fallback program of the transports, the fixed table of the transports over the typed
  letters (`trTablePS`), and the weight of the fallbacks (`fbWTyped`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps letterBits permsBits swBits colBits eBits)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

/-! ## The states -/

/-- **The letter before a state** at the typed datum of the expansion. -/
abbrev plusLoS : ℕ → Letter → Fin (plusTDatum X R ex).letters :=
  stateLoT (plusTD X R ex) (routePerm X)

/-- **The current of a state** at the typed datum of the expansion: a bank letter at the lift of the state. -/
abbrev plusClS : ℕ → Fin (plusTDatum X R ex).letters :=
  stateCl (plusTD X R ex) (routePerm X) (RouteCurTD X) (routeM₀ X)

/-- **The transition of a state through a typed letter**: the transported current at the lift before the letter. -/
abbrev plusTrS : Letter → ℕ → ℕ :=
  stateTrT (routeKeyData X R) (routePerm X) (RouteCurTD X) (routeM₀ X)

/-- **The current of a state as a program**: the table of the currents at the keys of the states. -/
abbrev plusClP : Program ℕ (Fin (plusTDatum X R ex).letters) NB (finBitEncoding _) :=
  stateClProgram (plusTD X R ex) (routePerm X) (routeM₀ X) (memNatProgram (routeLetters X).bankLetterList)

theorem plusClP_run (N : ℕ) : (plusClP X R ex).run N = plusClS X R ex N :=
  stateClProgram_run (plusTD X R ex) (routePerm X) (routeM₀ X) _ (routeCurP_run X) N

/-- **The transition of a state through a typed letter as a program**: the table of the transitions at the keys of
the letters and the states. -/
abbrev plusTrP : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB := routeTrTDP X R

theorem plusTrP_run (y : Letter) (N : ℕ) : (plusTrP X R).run (y, N) = plusTrS X R y N :=
  routeTrTDP_run X R y N

/-! ## The currents read by the walk -/

/-- **The currents read by the walk**: `0` and the typed names. -/
abbrev plusGl : List ℕ := routeGlTD X R

/-- **The currents of the walk are closed under the transitions.** -/
theorem plusGl_tr (y : Letter) (N : ℕ) (hN : N ∈ plusGl X R) : plusTrS X R y N ∈ plusGl X R :=
  routeGlTD_tr X R y N hN

/-- **The last current of every port word of a typed decorated program of the expansion is a current of the walk.** -/
theorem plusGl_last (P : DecoProgram) (i : ℕ) (b : Bool) :
    lastCur (pw (eraseDecorated (typedDecoProgram (routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)) (plusLo X R ex)
        (routeTypedLetter (routeKeyData X R).names (routePerm X)) P)) i b) ∈ plusGl X R :=
  lastCur_pw_typedDecoProgram
    (routeLifted_σ_lo_dual (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (plusCore X R ex) (tablePerm_dual D DL DR C X.fixed X.finite))
    (routeTypedLetter_dual (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (plusCore X R ex) (tablePerm_dual D DL DR C X.fixed X.finite))
    (fun y _ => typedName_mem _ (canonName_mem (routeNames_pos X R) y.1) _) P i b

/-! ## The fallbacks of the transports -/

attribute [local irreducible] plusCore plusTD

variable {laws : (plusTDatum X R ex).Laws} {M : MoritaLines (plusTDatum X R ex) laws} {hsize : ∀ b, 0 < M.size b}
  {Λ : Type} [CommGroup Λ] {val : Λ →* (routeLetters X).K.Kˣ} (Tb : EvenTables M hsize Λ val) (LB : LedgerOps Λ)
  (tp : Letter → ℕ → Fin (plusTDatum X R ex).signature.coupons)
  (tin : ∀ x N, (plusTDatum X R ex).signature.input (tp x N) = [plusLoS X R ex N x, plusClS X R ex N])
  (tout : ∀ x N, (plusTDatum X R ex).signature.output (tp x N) =
    [plusClS X R ex (plusTrS X R x N), plusLoS X R ex N x])
  (couponOut : Fin (plusTDatum X R ex).signature.coupons → (plusTDatum X R ex).Perms → SelWord (plusTDatum X R ex) →
    SelWord (plusTDatum X R ex))
  (carries : Fin (plusTDatum X R ex).signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin (plusTDatum X R ex).letters)}
    (e : SymPlGH.Evaluation.Odd.Record.Expr (plusTDatum X R ex).signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels (plusTDatum X R ex).Perms (plusTDatum X R ex).readerCount e →
    (plusTDatum X R ex).Perms → SelWord (plusTDatum X R ex) → Fin M.blocks → Tb.Entry)

/-- The alphabet of the typed letters of the expansion. -/
abbrev plusAlpha : List Letter := (routeTypedLetterTable (routeKeyData X R).names (routePerm X)).flatten

/-- **The fallback program of the transports**: the fixed table of the transports of the states over the typed
letters, on the currents of the walk. -/
abbrev plusTrFbP : Program (Word × ℕ × (plusTDatum X R ex).Perms × SelWord (plusTDatum X R ex) × Fin M.blocks) Tb.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks))))) (eBits Tb LB) :=
  EvenProg.trTablePS (plusLoS X R ex) (plusClS X R ex) (plusTrS X R) tp tin tout Tb couponOut carries leaf LB
    (plusAlpha X R) (plusGl X R)

/-- **The weight of the fallbacks**: that of the fixed tables of the read cups, the read caps (no table entries) and
the transports over the typed letters. -/
abbrev plusFbW (hF' : ∀ a, Forced (plusTDatum X R ex) laws (letterCapOf (plusTD X R ex).lo
    ((plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
    a)) : ℕ :=
  fbWTyped (plusAlpha X R) (plusTD X R ex).lo
    ((plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
    hF' (fun _ _ _ => none) (plusLoS X R ex) (plusClS X R ex) (plusTrS X R) tp tin tout Tb couponOut carries leaf LB
    (plusGl X R)

/-- **The typed letters lie in the alphabet.** -/
theorem plusAlpha_mem (a : Letter) (l : Equiv.Perm (ClassVariant D DL DR C)) :
    routeTypedLetter (routeKeyData X R).names (routePerm X) a l ∈ plusAlpha X R :=
  routeTypedLetter_mem (routeDatumAt X R) (routePerm X) a l

end SymPlGH.Paper.Section14Record
