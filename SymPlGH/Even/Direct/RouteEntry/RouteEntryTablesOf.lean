module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDataRoute
public import SymPlGH.Even.Direct.Route.RouteLeafTablesTD
public import SymPlGH.Even.Direct.Route.RouteProbeRowBank
public import SymPlGH.Even.Direct.Route.RouteLeafLedger
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryInstances
public import SymPlGH.Evaluation.Odd.Record.Row.RowBankLiftedBlocks
public import SymPlGH.Even.Direct.Route.RouteHandleRouteL
public import SymPlGH.Even.Direct.Route.RouteHLeaf
public import SymPlGH.Even.Direct.Route.RouteReaderHandle
public import SymPlGH.Even.Direct.Route.RouteIslandTablesKLG
public import SymPlGH.Even.Direct.Route.RouteGateCover
public import SymPlGH.Even.Direct.Route.RouteHandleBanks
public import SymPlGH.Even.Direct.Route.RouteTwistBankL
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryFields

/-!
# The tables of the entries of the route

See Lemmas 13.25 and 14.37.

The leaf labels of the cores of a list are read by a program (`coreLeafLP`, `coreLeafLP_run`), as the closure labels
are (`coreCloseLP`). The tables of the entries of the route (`routeEntryTables`) are, for the factors of the island
evaluation of the route paying the leaves (`RouteIslandC.factorsKL` at the island data of the replay of
the design, with the probe row bank of the route, `routeTD_probeRowBank`), on every scalar ledger whose values contain
them: the tables of the island evaluation on the ledger paying the rows of the leaves and of the identities at lifts
(`RouteIslandC.tabsKL`, `routeRowsAt`), the currents and transports
of the typed names (`routeGlTD`, `routeTrTDP`, `routeClTDP`), the leaves and identities of the typed datum
(`routeLeafTDP`, `routeLeafTDLK`), the fixed fallback tables of the read cups, the read caps and the transports over
the typed letters of the route with their weight bound (`routeCupFbProgram`, `routeCapFbProgram`, `trTablePS`, `fbWTyped`), the
typed letters (`routeTypedLetterProgram`), the first slots, the letters of the datum (`EvenDatumCore.loProgram`) and the leaf
labels of the cores of the table of the route (`coreLeafLP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.UnitEquation
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB LNB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps letterBits permsBits swBits colBits eBits trTablePS getDP
  getDP_run isNatProgram isNatProgram_run)

section Leaf

/-! ## The leaf labels as a program -/

/-- The leaf flags of a list of cores, in its order: `1` at a leaf core, `0` elsewhere. -/
def coreLeafFlags (ps : List (ℕ × CoreKind)) : List ℕ :=
  ps.map fun p => match p.2 with
    | .dl _ => 1
    | _ => 0

/-- **The leaf flag at the first index of a label is the leaf test of its first core.** -/
theorem getD_coreLeafFlags : ∀ (ps : List (ℕ × CoreKind)) (l : ℕ),
    (coreLeafFlags ps).getD ((ps.map Prod.fst).idxOf l) 0 = if coreLeafL (coreKindAt ps) l then 1 else 0
  | [], l => by simp [coreLeafFlags, coreKindAt, coreLeafL]
  | (a, k) :: ps, l => by
      by_cases h : a = l
      · subst h
        cases k <;> simp [coreLeafFlags, coreKindAt, coreLeafL]
      · have e1 : coreLeafL (coreKindAt ((a, k) :: ps)) l = coreLeafL (coreKindAt ps) l := by
          simp [coreLeafL, coreKindAt, h]
        have e2 : (((a, k) :: ps).map Prod.fst).idxOf l = (ps.map Prod.fst).idxOf l + 1 := by
          simp [h]
        rw [e1, ← getD_coreLeafFlags ps l, e2]
        simp only [coreLeafFlags, List.map_cons, List.getD_cons_succ]

/-- **The leaf test of the cores of a list as a program**: the first index of a label among the labels of the cores,
read in the list of their leaf flags. -/
def coreLeafLP (ps : List (ℕ × CoreKind)) : Program ℕ Bool NB BB :=
  isNatProgram (getDP ((firstIndexFramedList NB).comp ((Program.identity NB).fanout (constant NB LNB (ps.map Prod.fst))))
    (constant NB LNB (coreLeafFlags ps)) 0) 1

/-- Running the program `coreLeafLP ps` on `l` returns `coreLeafL (coreKindAt ps) l`. -/
theorem coreLeafLP_run (ps : List (ℕ × CoreKind)) (l : ℕ) :
    (coreLeafLP ps).run l = coreLeafL (coreKindAt ps) l := by
  simp only [coreLeafLP, isNatProgram_run, getDP_run, Program.comp_run, Program.fanout_run, Program.identity_run,
    constant_run, firstIndexFramedList_run, getD_coreLeafFlags]
  cases coreLeafL (coreKindAt ps) l <;> simp

end Leaf


/-! ## The tables of the island evaluation at the lifts with the tables of the word handle on a ledger -/

section TablesKL

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states) (railT : Letter → Bool)
  {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms}
  (readers : Fin (C.datum f conj).letters → ℕ) (hact1 : ∀ t, act t 1 = 1)
  {hreaders : ∀ l (a : Fin (C.datum f conj).letters),
    (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
  {nT : ℕ} {S : CouponSignature nT} {H' : Type} [Finite H'] {readers' : Fin nT → ℕ}
  (rowL : H' → ∀ {u v : List (Fin nT)} (e : SymPlGH.Evaluation.Odd.Record.Expr S u v),
      SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers' e → (TD.datum f conj).Perms → H' →
    ∀ tu tv : List (Σ a : Fin nT, Fin (readers' a)), tu.map Sigma.fst = u → tv.map Sigma.fst = v →
      Fin M.blocks → M.FullRow)
  (n : ℕ) (rep : Fin n → M.FullRow) (hrep : ∀ r, rep r ≠ 0)
  (inBlock outCol : Fin n → Fin M.blocks) (hin : ∀ r q, rep r q ≠ 0 → q.1.1 = inBlock r)
  (hout' : ∀ r q, rep r q ≠ 0 → q.2.2.1 = outCol r)
  (hTw : TwistLaws (TD.datum f conj) B act) (hT : TwistsLetters B (routeLifted TD f conj s) laws)
  (hR : TwistsReaders B (routeLifted TD f conj s) readers hreaders)
  (K : ℕ) (hKK : D.K ≤ K)
  (hbank : (routeLifted TD f conj s).ProbeRowBankL (routeMat C f conj) B readers hreaders ML (K + 2))
  (rows : Set M.FullRow) (hrows : rows.Finite) {mG : ℕ}
  (Gx : Fin mG → Σ u v, OExpr (TD.datum f conj).signature u v) (NTb : ℕ) (hbankP : ProbeRowBank ML NTb)

set_option quotPrecheck false in
/-- The tables of the island evaluation at the lifts of the route paying the rows. -/
local notation "EKL" => D.exists_routeTablesKLG railT readers hact1 ML rowL n rep hrep inBlock outCol hin hout' hTw hT
  hR K hKK hbank rows hrows Gx NTb hbankP

/-- **The factors of the tables of the island evaluation at the lifts paying the rows**, chosen once. -/
def factorsKL : Set L.K := (EKL).choose

/-- The factors of the entry tables are finite. -/
theorem factorsKL_finite : (D.factorsKL railT readers hact1 ML rowL n rep hrep inBlock outCol hin hout' hTw hT hR K
    hKK hbank rows hrows Gx NTb hbankP).Finite := (EKL).choose_spec.1

/-- Zero is not a factor of the entry tables. -/
theorem zero_not_mem_factorsKL : (0 : L.K) ∉ D.factorsKL railT readers hact1 ML rowL n rep hrep inBlock outCol hin
    hout' hTw hT hR K hKK hbank rows hrows Gx NTb hbankP := (EKL).choose_spec.2.1

variable {Λ : Type} [CommGroup Λ] (val : Λ →* L.Kˣ)
  (hval : ∀ c ∈ D.factorsKL railT readers hact1 ML rowL n rep hrep inBlock outCol hin hout' hTw hT hR K hKK hbank
    rows hrows Gx NTb hbankP, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = c)

set_option quotPrecheck false in
/-- The tables on a ledger paying the factors. -/
local notation "TKL" => (EKL).choose_spec.2.2 val hval

/-- **The tables of the island evaluation at the lifts on a ledger paying the factors**, chosen once. -/
def tabsKL : EvenTables M hsize Λ val := (TKL).choose

/-- **The probe tables at the lifts on a ledger paying the factors**, chosen once. -/
def probesKL : ProbeTables M hsize Λ val := (TKL).choose_spec.choose

/-- **The read tables of the probe tables at the lifts in the tables**, chosen once. -/
def readsKL : ReadTables (D.probesKL railT readers hact1 ML rowL n rep hrep inBlock outCol hin hout' hTw hT hR K hKK
    hbank rows hrows Gx NTb hbankP val hval) (D.tabsKL railT readers hact1 ML rowL n rep hrep inBlock outCol hin hout'
      hTw hT hR K
    hKK hbank rows hrows Gx NTb hbankP val hval) := (TKL).choose_spec.choose_spec.choose

set_option quotPrecheck false in
/-- The chosen tables. -/
local notation "TbK" => D.tabsKL railT readers hact1 ML rowL n rep hrep inBlock outCol hin hout' hTw hT hR K hKK
  hbank rows hrows Gx NTb hbankP val hval

set_option quotPrecheck false in
/-- The chosen probe tables. -/
local notation "PtK" => D.probesKL railT readers hact1 ML rowL n rep hrep inBlock outCol hin hout' hTw hT hR K hKK
  hbank rows hrows Gx NTb hbankP val hval

/-- **The chosen tables at the lifts pay the coefficients of the rows of the occurrences, of their conjugates and of
the rows, hold the lines of the bank and the read rows of the probe tables, whose representatives are reduced, and
satisfy the hypotheses of the probe evaluator at the lifts at every instance** (`exists_routeTablesKL`). -/
theorem tabsKL_spec :
    (∀ c ∈ couponScales rowL (TbK).rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = c) ∧
    (∀ c ∈ couponScales rowL (TbK).rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = (TD.datum f conj).conj c) ∧
    (∀ c ∈ rowScales rows (TbK).rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = c) ∧
    (∀ x, InLines rep x → InLines (TbK).rep x) ∧
    (∀ (x : Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a)) (c : Fin M.blocks)
      (r : Fin (PtK).n), InLines (TbK).rep (M.readRow hsize [x] rfl c ((PtK).rep r))) ∧ ReducedLinesP (PtK).rep ∧
    (∀ E, (∃ i, Gx i = E) → ∀ (ℓ : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount E.2.2)
      (h : (TD.datum f conj).Perms), ∃ a, (PtK).lrep a = ML.lmat E.2.2 ℓ h ∧ (PtK).lout a = E.2.1) ∧
    (∀ (x : Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a))
      (t : (TD.datum f conj).Perms) (c : Fin M.blocks),
      ∃ e : (PtK).Entry, (PtK).Represents e (ML.prow (SymPlGH.Evaluation.Odd.Record.Expr.id [x.1]) 1 t [x] rfl c)) ∧
    (∀ {u v : List (Fin (TD.datum f conj).letters)}
      (e : SymPlGH.Evaluation.Odd.Record.Expr (TD.datum f conj).signature u v)
      (ℓ : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount e), u.length ≤ NTb →
      (TD.datum f conj).ConsistentNode laws e ℓ → ∀ (h : (TD.datum f conj).Perms) (sv : SelWord (TD.datum f conj))
      (ev : sv.letters = v), (∀ s ∈ sv, M.isLine s.1) → ∀ c : Fin M.blocks,
      InLinesP (PtK).rep (ML.prow e ℓ h sv ev c)) ∧
    ∀ wt : Λ → ℕ, D.KeptProbeHypsL railT readers hact1 ML K (PtK) wt (hreaders := hreaders) :=
  (TKL).choose_spec.choose_spec.choose_spec

/-- **The chosen tables at the lifts pay the coefficients of the rows** (`tabsKL_spec`). -/
theorem tabsKL_rowScales : ∀ c ∈ rowScales rows (TbK).rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = c :=
  (D.tabsKL_spec railT readers hact1 ML rowL n rep hrep inBlock outCol hin hout' hTw hT hR K hKK hbank rows hrows Gx
    NTb hbankP val
    hval).2.2.1

variable {rows} (W : WordLines M)

/-- **The chosen tables at the lifts pay the coefficients of the rows of the leaves other than the identities** when
the rows hold the rows of the leaves. -/
theorem tabsKL_routeLeafTDScales (hsub : routeLeafRows W hsize ⊆ rows) :
    ∀ c ∈ routeLeafTDScales W hsize (TbK).rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = c := by
  intro c hc
  obtain ⟨hc0, x, hx, r, e⟩ := routeLeafTDScales_subset W hsize _ hc
  exact D.tabsKL_rowScales railT readers hact1 ML rowL n rep hrep inBlock outCol hin hout' hTw hT hR K hKK hbank rows
    hrows Gx NTb hbankP val hval c ⟨hc0, x, hsub hx, r, e⟩

end RouteIslandC

end TablesKL

/-! ## The tables of the entries -/

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

/-- The typed datum of the route. -/
local notation "RT" => routeTDatum X
/-- The typed letters of the route. -/
local notation "𝐂" => routeTD X (routeTyping X)
/-- The action of the twists on the slot permutations of the route. -/
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
/-- The alphabet of the typed letters of the route. -/
local notation "αX" => (routeTypedLetterTable (routeKeyData X (routeTyping X)).names (routePerm X)).flatten
/-- The letter of a state at a letter. -/
local notation "𝐥𝐨" => stateLoT (routeTD X (routeTyping X)) (routePerm X)
/-- The closure letter of a current. -/
local notation "𝐜𝐥" => stateCl (routeTD X (routeTyping X)) (routePerm X) (RouteCurTD X) (routeM₀ X)
/-- The transition of the currents. -/
local notation "𝐭𝐫" => stateTrT (routeKeyData X (routeTyping X)) (routePerm X) (RouteCurTD X) (routeM₀ X)
/-- The transport coupons of the states. -/
local notation "𝐭𝐩" => stateTpT (routeTD X (routeTyping X)) (routeCouponsAt X (routeTyping X)) (routePerm X)
  (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
  (RouteCurTD X) (routeM₀ X)
/-- The island data of the route at the respelled final states of the replay of the design. -/
local notation "𝐃ᵢ" => routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X)
    (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
    x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)
/-- The coupon image of the typed coupons of the route. -/
local notation "𝐈𝐌" => (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed
    X.finite) (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun
    _ => rfl))
/-- The coupon outputs of the typed datum of the route by kind. -/
local notation "𝐊𝐂𝐎" => kindCouponOut (routeTDatum X) (routeTD_readerCount_pos X (routeML X))
/-- The probe row bank of the route at the ports of the island data. -/
local notation "𝐁𝐊" => routeTD_twistedProbeRowBankL X (routeTyping X) Ct rawt (routeTD_couponsMem X
  (routeTyping X)) (routeMLs X) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
  (𝐃ᵢ.keyK (routeRail X) + 2)
/-- The twists of the letters of the route. -/
local notation "𝐡𝐓" => routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C
  X.fixed X.finite) (routeTD_laws X (routeTyping X))
/-- The read caps of the typed letters are forced. -/
local notation "𝐡𝐅" => fun a => forced_letterCapOf (laws := routeTD_laws X (routeTyping X)) (𝐂).lo
  ((𝐂).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) a

/-- The lifted letters of the route on its names. -/
local notation "TX" => routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
/-- The lifted letters of the route on the letters of its untyped datum. -/
local notation "TU" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
/-- The untyped datum of the route read in the field of its letters. -/
local notation "R₀X" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

/-- **The bank of the full rows at lifts of the route** (`exists_fullRowBankL_blocks` at the Morita lines and the twists
of the route): nonzero representatives, each at one input block and one output column, containing every multiple of
the full bank vector of two stored lists. -/
theorem routeRowBank_exists : ∃ (n : ℕ) (rep : Fin n → (routeML X).FullRow) (inBlock outCol : Fin n → Fin (routeML
  X).blocks),
    (∀ r, rep r ≠ 0) ∧ (∀ r q, rep r q ≠ 0 → q.1.1 = inBlock r) ∧ (∀ r q, rep r q ≠ 0 → q.2.2.1 = outCol r) ∧
      ∀ (g₁ : (RT).Perms) (t₁ : Equiv.Perm (ClassVariant D DL DR C)) (g₂ : (RT).Perms)
        (t₂ : Equiv.Perm (ClassVariant D DL DR C)) (x₀ z₀ x z : (routeML X).UnitIdx) (μ : (routeLetters X).K.K),
        InRowBank rep (μ • (routeML X).fullBankVecM (storedList (RT) (routeTwist X (routeTyping X)) g₁ t₁)
          (storedList (RT) (routeTwist X (routeTyping X)) g₂ t₂) x₀ z₀ x z) :=
  exists_fullRowBankL_blocks (routeML X) (routeTwist X (routeTyping X))

/-- The number of the representatives of the bank of the route. -/
def routeBankN : ℕ := (routeRowBank_exists X).choose
/-- The representatives of the bank of the route. -/
def routeBankRep : Fin (routeBankN X) → (routeML X).FullRow := (routeRowBank_exists X).choose_spec.choose
/-- The input blocks of the representatives. -/
def routeBankIn : Fin (routeBankN X) → Fin (routeML X).blocks := (routeRowBank_exists X).choose_spec.choose_spec.choose
/-- The output columns of the representatives. -/
def routeBankOut : Fin (routeBankN X) → Fin (routeML X).blocks :=
  (routeRowBank_exists X).choose_spec.choose_spec.choose_spec.choose

/-- The bank representative of the route is nonzero. -/
theorem routeBankRep_ne (r : Fin (routeBankN X)) : routeBankRep X r ≠ 0 :=
  (routeRowBank_exists X).choose_spec.choose_spec.choose_spec.choose_spec.1 r
/-- The bank representative is supported at its input block. -/
theorem routeBankRep_in (r : Fin (routeBankN X)) (q) (h : routeBankRep X r q ≠ 0) : q.1.1 = routeBankIn X r :=
  (routeRowBank_exists X).choose_spec.choose_spec.choose_spec.choose_spec.2.1 r q h
/-- The bank representative is supported at its output column. -/
theorem routeBankRep_out (r : Fin (routeBankN X)) (q) (h : routeBankRep X r q ≠ 0) : q.2.2.1 = routeBankOut X r :=
  (routeRowBank_exists X).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1 r q h
/-- Every multiple of a full bank vector of two stored lists lies in the bank of the route. -/
theorem routeBankRep_bank (g₁ : (RT).Perms) (t₁ : Equiv.Perm (ClassVariant D DL DR C)) (g₂ : (RT).Perms)
    (t₂ : Equiv.Perm (ClassVariant D DL DR C)) (x₀ z₀ x z : (routeML X).UnitIdx) (μ : (routeLetters X).K.K) :
    InRowBank (routeBankRep X) (μ • (routeML X).fullBankVecM (storedList (RT) (routeTwist X (routeTyping X)) g₁ t₁)
      (storedList (RT) (routeTwist X (routeTyping X)) g₂ t₂) x₀ z₀ x z) :=
  (routeRowBank_exists X).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2 g₁ t₁ g₂ t₂ x₀ z₀ x z μ

/-- The rows of the nodes at lifts of the route, at the occurrences. -/
local notation "𝐫𝐨𝐰𝐋" => fun ρ {_u _v} e ℓ h s tu tv eu ev c => (routeWL X).fullRowOfL (TX) (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routePerm X)) (routeMat (routeDatumAt X (routeTyping X))
    (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) (routeTwist X (routeTyping X))
  (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c

/-- **The rows of the identities at lifts of the empty word and of one letter** of the route: finitely many. -/
def routeIdRowsL : Set (routeML X).FullRow :=
  Set.range (fun p : Equiv.Perm (ClassVariant D DL DR C) × (RT).Perms × Equiv.Perm (ClassVariant D DL DR C) ×
      Fin (routeML X).blocks => (routeWL X).idRowL (TX) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X)
        _ _ (routePerm X))
      (R₀X).signature (routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)) (routeTwist X (routeTyping X)) (routeML_size_pos X) p.1 p.2.1 p.2.2.1 []
          p.2.2.2) ∪
    Set.range (fun p : Equiv.Perm (ClassVariant D DL DR C) × (RT).Perms × Equiv.Perm (ClassVariant D DL DR C) ×
      (Σ a : Fin (R₀X).letters, Fin (routeReaders X a)) × Fin (routeML X).blocks =>
        (routeWL X).idRowL (TX) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) (rangeSection
          (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routePerm X))
      (R₀X).signature (routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)) (routeTwist X (routeTyping X)) (routeML_size_pos X) p.1 p.2.1 p.2.2.1
          [p.2.2.2.1] p.2.2.2.2)

/-- The identity rows of the route are finite. -/
theorem routeIdRowsL_finite : (routeIdRowsL X).Finite :=
  (Set.finite_range _).union (Set.finite_range _)

/-- **The rows paid by the ledger**: the rows of the leaves of the typed datum, of the identities at lifts and of the
occurrences read at their output. -/
def routeRowsAt : Set (routeML X).FullRow :=
  routeLeafRows (routeWL X) (routeML_size_pos X) ∪ (routeIdRowsL X ∪ occReadRows (S := (R₀X).signature) (H :=
    Equiv.Perm (ClassVariant D DL DR C))
    (readers := routeReaders X) 𝐫𝐨𝐰𝐋)

/-- The rows of the route are finite. -/
theorem routeRowsAt_finite : (routeRowsAt X).Finite :=
  (routeLeafRows_finite (routeWL X) (routeML_size_pos X)).union
    ((routeIdRowsL_finite X).union (occReadRows_finite (S := (R₀X).signature)
      (H := Equiv.Perm (ClassVariant D DL DR C)) (readers := routeReaders X) 𝐫𝐨𝐰𝐋))

set_option maxHeartbeats 800000 in
/-- **The read caps of the typed letters of the route are forced** (`forced_letterCapOf`). -/
theorem routeTD_capsForced : ∀ a, Forced (RT) (routeTD_laws X (routeTyping X)) (letterCapOf (𝐂).lo
    ((𝐂).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) a) :=
  fun a => forced_letterCapOf (R := routeTDatum X) (laws := routeTD_laws X (routeTyping X)) _ _ a

/-- **The bank of the stored lists holds the full rows at the lifts of the consistent nodes keeping the selected
parts** with the output selected word of line letters at its left lift (`inLines_fullRowOfL`, as in
`routeTD_fullRowBank`). -/
theorem routeBankRep_inLinesL {mat : ∀ k, Matrix (WordIdx (TX).dim ((R₀X).signature.output k))
      (WordIdx (TX).dim ((R₀X).signature.input k)) (routeLetters X).K.K}
    {couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin (R₀X).signature.coupons → (RT).Perms →
      TSel (routeReaders X) → TSel (routeReaders X)} :
    type_of% ((routeWL X).inLines_fullRowOfL (TX) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X)
      (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X)) (mat := mat) (couponOutL := couponOutL)
      (routeML_size_pos X) (routeTwist_laws X (routeTyping X)) 𝐡𝐓
      (routeTD_twistsReaders X (routeTyping X) (routePerm X) (routeReaders X) (routeTD_readerCount_lifted X
        (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X)))
      (routeBankRep X) (routeBankRep_bank X)) :=
  (routeWL X).inLines_fullRowOfL (TX) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) (rangeSection
    (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X)) (mat := mat) (couponOutL := couponOutL)
      (routeML_size_pos X) (routeTwist_laws X (routeTyping X)) 𝐡𝐓
      (routeTD_twistsReaders X (routeTyping X) (routePerm X) (routeReaders X) (routeTD_readerCount_lifted X
        (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X)))
      (routeBankRep X) (routeBankRep_bank X)

/-- **The bank of the stored lists holds the full rows of the consistent nodes of the typed datum keeping the selected
parts on words of line letters** (`inLines_fullRowOf` at the lift `1`, as in `routeTD_fullRowBank`). -/
theorem routeBankRep_inLinesT {couponOut : Fin (RT).signature.coupons → (RT).Perms → SelWord (RT) → SelWord (RT)} :
    ∀ {u v : List (Fin (RT).letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr (RT).signature u v)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (RT).Perms (RT).readerCount e) (h : (RT).Perms)
      (su sv : SelWord (RT)) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin (routeML X).blocks),
      (RT).ConsistentNode (routeTD_laws X (routeTyping X)) e ℓ →
      KeepsSel (routeTD_laws X (routeTyping X)) couponOut e → LineExpr (routeML X) e →
      sv = outSel couponOut e ℓ (SelWord.move h su) →
      InLines (routeBankRep X) ((routeWL X).fullRowOf (routeML_size_pos X) e ℓ h su sv eu ev c) := by
  have hs : ∀ g, storedList (RT) (routeTwist X (routeTyping X)) g 1 = (RT).slotAction g := fun g => by
    rw [storedList, (routeTwist_laws X (routeTyping X)).one, Matrix.mul_one]
  intro u₀ v₀ e₀ ℓ₀ h₀ su₀ sv₀ eu₀ ev₀ c₀
  refine (routeWL X).inLines_fullRowOf (routeML_size_pos X) (routeBankRep X) ?_ e₀ ℓ₀ h₀ su₀ sv₀ eu₀ ev₀ c₀
  intro u v e ℓ su sv hv eu ev h b c k sel
  rcases (routeWL X).fullRow_twisted su sv hv eu ev ((RT).unitOf (routeTD_laws X (routeTyping X)) e ℓ)
      ((RT).topLabel e ℓ) (fun x => (RT).term_twistedLeft (routeTD_laws X (routeTyping X)) e ℓ x)
      ((RT).term_rightLin (routeTD_laws X (routeTyping X)) e ℓ) h b c k sel with
    h0 | ⟨μ, j₀, x, z, hμ⟩
  · exact Or.inl h0
  · have h1 := routeBankRep_bank X ((RT).topLabel e ℓ * h) 1 h 1 ⟨b, j₀⟩ ⟨c, k⟩ x z μ
    rw [hs, hs, ← MoritaLines.fullBankVec_eq_fullBankVecM] at h1
    rw [hμ]
    exact h1

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K]
  (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
  (Ct : FramedCyclicPresentation D period) (rawt : Ct.HasFiniteRawType)

/-- The family of the gates of the transports of the typed datum of the route. -/
local notation "𝐆𝐱" => routeGateFam (routeTD X (routeTyping X)) (routeCouponsAt X (routeTyping X)) (routePerm X)
  (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
  (tablePerm_dual D DL DR C X.fixed X.finite) (routeCur_perm X (routeTyping X)) (routeCur_tr X (routeTyping X))
  (routeM₀_mem X)
/-- The bank of the probe rows of the typed datum of the route at the input words of length at most `3`. -/
local notation "𝐁𝐓" => routeTD_probeRowBank X (routeTyping X) Ct rawt (routeTD_couponsMem X (routeTyping X))
  (routeMLs X) 3

/-- The carrying coupons of the typed datum of the route. -/
local notation "𝐜𝐚𝐫" => typedCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X))

/-- **The factors of the island evaluation of the route paying the rows of the ledger** (`factorsKL` at the
island data of the replay, the bank of the full rows at lifts and the rows `routeRowsAt`). -/
def routeEntryF : Set (routeLetters X).K.K :=
  𝐃ᵢ.factorsKL (routeRail X) (routeReaders X) (fun t => copySlotConj_apply_one _ _ t) (routeMLs X) 𝐫𝐨𝐰𝐋 (routeBankN X)
    (routeBankRep X) (routeBankRep_ne X) (routeBankIn X) (routeBankOut X) (routeBankRep_in X) (routeBankRep_out X)
    (routeTwist_laws X (routeTyping X)) 𝐡𝐓 (SlotTwist.twists_readers (routeSlotTwistR X)) (𝐃ᵢ.keyK (routeRail X))
    (le_max_left _ _) 𝐁𝐊
  (routeRowsAt X) (routeRowsAt_finite X) 𝐆𝐱 3 𝐁𝐓

/-- The factors of the route. -/
local notation "𝐅" => routeEntryF X d Cp finite Ct rawt

/-- **The tables of the island evaluation of the route on a covering ledger** (`tabsKL` at the rows
`routeRowsAt`). -/
def routeTabsAt (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ 𝐅, ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) :
    EvenTables (routeML X) (routeML_size_pos X) (ScalarLedger Γ k) val :=
  𝐃ᵢ.tabsKL (routeRail X) (routeReaders X) (fun t => copySlotConj_apply_one _ _ t) (routeMLs X) 𝐫𝐨𝐰𝐋 (routeBankN X)
    (routeBankRep X) (routeBankRep_ne X) (routeBankIn X) (routeBankOut X) (routeBankRep_in X) (routeBankRep_out X)
    (routeTwist_laws X (routeTyping X)) 𝐡𝐓 (SlotTwist.twists_readers (routeSlotTwistR X)) (𝐃ᵢ.keyK (routeRail X))
    (le_max_left _ _) 𝐁𝐊 (routeRowsAt X) (routeRowsAt_finite X) 𝐆𝐱 3 𝐁𝐓
      val hval

/-- **The probe tables at the lifts of the route on a covering ledger** (`probesKL`). -/
def routePtAt (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ 𝐅, ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) :
    ProbeTables (routeML X) (routeML_size_pos X) (ScalarLedger Γ k) val :=
  𝐃ᵢ.probesKL (routeRail X) (routeReaders X) (fun t => copySlotConj_apply_one _ _ t) (routeMLs X) 𝐫𝐨𝐰𝐋 (routeBankN X)
    (routeBankRep X) (routeBankRep_ne X) (routeBankIn X) (routeBankOut X) (routeBankRep_in X) (routeBankRep_out X)
    (routeTwist_laws X (routeTyping X)) 𝐡𝐓 (SlotTwist.twists_readers (routeSlotTwistR X)) (𝐃ᵢ.keyK (routeRail X))
    (le_max_left _ _) 𝐁𝐊 (routeRowsAt X) (routeRowsAt_finite X) 𝐆𝐱 3 𝐁𝐓
      val hval

/-- **The read tables of the probe tables at the lifts in the tables of the route on a covering ledger**
(`readsKL`). -/
def routeRdAt (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ 𝐅, ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) :
    ReadTables (routePtAt X d Cp finite Ct rawt Γ k val hval) (routeTabsAt X d Cp finite Ct rawt Γ k val hval) :=
  𝐃ᵢ.readsKL (routeRail X) (routeReaders X) (fun t => copySlotConj_apply_one _ _ t) (routeMLs X) 𝐫𝐨𝐰𝐋 (routeBankN X)
    (routeBankRep X) (routeBankRep_ne X) (routeBankIn X) (routeBankOut X) (routeBankRep_in X) (routeBankRep_out X)
    (routeTwist_laws X (routeTyping X)) 𝐡𝐓 (SlotTwist.twists_readers (routeSlotTwistR X)) (𝐃ᵢ.keyK (routeRail X))
    (le_max_left _ _) 𝐁𝐊 (routeRowsAt X) (routeRowsAt_finite X) 𝐆𝐱 3 𝐁𝐓
      val hval

/-- The tables of the island evaluation of the route on a ledger. -/
local notation "𝐓𝐛" => routeTabsAt X d Cp finite Ct rawt Γ k val hval

/-- The leaf handle of the typed datum on the tables. -/
local notation "𝐋𝐟" => routeLeafTD 𝐓𝐛 (routeWL X) 𝐊𝐂𝐎

set_option maxHeartbeats 4000000 in
/-- **The tables of the entries of the route** (Lemma 14.37): the factors of the island
evaluation of the route paying the leaves, and on every scalar ledger whose values contain them the tables of the
island evaluation, the currents and transports of the typed names, the leaves and identities of the typed datum, the
fixed fallback tables over the typed letters with their weight bound, the typed letters, the first slots, the letters
of the datum and the leaf labels of the cores of the route; the probe tables are reduced (`tabsKL_spec`). -/
def routeEntryTables : RouteEntryTables X where
  F := 𝐅
  hF := 𝐃ᵢ.factorsKL_finite (routeRail X) (routeReaders X) (fun t => copySlotConj_apply_one _ _ t) (routeMLs X) 𝐫𝐨𝐰𝐋
    (routeBankN X)
    (routeBankRep X) (routeBankRep_ne X) (routeBankIn X) (routeBankOut X) (routeBankRep_in X) (routeBankRep_out X)
    (routeTwist_laws X (routeTyping X)) 𝐡𝐓 (SlotTwist.twists_readers (routeSlotTwistR X)) (𝐃ᵢ.keyK (routeRail X))
    (le_max_left _ _) 𝐁𝐊
    (routeRowsAt X) (routeRowsAt_finite X) 𝐆𝐱 3 𝐁𝐓
  h0 := 𝐃ᵢ.zero_not_mem_factorsKL (routeRail X) (routeReaders X) (fun t => copySlotConj_apply_one _ _ t) (routeMLs X)
    𝐫𝐨𝐰𝐋 (routeBankN X)
    (routeBankRep X) (routeBankRep_ne X) (routeBankIn X) (routeBankOut X) (routeBankRep_in X) (routeBankRep_out X)
    (routeTwist_laws X (routeTyping X)) 𝐡𝐓 (SlotTwist.twists_readers (routeSlotTwistR X)) (𝐃ᵢ.keyK (routeRail X))
    (le_max_left _ _) 𝐁𝐊
    (routeRowsAt X) (routeRowsAt_finite X) 𝐆𝐱 3 𝐁𝐓
  tabs Γ _ _ k val hval :=
    { Tb := routeTabsAt X d Cp finite Ct rawt Γ k val hval
      carries := 𝐜𝐚𝐫
      Gl := routeGlTD X (routeTyping X)
      trProgram := routeTrTDP X (routeTyping X)
      leafP := routeLeafTDP 𝐓𝐛 (routeWL X) (EvenProg.scalarLedgerOps Γ k)
      LK := routeLeafTDLK 𝐓𝐛 (routeWL X) (EvenProg.scalarLedgerOps Γ k)
      cupFbP := routeCupFbProgram X 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) 𝐊𝐂𝐎 𝐜𝐚𝐫 𝐋𝐟 (𝐂).lo
        ((𝐂).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
        (fun _ _ _ => none)
      capFbP := routeCapFbProgram X 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) 𝐊𝐂𝐎 𝐜𝐚𝐫 𝐋𝐟 (𝐂).lo
        ((𝐂).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
          (routeTD_capsForced X)
        (fun _ _ _ => none)
      clP := routeClTDP X (routeTyping X)
      trFbP := trTablePS 𝐥𝐨 𝐜𝐥 𝐭𝐫 𝐭𝐩 (routeTpTD_input X (routeTyping X) _ _) (routeTpTD_output X (routeTyping X) _ _)
        𝐓𝐛 𝐊𝐂𝐎 𝐜𝐚𝐫 𝐋𝐟 (EvenProg.scalarLedgerOps Γ k) αX (routeGlTD X (routeTyping X))
      FbW := fbWTyped αX (𝐂).lo
        ((𝐂).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
          (routeTD_capsForced X)
        (fun _ _ _ => none) 𝐥𝐨 𝐜𝐥 𝐭𝐫 𝐭𝐩 (routeTpTD_input X (routeTyping X) _ _)
        (routeTpTD_output X (routeTyping X) _ _) 𝐓𝐛 𝐊𝐂𝐎 𝐜𝐚𝐫 𝐋𝐟 (EvenProg.scalarLedgerOps Γ k)
        (routeGlTD X (routeTyping X))
      Ks := 1
      K := 𝐃ᵢ.keyK (routeRail X)
      tlP := routeTypedLetterProgram (routeKeyData X (routeTyping X)).names (routePerm X)
      htl := routeTypedLetterProgram_run (routeKeyData X (routeTyping X)).names (routePerm X) (routeDatumAt X (routeTyping X))
      loProgram := (routeDatumAt X (routeTyping X)).loProgram
      leafFlagP := coreLeafLP (coreList (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      c₀ := .select []
      Pt := routePtAt X d Cp finite Ct rawt Γ k val hval
      Rd := routeRdAt X d Cp finite Ct rawt Γ k val hval
      hred := (𝐃ᵢ.tabsKL_spec (routeRail X) (routeReaders X) (fun t => copySlotConj_apply_one _ _ t) (routeMLs X)
        𝐫𝐨𝐰𝐋 (routeBankN X) (routeBankRep X) (routeBankRep_ne X) (routeBankIn X) (routeBankOut X) (routeBankRep_in X)
        (routeBankRep_out X) (routeTwist_laws X (routeTyping X)) 𝐡𝐓 (SlotTwist.twists_readers (routeSlotTwistR X))
        (𝐃ᵢ.keyK (routeRail X)) (le_max_left _ _) 𝐁𝐊 (routeRowsAt X) (routeRowsAt_finite X) 𝐆𝐱 3 𝐁𝐓 val
          hval).2.2.2.2.2.1
      hreadRows := (𝐃ᵢ.tabsKL_spec (routeRail X) (routeReaders X) (fun t => copySlotConj_apply_one _ _ t)
        (routeMLs X) 𝐫𝐨𝐰𝐋 (routeBankN X) (routeBankRep X) (routeBankRep_ne X) (routeBankIn X) (routeBankOut X)
        (routeBankRep_in X) (routeBankRep_out X) (routeTwist_laws X (routeTyping X)) 𝐡𝐓
        (SlotTwist.twists_readers (routeSlotTwistR X)) (𝐃ᵢ.keyK (routeRail X)) (le_max_left _ _) 𝐁𝐊 (routeRowsAt X)
        (routeRowsAt_finite X) 𝐆𝐱 3 𝐁𝐓 val hval).2.2.2.2.1 }

/-- **The banks of the stored lists lie in the row bank of the tables of the entries** (Lemma 14.37, the hypothesis
`hidBank` of the entries): every multiple of a full bank vector of two stored lists lies in the bank of the route
(`routeBankRep_bank`), whose lines are lines of the tables on every covering ledger (`tabsKL_spec`). -/
theorem routeEntryTables_hidBank (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)
    (g₁ : (RT).Perms) (t₁ : Equiv.Perm (ClassVariant D DL DR C)) (g₂ : (RT).Perms)
    (t₂ : Equiv.Perm (ClassVariant D DL DR C)) (x₀ z₀ x z : (routeML X).UnitIdx) (μ : (routeLetters X).K.K) :
    InRowBank ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).Tb.rep
      (μ • (routeML X).fullBankVecM (storedList (RT) (routeTwist X (routeTyping X)) g₁ t₁)
        (storedList (RT) (routeTwist X (routeTyping X)) g₂ t₂) x₀ z₀ x z) := by
  obtain ⟨-, -, -, hlines, -⟩ := 𝐃ᵢ.tabsKL_spec (routeRail X) (routeReaders X) (fun t => copySlotConj_apply_one _ _ t)
    (routeMLs X) 𝐫𝐨𝐰𝐋 (routeBankN X)
    (routeBankRep X) (routeBankRep_ne X) (routeBankIn X) (routeBankOut X) (routeBankRep_in X) (routeBankRep_out X)
    (routeTwist_laws X (routeTyping X)) 𝐡𝐓 (SlotTwist.twists_readers (routeSlotTwistR X)) (𝐃ᵢ.keyK (routeRail X))
    (le_max_left _ _) 𝐁𝐊 (routeRowsAt X) (routeRowsAt_finite X) 𝐆𝐱 3 𝐁𝐓
    val hval
  exact hlines _ (routeBankRep_bank X g₁ t₁ g₂ t₂ x₀ z₀ x z μ)

/-- **The tables of the entries hold the full rows at the lifts of the consistent nodes keeping the selected parts**
with the output selected word of line letters at its left lift (the hypothesis `hbank` of the entry tuple, at every
node the flow reaches: its words are of line letters there, `flowLI_line`; `routeBankRep_inLinesL` and the lines of the
bank in the tables, `tabsKL_spec`). -/
theorem routeEntryTables_inLinesL (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) {mat : ∀ k, Matrix (WordIdx (TX).dim
        ((R₀X).signature.output k))
      (WordIdx (TX).dim ((R₀X).signature.input k)) (routeLetters X).K.K}
    {couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin (R₀X).signature.coupons → (RT).Perms →
      TSel (routeReaders X) → TSel (routeReaders X)} :
    ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (R₀X).letters)}
      (e : SymPlGH.Evaluation.Odd.Record.Expr (R₀X).signature u v)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (RT).Perms (routeReaders X) e) (h : (RT).Perms)
      (s : Equiv.Perm (ClassVariant D DL DR C)) (tu tv : TSel (routeReaders X)) (eu : tu.letters = u)
      (ev : tv.letters = v) (c : Fin (routeML X).blocks),
      (RT).LiftConsistentNode (routeTD_laws X (routeTyping X)) (TX).dim (TX).σ ((TX).passage (routeTD_laws X
        (routeTyping X))) mat (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) ρ e ℓ →
      (TX).KeepsSelL (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X)) couponOutL (routeTD_laws X (routeTyping X)) mat
        (routeTwist X (routeTyping X)) 𝔞 e →
      (∀ x ∈ (TX).selWord (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters
        X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X)) tv (leftLift (TX).σ v ρ), (routeML X).isLine x.1) →
      tv = (TX).outSelL (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X)) couponOutL ρ e ℓ
        ((TX).moveSel (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X)) h (leftLift (TX).σ u ρ) tu) →
      InLines ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).Tb.rep ((routeWL X).fullRowOfL (TX)
        (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X)) mat
        (routeTwist X (routeTyping X)) (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) := by
  intro ρ u v e ℓ h s tu tv eu ev c hc hk hl htv
  obtain ⟨-, -, -, hlines, -⟩ := 𝐃ᵢ.tabsKL_spec (routeRail X) (routeReaders X) (fun t => copySlotConj_apply_one _ _ t)
      (routeMLs X) 𝐫𝐨𝐰𝐋 (routeBankN X) (routeBankRep X) (routeBankRep_ne X) (routeBankIn X) (routeBankOut X)
      (routeBankRep_in X) (routeBankRep_out X) (routeTwist_laws X (routeTyping X)) 𝐡𝐓
      (SlotTwist.twists_readers (routeSlotTwistR X)) (𝐃ᵢ.keyK (routeRail X)) (le_max_left _ _) 𝐁𝐊 (routeRowsAt X)
      (routeRowsAt_finite X) 𝐆𝐱 3 𝐁𝐓 val hval
  exact hlines _ (routeBankRep_inLinesL X ρ e ℓ h s tu tv eu ev c hc hk hl htv)

/-- **The tables of the entries hold the full rows of the consistent nodes of the typed datum keeping the selected parts
on words of line letters** (the hypothesis `hbankT` of the entry tuple; `routeBankRep_inLinesT` and the lines of the
bank in the tables, `tabsKL_spec`). -/
theorem routeEntryTables_inLinesT (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) {couponOut : Fin (RT).signature.coupons →
        (RT).Perms → SelWord (RT) → SelWord (RT)} :
    ∀ {u v : List (Fin (RT).letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr (RT).signature u v)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (RT).Perms (RT).readerCount e) (h : (RT).Perms)
      (su sv : SelWord (RT)) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin (routeML X).blocks),
      (RT).ConsistentNode (routeTD_laws X (routeTyping X)) e ℓ →
      KeepsSel (routeTD_laws X (routeTyping X)) couponOut e → LineExpr (routeML X) e →
      sv = outSel couponOut e ℓ (SelWord.move h su) →
      InLines ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).Tb.rep ((routeWL X).fullRowOf
        (routeML_size_pos X) e ℓ h su sv eu ev c) := by
  intro u v e ℓ h su sv eu ev c hc hk hl hsv
  obtain ⟨-, -, -, hlines, -⟩ := 𝐃ᵢ.tabsKL_spec (routeRail X) (routeReaders X) (fun t => copySlotConj_apply_one _ _ t)
      (routeMLs X) 𝐫𝐨𝐰𝐋 (routeBankN X) (routeBankRep X) (routeBankRep_ne X) (routeBankIn X) (routeBankOut X)
      (routeBankRep_in X) (routeBankRep_out X) (routeTwist_laws X (routeTyping X)) 𝐡𝐓
      (SlotTwist.twists_readers (routeSlotTwistR X)) (𝐃ᵢ.keyK (routeRail X)) (le_max_left _ _) 𝐁𝐊 (routeRowsAt X)
      (routeRowsAt_finite X) 𝐆𝐱 3 𝐁𝐓 val hval
  exact hlines _ (routeBankRep_inLinesT X e ℓ h su sv eu ev c hc hk hl hsv)

/-- **The nonzero scalars of the identity rows at lifts of one letter are ledger values** (the hypothesis `hidValL` of
the entries): those rows are rows paid by the ledger (`routeRowsAt`, `tabsKL_rowScales`). -/
theorem routeEntryTables_hidValL (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)
    (l : Equiv.Perm (ClassVariant D DL DR C)) (h : (RT).Perms) (s : Equiv.Perm (ClassVariant D DL DR C))
    (x : Σ a : Fin (R₀X).letters, Fin (routeReaders X a)) (c₁ : Fin (routeML X).blocks) (c : (routeLetters X).K.K)
    (r : Fin ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).Tb.n) (hc : c ≠ 0)
    (he : (routeWL X).idRowL (TX) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) (rangeSection
      (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routePerm X))
      (R₀X).signature (routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)) (routeTwist X (routeTyping X)) (routeML_size_pos X) l h s [x] c₁ = c •
          ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).Tb.rep r) :
    ∃ g : ScalarLedger Γ k, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c :=
  𝐃ᵢ.tabsKL_rowScales (routeRail X) (routeReaders X) (fun t => copySlotConj_apply_one _ _ t) (routeMLs X) 𝐫𝐨𝐰𝐋
    (routeBankN X)
    (routeBankRep X) (routeBankRep_ne X) (routeBankIn X) (routeBankOut X) (routeBankRep_in X) (routeBankRep_out X)
    (routeTwist_laws X (routeTyping X)) 𝐡𝐓 (SlotTwist.twists_readers (routeSlotTwistR X)) (𝐃ᵢ.keyK (routeRail X))
    (le_max_left _ _) 𝐁𝐊 (routeRowsAt X) (routeRowsAt_finite X) 𝐆𝐱 3 𝐁𝐓
    val hval c
    ⟨hc, _, Or.inr (Or.inl (Or.inr ⟨(l, h, s, x, c₁), rfl⟩)), r, he⟩

/-- **The nonzero scalars of the identity rows at lifts of the empty word are ledger values** (the hypothesis
`hidValE` of the entries). -/
theorem routeEntryTables_hidValE (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)
    (l : Equiv.Perm (ClassVariant D DL DR C)) (h : (RT).Perms) (s : Equiv.Perm (ClassVariant D DL DR C))
    (c₁ : Fin (routeML X).blocks) (c : (routeLetters X).K.K) (r : Fin ((routeEntryTables X d Cp finite Ct rawt).tabs Γ
      k val hval).Tb.n) (hc : c ≠ 0)
    (he : (routeWL X).idRowL (TX) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) (rangeSection
      (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routePerm X))
      (R₀X).signature (routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)) (routeTwist X (routeTyping X)) (routeML_size_pos X) l h s [] c₁ = c •
          ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).Tb.rep r) :
    ∃ g : ScalarLedger Γ k, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c :=
  𝐃ᵢ.tabsKL_rowScales (routeRail X) (routeReaders X) (fun t => copySlotConj_apply_one _ _ t) (routeMLs X) 𝐫𝐨𝐰𝐋
    (routeBankN X)
    (routeBankRep X) (routeBankRep_ne X) (routeBankIn X) (routeBankOut X) (routeBankRep_in X) (routeBankRep_out X)
    (routeTwist_laws X (routeTyping X)) 𝐡𝐓 (SlotTwist.twists_readers (routeSlotTwistR X)) (𝐃ᵢ.keyK (routeRail X))
    (le_max_left _ _) 𝐁𝐊 (routeRowsAt X) (routeRowsAt_finite X) 𝐆𝐱 3 𝐁𝐓
    val hval c
    ⟨hc, _, Or.inr (Or.inl (Or.inl ⟨(l, h, s, c₁), rfl⟩)), r, he⟩

/-- **The tables of the entries have the probe tables, the read tables and the hypotheses of the probe evaluator**
(`tabsKL_spec` at the rows paid by the ledger). -/
theorem routeEntryTables_spec (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) :
    type_of% (𝐃ᵢ.tabsKL_spec (routeRail X) (routeReaders X) (fun t => copySlotConj_apply_one _ _ t) (routeMLs X) 𝐫𝐨𝐰𝐋
      (routeBankN X)
    (routeBankRep X) (routeBankRep_ne X) (routeBankIn X) (routeBankOut X) (routeBankRep_in X) (routeBankRep_out X)
    (routeTwist_laws X (routeTyping X)) 𝐡𝐓 (SlotTwist.twists_readers (routeSlotTwistR X)) (𝐃ᵢ.keyK (routeRail X))
    (le_max_left _ _) 𝐁𝐊 (routeRowsAt X) (routeRowsAt_finite X) 𝐆𝐱 3 𝐁𝐓 val hval) :=
  𝐃ᵢ.tabsKL_spec (routeRail X) (routeReaders X) (fun t => copySlotConj_apply_one _ _ t) (routeMLs X) 𝐫𝐨𝐰𝐋 (routeBankN X)
    (routeBankRep X) (routeBankRep_ne X) (routeBankIn X) (routeBankOut X) (routeBankRep_in X) (routeBankRep_out X)
    (routeTwist_laws X (routeTyping X)) 𝐡𝐓 (SlotTwist.twists_readers (routeSlotTwistR X)) (𝐃ᵢ.keyK (routeRail X))
    (le_max_left _ _) 𝐁𝐊 (routeRowsAt X) (routeRowsAt_finite X) 𝐆𝐱 3 𝐁𝐓 val hval

/-- **The ledger pays the coefficients of the rows of the leaves of the typed datum** against the representatives of
the tables of the entries (`tabsKL_routeLeafTDScales`). -/
theorem routeEntryTables_leafScales (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) :
    type_of% (𝐃ᵢ.tabsKL_routeLeafTDScales (routeRail X) (routeReaders X) (fun t => copySlotConj_apply_one _ _ t)
      (routeMLs X) 𝐫𝐨𝐰𝐋 (routeBankN X)
    (routeBankRep X) (routeBankRep_ne X) (routeBankIn X) (routeBankOut X) (routeBankRep_in X) (routeBankRep_out X)
    (routeTwist_laws X (routeTyping X)) 𝐡𝐓 (SlotTwist.twists_readers (routeSlotTwistR X)) (𝐃ᵢ.keyK (routeRail X))
    (le_max_left _ _) 𝐁𝐊 (routeRowsAt_finite X) 𝐆𝐱 3 𝐁𝐓 val hval (routeWL X)
      Set.subset_union_left) :=
  𝐃ᵢ.tabsKL_routeLeafTDScales (routeRail X) (routeReaders X) (fun t => copySlotConj_apply_one _ _ t) (routeMLs X) 𝐫𝐨𝐰𝐋
    (routeBankN X)
    (routeBankRep X) (routeBankRep_ne X) (routeBankIn X) (routeBankOut X) (routeBankRep_in X) (routeBankRep_out X)
    (routeTwist_laws X (routeTyping X)) 𝐡𝐓 (SlotTwist.twists_readers (routeSlotTwistR X)) (𝐃ᵢ.keyK (routeRail X))
    (le_max_left _ _) 𝐁𝐊 (routeRowsAt_finite X) 𝐆𝐱 3 𝐁𝐓 val hval (routeWL X)
      Set.subset_union_left

/-- **The ledger pays the coefficients of the rows of the occurrences read at their output** against the representatives
of the tables of the entries: those rows are rows paid by the ledger (`routeRowsAt`). -/
theorem routeEntryTables_occReadScales (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) :
    ∀ c ∈ occReadScales (S := (R₀X).signature) (H := Equiv.Perm (ClassVariant D DL DR C)) (readers := routeReaders X)
      𝐫𝐨𝐰𝐋 ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).Tb.rep, ∃ g : ScalarLedger Γ k, ((val g :
        (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c :=
  fun c hc => 𝐃ᵢ.tabsKL_rowScales (routeRail X) (routeReaders X) (fun t => copySlotConj_apply_one _ _ t) (routeMLs X)
    𝐫𝐨𝐰𝐋 (routeBankN X)
    (routeBankRep X) (routeBankRep_ne X) (routeBankIn X) (routeBankOut X) (routeBankRep_in X) (routeBankRep_out X)
    (routeTwist_laws X (routeTyping X)) 𝐡𝐓 (SlotTwist.twists_readers (routeSlotTwistR X)) (𝐃ᵢ.keyK (routeRail X))
    (le_max_left _ _) 𝐁𝐊 (routeRowsAt X) (routeRowsAt_finite X) 𝐆𝐱 3 𝐁𝐓 val hval c
    ⟨hc.1, hc.2.choose, Or.inr (Or.inr hc.2.choose_spec.1), hc.2.choose_spec.2⟩

/-- **The leaf flags of the tables of the entries are the leaf labels of the cores of the table of the route**
(`coreLeafLP_run`). -/
theorem routeEntryTables_leafFlag (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) (l : ℕ) :
    ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).leafFlagP.run l =
      leafOfCore (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) l := by
  show (coreLeafLP (coreList (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)).run l = _
  rw [coreLeafLP_run]
  unfold routeCoreOf
  cases coreKindAt (coreList (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) l with
  | none => rfl
  | some kk => cases kk <;> rfl

/-- **The ledger pays the coefficients of the rows of the coupons** against the representatives of the tables of the
entries (`tabsKL_spec`). -/
theorem routeEntryTables_couponScales (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) :
    ∀ c ∈ couponScales (fun ρ {_u _v} e ℓ h s tu tv eu ev col => (routeWL X).fullRowOfL (TU) (routeReaders X)
      (routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routePerm X)) (routeMat (routeDatumAt X (routeTyping X)) (rangeSection
          (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) (routeTwist X (routeTyping X)) (routeML_size_pos X) ρ
            e ℓ h s tu tv eu ev col)
      ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).Tb.rep, ∃ a : ScalarLedger Γ k,
        ((val a : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c :=
  (routeEntryTables_spec X d Cp finite Ct rawt Γ k val hval).1

/-- **The tables of the entries hold the read rows of the probe tables at the lifts** (`tabsKL_spec`). -/
theorem routeEntryTables_readRows (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) :
    ∀ (x : Σ a : Fin (RT).letters, Fin ((RT).readerCount a)) (c : Fin (routeML X).blocks)
      (r : Fin ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).Pt.n), InLines ((routeEntryTables X d Cp
        finite Ct rawt).tabs Γ k val hval).Tb.rep
        ((routeML X).readRow (routeML_size_pos X) [x] rfl c (((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val
          hval).Pt.rep r)) :=
  (routeEntryTables_spec X d Cp finite Ct rawt Γ k val hval).2.2.2.2.1

/-- **The probe tables at the lifts of the entries hold the local matrices of the family of the gates of the
  transports** at every labelling
and twist (`tabsKL_spec`). -/
theorem routeEntryTables_hcovG (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) :
    ∀ E, (∃ i, 𝐆𝐱 i = E) → ∀ (ℓ : Expr.Labels (RT).Perms (RT).readerCount E.2.2) (h : (RT).Perms),
      ∃ a, ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).Pt.lrep a = (routeMLs X).lmat E.2.2 ℓ h ∧
        ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).Pt.lout a = E.2.1 :=
  (routeEntryTables_spec X d Cp finite Ct rawt Γ k val hval).2.2.2.2.2.2.1

/-- **The probe tables at the lifts of the entries represent the probe rows of the identities of one letter**
(`tabsKL_spec`). -/
theorem routeEntryTables_hcovI (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) :
    ∀ (x : Σ a : Fin (RT).letters, Fin ((RT).readerCount a)) (t : (RT).Perms) (c : Fin (routeML X).blocks),
      ∃ e : ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).Pt.Entry, ((routeEntryTables X d Cp finite Ct
        rawt).tabs Γ k val hval).Pt.Represents e
        ((routeMLs X).prow (SymPlGH.Evaluation.Odd.Record.Expr.id [x.1]) 1 t [x] rfl c) :=
  (routeEntryTables_spec X d Cp finite Ct rawt Γ k val hval).2.2.2.2.2.2.2.1

/-- **The lines of the probe tables at the lifts of the entries hold the probe rows of the typed datum** at the input
words of length at most `3` (`tabsKL_spec`). -/
theorem routeEntryTables_hprowB (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) :
    ∀ {u v : List (Fin (RT).letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr (RT).signature u v)
      (ℓ : Expr.Labels (RT).Perms (RT).readerCount e), u.length ≤ 3 →
      (RT).ConsistentNode (routeTD_laws X (routeTyping X)) e ℓ → ∀ (h : (RT).Perms) (sv : SelWord (RT))
      (ev : sv.letters = v), (∀ s ∈ sv, (routeML X).isLine s.1) → ∀ c : Fin (routeML X).blocks,
      InLinesP ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).Pt.rep ((routeMLs X).prow e ℓ h sv ev c) :=
  (routeEntryTables_spec X d Cp finite Ct rawt Γ k val hval).2.2.2.2.2.2.2.2.1

/-- **The probe tables at the lifts of the entries satisfy the hypotheses of the probe evaluator at the lifts** at
every instance meeting the conditions of the walk, at the weights of the ledger (`tabsKL_spec`). -/
theorem routeEntryTables_hPt (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) :
    𝐃ᵢ.KeptProbeHypsL (routeRail X) (routeReaders X) (fun t => copySlotConj_apply_one _ _ t) (routeMLs X)
      (𝐃ᵢ.keyK (routeRail X)) ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).Pt (EvenProg.scalarLedgerOps
        Γ k).wt
      (hreaders := routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (act := 𝔞) :=
  (routeEntryTables_spec X d Cp finite Ct rawt Γ k val hval).2.2.2.2.2.2.2.2.2 _

/-- **The tables of the entries hold the rows of the occurrences** (Lemma 14.37; the ledger premise `hrepL`;
`route_occ_rep` at the bank of the stored lists, `routeEntryTables_hidBank`, and the coefficients of the occurrence rows
paid by the ledger). -/
theorem routeEntryTables_hrepL (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) :
    type_of% (route_occ_rep (Tb := ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).Tb)
      (mat := routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)) (hsize := routeML_size_pos X) (TU) (routeReaders X)
          (routeTD_readerCount_lifted X (routeTyping X) (rangeSection
      (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routePerm X))
      (couponOutLOf (TU) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters
        X).K)
        (starRingEnd (routeLetters X).K.K) (routePerm X))
      (routeUntyped X (routeTyping X))
      (fun b => (routeUntyped_readerCount X (routeTyping X) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) b).symm) 𝐈𝐌 𝐊𝐂𝐎) (routeWL X) (routeTwist X (routeTyping X)) 𝔞
          (routeTwist_laws X (routeTyping X))
      (routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite)
        (routeTD_laws X (routeTyping X))) (SlotTwist.twists_readers (routeSlotTwistR X))
      (routeEntryTables_hidBank X d Cp finite Ct rawt Γ k val hval)
      (routeEntryTables_couponScales X d Cp finite Ct rawt Γ k val hval)) :=
  route_occ_rep (Tb := ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).Tb)
      (mat := routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)) (hsize := routeML_size_pos X) (TU) (routeReaders X)
          (routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routePerm X))
      (couponOutLOf (TU) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters
        X).K)
        (starRingEnd (routeLetters X).K.K) (routePerm X))
      (routeUntyped X (routeTyping X))
      (fun b => (routeUntyped_readerCount X (routeTyping X) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) b).symm) 𝐈𝐌 𝐊𝐂𝐎) (routeWL X) (routeTwist X (routeTyping X)) 𝔞
          (routeTwist_laws X (routeTyping X))
      (routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite)
        (routeTD_laws X (routeTyping X))) (SlotTwist.twists_readers (routeSlotTwistR X))
      (routeEntryTables_hidBank X d Cp finite Ct rawt Γ k val hval)
      (routeEntryTables_couponScales X d Cp finite Ct rawt Γ k val hval)

omit [DecidableEq (routeLetters X).K.K] in
/-- **The coupon outputs at the lifts of the route output the output letters of the coupons** (`letters_couponOutLOf`
at the kind coupon outputs of the typed datum). -/
theorem routeCouponOutL_letters :
    ∀ ρ k g (tu : TSel (routeReaders X)), tu.letters = (R₀X).signature.input k →
      ((couponOutLOf (TU) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters
        X).K)
        (starRingEnd (routeLetters X).K.K) (routePerm X))
      (routeUntyped X (routeTyping X))
      (fun b => (routeUntyped_readerCount X (routeTyping X) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) b).symm) 𝐈𝐌 𝐊𝐂𝐎) ρ k g tu).letters = (R₀X).signature.output k :=
  fun ρ k g tu htu => letters_couponOutLOf _ _ _ _ _ _ _ (routeUntyped_lo X (routeTyping X) (rangeSection
    (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)) (kindCouponOut_letters (routeTDatum X)
    (routeTD_readerCount_pos X (routeML X))) ρ k g tu htu

/-- **The tables of the entries hold the rows of the occurrences read at their output** (Lemma 14.37; the ledger
premise `hrepRL`; `route_occ_read_rep`, the rows being rows paid by the ledger, `routeRowsAt`). -/
theorem routeEntryTables_hrepRL (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)
 :
    type_of% (route_occ_read_rep (Tb := ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).Tb)
      (mat := routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)) (hsize := routeML_size_pos X) (TU) (routeReaders X)
          (routeTD_readerCount_lifted X (routeTyping X) (rangeSection
      (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routePerm X))
      (couponOutLOf (TU) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters
        X).K)
        (starRingEnd (routeLetters X).K.K) (routePerm X))
      (routeUntyped X (routeTyping X))
      (fun b => (routeUntyped_readerCount X (routeTyping X) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) b).symm) 𝐈𝐌 𝐊𝐂𝐎) (routeWL X) (routeTwist X (routeTyping X)) 𝔞
          (routeTwist_laws X (routeTyping X))
      (routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite)
        (routeTD_laws X (routeTyping X))) (SlotTwist.twists_readers (routeSlotTwistR X)) (routeCouponOutL_letters X)
      (routeEntryTables_hidBank X d Cp finite Ct rawt Γ k val hval)
      (routeEntryTables_occReadScales X d Cp finite Ct rawt Γ k val hval)) :=
  route_occ_read_rep (Tb := ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).Tb)
      (mat := routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)) (hsize := routeML_size_pos X) (TU) (routeReaders X)
          (routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routePerm X))
      (couponOutLOf (TU) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters
        X).K)
        (starRingEnd (routeLetters X).K.K) (routePerm X))
      (routeUntyped X (routeTyping X))
      (fun b => (routeUntyped_readerCount X (routeTyping X) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) b).symm) 𝐈𝐌 𝐊𝐂𝐎) (routeWL X) (routeTwist X (routeTyping X)) 𝔞
          (routeTwist_laws X (routeTyping X))
      (routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite)
        (routeTD_laws X (routeTyping X))) (SlotTwist.twists_readers (routeSlotTwistR X)) (routeCouponOutL_letters X)
      (routeEntryTables_hidBank X d Cp finite Ct rawt Γ k val hval)
      (routeEntryTables_occReadScales X d Cp finite Ct rawt Γ k val hval)

set_option maxHeartbeats 2000000 in
/-- **The carrying coupons of the tables of the entries** are the carrying coupons of the typed datum. -/
theorem routeEntryTables_carries (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) :
    ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).carries = typedCarries (routeTD X (routeTyping X))
      (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X)) :=
  rfl

/-- **The key bound of the tables of the entries** is the key bound of the island data of the route. -/
theorem routeEntryTables_K (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) :
    ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).K = 𝐃ᵢ.keyK (routeRail X) :=
  rfl

/-- **The leaf program of the tables of the entries** is the leaf program of the typed datum. -/
theorem routeEntryTables_leafP (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) :
    ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).leafP = routeLeafTDP ((routeEntryTables X d Cp finite
      Ct rawt).tabs Γ k val hval).Tb (routeWL X) (EvenProg.scalarLedgerOps Γ k) :=
  rfl

/-- **The leaf bound of the tables of the entries** is the leaf bound of the typed datum. -/
theorem routeEntryTables_LK (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) :
    ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).LK = routeLeafTDLK ((routeEntryTables X d Cp finite Ct
      rawt).tabs Γ k val hval).Tb (routeWL X) (EvenProg.scalarLedgerOps Γ k) :=
  rfl

/-- **The currents of the tables of the entries** are the currents of the typed names. -/
theorem routeEntryTables_Gl (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) :
    ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).Gl = routeGlTD X (routeTyping X) :=
  rfl

/-- **The closure program of the tables of the entries computes the closure letters of the currents**
(`routeClTDP_run`). -/
theorem routeEntryTables_clP (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) :
    ∀ N, ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).clP.run N = (stateCl (routeTD X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) N :=
  fun N => routeClTDP_run X (routeTyping X) N

set_option maxHeartbeats 2000000 in
/-- **The transport program of the tables of the entries computes the transitions of the currents**
(`routeTrTDP_run`). -/
theorem routeEntryTables_trP (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) :
    ∀ a N, ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).trProgram.run (a, N) = (stateTrT (routeKeyData X
      (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) a N :=
  fun a N => routeTrTDP_run X (routeTyping X) a N

set_option maxHeartbeats 2000000 in
/-- **The fallback program of the read cups of the tables of the entries** at the typed letters. -/
theorem routeEntryTables_cupFbP (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) :
    ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).cupFbP = routeCupFbProgram X ((routeEntryTables X d Cp
      finite Ct rawt).tabs Γ k val hval).Tb (EvenProg.scalarLedgerOps Γ k) 𝐊𝐂𝐎 ((routeEntryTables X d Cp finite Ct
        rawt).tabs Γ k val hval).carries (routeLeafTD ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).Tb
          (routeWL X) 𝐊𝐂𝐎)
      ((routeTD X (routeTyping X)).lo : Letter → Fin (routeTDatum X).letters) ((routeTD X (routeTyping
        X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
      (conj := starRingEnd (routeLetters X).K.K)) (fun _ _ _ => none) :=
  rfl

set_option maxHeartbeats 2000000 in
/-- **The fallback program of the read caps of the tables of the entries** at the typed letters. -/
theorem routeEntryTables_capFbP (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) :
    ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).capFbP = routeCapFbProgram X ((routeEntryTables X d Cp
      finite Ct rawt).tabs Γ k val hval).Tb (EvenProg.scalarLedgerOps Γ k) 𝐊𝐂𝐎 ((routeEntryTables X d Cp finite Ct
        rawt).tabs Γ k val hval).carries (routeLeafTD ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).Tb
          (routeWL X) 𝐊𝐂𝐎)
      ((routeTD X (routeTyping X)).lo : Letter → Fin (routeTDatum X).letters) ((routeTD X (routeTyping
        X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
      (conj := starRingEnd (routeLetters X).K.K)) (routeTD_capsForced X) (fun _ _ _ => none) :=
  rfl

set_option maxHeartbeats 2000000 in
/-- **The fallback program of the transports of the tables of the entries** over the typed letters. -/
theorem routeEntryTables_trFbP (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) :
    ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).trFbP = trTablePS 𝐥𝐨 𝐜𝐥 𝐭𝐫 𝐭𝐩 (routeTpTD_input X
      (routeTyping X) _ _)
      (routeTpTD_output X (routeTyping X) _ _) ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).Tb 𝐊𝐂𝐎
        ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).carries (routeLeafTD ((routeEntryTables X d Cp
          finite Ct rawt).tabs Γ k val hval).Tb (routeWL X) 𝐊𝐂𝐎)
      (EvenProg.scalarLedgerOps Γ k) αX ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).Gl :=
  rfl

set_option maxHeartbeats 8000000 in
/-- **The weight bound of the fallback tables of the entries** over the typed letters. -/
theorem routeEntryTables_FbW (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) :
    ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).FbW = fbWTyped αX (𝐂).lo
      ((𝐂).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
      (routeTD_capsForced X) (fun _ _ _ => none) 𝐥𝐨 𝐜𝐥 𝐭𝐫 𝐭𝐩 (routeTpTD_input X (routeTyping X) _ _)
      (routeTpTD_output X (routeTyping X) _ _) ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).Tb 𝐊𝐂𝐎
        ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).carries (routeLeafTD ((routeEntryTables X d Cp
          finite Ct rawt).tabs Γ k val hval).Tb (routeWL X) 𝐊𝐂𝐎)
      (EvenProg.scalarLedgerOps Γ k) ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).Gl :=
  rfl

end Route

end SymPlGH.Record.Direct
