module

public import SymPlGH.Even.Direct.Route.RouteMoritaLines
public import SymPlGH.Even.Direct.Route.RouteTDTransportFamily
public import SymPlGH.Even.Direct.TD.TDFallbackTables
public import SymPlGH.Even.Direct.Route.RouteProbePrograms
public import SymPlGH.Even.Direct.Route.RouteProbeProgTD

/-!
# The fallbacks, gates and identities of the leaves of the walk at the typed datum of the route

Lemma 14.37 (at a node of kind F the local multilinear map gives zero or a fixed multiple of a fixed vector; along
a reused word each result is remembered by word node, orientation, finite local data and accumulated permutation), at
the typed datum of the route with its Morita lines (`routeML`; Section 13 and Lemma 14.37).

At a typed decorated program of the route, whatever the untyped letters of its letter nodes and the reading at the
typed datum, the typed letters of its letter nodes are typed letters of the route, finitely many
(`routeTypedLetter_mem`), and the last current of every port word is `0` or a typed name (`routeLastCur_td`). So the
fixed tables of the read cups and the read caps over the typed letters of the route (`routeCupFbProgram`, `routeCapFbProgram`)
give the fallbacks of the read cups and the read caps at every late node of the program read through its expansion
(`routeCupFbProgram_run`, `routeCapFbProgram_run`), with entries of bounded weight.

On probe tables of the Morita lines of the route the gates of the transports of the states of the route are read off
the table of their entries at the keys of the typed letters and the states (`routeGateEPT`, `routeGateEPT_run`), of
weight at most `routeGateWBT` (`plw_routeGateET_le`), and the identities of single selected letters are read off the
table of their least entries representing their probe rows (`routeIdEPT`, `routeIdEPT_run`), of weight at most
`routeIdWBT` (`pew_routeIdET_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps cupTableProgram capTableProgram FbOKS Late letterBits permsBits swBits
  eBits plBits peBits slotBits idTabProgram idTabProgram_run)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
/-- The letters of the typed names of the route at the lifts. -/
local notation "TX" => routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite)

set_option hygiene false in
/-- The typed letters of the route. -/
local notation "tlX" => routeTypedLetter (routeKeyData X (routeTyping X)).names (tablePerm D DL DR C X.fixed X.finite)

set_option hygiene false in
/-- The alphabet of the typed letters of the route. -/
local notation "αX" => (routeTypedLetterTable (routeKeyData X (routeTyping X)).names
  (tablePerm D DL DR C X.fixed X.finite)).flatten

/-! ## The last currents of the typed programs of the route -/

variable {xl : Letter → Fin (2 * (routeKeyData X (routeTyping X)).names.length)}

/-- **The last current of every port word of a typed decorated program of the route is a current of the walk** (`0`
or a typed name), for every choice of the untyped letters of its letter nodes whose permutations are inverse at dual
letters and at which the typed letter of a dual letter is the dual of the typed letter: the hypothesis `hlast` of the
walk at the currents `routeGlTD`. -/
theorem routeLastCur_td (hmate : ∀ x, (TX).σ (xl (dualLetter x)) = ((TX).σ (xl x))⁻¹)
    (hdual : ∀ x l, tlX (dualLetter x) ((TX).σ (xl x) * l) = dualLetter (tlX x l)) (P₁ : DecoProgram) :
    ∀ x, x < (typedDecoProgram (TX) xl (tlX) P₁).length →
      ∀ b, lastCur (pw (eraseDecorated (typedDecoProgram (TX) xl (tlX) P₁)) x b) ∈ routeGlTD X (routeTyping X) :=
  fun x _ b => lastCur_pw_typedDecoProgram hmate hdual
    (fun y _ => typedName_mem _ (canonName_mem (routeNames_pos X (routeTyping X)) y.1) _) P₁ x b

/-! ## The fallbacks of the read cups and the read caps -/

variable {Λ : Type} [CommGroup Λ] {val : Λ →* (routeLetters X).K.Kˣ}
  (Tb : EvenTables (routeML X) (routeML_size_pos X) Λ val) (LB : LedgerOps Λ)
  (couponOut : Fin (routeTDatum X).signature.coupons → (routeTDatum X).Perms → SelWord (routeTDatum X) →
    SelWord (routeTDatum X))
  (carries : Fin (routeTDatum X).signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin (routeTDatum X).letters)}
    (e : SymPlGH.Evaluation.Odd.Record.Expr (routeTDatum X).signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels (routeTDatum X).Perms (routeTDatum X).readerCount e →
      (routeTDatum X).Perms → SelWord (routeTDatum X) → Fin (routeML X).blocks → Tb.Entry)
  (lo' : Letter → Fin (routeTDatum X).letters) (hd' : ∀ a, lo' (dualLetter a) = (routeTDatum X).dual (lo' a))
  (hF' : ∀ a, Forced (routeTDatum X) (routeTD_laws X (routeTyping X)) (letterCapOf lo' hd' a))
  (table : ℕ → (u v : Word) → Option (OExpr (routeTDatum X).signature (u.map lo') (v.map lo')))

/-- **The fallback program of the read cups of the route**: the fixed table of the read cups over the typed letters of
the route, the read cup of a letter read as one leaf. -/
abbrev routeCupFbProgram : Program (Word × (routeTDatum X).Perms × SelWord (routeTDatum X) × Fin (routeML X).blocks) Tb.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding (routeML X).blocks)))) (eBits Tb LB) :=
  cupTableProgram (datumExpansion lo' hd' table) (letterCupOf lo' hd') Tb couponOut carries leaf
    (letterCupH lo' (SelAlg.explicit (routeTDatum X)) Tb leaf) LB αX

set_option maxHeartbeats 300000 in
/-- **The fallback program of the read caps of the route**: the fixed table of the read caps over the typed letters of
the route. -/
abbrev routeCapFbProgram : Program (Word × (routeTDatum X).Perms × SelWord (routeTDatum X) × SelWord (routeTDatum X) ×
      Fin (routeML X).blocks) Tb.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
      (prodBitEncoding swBits (finBitEncoding (routeML X).blocks))))) (eBits Tb LB) :=
  capTableProgram (datumExpansion lo' hd' table) (letterCapOf lo' hd') hF' Tb couponOut carries leaf LB αX

variable (hmate : ∀ x, (TX).σ (xl (dualLetter x)) = ((TX).σ (xl x))⁻¹)
  (hdual : ∀ x l, tlX (dualLetter x) ((TX).σ (xl x) * l) = dualLetter (tlX x l)) (P₁ : DecoProgram)
  (DT : DecoReading (routeTDatum X))

include hmate hdual in
set_option maxHeartbeats 800000 in
/-- The fixed tables give the fallbacks at a typed decorated program of the route (`fbOKS_typedTables`). -/
theorem routeFbOKS_td :
    FbOKS (datumExpansion lo' hd' table) (stateLoT (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite))
      (stateCl (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X))
      (stateTrT (routeKeyData X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X))
      (stateTpT (routeTD X (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)
        (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (RouteCurTD X) (routeM₀ X))
      (routeTpTD_input X (routeTyping X) _ _) (routeTpTD_output X (routeTyping X) _ _)
      (typedDecoProgram (TX) xl (tlX) P₁) DT (letterCupOf lo' hd') (letterCapOf lo' hd') hF' Tb couponOut carries leaf
      (letterCupH lo' (decoAlg (typedDecoProgram (TX) xl (tlX) P₁) DT) Tb leaf) LB (routeGlTD X (routeTyping X))
      (routeCupFbProgram X Tb LB couponOut carries leaf lo' hd' table) (routeCapFbProgram X Tb LB couponOut carries leaf lo' hd' hF'
        table)
      (EvenProg.trTablePS (stateLoT (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite))
        (stateCl (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X))
        (stateTrT (routeKeyData X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X))
        (stateTpT (routeTD X (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)
          (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
          (RouteCurTD X) (routeM₀ X))
        (routeTpTD_input X (routeTyping X) _ _) (routeTpTD_output X (routeTyping X) _ _) Tb couponOut carries leaf LB αX
        (routeGlTD X (routeTyping X))) :=
  fbOKS_typedTables (TX) xl (tlX) P₁ αX lo' hd' hF' table _ _ _ _ (routeTpTD_input X (routeTyping X) _ _)
    (routeTpTD_output X (routeTyping X) _ _) DT Tb couponOut carries leaf LB (routeGlTD X (routeTyping X))
    (routeTypedLetter_mem (routeDatumAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite))
    (routeLastCur_td X hmate hdual P₁)

include hF' hmate hdual in
set_option maxHeartbeats 300000 in
/-- **The fallback program of the read cups of the route reads the read cup at every late node** of a typed decorated
program of the route read through its expansion (the hypothesis `hfbC` of the walk), with the read cup of a letter
read as one leaf. -/
theorem routeCupFbProgram_run : ∀ j b g h col, Late (typedDecoProgram (TX) xl (tlX) P₁) j →
    (routeCupFbProgram X Tb LB couponOut carries leaf lo' hd' table).run
        (pw (eraseDecorated (typedDecoProgram (TX) xl (tlX) P₁)) j b, h,
          DecoSel.den (typedDecoProgram (TX) xl (tlX) P₁) DT (cupSel (j, b) g), col) =
      readCupL lo' (letterCupOf lo' hd') (decoAlg (typedDecoProgram (TX) xl (tlX) P₁) DT) Tb couponOut carries leaf
        (letterCupH lo' (decoAlg (typedDecoProgram (TX) xl (tlX) P₁) DT) Tb leaf)
        (pw (eraseDecorated (typedDecoProgram (TX) xl (tlX) P₁)) j b) h (cupSel (j, b) g) col :=
  (routeFbOKS_td X Tb LB couponOut carries leaf lo' hd' hF' table hmate hdual P₁ DT).cup

include hmate hdual in
set_option maxHeartbeats 800000 in
/-- **The fallback program of the read caps of the route reads the fallback of the read cap at every late node** of a
typed decorated program of the route read through its expansion (the hypothesis `hfbA` of the walk). -/
theorem routeCapFbProgram_run : ∀ j b g h col, Late (typedDecoProgram (TX) xl (tlX) P₁) j →
    (routeCapFbProgram X Tb LB couponOut carries leaf lo' hd' hF' table).run
        (pw (eraseDecorated (typedDecoProgram (TX) xl (tlX) P₁)) j b, h,
          DecoSel.den (typedDecoProgram (TX) xl (tlX) P₁) DT (capSel (j, b) (h⁻¹ * g)),
          DecoSel.den (typedDecoProgram (TX) xl (tlX) P₁) DT (capSel (j, b) g), col) =
      capFallback lo' (letterCapOf lo' hd') hF' (decoAlg (typedDecoProgram (TX) xl (tlX) P₁) DT) Tb couponOut carries
        leaf (pw (eraseDecorated (typedDecoProgram (TX) xl (tlX) P₁)) j b) h (capSel (j, b) (h⁻¹ * g))
        (capSel (j, b) g) col :=
  (routeFbOKS_td X Tb LB couponOut carries leaf lo' hd' hF' table hmate hdual P₁ DT).cap

/-! ## The gates and the identities on probe tables -/

variable (Pt : ProbeTables (routeML X) (routeML_size_pos X) Λ val)

/-- **The entry of the gate of the transport of the states of the route** at a typed letter, a state and a label
(Lemma 14.37): the entry of least weight representing its local matrix at every consistent labelling. -/
abbrev routeGateET (y : Letter) (N : ℕ) (h : (routeTDatum X).Perms) : Pt.LEntry :=
  routeGateE (routeTD X (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)
    (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (tablePerm_dual D DL DR C X.fixed X.finite) (routeCur_perm X (routeTyping X)) (routeCur_tr X (routeTyping X))
    (routeM₀_mem X) (routeMLs X) Pt LB y N h

/-- **The program of the gates of the route**: the table of their entries at the keys of the typed letters and the
states, the currents decided by the membership program of the bank letters. -/
abbrev routeGateEPT : Program (Letter × ℕ × (routeTDatum X).Perms) Pt.LEntry
    (prodBitEncoding letterBits (prodBitEncoding NB permsBits)) (plBits Pt LB) :=
  routeGateEP (routeTD X (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)
    (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (tablePerm_dual D DL DR C X.fixed X.finite) (routeCur_perm X (routeTyping X)) (routeCur_tr X (routeTyping X))
    (routeM₀_mem X) (routeMLs X) Pt LB (memNatProgram (routeLetters X).bankLetterList)

/-- The bound of the weights of the gates of the route. -/
abbrev routeGateWBT : ℕ :=
  routeGateWB (routeTD X (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)
    (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (tablePerm_dual D DL DR C X.fixed X.finite) (routeCur_perm X (routeTyping X)) (routeCur_tr X (routeTyping X))
    (routeM₀_mem X) (routeMLs X) Pt LB

/-- **The program of the gates of the route gives the entry of the gate** at every typed letter, state and label (the
hypothesis `hgate` of the walk). -/
theorem routeGateEPT_run : ∀ y N h, (routeGateEPT X LB Pt).run (y, N, h) = routeGateET X LB Pt y N h :=
  routeGateEP_run _ _ _ _ _ _ _ _ _ _ _ _ _ (routeCurP_run X)

/-- **The gates of the route weigh at most `routeGateWBT`** (the hypothesis `hGw` of the walk). -/
theorem plw_routeGateET_le : ∀ y N h, Pt.plw LB.wt (routeGateET X LB Pt y N h) ≤ routeGateWBT X LB Pt :=
  plw_routeGateE_le _ _ _ _ _ _ _ _ _ _ _ _ _

/-- **The entry of the identity of one selected letter of the route** at a twist and a block (Lemma 14.37): the entry
of least weight representing its probe row. -/
abbrev routeIdET (s : Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a))
    (t : (routeTDatum X).Perms) (c : Fin (routeML X).blocks) : Pt.Entry :=
  idProbeH (routeMLs X) Pt LB.wt s t c

/-- **The program of the identities of the route**: the table of their entries on their finitely many arguments. -/
abbrev routeIdEPT : Program ((Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a)) ×
      (routeTDatum X).Perms × Fin (routeML X).blocks) Pt.Entry
    (prodBitEncoding slotBits (prodBitEncoding permsBits (finBitEncoding (routeML X).blocks))) (peBits Pt LB) :=
  idTabProgram Pt LB (routeIdET X LB Pt)

/-- The bound of the weights of the identities of the route. -/
abbrev routeIdWBT : ℕ := idWB Pt LB (routeIdET X LB Pt)

/-- **The program of the identities of the route gives the entry of the identity** (the hypothesis `hid` of the
walk). -/
theorem routeIdEPT_run : ∀ s t c, (routeIdEPT X LB Pt).run (s, t, c) = routeIdET X LB Pt s t c :=
  fun s t c => idTabProgram_run Pt LB _ s t c

/-- **The identities of the route weigh at most `routeIdWBT`** (the hypothesis `hIw` of the walk). -/
theorem pew_routeIdET_le : ∀ s t c, Pt.pew LB.wt (routeIdET X LB Pt s t c) ≤ routeIdWBT X LB Pt :=
  fun s t c => pew_le_idWB _ s t c

end Route

end SymPlGH.Record.Direct
