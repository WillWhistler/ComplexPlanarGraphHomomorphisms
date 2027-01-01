module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessPartsOf
public import SymPlGH.Even.Direct.Route.RouteFamData
public import SymPlGH.Even.Direct.Route.RouteFamIr
public import SymPlGH.Even.Direct.Route.RouteFamOccs
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkFamTurns
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkStripFits

/-!
# The parts of the support witness at the data of the walks of the route

See Lemmas 14.32, 14.36 and 14.37, read in the labelled frame of Lemmas 13.19, 13.25, 13.27 and 14.36.

At an input `x`, with a state `p x`, a straight-line program `S x` of the keys of its recipe words, table pieces, a
starts list and read lists of its cut graph, the walk of the route runs on the data of `RouteFamData`: its program,
expression, merged table split by kinds, group words, shared words, word coordinates, start marks and reading. There
the word coordinates are those of the route (by definition), the coupons of the expression transport bank currents
(`routeFam_hocc`), the references off the rails are those of the compact program (`routeFamRefOff`), the turn tuples
of the walks are read at the values of the group words (`routeFam_htvY`, `routeFam_hrailY`) and the oracles fit the
expressions under the strip condition of the word program (`rwOracleFits_strip`): the parts of the support witness at
the route (`RouteWitnessParts.ofRoute`, through `RouteWitnessParts.ofFam`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped NumberField BigOperators

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

section Route

open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist
open SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
/-- The typed core of the route. -/
local notation "𝐂" => (routeTD X (routeTyping X))
set_option hygiene false in
/-- The untyped core of the route. -/
local notation "𝐂₀" => (routeDatumAt X (routeTyping X))
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => (rangeSection (routeLetters X).K)
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => (starRingEnd (routeLetters X).K.K)
set_option hygiene false in
/-- The expansion of the route. -/
local notation "𝐗" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
set_option hygiene false in
/-- The compressed expressions of the route with the readers at the cuts. -/
local notation "𝐞" => (routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X)

set_option hygiene false in
/-- The action of the twists on the slot permutations of the route. -/
local notation "𝔞" => (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X)))
set_option hygiene false in
/-- The reorders of the slots of the copies of the route. -/
local notation "𝔱𝔰" => (copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X)))
set_option hygiene false in
/-- The twist laws of the route. -/
local notation "𝔥𝔄" => (routeTwist_laws X (routeTyping X))
set_option hygiene false in
/-- The twists of the letters of the route. -/
local notation "𝔥𝔗" => (routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl)
  (tablePerm_dual D DL DR C X.fixed X.finite) (routeTD_laws X (routeTyping X)))
set_option hygiene false in
/-- The duals of the letter permutations of the route. -/
local notation "𝔪" => (tablePerm_dual D DL DR C X.fixed X.finite)
set_option hygiene false in
/-- The twist of the identity of the route. -/
local notation "𝔥𝔄₁" => (routeTwist_laws X (routeTyping X)).one
set_option hygiene false in
/-- The entries of the untyped core of the route in the range of the section. -/
local notation "𝔣₀" => (routeDatum_rangeSection X (routeTyping X))
set_option hygiene false in
/-- The entries of the typed core of the route in the range of the section. -/
local notation "𝔣₁" => (routeTD_rangeSection X (routeTyping X))


set_option quotPrecheck false
set_option hygiene false

/-- The rows of the table side of the route. -/
local notation "LO" => (routeTableSide X).NT.listOne
/-- The letters of the transport at the core of the route. -/
local notation "TS" => (letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
/-- The cut reads of the cut graph at an input. -/
local notation "CR" ξ:max => (cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (p ξ)) hpos (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
  (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
  (respellState (p ξ)) (TP ξ) (ss ξ) (rd ξ))
/-- The programs of the walks. -/
local notation "𝐏𝐟" => (routeFamPf X p hpos TP ss rd S)
/-- The expressions of the walks. -/
local notation "𝐜𝐟" => (routeFamCf X p hpos S)
/-- The start marks of the walks. -/
local notation "𝐦𝐤𝐟" => (routeFamMk X p)
/-- The merged tables of the walks split by kinds. -/
local notation "𝐓𝐦𝐟" => (routeFamTm X p hpos TP ss rd S)
/-- The shared words of the walks. -/
local notation "𝐖𝐬𝐟" => (routeFamWs X p hpos TP ss rd)
/-- The group words of the walks. -/
local notation "𝐖𝐨𝐟" => (routeFamWo X p hpos TP ss rd S)
/-- The word coordinates of the walks. -/
local notation "𝐰𝐩𝐟" => (routeFamWp X p hpos TP ss rd S)
/-- The readings of the decorations of the walks. -/
local notation "𝐃₀𝐟" => (routeFamD₀ X p hpos)
/-- The references off the rails of the walks. -/
local notation "𝐫𝐎𝐟𝐟" => fun ξ => routeFamRefOff X (p ξ) (CR ξ) (S ξ)
/-- The strip condition of the word programs of the walks. -/
local notation "𝐐𝐰" => fun ξ => StripPairW (eraseDecorated (𝐏𝐟 ξ)) (routeStripL X)

/-! ### The facts of the walks from the family of contexts -/

/-- The coupons of the expressions of the walks transport bank currents. -/
local notation "𝐨𝐜𝐜" => fun ξ k hk => routeFam_hocc X (p ξ) hpos _ _ k hk
/-- The turn tuples of the walks at the values of the group words. -/
local notation "𝐭𝐯𝐘" => (routeFam_htvY X (hEf := hEf) (hlo := hlo) (hdual := hdual)
  (hrd := hrd) (M := M) (tl := tl) (loT := loT) (un := un) (hcount := hcountU)
  (hreaders₀ := hreaders₀) (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (mkf := 𝐦𝐤𝐟) (Tmf := 𝐓𝐦𝐟) (Wsf := 𝐖𝐬𝐟) (Wof := 𝐖𝐨𝐟) (wpf := 𝐰𝐩𝐟) (D₀f
    := 𝐃₀𝐟) (refOff := 𝐫𝐎𝐟𝐟) (hext := hext) (hdec := hdec) (hbase := hbase) (hsd := hsd) (htyped := htyped) (hfit :=
      hfit) (hstart := hstart))
/-- The rails of the turn tuples of the walks. -/
local notation "𝐫𝐚𝐢𝐥𝐘" => (routeFam_hrailY X (hEf := hEf) (hlo := hlo) (hdual := hdual)
  (hrd := hrd) (M := M) (tl := tl) (loT := loT) (un := un) (hcount :=
  hcountU) (hreaders₀ := hreaders₀) (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (mkf := 𝐦𝐤𝐟) (Tmf := 𝐓𝐦𝐟) (Wsf := 𝐖𝐬𝐟) (Wof := 𝐖𝐨𝐟) (wpf :=
    𝐰𝐩𝐟) (D₀f := 𝐃₀𝐟) (refOff := 𝐫𝐎𝐟𝐟) (hext := hext) (hdec := hdec) (hbase := hbase) (hsd := hsd) (htyped := htyped)
      (hfit := hfit) (hunm := hunm) (hzero := hzero))
/-- The oracles of the walks fit under the strip condition. -/
local notation "𝐟𝐢𝐭𝐘" => fun ξ => rwOracleFits_strip (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X) (C₀ := 𝐂₀) (A :=
  routeTwist X (routeTyping X)) (act := 𝔞) (readers := routeReaders X) (hreaders := routeTD_readerCount_lifted X
    (routeTyping X) _ _ (routePerm X)) (code := textLabelCode (routeTDatum X)) (X := 𝐗) (tl := tl) (loT := loT) (un :=
      un) (hcount := hcountU) (hreaders₀ := hreaders₀) (hτ := routeSlotTwistR X) (P := 𝐏𝐟 ξ) (c := 𝐜𝐟 ξ) (mk := 𝐦𝐤𝐟 ξ)
        (Tm := 𝐓𝐦𝐟 ξ) (Ws := 𝐖𝐬𝐟 ξ) (Wo := 𝐖𝐨𝐟 ξ) (wp := 𝐰𝐩𝐟 ξ) (D₀ := 𝐃₀𝐟 ξ) (stripL := routeStripL X) (hE := hEf ξ)
          (hfit := hfit ξ) (hQw := hQw ξ)

set_option hygiene false in
/-- The default slots of the reader variables of the texts: the first slots of their letters. -/
local notation "𝔡𝔣" => (routeFamDflt X
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf) (hpos := hcount))

set_option hygiene false in
/-- The layouts of the texts are closed under the operation. -/
local notation "𝔥𝔠𝔩" => (routeFam_hclosed X (hrd := hrd) (M := M) (hop := hop)
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf) (laws₀ := laws₀) (hML := hML) (hcol := hcol)
    (hmal := hmal) (hfam := hfam))

set_option hygiene false in
/-- The domains of the texts are preserved by the operation. -/
local notation "𝔥𝔡" => (routeFam_hD X (hrd := hrd) (M := M)
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf) (laws₀ := laws₀) (hML := hML) (hcol := hcol)
    (hmal := hmal) (hfam := hfam))

set_option hygiene false in
/-- The codes of the points of the domains of the texts lie in the domains of the entries. -/
local notation "𝔥𝔯𝔡" => (routeFam_hRD X (hrd := hrd) (M := M)
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf))

set_option hygiene false in
/-- The word coordinates of the route are labels of the expansions of the word nodes. -/
local notation "𝔥𝔴𝔟" => (routeFam_hwb X (Pf := 𝐏𝐟) (wpf := 𝐰𝐩𝐟) (hwp := (fun _ => rfl)))

set_option hygiene false in
/-- The word coordinates of the route at a node are distinct. -/
local notation "𝔥𝔴𝔫" => (routeFam_hwn X (Pf := 𝐏𝐟) (wpf := 𝐰𝐩𝐟) (hwp := (fun _ => rfl)))

set_option hygiene false in
/-- Every coordinate of the closed expansion of a text is covered. -/
local notation "𝔥𝔠₀" => (routeFam_hcover₀ X (M := M)
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf) (wpf := 𝐰𝐩𝐟) (hwp := (fun _ => rfl)) (hML := hML))

set_option hygiene false in
/-- Every coordinate of an expansion of a node of a text is covered at every lift. -/
local notation "𝔥𝔠𝔳" => (routeFam_hcover X (M := M) (Pf := 𝐏𝐟) (wpf := 𝐰𝐩𝐟) (hwp := (fun _ => rfl)) (hML :=
  hML))

set_option hygiene false in
/-- The coupons of the lifts of the texts output by kind carry positions. -/
local notation "𝔥𝔠𝔭" => (routeFam_hcoup X (M := M) (un := un) (hun := hun) (hunlo := hunlo)
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf)
    (dflt := 𝔡𝔣) (hpos := hcount) (hco := hcoK) (hocc := 𝐨𝐜𝐜))

set_option hygiene false in
/-- The walks of the route at the inputs. -/
local notation "𝕎" => (routeWalkFam 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping
  X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode
    (routeTDatum X)) hrd hrL M 𝐗 op hop couponOutL carries island tl loT un hun hunlo (routeActsOnSortsR X) hcountU
      hreaders₀ (routeSlotTwistR X) 𝐏𝐟 𝐜𝐟 𝐦𝐤𝐟 𝐓𝐦𝐟 𝐖𝐬𝐟 𝐖𝐨𝐟 𝐰𝐩𝐟 𝐃₀𝐟 hEf hlo hdual hmate Hout 𝐐𝐰 B 𝔡𝔣 𝐫𝐎𝐟𝐟 𝔥𝔠𝔩 𝔥𝔡
        𝔥𝔯𝔡 𝔥𝔴𝔟 𝔥𝔴𝔫 (routeReaders_pos X M) 𝐭𝐯𝐘 𝐫𝐚𝐢𝐥𝐘 𝐟𝐢𝐭𝐘 𝔥𝔠₀ 𝔥𝔠𝔳 𝔥𝔠𝔭)


/-- **The parts of the support witness at the data of the walks of the route**
(Lemmas 14.36 and 14.37): `RouteWitnessParts.ofFam` at the data of `RouteFamData`, with the word
coordinates of the route, the coupons
of the expressions transporting bank currents (`routeFam_hocc`), the references off the rails of the compact programs
(`routeFamRefOff`), the turn tuples at the values of the group words (`routeFam_htvY`, `routeFam_hrailY`) and the
oracles fitting under the strip condition (`rwOracleFits_strip`). -/
def RouteWitnessParts.ofRoute (st : Input D → MacroState)
    (p : Input D → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : Input D → TablePieces LO TS) (ss : Input D → List CEnd) (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : Input D → KeySLP)
    (hq₀ : 0 < (routeTDatum X).slotWidth)
    (hrd : ∀ a, (routeTDatum X).readerCount a ≤ textLabelCount (routeTDatum X))
    (hrL : ∀ a, routeReaders X a ≤ textLabelCount (routeTDatum X))
    (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
    (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
      (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
      (routeLabelledName X (routeTyping X))))
    (hcol : ∀ x, M.isLine x → ∀ i c, ∃ b, 0 < M.mult x i b c)
    (hrow : ∀ x, M.isLine x → ∀ i b, ∃ c, 0 < M.mult x i b c)
    (op : Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth →
      Fin (routeTDatum X).slotWidth)
    (hop : TwistOperation ((routeTDatum X).sortFrame (le_refl _) Finset.univ) op)
    (couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons →
      (routeTDatum X).Perms → TSel (routeReaders X) → TSel (routeReaders X))
    (carries : Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons → Bool)
    (island : CExpr ((𝐂₀).datum 𝐟 𝐜).signature → Bool)
    (tl : Letter → Equiv.Perm (ClassVariant D DL DR C) → Letter)
    (loT : Letter → Fin (𝐂.datum 𝐟 𝐜).letters)
    (un : Fin (𝐂.datum 𝐟 𝐜).letters → Fin (𝐂₀.datum 𝐟 𝐜).letters)
    (hun : ∀ x, (𝐂.datum 𝐟 𝐜).readerCount x = (routeReaders X) (un x))
    (hunlo : ∀ l a, un ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).lo l a) = a)
    (hcountU : ∀ a, (𝐂₀.datum 𝐟 𝐜).readerCount (un a) = (𝐂.datum 𝐟 𝐜).readerCount a)
    (hreaders₀ : ∀ l a, (𝐂.datum 𝐟 𝐜).readerCount ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).lo l a) =
    (𝐂₀.datum 𝐟 𝐜).readerCount a)
    (e₀f : (Input D) → OExpr (𝐂₀.datum 𝐟 𝐜).signature [] [])
    (psf : (Input D) → List ℕ)
    (hEf : ∀ ξ, CExpr.expandVars 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) = some (⟨[], [], e₀f ξ⟩, psf ξ))
    (hlo : ∀ x l, loT (tl x l) = (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).lo l (𝐗.letterOf x))
    (hdual : ∀ x l, tl (dualLetter x) ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ (𝐗.letterOf x) * l) = dualLetter (tl x
      l))
    (hmate : ∀ x, (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ (𝐗.letterOf (dualLetter x)) =
    ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ (𝐗.letterOf x))⁻¹)
    (laws₀ : ((𝐂₀).datum 𝐟 𝐜).Laws)
    (hcount : ∀ x, 0 < (routeTDatum X).readerCount x)
    (hfam : ∀ m (F : (Fin m → Fin (routeTDatum X).slotWidth) → (routeLetters X).K.K),
      F ∈ (twPlanarFamily (routeCodeLegs X) (routeTwist X (routeTyping X)) 𝔞).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    (hmal : IsMalTsev op)
    (hcoK : couponOutL = couponOutLOf (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeReaders X)
      (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) un hun
      (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) 𝔪 𝔣₀ 𝔣₁ (RingHom.id _) (fun _ => rfl))
      (kindCouponOut (routeTDatum X) hcount))
    (Hout : ∀ ξ, (Y : List (Fin (textLabelCount (routeTDatum X)))) → CExpr (𝐂₀.datum 𝐟 𝐜).signature → List (Fin
      (textLabelCount (routeTDatum X))) → ℕ → Equiv.Perm (ClassVariant D DL DR C) →
      (rwAL 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X
        (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 tl loT un hun hunlo (routeActsOnSortsR X)
        hcountU (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ)
        (𝐃₀𝐟 ξ) hlo hdual hmate Y).Sel →
      (rwAL 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X
        (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 tl loT un hun hunlo (routeActsOnSortsR X)
        hcountU (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ)
        (𝐃₀𝐟 ξ) hlo hdual hmate Y).Sel)
    (B : ∀ ξ, RouteWalkLeafFacts 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping
      X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode
        (routeTDatum X)) hrd hrL M 𝐗 couponOutL carries island tl
    loT
    un hun hunlo (routeActsOnSortsR X) hcountU hreaders₀ (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐓𝐦𝐟 ξ) (𝐖𝐬𝐟 ξ)
      (𝐖𝐨𝐟 ξ) (𝐰𝐩𝐟 ξ) (𝐃₀𝐟 ξ) hlo hdual hmate
      (fun Y => rwHO 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
        (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 tl loT un
        hun hunlo (routeActsOnSortsR X) hcountU (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ)
        (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) hlo hdual hmate Y (Hout ξ Y)) (𝐐𝐰 ξ))
    (hext : ∀ ξ, ExtendsW (𝐖𝐬𝐟 ξ) (𝐖𝐨𝐟 ξ))
    (hdec : ∀ ξ, ∀ g ∈ (𝐏𝐟 ξ).decos, g < (𝐖𝐬𝐟 ξ).length)
    (hbase : ∀ ξ, (𝐖𝐨𝐟 ξ)[0]? = some .one)
    (hsd : ∀ y, (𝐂.datum 𝐟 𝐜).letterSort (loT (dualLetter y)) = (𝐂.datum 𝐟 𝐜).letterSort (loT y))
    (htyped : ∀ ξ, TypedRefsL (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗.letterOf
      (routeStart (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (labelDefault 𝐗 (𝐏𝐟
        ξ)))
      (routeWordTw (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) (𝐖𝐨𝐟 ξ)) (𝐏𝐟 ξ) (𝐓𝐦𝐟 ξ)
      (slotLiftsC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐰𝐩𝐟 ξ)
        (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (𝐏𝐟 ξ))) 1 (𝐜𝐟 ξ)) (𝐜𝐟 ξ))
    (hfit : ∀ ξ, KindsFitC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐰𝐩𝐟 ξ) tl loT hreaders₀
      (𝐓𝐦𝐟 ξ) (𝐏𝐟 ξ) 1 (𝐜𝐟 ξ) 0)
    (hstart : ∀ ξ, ∀ Y, (RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (fun k ρ => (𝐂.datum 𝐟
      𝐜).LiftNatural (routeTD_laws X (routeTyping X))
      (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ ((routeLiftedU 𝐂 𝐟 𝐜
        (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X)))
      (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ρ k) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗
        (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y) → ∀ m dl,
      (routeTurnData (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) tl 𝐗 (eraseDecorated (𝐏𝐟 ξ)) hreaders₀ (𝐜𝐟 ξ) (𝐓𝐦𝐟 ξ) (𝐏𝐟
        ξ) (𝐰𝐩𝐟 ξ))[m]? =
        some (.inl dl) → (𝐫𝐎𝐟𝐟 ξ) dl = true →
      ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).liftKinds 1 (e₀f ξ)).getD ((psf ξ).getD (turnStartVar (𝐦𝐤𝐟 ξ).1
          (routeTurnData (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) tl 𝐗 (eraseDecorated (𝐏𝐟 ξ)) hreaders₀ (𝐜𝐟 ξ) (𝐓𝐦𝐟 ξ)
            (𝐏𝐟 ξ) (𝐰𝐩𝐟 ξ)) m) 0) .unit =
          .reader ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).lo
            (routeStart (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (labelDefault
              𝐗 (𝐏𝐟 ξ)) dl.2.2.1).1
            (routeStart (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (labelDefault
              𝐗 (𝐏𝐟 ξ)) dl.2.2.1).2) ∧
        (Y[turnStartVar (𝐦𝐤𝐟 ξ).1
          (routeTurnData (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) tl 𝐗 (eraseDecorated (𝐏𝐟 ξ)) hreaders₀ (𝐜𝐟 ξ) (𝐓𝐦𝐟 ξ)
            (𝐏𝐟 ξ) (𝐰𝐩𝐟 ξ)) m]?).map Fin.val =
          some (((𝐃₀𝐟 ξ) Y).start dl.2.2.1 (un (loT dl.2.1))).val)
    (hunm : ∀ ξ, ∀ (m : ℕ) (dl : ℕ × DecoLetter),
      (routeTurnData (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) tl 𝐗 (eraseDecorated (𝐏𝐟 ξ)) hreaders₀ (𝐜𝐟 ξ) (𝐓𝐦𝐟 ξ) (𝐏𝐟
        ξ) (𝐰𝐩𝐟 ξ))[m]? =
      some (.inl dl) → (𝐫𝐎𝐟𝐟 ξ) dl = false → (𝐦𝐤𝐟 ξ).1.find? (fun s => s.1 == dl.2.2.1) =
        none)
    (hzero : ∀ ξ, ∀ Y lab a, (𝐦𝐤𝐟 ξ).1.find? (fun s => s.1 == lab) = none → ((((𝐃₀𝐟 ξ)
      Y).start lab a : Fin _) : ℕ) = 0)
    (hQw : ∀ ξ Y, RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (fun k ρ => (𝐂.datum 𝐟 𝐜).LiftNatural
      (routeTD_laws X (routeTyping X)) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ
        ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X))) (routeMat 𝐂₀ 𝐟 𝐜)
        (routeTwist X (routeTyping X)) ρ k) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗
        (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y →
      WordNodesFit (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (fun _ J off =>
        StripPairW (eraseDecorated (𝐏𝐟 ξ)) (routeStripL X) J
          (DecoSel.den (typedDecoProgram (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗.letterOf tl (𝐏𝐟 ξ))
          (rwDT 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
            (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 loT un
            hcountU (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) Y)
          (rwOr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
            (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗
            hreaders₀ (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐓𝐦𝐟 ξ) (𝐖𝐨𝐟 ξ) (𝐰𝐩𝐟 ξ) Y off))) 1 (𝐜𝐟 ξ) 0)
    (harity : ∀ x, textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X)) (routeCodeLegs X) 𝐗
        (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞 (st x) =
      ∑ j, LiftedLetters.textWidth (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeTD_laws X (routeTyping X)) (le_refl _)
        (𝕎 x).e₀ (CExpr.selectOf 𝐗 (𝕎 x).ws (𝕎 x).hE) j)
    (WL : WordLines M)
    (hsize : ∀ b, 0 < M.size b)
    (r₀ : ℕ)
    (nzr : NeZero r₀)
    (hqr : (routeTDatum X).slotWidth ≤ r₀)
    (dfl : Fin r₀)
    (E : Type)
    (A' : Type)
    (eE : BitEncoding E)
    (eA : BitEncoding A')
    (FI : RouteFoldInputs 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
      (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) hrd hrL M 𝔱𝔰 𝐗
        (SelAlg.explicit (routeTDatum X))
      Finset.univ [] op hop couponOutL carries island (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞 st 𝕎 harity WL
        hsize 𝔥𝔄
      𝔥𝔗 𝔪 𝔥𝔄₁ 𝔣₀ 𝔣₁ (routeWordTotalLines X M hML hcol hrow) (InputBits D) hqr dfl eE eA)
    (couponLetters : ∀ ρ k g (tu : TSel (routeReaders X)), tu.letters = ((𝐂₀).datum 𝐟 𝐜).signature.input k →
      (couponOutL ρ k g tu).letters = ((𝐂₀).datum 𝐟 𝐜).signature.output k)
    (couponOutLM : Equiv.Perm (ClassVariant D DL DR C) → Fin (routeSignatureM 𝐂₀ 𝐟 𝐜).coupons →
      (routeTDatum X).Perms → TSel (routeReaders X) → TSel (routeReaders X))
    (hco : ∀ ρ k g tu, couponOutLM ρ (((𝐂₀).datum 𝐟 𝐜).embedIdx k) g tu = couponOutL ρ k g tu)
    (φK : (routeLetters X).K.K →+* (routeLetters X).K.K)
    (hφ : ∀ x, (routeLetters X).K.complexEmbedding (φK x) = (routeLetters X).K.complexEmbedding x)
    (hexp : ∀ x, CExpr.expandVars 𝐗 (EvenDatumCore.routeWordsC (routeCutsOf X) (st x)) (𝐞 (st x)) =
      CExpr.expandVars 𝐗 (𝕎 x).ws (𝕎 x).c)
    (hliveA : ∀ ξ Y, RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (fun k ρ => (𝐂.datum 𝐟 𝐜).LiftNatural
      (routeTD_laws X (routeTyping X))
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ ((routeLiftedU 𝐂 𝐟 𝐜
        (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X)))
        (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ρ k) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗
        (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y → ∀ ℓ,
      (𝐂.datum 𝐟 𝐜).LiftConsistentNode (routeTD_laws X (routeTyping X)) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ
          ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X))) (routeMat 𝐂₀ 𝐟 𝐜)
          (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) 1 (e₀f ξ) ℓ →
        Agrees (textLabelCode (routeTDatum X)) hrL (e₀f ξ) ℓ (psf ξ) Y →
        twRecord (𝐂.datum 𝐟 𝐜) (routeTD_laws X (routeTyping X)) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeMat 𝐂₀ 𝐟
        𝐜) (routeTwist X (routeTyping X)) (routeReaders X)
            ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).liftedReader (routeReaders X) (routeTD_readerCount_lifted X
            (routeTyping X) _ _ (routePerm X))) (e₀f ξ) ℓ ≠ 0 →
          Agrees (textLabelCode (routeTDatum X)) hrL (e₀f ξ) ℓ (wordCoords (eraseDecorated (𝐏𝐟 ξ)) 𝐗 (𝐰𝐩𝐟 ξ) (𝐜𝐟 ξ))
            (oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗.letterOf tl (𝐏𝐟 ξ))
                (rwDT 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
                (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 loT
                un hcountU (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) Y))
              (rwOr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
              (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗
              hreaders₀ (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐓𝐦𝐟 ξ) (𝐖𝐨𝐟 ξ) (𝐰𝐩𝐟 ξ) Y) (𝐜𝐟 ξ) 0)) :
    RouteWitnessParts X st :=
  RouteWitnessParts.ofFam X st (hq₀ := hq₀) (hrd := hrd) (hrL := hrL) (M := M) (hML := hML) (hcol := hcol)
    (hrow := hrow) (op := op) (hop := hop) (couponOutL := couponOutL) (carries := carries) (island := island) (tl := tl)
    (loT := loT) (un := un) (hun := hun) (hunlo := hunlo) (hcountU := hcountU) (hreaders₀ := hreaders₀) (Pf := 𝐏𝐟)
    (cf := 𝐜𝐟) (mkf := 𝐦𝐤𝐟) (Tmf := 𝐓𝐦𝐟) (Wsf := 𝐖𝐬𝐟) (Wof := 𝐖𝐨𝐟) (wpf := 𝐰𝐩𝐟) (D₀f := 𝐃₀𝐟) (e₀f := e₀f) (psf := psf)
    (hEf := hEf) (hlo := hlo) (hdual := hdual) (hmate := hmate) (laws₀ := laws₀) (hcount := hcount) (hfam := hfam)
    (hmal := hmal) (hwp := fun _ => rfl) (hcoK := hcoK) (hocc := 𝐨𝐜𝐜) (Hout := Hout) (Qw := 𝐐𝐰) (B := B)
    (refOff := 𝐫𝐎𝐟𝐟) (htvY := 𝐭𝐯𝐘) (hrailY := 𝐫𝐚𝐢𝐥𝐘) (hfitY := 𝐟𝐢𝐭𝐘) (harity := harity) (WL := WL) (hsize := hsize)
    (r₀ := r₀) (nzr := nzr) (hqr := hqr) (dfl := dfl) (E := E) (A' := A') (eE := eE) (eA := eA) (FI := FI)
    (couponLetters := couponLetters) (couponOutLM := couponOutLM) (hco := hco) (φK := φK) (hφ := hφ) (hexp := hexp)
    (hliveA := hliveA)

end Route

end SymPlGH.Record.Direct
