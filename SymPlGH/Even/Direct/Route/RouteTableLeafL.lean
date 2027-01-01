module

public import SymPlGH.Even.Direct.Route.RouteTableFlowByKind
public import SymPlGH.Even.Direct.Lifted.LiftedTableLeaf
public import SymPlGH.Even.Direct.Lifted.LiftedTableLeafCompat
public import SymPlGH.Even.Direct.Lifted.LiftedTableLeafValue
public import SymPlGH.Even.Direct.Route.RouteOwnerEntries
public import SymPlGH.Even.Direct.Route.RouteLiftNatural
public import SymPlGH.Even.Direct.Route.RouteTypedClosure
public import SymPlGH.Even.Direct.Route.RouteTDParts
public import SymPlGH.Even.Direct.CupDiagDatum
public import SymPlGH.Even.Direct.LetterFitRouteTables
public import SymPlGH.Even.Direct.Route.RouteTablesFlow
public import SymPlGH.Even.Direct.Route.RouteStartsRead
public import SymPlGH.Even.Direct.Route.RouteDecoReads
public import SymPlGH.Even.Direct.Route.Notation

/-!
# The leaves of the owners of the route flow at their lifts

Lemmas 14.23, 14.34 and 14.37, read at the typed datum of the route (Lemma 14.24).

A leaf of an island core of an owner of the respelled terminal state of the route has as entry the enlarged leaf of
its shore on its target word, retyped along its source `[Aᵛ] Z [A]` (`coreAt`, `dlAtOf_eq`). The letters of the target
are old letters (`coreShapeAt_of_coreShapeOf`), so no rail letter and no summed letter. At every right lift its typed
image has the links of a typed leaf and is compatible on its diagonal (`typedLeafCast_linksCompat`, from
`leafFacts_typedLeaf` and `exprCompat_typedLeaf`); its value, the segments of the target each read by the four slots
of its passage (`leafTableVal`), is read by the typed oracle at the lifts of a leaf (`leafReads_dlEntry`), where the
members read it as `leafRead` does (`den_typedSelL_eq_denAtL`, `denAtL_leafTableVal`), its value typed by the typing of
the target (`typedSelLM_leafTableVal`). The four slots of the letter `j` then read the slot of the letter `j` of the
target, and of the letter `j + 1` of the source, the rails of the shore not moving the lifts (`posOf_leafRead`). So the
leaves of the owners flow at their lifts (`routeLeaf_flowL`), and the tables of list `1` of an owner flow at its lifts
(`routeOwner_tableFlowL_leaves`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## A typed leaf retyped along its source -/

section TypedLeafCast

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {s : Letter → Equiv.Perm V} {T : ReplayTable L.K} (H : RouteCoupons κ (T := T) C) {hTC : TypedCouponsOf TD s C}
  {I : (routeLifted TD f conj s).CouponImage (routeMat C f conj)}
  (hI : I.coupon = routeTypedCoupon (f := f) (conj := conj) hTC)
  (hpos : ∀ a, 0 < (TD.datum f conj).readerCount a) {laws : (TD.datum f conj).Laws}
  (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
  (readers : Fin (2 * κ.names.length) → ℕ)
  (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
  {rotIdx : Bool → Letter → Fin C.coupons}
  (rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)])
  (rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z])
  (hA : ∀ sh, T.L.strand sh ∈ κ.names) (hsA : ∀ sh, s (T.L.strand sh, true) = 1)
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K} (hB1 : B 1 = 1)
  (hcupN : ∀ b, RouteLiftNatural TD C f conj s laws B (datumCup (C.datum f conj) b))
  (hcapN : ∀ b, RouteLiftNatural TD C f conj s laws B (datumCap (C.datum f conj) b))
  (natural : ∀ sh z, RouteLiftNatural TD C f conj s laws B (C.tableCoupon f conj (rotIdx sh z)))
  (hdimT : ∀ a, 0 < (TD.datum f conj).letterDim a)
  (hddT : ∀ a, (TD.datum f conj).letterDim ((TD.datum f conj).dual a) = (TD.datum f conj).letterDim a)
  (hcountT : ∀ a, (TD.datum f conj).readerCount ((TD.datum f conj).dual a) = (TD.datum f conj).readerCount a)

set_option hygiene false in
local notation "𝔏𝔉" => leafFold (loD C f conj) (T.L.strand sh) (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh))
  (cupLR C f conj) (capLR C f conj) (capL C f conj (T.L.strand sh, false)) Z

include hI hfT hc hreaders hA hsA hB1 hcupN hcapN natural hdimT hddT hcountT in
/-- **A typed leaf retyped along its source has the links of a leaf and is compatible on its
diagonal** (Lemmas 14.23, 14.34 and 14.37): at every right lift, on a word of letters that are not
rail letters, the typed image of the
leaf of the left rail retyped along its input word has the origins `dlOrig` and the links `dlSteps`, and is compatible
at every consistent labelling whose four slots of the letter `j` read the position of the letter `j + 1` of the
input. -/
theorem typedLeafCast_linksCompat (sh : Bool) (Z : Word) {U : List (Fin (C.datum f conj).letters)}
    (hu : [loD C f conj (T.L.strand sh, true)] ++ (Z.map (loD C f conj) ++ [loD C f conj (T.L.strand sh, false)]) =
      U) (ρ : Equiv.Perm V) (h : Expr.Untwisted (routeLifted TD f conj s).σ (castSource hu 𝔏𝔉))
    (hZ : ∀ y ∈ Z, canonLetter κ.names y ∉ κ.railLetters) :
    EntryLinks laws (typedCouponOut TD f conj hpos) (typedCarries TD f conj H hTC)
        (LiftedLetters.typedImage I ρ (castSource hu 𝔏𝔉) h) (dlOrig Z.length) (dlSteps Z.length) ∧
      ∀ ℓ (σ : SelWord (TD.datum f conj)),
        σ.letters = (routeLifted TD f conj s).word U (leftLift (routeLifted TD f conj s).σ U ρ) →
        (TD.datum f conj).ConsistentNode laws (LiftedLetters.typedImage I ρ (castSource hu 𝔏𝔉) h) ℓ →
        (∀ j < Z.length, ∀ i < 4,
          (readVals (LiftedLetters.typedImage I ρ (castSource hu 𝔏𝔉) h) ℓ).getD (4 * j + i) 0 =
            (TD.datum f conj).posOf σ (j + 1)) →
        ExprCompat laws (typedCouponOut TD f conj hpos) (typedCarries TD f conj H hTC)
          (LiftedLetters.typedImage I ρ (castSource hu 𝔏𝔉) h) ℓ σ := by
  subst hu
  refine ⟨?_, fun ℓ σ hσ hcn hv => exprCompat_typedLeaf H hI hpos hfT hc readers hreaders rotIn rotOut hA hsA hB1
    natural hdimT hddT hcountT sh Z ρ h hZ ℓ σ hσ hcn fun j hj i hi =>
      hv j (hj.trans_eq (by rw [LiftedLetters.length_word]; exact List.length_map _)) i hi⟩
  have hR : (readSlots 𝔏𝔉).length = 4 * (Z.map (loD C f conj)).length := by
    rw [List.length_map]
    exact length_readSlots_leafFold (lo := loD C f conj) (A := T.L.strand sh)
      (rot := rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh))
      (cupC := fun b => letterCupOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) b)
      (capC := fun b => letterCapOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) b)
      (fun b => readSlots_letterCupOf _ _ b) (fun b => readSlots_letterCapOf _ _ b) (fun z => readSlots_rotC z) _
      (readSlots_letterCapOf _ _ _) Z
  exact entryLinks_typedOfLeafFacts I ρ _ h
    (leafFacts_typedLeaf H hI hpos hfT hc readers hreaders rotIn rotOut hA hsA hB1 hcupN hcapN natural sh Z ρ h hZ)
    hR (length_singleton_append_singleton _ _ _) Z.length (List.length_map _)

end TypedLeafCast

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (I : (routeTL X).CouponImage (routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)))
  (hI : I.coupon = routeTypedCoupon (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
    (routeTypedCouponsOf X (routeTyping X)))
  {hreaders : ∀ l a, (routeTDatum X).readerCount ((routeTL X).lo l a) = (routeRd X).readerCount a}
  (tl : Letter → Equiv.Perm (ClassVariant D DL DR C) → Letter) (loT : Letter → Fin (routeTDatum X).letters)
  {A : Equiv.Perm (ClassVariant D DL DR C) → Matrix (routeTDatum X).Reg (routeTDatum X).Reg (routeLetters X).K.K}
  {act : Equiv.Perm (ClassVariant D DL DR C) → (routeTDatum X).Perms → (routeTDatum X).Perms}
  {τ : Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (Σ s, Fin ((routeTDatum X).slots s))}
  (hτ : SlotTwist (routeTL X) A act (routeRd X).readerCount hreaders τ)
  (pv : ℕ → (routeTDatum X).Perms ⋊[actHom hτ.act hτ.mul] Equiv.Perm (ClassVariant D DL DR C))
  (D₀ : DecoReading (routeRd X)) (untyped : Fin (routeTDatum X).letters → Fin (routeRd X).letters)
  (hcount : ∀ a, (routeRd X).readerCount (untyped a) = (routeTDatum X).readerCount a)
  (κ : ℕ → Equiv.Perm (ClassVariant D DL DR C)) (st : ℕ × ℕ → Equiv.Perm (ClassVariant D DL DR C) × Fin (routeRd
      X).letters)
  {d : ℕ} (code : (routeTDatum X).Perms ↪ Fin d) (hr : ∀ a, (routeTDatum X).readerCount a ≤ d)
  (inProgram outP : CExpr (routeRd X).signature → Equiv.Perm (ClassVariant D DL DR C))
  (wp : CExpr (routeRd X).signature → List ℕ)
  (letterCup : ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a,
    (routeEx X).letterOf (dualLetter a)])
  (couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin (routeRd X).signature.coupons → (routeTDatum X).Perms →
    TSel (routeRd X).readerCount → TSel (routeRd X).readerCount)
  (carries : Fin (routeRd X).signature.coupons → Bool) (sm : Fin (routeRd X).letters → Bool)
  (ev : AccTerm → (routeTDatum X).Perms ⋊[actHom hτ.act hτ.mul] Equiv.Perm (ClassVariant D DL DR C))
  (hpos : ∀ a, 0 < (routeRd X).readerCount a) (hposT : ∀ a, 0 < (routeTDatum X).readerCount a)

open scoped Notation.𝒲 Notation.calP Notation.𝓡𝓐 Notation.𝓢 Notation.𝓒 Notation.𝓜_𝓡_etc Notation.𝒸𝓌 Notation.𝒸𝓋 Notation.𝓣𝓥
  Notation.𝔩𝔦𝔫𝔢_𝔩₀_etc
set_option hygiene false in
local notation "𝔚𝔰" => portWordAt 𝒲 (𝓡𝓐 s, false)
set_option hygiene false in
local notation "𝔚𝔱" => portWordAt 𝒲 (𝓡𝓐 t, false)
open scoped Notation.𝔪_𝔩𝔬
set_option hygiene false in
local notation "𝔤" => fun (σ : ℕ × Bool × Bool × ℕ) => (routeEx X).letterOf (segDecoLetter 𝒫 σ).1
set_option hygiene false in
local notation "𝔩𝔞𝔪" => fun j => (𝓡).after 𝔩𝔬 (((𝓢 (𝓡𝓐 t)).take j).map 𝔤)

/-- The typed letters of the route have positive dimension. -/
theorem routeTDatum_dim_pos (a : Fin (routeTDatum X).letters) : 0 < (routeTDatum X).letterDim a :=
  routeTD_dim_pos X (routeTyping X) (nameOf a)

/-- A typed letter of the route and its dual have one dimension. -/
theorem routeTDatum_dim_dual (a : Fin (routeTDatum X).letters) :
    (routeTDatum X).letterDim ((routeTDatum X).dual a) = (routeTDatum X).letterDim a :=
  (routeTD X (routeTyping X)).dim_dual a

/-- A typed letter of the route and its dual have one number of readers. -/
theorem routeTDatum_readerCount_dual (a : Fin (routeTDatum X).letters) :
    (routeTDatum X).readerCount ((routeTDatum X).dual a) = (routeTDatum X).readerCount a :=
  congrArg (routeTDatum X).slots ((routeTD X (routeTyping X)).letterSort_dual a).symm

include hI in
/-- **A leaf of an owner of the route flows at its lift** (Lemmas 14.23, 14.24, 14.34 and 14.37): at a leaf coupon of an
island core of an owner of the respelled terminal state, with the creators of its target,
the members of its source those of the source segments and every segment of the target typed under its member from the
left lift of the target, the old letters off the summed letters, the turn coordinates of the tables their reader slots
and the output permutations those of the words. -/
theorem routeLeaf_flowL {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (ITD : TDInputs (routeTL X) (routeEx X).letterOf tl loT hτ pv D₀ untyped 𝒫 κ st) (hDL : (𝓡).DualLaw)
    (hU : ∀ l u w (e : OExpr (routeRd X).signature (u.map (routeEx X).letterOf) (w.map (routeEx X).letterOf)),
      (routeEx X).table l u w = some e → Expr.Untwisted (routeTL X).σ e)
    (hco : ∀ ρ k g (tu : TSel (routeRd X).readerCount), TSel.letters tu = (routeRd X).signature.input k →
      𝓣𝓒 (I.coupon ρ k) g ((routeTL X).selWord (routeRd X).readerCount hreaders tu
        (leftLift (routeTL X).σ ((routeRd X).signature.input k) ρ)) =
      (routeTL X).selWord (routeRd X).readerCount hreaders (couponOutL ρ k g tu)
        (leftLift (routeTL X).σ ((routeRd X).signature.output k) ρ))
    (couponLettersL : ∀ ρ k g (tu : TSel (routeRd X).readerCount), TSel.letters tu = (routeRd X).signature.input k →
      TSel.letters (couponOutL ρ k g tu) = (routeRd X).signature.output k)
    (hout : ∀ c, outP c = wordPerm (routeTL X).σ (outLettersC (routeEx X) 𝒲 c))
    (hwp : ∀ l (s t : ℕ × Bool) (e : OExpr (routeRd X).signature ((portWordAt 𝒲 s).map (routeEx X).letterOf)
      ((portWordAt 𝒲 t).map (routeEx X).letterOf)), (routeEx X).table l (portWordAt 𝒲 s) (portWordAt 𝒲 t) = some e →
      wp (.table l s t) = readSlots e)
    (hsm : ∀ y : Letter, y.1 ∈ (routeTable X (routeTyping X)).oldLetters → sm ((routeEx X).letterOf y) = false)
    {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {recipe : Recipe} (hrc : v.1 = .inr recipe)
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) (l s t offW offV : ℕ) (ms : List AccTerm) (b : Bool)
    (hk : routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel l = some (.dl b))
    (hmem : (l, s, t) ∈ recipeTriples recipe) (hL : (routeTableSide X).NT.listOne l = true)
    (hC : CreatorsAt (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 𝓢 𝓜 (𝒸𝓌 v) (𝒸𝓋 v) (.coupon l s t) offW offV)
    (hms : ms.map ev = ((𝓢 (𝓡𝓐 s)).map 𝓜).map ev)
    (hty : ∀ i < (𝓢 (𝓡𝓐 t)).length, SegTyped (routeTL X) (routeEx X).letterOf st (fun h => (pv h).right) 𝒫
      (segPairs (𝓢 (𝓡𝓐 t))) (leftLift (routeTL X).σ (((𝒲).word (𝓡𝓐 t)).map (routeEx X).letterOf) ρ) i
      (ev (((𝓢 (𝓡𝓐 t)).map 𝓜).getD i .one)).right) :
    (𝓕 v) ρ (.coupon l s t) offW offV ms := by
  intro l' s' t' heq _
  injection heq with e1 e2 e3
  subst e1 e2 e3
  have hcoreTr : routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
      (routeTable X (routeTyping X)).transportLabel = none :=
    routeCoreOf_islandLabel_none (routeTable X (routeTyping X)).transportLabel_not_mem_islandLabels
  have htl : l ≠ (routeTable X (routeTyping X)).transportLabel := fun h => by rw [h, hcoreTr] at hk; cases hk
  obtain ⟨hs, ht⟩ := recipeTriples_addresses recipe _ hmem
  have h1 : 𝔚𝔰 = (respellState p).1.1.word s := routeDeco_word X hv hrc hs
  have h2 : 𝔚𝔱 = (respellState p).1.1.word t := routeDeco_word X hv hrc ht
  have hex : ∃ e, (routeEx X).table l 𝔚𝔰 𝔚𝔱 = some e := by
    rw [h1, h2]
    exact routeTableSide_entries_respell X hT hprobes typed v hv recipe hrc _ hmem hL
  obtain ⟨e, he⟩ := hex
  -- the segments of the leaf
  have laws' := routeDeco_laws X hT hprobes typed hlabels hLC
  obtain ⟨hW, -, -⟩ := laws'.owners v hv recipe hrc
  have hws : ∀ a, ((𝒫).word a).map Prod.fst = (𝒲).word a := fun a => word_eraseDecorated _ a
  have hshape := routeOwnerTables_shape X hT hprobes typed hlabels hLC v hv recipe hrc _ hmem hL
  obtain ⟨ρ₀, ρ₁, hss₀⟩ := hshape.leaf htl b hk
  have hss : 𝓢 (𝓡𝓐 s) = ρ₀ :: (𝓢 (𝓡𝓐 t) ++ [ρ₁]) := hss₀
  have hlen1 : ∀ σ ∈ 𝓢 (𝓡𝓐 s) ++ 𝓢 (𝓡𝓐 t), (𝒫).len σ.1 = 1 := by
    intro σ hσ
    have h := hshape.segOne σ hσ
    unfold segWidth at h
    rw [← h, ← hws, List.length_map]
    rfl
  have hs1 : ∀ σ ∈ 𝓢 (𝓡𝓐 s), (𝒫).len σ.1 = 1 := fun σ hσ => hlen1 σ (List.mem_append_left _ hσ)
  have ht1 : ∀ σ ∈ 𝓢 (𝓡𝓐 t), (𝒫).len σ.1 = 1 := fun σ hσ => hlen1 σ (List.mem_append_right _ hσ)
  have hPs : segDecoWord 𝒫 (𝓢 (𝓡𝓐 s)) = (𝒫).word (𝓡𝓐 s) := wordsOK_atom recipe hW s hs
  have hPt : segDecoWord 𝒫 (𝓢 (𝓡𝓐 t)) = (𝒫).word (𝓡𝓐 t) := wordsOK_atom recipe hW t ht
  have hWs : (𝓢 (𝓡𝓐 s)).map (fun σ => (segDecoLetter 𝒫 σ).1) = 𝔚𝔰 := by
    have e := congrArg (List.map Prod.fst) ((segDecoWord_of_single hs1).symm.trans hPs)
    rw [List.map_map] at e
    exact e.trans (hws _)
  have hWt : (𝓢 (𝓡𝓐 t)).map (fun σ => (segDecoLetter 𝒫 σ).1) = 𝔚𝔱 := by
    have e := congrArg (List.map Prod.fst) ((segDecoWord_of_single ht1).symm.trans hPt)
    rw [List.map_map] at e
    exact e.trans (hws _)
  -- the entry: the enlarged leaf of the shore on the target word
  have hte : (routeTableSide X).table l 𝔚𝔰 𝔚𝔱 = some e := he
  rw [routeTableSide_table, RouteCoupons.routeCoreTable_of_some _ _ _ _ _ _ _ _ _ _ _ _ hk] at hte
  simp only [RouteCoupons.coreAt] at hte
  split_ifs at hte with hh
  obtain ⟨e₀, he₀, hee⟩ := Option.map_eq_some_iff.mp hte
  obtain ⟨-, rfl⟩ := dlAtOf_eq he₀
  have hLR : LeafReads (routeTL X) (routeEx X).letterOf e 𝔚𝔱 := by
    rw [← hee]
    exact leafReads_castSource (routeTL X) _ _ (leafReads_dlEntry (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeTL X) (routeTable X (routeTyping X)) b (routeRotIdx X (routeTyping X) b)
      (route_rot_in X (routeTyping X) b) (route_rot_out X (routeTyping X) b) (routeTL_mate_lo X) (routeTL_strand X b true)
      (routeTL_strand X b false) 𝔚𝔱)
  have hu : [loD (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      ((routeTable X (routeTyping X)).L.strand b, true)] ++ ((𝔚𝔱).map (loD (routeDatumAt X (routeTyping X))
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) ++
      [loD (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        ((routeTable X (routeTyping X)).L.strand b, false)]) =
      (𝔚𝔰).map (loD (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)) := by
    rw [hh]
    simp
  have heq0 : e = castSource hu (leafFold (loD (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) ((routeTable X (routeTyping X)).L.strand b)
      (rotC (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (routeTable X (routeTyping X)) b (routeRotIdx X (routeTyping X) b) (route_rot_in X (routeTyping X) b)
        (route_rot_out X (routeTyping X) b))
      (cupLR (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
      (capLR (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
      (capL (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        ((routeTable X (routeTyping X)).L.strand b, false)) 𝔚𝔱) := by
    rw [← hee]
    exact castSource_castSource' _ _ _
  -- the letters of the target are old letters, no rail letter and no summed letter
  have typed' := MacroState.routeTyped_respell (routeTable X (routeTyping X)) (routeTyping X) hT.wellFormed typed
  have hold : ∀ y ∈ 𝔚𝔱, y.1 ∈ (routeTable X (routeTyping X)).oldLetters := by
    intro y hy
    rw [h2] at hy
    obtain ⟨hl', hkm⟩ := routeCoreOf_mem hk
    obtain ⟨s', hs'⟩ := coreLabel_mem_islandLabels hkm
    have hsh := (typed'.2.2.2 v hv recipe hrc (l, s, t) hmem).2.2.2.1 s' (hl' ▸ hs')
    obtain ⟨Z, holdZ, hZ⟩ := coreShapeAt_of_coreShapeOf (routeCoreNodup X (routeTyping X)) hk hsh
    simp only [IslandShape.source, IslandShape.target, Prod.mk.injEq] at hZ
    rw [hZ.2] at hy
    exact holdZ y hy
  have hZ : ∀ y ∈ 𝔚𝔱, canonLetter (routeKeyData X (routeTyping X)).names y ∉
      (routeKeyData X (routeTyping X)).railLetters := by
    intro y hy
    have hyo := hold y hy
    have e : canonLetter (routeKeyData X (routeTyping X)).names y = y := by
      show (canonName (routeKeyData X (routeTyping X)).names y.1, y.2) = y
      rw [canonName_of_mem (routeNames_old X (routeTyping X) _ hyo)]
    rw [e, mem_routeRailLetters]
    rintro (h | h)
    · have h' : (routeTable X (routeTyping X)).L.strandL ∈ (routeTable X (routeTyping X)).oldLetters := h ▸ hyo
      exact ReplayTable.strand_not_old (routeTable X (routeTyping X)) false h'
    · have h' : (routeTable X (routeTyping X)).L.strandR ∈ (routeTable X (routeTyping X)).oldLetters := h ▸ hyo
      exact ReplayTable.strand_not_old (routeTable X (routeTyping X)) true h'
  -- the value: the segments of the target read at the lifts of a leaf
  have hmo : (𝒸𝓌 v) (offW + inWords (routeTableSide X).NT 𝒲 l (𝓡𝓐 s) (𝓡𝓐 t)) = 𝔪 :=
    cw_coupon_of_creatorsAt 𝒲 (routeTableSide X).NT 𝓡𝓐 𝓒 𝓢 _ _ _ hL hC
  have hval0 : (𝓣𝓥 v) l (𝓡𝓐 s) (𝓡𝓐 t) ms ((𝒸𝓌 v) (offW + inWords (routeTableSide X).NT 𝒲 l (𝓡𝓐 s) (𝓡𝓐 t))) =
      some (leafTableVal (𝓢 (𝓡𝓐 t)) 𝔪) := by
    rw [routeTabVOf_dl (R := routeRd X) hpos (routeEx X) _ _ _ _ _ _ (respellState p) v htl hk, hmo]
  have hlm : (𝓢 (𝓡𝓐 t)).length = (𝔪).length := by rw [List.length_map]
  have hlme : (𝓢 (𝓡𝓐 t)).length = ((𝔪).map ev).length := by rw [List.length_map, List.length_map]
  have hE : CExpr.expandVars (routeEx X) 𝒲 (.table l (𝓡𝓐 s, false) (𝓡𝓐 t, false)) = some (⟨_, _, e⟩, []) := by
    simp only [CExpr.expandVars, he, Option.map_some]
  have hπ : (𝔚𝔱).map (fun y => (routeTL X).σ ((routeEx X).letterOf y)) =
      (𝓢 (𝓡𝓐 t)).map fun σ => (routeTL X).σ ((routeEx X).letterOf (segDecoLetter 𝒫 σ).1) := by
    rw [← hWt, List.map_map]
    rfl
  have hls : nodeSlotLifts (routeTL X) (routeEx X) 𝒲 wp ρ (.table l (𝓡𝓐 s, false) (𝓡𝓐 t, false)) =
      leafLiftsL 𝔩𝔬 ((𝓢 (𝓡𝓐 t)).map fun σ => (routeTL X).σ ((routeEx X).letterOf (segDecoLetter 𝒫 σ).1)) := by
    rw [nodeSlotLifts_eq_readLifts hE (hwp _ _ _ e he), hLR.1 ρ, hπ]
  have hgetm : ∀ j < (𝓢 (𝓡𝓐 t)).length, ((𝔪).map ev).getD j 1 = ev (𝓜 ((𝓢 (𝓡𝓐 t)).getD j default)) := by
    intro j hj
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_map]; exact hj), List.getElem_map,
      List.getElem_map, List.getD_eq_getElem _ _ hj]
  have htyLM : TypedSelLM hτ st pv 𝒫 (lo := (routeEx X).letterOf) (leafTableVal (𝓢 (𝓡𝓐 t)) ((𝔪).map ev))
      (leafLiftsL 𝔩𝔬 ((𝓢 (𝓡𝓐 t)).map fun σ => (routeTL X).σ ((routeEx X).letterOf (segDecoLetter 𝒫 σ).1))) :=
    typedSelLM_leafTableVal hτ st pv 𝒫 ITD.mate _ _ _ ht1 hlme fun j hj => by
      have h := hty j hj
      rw [hgetm j hj]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
        ← List.getD_eq_getElem _ default hj] at h
      exact h
  have hV : (𝓦) ρ (.table l (𝓡𝓐 s, false) (𝓡𝓐 t, false)) ((leafTableVal (R := routeRd X) (𝓢 (𝓡𝓐 t)) 𝔪).map ev) =
      (𝓡).leafRead 𝒫 𝔩𝔞𝔪 (𝓢 (𝓡𝓐 t)) ((𝔪).map ev) := by
    refine Eq.trans ?_ (denAtL_leafTableVal (routeTL X) (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount 𝒫 κ _ _ _
      ht1 hlme)
    rw [map_leafTableVal]
    show DecoSel.den (typedDecoProgram (routeTL X) (routeEx X).letterOf tl 𝒫)
      (tdReading D₀ loT untyped hcount (fun h => (pv h).left) 𝒫 act κ)
      (typedSelL (routeTL X) (routeEx X).letterOf hreaders 𝒫
        ((leafTableVal (R := routeRd X) (𝓢 (𝓡𝓐 t)) ((𝔪).map ev)).map fun x => x.left)
        (nodeSlotLifts (routeTL X) (routeEx X) 𝒲 wp ρ (.table l (𝓡𝓐 s, false) (𝓡𝓐 t, false)))) = _
    rw [hls]
    exact den_typedSelL_eq_denAtL (routeTL X) (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount 𝒫 κ st ITD _ _
      (noDupRef_leafTableVal _ _) htyLM
  have htv : tableValL 𝒲 (routeTableSide X).NT 𝓡𝓐 (𝒸𝓌 v) (𝓣𝓥 v) 𝓡 𝓦 ev ρ l s t offW ms =
      (𝓡).leafRead 𝒫 𝔩𝔞𝔪 (𝓢 (𝓡𝓐 t)) ((𝔪).map ev) := by
    unfold tableValL
    erw [hval0]
    exact hV
  have hzl : SelWord.letters ((𝓡).leafRead 𝒫 𝔩𝔞𝔪 (𝓢 (𝓡𝓐 t)) ((𝔪).map ev)) =
      Expr.readLetters (LiftedLetters.typedImage I ρ e (hU _ _ _ e he)) := by
    refine (letters_leafRead (routeTL X) (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount 𝒫 κ ITD.lo_tl _ _ _
      hlme).trans (Eq.trans ?_ (readLetters_typedImage I ρ e (hU _ _ _ e he)).symm)
    erw [hLR.1 ρ, hLR.2]
    rw [hπ, hWt]
  have hsel : ∀ (z : SelWord (routeTDatum X)) (k : ℕ),
      ((selTurns hr z).map Fin.val).getD k 0 = (routeTDatum X).posOf z k := by
    intro z k
    simp [selTurns, RecordDatum.posOf, List.getD_eq_getElem?_getD, Function.comp_def]
  have hkey : ∀ (l₁ l₂ : Equiv.Perm (ClassVariant D DL DR C)) (x₁ x₂ : (𝓡).M) (d₁ d₂ : DecoLetter), l₁ = l₂ →
      x₁ = x₂ → d₁ = d₂ → (((𝓡).sel l₁ x₁ d₁).2 : ℕ) = ((𝓡).sel l₂ x₂ d₂).2 := by
    rintro _ _ _ _ _ _ rfl rfl rfl
    rfl
  -- the slots of the value, the target and the source
  have hposZ : ∀ j < (𝓢 (𝓡𝓐 t)).length, ∀ i < 4,
      (routeTDatum X).posOf ((𝓡).leafRead 𝒫 𝔩𝔞𝔪 (𝓢 (𝓡𝓐 t)) ((𝔪).map ev)) (4 * j + i) =
        ((𝓡).sel ((𝓡).after 𝔩𝔬 (((𝓢 (𝓡𝓐 t)).take j).map 𝔤)) (((𝔪).map ev).getD j 1)
          (segDecoLetter 𝒫 ((𝓢 (𝓡𝓐 t)).getD j default))).2 :=
    fun j hj i hi => MemberReading.posOf_leafRead (𝓡) hDL 𝒫 𝔩𝔞𝔪 (𝓢 (𝓡𝓐 t)) ((𝔪).map ev) hlme hj hi
  have hposB : ∀ j < (𝓢 (𝓡𝓐 t)).length,
      (routeTDatum X).posOf ((𝓡).den 𝒫 𝔩𝔬 ((segSel (R := routeRd X) (𝓢 (𝓡𝓐 t)) 𝔪).map ev)) j =
        ((𝓡).sel ((𝓡).after 𝔩𝔬 (((𝓢 (𝓡𝓐 t)).take j).map 𝔤)) (((𝔪).map ev).getD j 1)
          (segDecoLetter 𝒫 ((𝓢 (𝓡𝓐 t)).getD j default))).2 := by
    intro j hj
    have hw : ((segDecoWord 𝒫 ((𝓢 (𝓡𝓐 t)).take j)).map Prod.fst).map (routeEx X).letterOf =
        ((𝓢 (𝓡𝓐 t)).take j).map 𝔤 := by
      rw [segDecoWord_of_single (fun σ hσ => ht1 σ (List.mem_of_mem_take hσ)), List.map_map, List.map_map]
      rfl
    have hm : ev ((𝔪).getD j .one) = ((𝔪).map ev).getD j 1 := by
      rw [hgetm j hj, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
        List.getD_eq_getElem _ _ hj]
    exact (MemberReading.posOf_den_segSel_of_single (𝓡) 𝒫 ev 𝔩𝔬 (𝓢 (𝓡𝓐 t)) 𝔪 ht1 hlm hj).trans
      (hkey _ _ _ _ _ _ (congrArg (fun w => ((𝓡).after 𝔩𝔬 w : Equiv.Perm (ClassVariant D DL DR C))) hw) hm rfl)
  have hA1 : (routeTL X).σ ((routeEx X).letterOf ((routeTable X (routeTyping X)).L.strand b, true)) = 1 :=
    routeTL_strand X b true
  have hA0 : (routeTL X).σ ((routeEx X).letterOf ((routeTable X (routeTyping X)).L.strand b, false)) = 1 :=
    routeTL_strand X b false
  have hlA : (leftLift (routeTL X).σ ((𝔚𝔰).map (routeEx X).letterOf) ρ : Equiv.Perm (ClassVariant D DL DR C)) =
      𝔩𝔬 := by
    simp only [leftLift]
    rw [hh]
    simp only [List.map_append, List.map_cons, List.map_nil, wordPerm_append, wordPerm_cons, wordPerm_nil, hA1, hA0,
      one_mul, mul_one]
  have h0 : (segDecoLetter 𝒫 ρ₀).1 = ((routeTable X (routeTyping X)).L.strand b, true) := by
    have e := hWs
    rw [hss, hh] at e
    simp only [List.map_cons, List.singleton_append, List.cons.injEq] at e
    exact e.1
  have hmsl : ms.length = (𝓢 (𝓡𝓐 s)).length := by
    have e := congrArg List.length hms
    simpa using e
  have hposA : ∀ j < (𝓢 (𝓡𝓐 t)).length,
      (routeTDatum X).posOf ((𝓡).den 𝒫 (leftLift (routeTL X).σ ((𝔚𝔰).map (routeEx X).letterOf) ρ :
        Equiv.Perm (ClassVariant D DL DR C)) ((segSel (R := routeRd X) (𝓢 (𝓡𝓐 s)) ms).map ev)) (j + 1) =
        ((𝓡).sel ((𝓡).after 𝔩𝔬 (((𝓢 (𝓡𝓐 t)).take j).map 𝔤)) (((𝔪).map ev).getD j 1)
          (segDecoLetter 𝒫 ((𝓢 (𝓡𝓐 t)).getD j default))).2 := by
    intro j hj
    have hj1 : j + 1 < (𝓢 (𝓡𝓐 s)).length := by rw [hss]; simp; omega
    have eA : ((𝓡).after (leftLift (routeTL X).σ ((𝔚𝔰).map (routeEx X).letterOf) ρ :
        Equiv.Perm (ClassVariant D DL DR C)) (((segDecoWord 𝒫 ((𝓢 (𝓡𝓐 s)).take (j + 1))).map Prod.fst).map
          (routeEx X).letterOf) : Equiv.Perm (ClassVariant D DL DR C)) =
        (𝓡).after 𝔩𝔬 (((𝓢 (𝓡𝓐 t)).take j).map 𝔤) := by
      refine (after_rdTD (routeTL X) (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount 𝒫 κ _ _).trans
        (Eq.trans ?_ (after_rdTD (routeTL X) (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount 𝒫 κ _ _).symm)
      rw [hlA, segDecoWord_of_single (fun σ hσ => hs1 σ (List.mem_of_mem_take hσ)), List.map_map, List.map_map, hss,
        List.take_succ_cons, List.take_append_of_le_length (by omega), List.map_cons, wordPerm_cons]
      simp only [Function.comp_apply, h0, hA1, mul_one]
      rfl
    have eM : ev (ms.getD (j + 1) .one) = ((𝔪).map ev).getD j 1 := by
      have hj' : j + 1 < ms.length := by rw [hmsl]; exact hj1
      have e := List.getElem_of_eq hms (by rw [List.length_map]; exact hj')
      simp only [List.getElem_map] at e
      rw [List.getD_eq_getElem _ _ hj', e, hgetm j hj]
      congr 2
      rw [List.getD_eq_getElem _ _ hj]
      simp only [hss, List.getElem_cons_succ]
      rw [List.getElem_append_left hj]
    have eD : (𝓢 (𝓡𝓐 s)).getD (j + 1) default = (𝓢 (𝓡𝓐 t)).getD j default := by
      rw [hss, List.getD_cons_succ, List.getD_append _ _ _ _ hj]
    exact (MemberReading.posOf_den_segSel_of_single (𝓡) 𝒫 ev _ (𝓢 (𝓡𝓐 s)) ms hs1 hmsl.symm hj1).trans
      (hkey _ _ _ _ _ _ eA eM (congrArg (segDecoLetter 𝒫) eD))
  -- the target and the source
  have hpl : ∀ q : ℕ × Bool, (permLift (outP (.identity q)) (permLift (rowPermL outP id []) ρ) :
      Equiv.Perm (ClassVariant D DL DR C)) =
      leftLift (routeTL X).σ ((portWordAt 𝒲 q).map (routeEx X).letterOf) ρ := by
    intro q
    rw [hout]
    simp [permLift, rowPermL, leftLift, outLettersC]
  have hAw : sideDenL 𝓡 𝒫 outP (fun (lam : Equiv.Perm (ClassVariant D DL DR C)) q =>
      (permLift (outP (.identity q)) lam : Equiv.Perm (ClassVariant D DL DR C))) 𝓢 ρ
      (srcPorts 𝓡𝓐 (.coupon l s t)) ms ev =
      (𝓡).den 𝒫 (leftLift (routeTL X).σ ((𝔚𝔰).map (routeEx X).letterOf) ρ : Equiv.Perm (ClassVariant D DL DR C))
        ((segSel (R := routeRd X) (𝓢 (𝓡𝓐 s)) ms).map ev) := by
    simp only [srcPorts, sideDenL, List.append_nil, portSegsAt, id, Bool.false_eq_true, ↓reduceIte]
    rw [hpl, List.take_of_length_le (by rw [hmsl])]
  have hBw : sideDenL 𝓡 𝒫 outP (fun (lam : Equiv.Perm (ClassVariant D DL DR C)) q =>
      (permLift (outP (.identity q)) lam : Equiv.Perm (ClassVariant D DL DR C))) 𝓢 ρ
      (tgtPorts 𝓡𝓐 (.coupon l s t))
      (memOut (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) (.coupon l s t) offW offV ms) ev =
      (𝓡).den 𝒫 𝔩𝔬 ((segSel (R := routeRd X) (𝓢 (𝓡𝓐 t)) 𝔪).map ev) := by
    simp only [tgtPorts, sideDenL, memOut, hL, List.append_nil, portSegsAt, id, Bool.false_eq_true, ↓reduceIte]
    rw [hmo, hpl, List.take_of_length_le (by simp)]
  have hsrcL : sideLetters (routeEx X) 𝒲 (srcPorts 𝓡𝓐 (.coupon l s t)) = (𝔚𝔰).map (routeEx X).letterOf := by
    simp [sideLetters, srcPorts]
  have htgtL : sideLetters (routeEx X) 𝒲 (tgtPorts 𝓡𝓐 (.coupon l s t)) = (𝔚𝔱).map (routeEx X).letterOf := by
    simp [sideLetters, tgtPorts]
  have hlenT : (𝓢 (𝓡𝓐 t)).length = (𝔚𝔱).length := by rw [← hWt, List.length_map]
  have hu' : (𝔚𝔰).map (routeEx X).letterOf = (routeEx X).letterOf ((routeTable X (routeTyping X)).L.strand b, true) ::
      ((𝔚𝔱).map (routeEx X).letterOf ++ [(routeEx X).letterOf ((routeTable X (routeTyping X)).L.strand b, false)]) := by
    rw [hh]
    simp
  have hun : ∀ a ∈ (𝔚𝔱).map (routeEx X).letterOf, sm a = false := by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
    exact hsm y (hold y hy)
  have hzt : ∀ z : SelWord (routeTDatum X), z.map (fun x => x.2.val) = (selTurns hr z).map Fin.val := by
    intro z
    simp [selTurns, Function.comp_def]
  erw [htv, hsrcL, htgtL]
  subst heq0
  obtain ⟨hlinks, hcompat⟩ := typedLeafCast_linksCompat (routeCouponsAt X (routeTyping X)) hI hposT
    (routeTD_rangeSection X (routeTyping X)) (routeLetters X).conj_emb (routeRd X).readerCount hreaders
    (route_rot_in X (routeTyping X)) (route_rot_out X (routeTyping X))
    (fun sh => (routeStrand_names X (routeTyping X) sh).1)
    (fun sh => tablePerm_of_not_old X (routeStrand_names X (routeTyping X) sh).2 true) (B := fun _ => 1)
    (laws := routeTD_laws X (routeTyping X)) rfl
    (routeLiftNatural_datumCup (tablePerm_dual D DL DR C X.fixed X.finite) rfl
      (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)))
    (routeLiftNatural_datumCap (tablePerm_dual D DL DR C X.fixed X.finite) rfl
      (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)))
    (routeTD_rot_liftNatural X (routeTyping X) rfl (routeDatum_rangeSection X (routeTyping X))
      (routeTD_rangeSection X (routeTyping X)))
    (routeTDatum_dim_pos X) (routeTDatum_dim_dual X) (routeTDatum_readerCount_dual X) b 𝔚𝔱 hu ρ (hU _ _ _ _ he) hZ
  refine flowAtL_liftTab_leaf (routeTL X) I (routeTD_laws X (routeTyping X)) hreaders act code (routeEx X) 𝒲
    (fun _ => false) 𝓣𝓒 𝓣𝓚 couponOutL letterCup carries inProgram outP sm hco couponLettersL l _ _ rfl he
    (hU _ _ _ _ he) ρ [] _ _ _ _ _ hu' hun hlinks hcompat _ hzl (hzt _) ?_ ?_ ?_
  · intro j hj i hi
    erw [hAw]
    have hj' : j < (𝓢 (𝓡𝓐 t)).length := by rw [hlenT]; exact hj
    exact (hsel _ _).trans ((hposZ j hj' i hi).trans (hposA j hj').symm)
  · erw [hBw]
    rw [(𝓡).length_den_segSel_reading 𝒫 𝔩𝔬 _ _ ev hlm, length_segDecoWord_of_single ht1, hlenT]
  · intro j hj
    erw [hBw, hAw]
    have hj' : j < (𝓢 (𝓡𝓐 t)).length := by rw [hlenT]; exact hj
    exact (hposB j hj').trans (hposA j hj').symm

include hI in
/-- **The tables of list `1` of an owner of the route flow at their lifts**
(Lemmas 14.24, 14.34 and 14.37): `routeOwner_tableFlowL_route` with its leaves flowing at their lifts
(`routeLeaf_flowL`), the letters off the rails of the catalogue being off the summed letters. -/
theorem routeOwner_tableFlowL_leaves {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshp : routeShapes X p) (hA : RouteAnchor X p)
    (ITD : TDInputs (routeTL X) (routeEx X).letterOf tl loT hτ pv D₀ untyped 𝒫 κ st) (hDL : (𝓡).DualLaw)
    (hU : ∀ l u w (e : OExpr (routeRd X).signature (u.map (routeEx X).letterOf) (w.map (routeEx X).letterOf)),
      (routeEx X).table l u w = some e → Expr.Untwisted (routeTL X).σ e)
    (hco : ∀ ρ k g (tu : TSel (routeRd X).readerCount), TSel.letters tu = (routeRd X).signature.input k →
      𝓣𝓒 (I.coupon ρ k) g ((routeTL X).selWord (routeRd X).readerCount hreaders tu
        (leftLift (routeTL X).σ ((routeRd X).signature.input k) ρ)) =
      (routeTL X).selWord (routeRd X).readerCount hreaders (couponOutL ρ k g tu)
        (leftLift (routeTL X).σ ((routeRd X).signature.output k) ρ))
    (couponLettersL : ∀ ρ k g (tu : TSel (routeRd X).readerCount), TSel.letters tu = (routeRd X).signature.input k →
      TSel.letters (couponOutL ρ k g tu) = (routeRd X).signature.output k)
    (hout : ∀ c, outP c = wordPerm (routeTL X).σ (outLettersC (routeEx X) 𝒲 c))
    (hwp : ∀ l (s t : ℕ × Bool) (e : OExpr (routeRd X).signature ((portWordAt 𝒲 s).map (routeEx X).letterOf)
      ((portWordAt 𝒲 t).map (routeEx X).letterOf)), (routeEx X).table l (portWordAt 𝒲 s) (portWordAt 𝒲 t) = some e →
      wp (.table l s t) = readSlots e)
    {lineT : Fin (routeTDatum X).letters → Bool}
    (gl : TypedGateLaws (R₀ := routeRd X) (routeTL X) (fun P => P ∈ 𝔩𝔢𝔤𝔰) (coreGood (routeTable X (routeTyping X)))
      lineT 𝔣 𝔡 (portNext (routeRd X) 𝔩𝔦𝔫𝔢 𝔩₀ 𝔩𝔢𝔤𝔰) 𝔤𝔞𝔱𝔢)
    (hrs : ∀ x, routeRail X x = true → sm ((routeEx X).letterOf x) = true)
    {carries₀ : Fin (routeRd X).signature.coupons → Bool} (hcar : ∀ ρ k, 𝓣𝓚 (I.coupon ρ k) = carries₀ k)
    (hwv : ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) l (s t : ℕ × Bool) (σ : DecoSel (routeRd X) (𝓡).M),
      ((𝓦) ρ (.table l s t) σ).length = (decoSelLetters (routeEx X).letterOf 𝒫 σ).length)
    (hden : ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (qs : List (ℕ × Bool)) (ms : List AccTerm),
      (qs.flatMap (portSegsAt 𝓢 id)).length = ms.length →
      (sideDenL 𝓡 𝒫 outP (fun (lam : Equiv.Perm (ClassVariant D DL DR C)) q =>
        (permLift (outP (.identity q)) lam : Equiv.Perm (ClassVariant D DL DR C))) 𝓢 ρ qs ms ev).length =
        (segDecoWord 𝒫 (qs.flatMap (portSegsAt 𝓢 id))).length)
    (leaf fr : ℕ → (𝓡).M) (hev : ∀ a, ev a = a.eval leaf fr)
    {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {recipe : Recipe} (hrc : v.1 = .inr recipe)
    (hsmR : ∀ a, RouteCoupons.routeSm (routeKeyData X (routeTyping X)) a = false → sm a = false)
    (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (hside : CouponSidesL (routeTL X) (routeEx X).letterOf st (fun h => (pv h).right) 𝒫 outP (routeTableSide X).NT 𝒲
      𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) (fun m => (ev m).right) ρ recipe 0 0 []) :
    AtAtomsL outP (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) (𝓕 v) ρ recipe 0 0 [] :=
  routeOwner_tableFlowL_route X I hI (tl := tl) (loT := loT) (hτ := hτ) (pv := pv) (D₀ := D₀) (untyped := untyped)
    (hcount := hcount) (κ := κ) (st := st) (code := code) (hr := hr) (inProgram := inProgram) (outP := outP) (wp := wp)
    (letterCup := letterCup) (couponOutL := couponOutL) (carries := carries) (sm := sm) (ev := ev) (hpos := hpos)
    (hposT := hposT) hT hprobes typed hlabels hLC hshp hA ITD hDL hU hco couponLettersL hout hwp gl hrs hcar hwv hden
    leaf fr hev hv hrc
    (fun ρ l s t offW offV ms b hk hmem hL hC hms hty =>
      routeLeaf_flowL X I hI (tl := tl) (loT := loT) (hτ := hτ) (pv := pv) (D₀ := D₀) (untyped := untyped)
        (hcount := hcount) (κ := κ) (st := st) (code := code) (hr := hr) (inProgram := inProgram) (outP := outP) (wp := wp)
        (letterCup := letterCup) (couponOutL := couponOutL) (carries := carries) (sm := sm) (ev := ev)
        (hpos := hpos) (hposT := hposT) hT hprobes typed hlabels hLC ITD hDL hU hco couponLettersL hout hwp
        (fun _ hy => hsmR _ (routeSm_of_readL X (routeReadL_lo X hy))) hv hrc ρ l s t offW offV ms b hk hmem hL hC
        hms hty)
    ρ hside

end Route

end SymPlGH.Record.Direct
