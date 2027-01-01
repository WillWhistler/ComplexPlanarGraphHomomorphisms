module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivHPTupleData
public import SymPlGH.Even.Direct.Route.RouteCapInputs
public import SymPlGH.Even.Direct.TD.TDWalkInputs
public import SymPlGH.Even.Direct.TD.TDWalkConds
public import SymPlGH.Even.Direct.Route.RouteRetypeRefs

/-!
# The inputs of the walk of an entry at the root, the probe hypotheses read at an auxiliary coupon matrix

Lemma 14.37.

As `TDEntryTupleData.rootIn`, on the data `TDEntryTupleDataA` of an entry at a tuple with the letters of the untyped
datum read by their own readers: the inputs of the walk from the root are at their oracle words (`TDEntryRootInA`) as
soon as the root carries a labelling consistent at the root lift agreeing with the tuple and with the turns of the
oracle, the oracle fits its condition at the root, the tables flow at the lifts, the read caps and the transports have
the typed letters of their input words, and the empty input of the root is compatible with the strands and is the
decorated input word at every transport (`TDEntryTupleDataA.rootIn`, `flowIL_inputs` at the root with the empty
input).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB lensOf)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  permsBits swBits NoDupRef SmallToks ntok occKeyLBits slotLBits idColLetterBits smallToks_lit smallToks_ref
  smallToks_cat)

section Data

variable {L : ExactFieldPresentation} {RT : RecordDatum L} [RT.PrincipalReaders]
  {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = R₀.readerCount (un x)) (act : H → RT.Perms → RT.Perms)
  (xl : Letter → Fin R₀.letters) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  {Am : H → Matrix RT.Reg RT.Reg L.K} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T Am act R₀.readerCount hreaders τ)
  (hcount : ∀ a, R₀.readerCount (un a) = RT.readerCount a)
  (hunlo : ∀ l a, un (T.lo l a) = a) (hlo : ∀ x l, loT (tl x l) = T.lo l (xl x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (xl x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (xl (dualLetter x)) = (T.σ (xl x))⁻¹) (hS : T.ActsOnSorts R₀.readerCount hreaders act)
  (leafP : Program (RT.Perms × SelWord RT) (Fin M.blocks → Tb.Entry) (prodBitEncoding permsBits swBits)
    (colBits Tb LB)) (LK : ℕ)
  (cupFbP : Program (Word × RT.Perms × SelWord RT × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding EvenProg.letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (EvenProg.eBits Tb LB))
  (capFbP : Program (Word × RT.Perms × SelWord RT × SelWord RT × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding EvenProg.letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (EvenProg.eBits Tb LB))
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb)
  (clP : Program ℕ (Fin RT.letters) NB (finBitEncoding RT.letters))
  (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding EvenProg.letterBits NB) NB)
  (gateEP : Program (Letter × ℕ × RT.Perms) Pt.LEntry
    (prodBitEncoding EvenProg.letterBits (prodBitEncoding NB permsBits)) (EvenProg.plBits Pt LB))
  (idEP : Program ((Σ a : Fin RT.letters, Fin (RT.readerCount a)) × RT.Perms × Fin M.blocks) Pt.Entry
    (prodBitEncoding EvenProg.slotBits (prodBitEncoding permsBits (finBitEncoding M.blocks))) (EvenProg.peBits Pt LB))
  (s₀ : Σ a : Fin RT.letters, Fin (RT.readerCount a)) (WG WI : ℕ) (trLabel : ℕ)
  (letProgram : Program ((H × RT.Perms × H) × (Σ a : Fin R₀.letters, Fin (R₀.readerCount a))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H)))
      (idColLetterBits R₀.readerCount)) (colBits Tb LB))
  (emptyP : Program (H × RT.Perms × H) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H))) (colBits Tb LB)) (LKi : ℕ)
  (occTP : Program (ℕ × Option (Fin d) × H × RT.Perms × H × List (Σ a : Fin R₀.letters, Fin (R₀.readerCount a)))
    ((Fin M.blocks → Tb.Entry) × List (Σ a : Fin R₀.letters, Fin (R₀.readerCount a)))
    (occKeyLBits RT R₀.letters R₀.readerCount d)
    (prodBitEncoding (colBits Tb LB) (listBitEncoding (slotLBits R₀.letters R₀.readerCount)))) (mI : ℕ)
  (rdP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))) (colBits Tb LB))
  (rdOP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (List (Tok RT × (H × H)))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))) (aToksBits RT H))
  (islP : Program (WEnvL Tb Gl R₀ H d × (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))) ×
      List (Tok RT × (H × H)))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H))
      (aToksBits RT H))) (colBits Tb LB))
  (rtP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H)))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))))
  (tabOP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (List (Tok RT × (H × H)))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))) (aToksBits RT H))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin R₀.signature.coupons → Bool)
  {I : Type} (eI : BitEncoding I)
  (envInP : Program (I × List (Fin d)) (((CExpr R₀.signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (EvenProg.envLInBits Tb LB Gl (R₀ := R₀) (d := d)))
  (lo₀ : Letter → Fin R₀.letters) (hd₀ : ∀ a, lo₀ (dualLetter a) = R₀.dual (lo₀ a)) (rail : Letter → Bool)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
  (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = ((datumExpansionAt lo₀ hd₀ rail table₀).letterOf x).val)
  (code : RT.Perms ↪ Fin d) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (Im : T.CouponImage mat)
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (couponLetters : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
    (couponOut k g su).letters = RT.signature.output k)
  (cl : ℕ → Fin RT.letters) (tr : Letter → ℕ → ℕ) (hr : ∀ a, RT.readerCount a ≤ d)
  (stripL : ℕ → Bool) (carries : Fin RT.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e → RT.Perms → SelWord RT → Fin M.blocks →
      Tb.Entry)
  (gateE : Letter → ℕ → RT.Perms → Pt.LEntry)
  (idE : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → RT.Perms → Fin M.blocks → Pt.Entry)
  (leafCol : RT.Perms → SelWord RT → Fin M.blocks → Tb.Entry)
  (letE : H → RT.Perms → H → (Σ a : Fin R₀.letters, Fin (R₀.readerCount a)) → Fin M.blocks → Tb.Entry)
  (emptyE : H → RT.Perms → H → Fin M.blocks → Tb.Entry)
  (lo' : Letter → Fin RT.letters) (hd' : ∀ a, lo' (dualLetter a) = RT.dual (lo' a))
  (hF' : ∀ a, Forced RT laws (letterCapOf lo' hd' a))
  (WL : WordLines M) (Aw : H → Matrix RT.Reg RT.Reg L.K)
  (closeL localL leafL : ℕ → Bool)
  (KT Cw ew : ℕ) (c₀ : Fin M.blocks) (hrL : ∀ a, R₀.readerCount a ≤ d)
  (wsOf : I → WordProgram) (cOf : I → CExpr R₀.signature)
  (x : I) (ys : List (Fin d)) {E : OExpr R₀.signature [] []} {ps : List ℕ} (z : Fin ps.length → Fin d)
  (rec : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms R₀.readerCount E → L.K)

set_option quotPrecheck false
set_option hygiene false

/-- The expansion of the route, with unread rail caps. -/
local notation "XR" => datumExpansionAt lo₀ hd₀ rail table₀
/-- The coupon outputs at the lifts read from the coupon outputs of the typed datum. -/
local notation "OUTL" => couponOutLOf T R₀.readerCount hreaders un hun Im couponOut
/-- The word program of the data at the tuple. -/
local notation "WSD" => eraseDecorated Dt.P₀
/-- The typed decorated program of the data at the tuple. -/
local notation "PTD" => typedDecoProgram T xl tl Dt.P₁
/-- The reading at the typed datum of the data at the tuple. -/
local notation "DTD" => tdReading Dt.D₀ loT un hcount Dt.vz Dt.P₁ act Dt.κ
/-- The relifting algebra of the data at the tuple. -/
local notation "ARTD" => liftSelReliftTD xl tl loT hτ Dt.P₁ Dt.D₀ un hcount Dt.vz Dt.κ hun hunlo hlo hdual hmate hS
/-- The typed references of the data at the tuple. -/
local notation "HCD" => refCons_typed T un xl tl Dt.P₁ (DTD) hmate hdual
  (hlo : ∀ x l, (DTD).lo (tl x l) = T.lo l (xl x)) hunlo
/-- Retyping keeps the untyped selected words at the typed program of the data at the tuple. -/
local notation "RTDD" => untypeSel_den_retypeRef xl tl loT hτ Dt.P₁ Dt.D₀ un hcount Dt.vz Dt.κ hun hunlo hlo hdual
/-- The permutations of the input words of the data at the tuple. -/
local notation "IPD" => EvenProg.inPC T (XR) (WSD)
/-- The permutations of the output words of the data at the tuple. -/
local notation "OPD" => EvenProg.outPC T (XR) (WSD)
/-- The output handle of the walk at the lifts of the nodes of the data at the tuple. -/
local notation "HOD" => rtOut xl tl loT hτ Dt.P₁ Dt.D₀ un hcount Dt.vz Dt.κ hun hunlo hlo hdual hmate hS
  (tdHoutLR laws T R₀.readerCount hreaders un hun act (PTD) (DTD) hunlo hS (HCD) Im lo₀ table₀ (WSD) couponOut cl tr
    trLabel hr (OUTL) code xl Dt.P₁ stripL Dt.Or Dt.Ir)
/-- The condition of the data at the tuple at the nodes outside the island cores. -/
local notation "QTD" => fun (s : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) =>
  Dt.Qn s y off ρ ∧ isStripT stripL trLabel s = false ∧ TDLeafOK trLabel s
/-- The turn tuple of the oracle of the data at the tuple at the root. -/
local notation "TRD" => oracleTurns hr (decoAlg (PTD) (DTD)) Dt.Or Dt.c 0

/-- The data of an entry at the tuple `List.ofFn z`, the probe hypotheses read at an auxiliary coupon matrix. -/
local notation "TDATA" => TDEntryTupleDataA
    Tb LB Gl R₀ H d T R₀.readerCount hreaders un hun act xl tl loT hτ hcount hunlo hlo hdual hmate hS leafP LK cupFbP
      capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP islP rtP tabOP
      islandTokProgram carriesC eI envInP lo₀ hd₀ rail table₀ letterP letter_run code code₀ Im couponOut
      cl tr hr stripL carries leaf gateE idE leafCol letE emptyE lo' hd' hF' WL Aw closeL localL leafL
      KT Cw ew hrL wsOf cOf x (List.ofFn z)

variable {Tb LB Gl R₀ H d T hreaders un hun act xl tl loT hτ hcount hunlo hlo hdual hmate hS leafP LK cupFbP capFbP
  Pt Rd clP trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP islP rtP tabOP islandTokProgram carriesC eI
  envInP lo₀ hd₀ rail table₀ letterP letter_run code code₀ Im couponOut couponLetters cl tr hr stripL carries leaf
  gateE idE leafCol letE emptyE lo' hd' hF' WL Aw closeL localL leafL KT Cw ew c₀ hrL wsOf cOf x ys z rec}

/-- **The inputs of the walk of an entry at a tuple are at their oracle words, from the facts of the root**: on the data `Dt` of an entry at the tuple,
read with the readers of the untyped datum, a labelling consistent at the root lift reading the tuple and the turn
tuple of the oracle at the root (`hc`, `hy`, `hw`), the oracle fitting its condition there (`hfit`), the flow of the
tables at the lifts (`tableFlow`), the typed letters of the oracle values of the read caps and of the decorated input
words of the transports where the condition of the walk at the blocks holds (`hcapL`, `hIr`), the read caps reading
slots or closing the empty word there (`hcapR`), the condition of the outputs being the one of the walk at the typed
datum (`hOI`), and the empty input of the root compatible with the strands (`hcomp`) and at the decorated input words
of the transports (`hinp`), both at the turn tuple of the oracle at the root (`ht`): `flowIL_inputs` at the root, the
move at the root lift keeping the empty input. -/
theorem TDEntryTupleDataA.rootIn (Dt : TDATA)
    {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
    {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
    (hE : CExpr.expandVars (XR) (WSD) Dt.c = some (⟨[], [], E⟩, ps))
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms R₀.readerCount E)
    (hc : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act R₀.readerCount 1 E ℓ)
    (hy : Agrees code hrL E ℓ ps (List.ofFn z))
    (hfit : OracleFits (turnCoords (XR) (letterCupOf lo₀ hd₀) (WSD)) (decoAlg (PTD) (DTD)) Dt.Or Dt.Qr Dt.c 0)
    (hw : Agrees code hrL E ℓ (wordCoords (WSD) (XR) (turnCoords (XR) (letterCupOf lo₀ hd₀) (WSD)) Dt.c) (TRD))
    (tableFlow : ∀ (l : ℕ) (s t : ℕ × Bool) {E' : Σ u v, OExpr R₀.signature u v} {ps' : List ℕ},
      CExpr.expandVars (XR) (WSD) (.table l s t) = some (E', ps') → ∀ (ρ : H)
      (ℓ' : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms R₀.readerCount E'.2.2) (τ : List (Fin d))
      (tu : TSel R₀.readerCount),
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act R₀.readerCount ρ E'.2.2 ℓ' →
      Agrees code hrL E'.2.2 ℓ' (readSlots E'.2.2) τ → tu.letters = E'.1 →
      tabF l s t ρ τ tu = T.outSelL R₀.readerCount hreaders (OUTL) ρ E'.2.2 ℓ' tu)
    (hcapL : ∀ (q : ℕ × Bool) (y : List (Fin d)) (off : ℕ) (ρ : H), Dt.Qb (.cap q) y off ρ →
      ∀ {E' : Σ u v, OExpr R₀.signature u v} {ps' : List ℕ}, CExpr.expandVars (XR) (WSD) (.cap q) = some (E', ps') →
        SelWord.letters (DecoSel.den (PTD) (DTD) (Dt.Or off)) = T.word E'.1 (leftLift T.σ E'.1 ρ))
    (hcapR : ∀ (q : ℕ × Bool) (y : List (Fin d)) (off : ℕ) (ρ : H), Dt.Qb (.cap q) y off ρ →
      turnCoords (XR) (letterCupOf lo₀ hd₀) (WSD) (.cap q) ≠ [] ∨ portWordAt (WSD) q = [])
    (hIr : ∀ (l : ℕ) (s t : ℕ × Bool) (y : List (Fin d)) (off : ℕ) (ρ : H), Dt.Qb (.table l s t) y off ρ →
      l = trLabel → ∀ {E' : Σ u v, OExpr R₀.signature u v} {ps' : List ℕ},
        CExpr.expandVars (XR) (WSD) (.table l s t) = some (E', ps') →
          SelWord.letters (DecoSel.den (PTD) (DTD) (Dt.Ir off)) = T.word E'.1 (leftLift T.σ E'.1 ρ))
    (hOI : ∀ (s : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (ARTD).Sel),
      TDOutOK T R₀.readerCount hreaders un hun act (PTD) (DTD) hunlo hS (HCD) xl Dt.P₁ (RTDD) (XR) (WSD) (OPD) (QTD)
        Dt.Qo s y off ρ σ → Dt.OI s y off ρ σ)
    {t : List (Fin d)} (ht : TRD = t)
    (hcomp : T.StrandCompatibleCL hreaders code act (IPD) (OPD) (XR) (WSD) (letterCupOf lo₀ hd₀) (OUTL) carriesC tabC
      tabF 1 Dt.c (List.ofFn z) t [])
    (hinp : T.FlowInputsL hreaders code act (IPD) (OPD) (XR) (WSD) (letterCupOf lo₀ hd₀) (OUTL) carriesC tabF trLabel
      (fun k => untypeSel R₀.readerCount un hun (DecoSel.den (PTD) (DTD) (Dt.Ir k))) 1 Dt.c (List.ofFn z) t 0 []) :
    TDEntryRootInA
    Tb LB Gl R₀ H d T R₀.readerCount hreaders un hun act xl tl loT hτ hcount hunlo hlo hdual hmate hS leafP LK cupFbP
      capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP islP rtP tabOP
      islandTokProgram carriesC eI envInP lo₀ hd₀ rail table₀ letterP letter_run code code₀ Im couponOut
      cl tr hr stripL carries leaf gateE idE leafCol letE emptyE lo' hd' hF' WL Aw closeL localL leafL
      KT Cw ew hrL wsOf cOf x z Dt := by
  subst ht
  have h0 : (ARTD).den ((ARTD).move 1 (permLift ((IPD) Dt.c) 1) ((ARTD).lit [])) = [] := by
    rw [(ARTD).den_move, (ARTD).den_lit]
    rfl
  refine ⟨?_⟩
  exact flowIL_inputs (X := XR) (ws := WSD) (code := code) (hr := hr) (hrL := hrL) (inProgram := IPD) (outP := OPD)
    (letterCup := letterCupOf lo₀ hd₀) (couponOutL := OUTL) (tabC := tabC) (tabF := tabF)
    (wp := turnCoords (XR) (letterCupOf lo₀ hd₀) (WSD)) (Or := Dt.Or) (Q := Dt.Qr) (carries := carriesC)
    (isIslandC := Dt.isIslandC) (Qb := Dt.Qb) (Qo := Dt.Qo)
    trLabel Dt.Ir Dt.TL
    (letters_den_retypeRef xl tl loT Dt.P₁ Dt.D₀ un hcount Dt.vz Dt.κ hun hunlo hlo hdual hmate)
    Dt.SL Dt.htop Dt.hwb Dt.OI Dt.hOIc Dt.hOIt Dt.hout Dt.couponLettersL tableFlow (fun _ => rfl)
    (fun q {_E} {_ps} hq => expandVars_cap_input (XR) (WSD) q hq) (fun _ _ => rfl) Dt.hact
    (fun s y off ρ h t σ hJ => hOI s y off ρ _ (tdOutOK_move (tdOutOK_of_tdWalkC Dt.TL hJ) h _))
    hcapL hcapR hIr Dt.c hE 1 ℓ (List.ofFn z) 0 hc hy hfit hw 1 1 ((ARTD).lit []) Dt.hC0
    (by rw [h0]; exact hcomp) (by rw [h0]; exact hinp)

end Data

end SymPlGH.Record.Direct
