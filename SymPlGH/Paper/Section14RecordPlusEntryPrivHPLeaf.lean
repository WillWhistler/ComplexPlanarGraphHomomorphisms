module

public import SymPlGH.Even.Direct.Route.RouteHLeafML
public import SymPlGH.Paper.Section14RecordPlusEntryPrivHPSupport

/-!
# The leaves of the walk at the lifts, the probe hypotheses read at an auxiliary coupon matrix

Lemma 14.37 (the island cores read by the probe evaluator at the lifts). The leaf hypothesis of the
evaluator at the lifts (`routeHLeafML`) with the hypotheses of the probe evaluator at the lifts and the top labels of
its leaves stated at an auxiliary coupon matrix `matP` of the same untyped signature, whose coupons are those of `mat`
on the expansions of the island cores reached by the walk of the text (`routeHLeafMLA`). At such a core the consistent
labelling at `mat` is consistent at `matP`, the hook represents the row at the lifts at `matP`, and this row is the row
at `mat` (`Bend.CouponsIn`). The typed letters, the selected words, the outputs and the tables stay as they are.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Leaves

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (P : DecoProgram) (D : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den P D (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den P D (.ref a m b))).map un) (refLift T un P D a b))
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (couponLetters : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
    (couponOut k g su).letters = RT.signature.output k)
  (W : WordLines M) (A : H → Matrix RT.Reg RT.Reg L.K) (code : RT.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d)

local notation "AL" => liftSelTyped T readers hreaders un hun act P D hunlo hS hcons

/-- The coupon outputs at the lifts read from the coupon outputs of the typed datum. -/
local notation "OUTL" => (couponOutLOf T readers hreaders un hun I couponOut)

/-- The full rows at the lifts, the rows of the walk. -/
local notation "ROWL" => fun ρ {_u _v} e ℓ h s tu tv eu ev c =>
  W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ h s tu tv eu ev c

/-! ### The occurrences -/


section Leaf

variable (lo₀ : Letter → Fin R₀.letters) (hd₀ : ∀ a, lo₀ (dualLetter a) = R₀.dual (lo₀ a))
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))) (rail : Letter → Bool)
  (P₀ : DecoProgram) (tl : Letter → H → Letter)
  (lo' : Letter → Fin RT.letters) (hd' : ∀ a, lo' (dualLetter a) = RT.dual (lo' a))
  (hF' : ∀ a, Forced RT laws (letterCapOf lo' hd' a)) (carries : Fin RT.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e → RT.Perms → SelWord RT → Fin M.blocks →
      Tb.Entry)
  (letterH : Letter → RT.Perms → (decoAlg P D).Sel → Fin M.blocks → Tb.Entry)
  (cl : ℕ → Fin RT.letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) (hr : ∀ a, RT.readerCount a ≤ d)
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb) (gateE : Letter → ℕ → RT.Perms → Pt.LEntry)
  (idE : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → RT.Perms → Fin M.blocks → Pt.Entry)
  (Or Ir : ℕ → DecoSel RT RT.Perms) (carriesC : Fin R₀.signature.coupons → Bool)
  (isIslandC : CExpr R₀.signature → Bool) (inProgram outP : CExpr R₀.signature → H)
  (HoutL : CExpr R₀.signature → List (Fin d) → ℕ → H →
    (liftSelTyped T readers hreaders un hun act P D hunlo hS hcons).Sel →
      (liftSelTyped T readers hreaders un hun act P D hunlo hS hcons).Sel)
  (Qw : CExpr R₀.signature → H → ℕ → Prop) (Cw : CExpr R₀.signature → H → ℕ → RT.Perms → (decoAlg P D).Sel → Prop)
  (closeL localL stripL leafL : ℕ → Bool)

/-- The expansion of the route, with unread rail caps. -/
local notation "XR" => datumExpansionAt lo₀ hd₀ rail table₀

/-- The word program of the route. -/
local notation "WS" => eraseDecorated P₀

variable (mv : RT.Perms → H → (liftSelTyped T readers hreaders un hun act P D hunlo hS hcons).Sel →
    (liftSelTyped T readers hreaders un hun act P D hunlo hS hcons).Sel)
  (hmvd : ∀ g l σ, (liftSelTyped T readers hreaders un hun act P D hunlo hS hcons).den (mv g l σ) =
    T.moveSel readers hreaders g l ((liftSelTyped T readers hreaders un hun act P D hunlo hS hcons).den σ))

set_option quotPrecheck false in
/-- The typed terms with the move `mv`. -/
local notation "AM" => LiftSelAlg.withMove (AL) mv hmvd

include couponLetters in
/-- **With the move `mv` the leaves of the walk at the lifts represent their rows, the probe hypotheses at an auxiliary
coupon matrix** (Lemma 14.37): as `routeHLeafML`, with `HPA` in place of the hypotheses of the probe evaluator and
the top labels of its leaves: these hold at a coupon matrix `matP` whose coupons are those of `mat` on the expansion of
every island core reached by the walk of the text. At such a core the consistent labelling at `mat` is consistent at
`matP`, the hook represents the row at the lifts at `matP` (`routeHL_islL`), and that row is the row at `mat`. -/
theorem routeHLeafMLA (letE : H → RT.Perms → H → (Σ a : Fin R₀.letters, Fin (readers a)) → Fin M.blocks → Tb.Entry)
    (emptyE : H → RT.Perms → H → Fin M.blocks → Tb.Entry)
    (hrep : ∀ (k : Fin R₀.signature.coupons) (g : RT.Perms) (ρ : H) (h : RT.Perms) (s : H)
      (tu : List (Σ a : Fin R₀.letters, Fin (readers a))) (col : Fin M.blocks)
      (eu : tu.map Sigma.fst = R₀.signature.input k)
      (ev : (EvenProg.occOutL T.σ (T.moveSel readers hreaders) (T.outSelL readers hreaders OUTL) k g ρ h
        tu).map Sigma.fst = R₀.signature.output k), routeOccOK M T readers hreaders OUTL mat A act k g ρ h s tu →
      ∃ x : Tb.Entry, Tb.Represents x (W.fullRowOfL T readers hreaders mat A hsize ρ
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g h s tu
        (EvenProg.occOutL T.σ (T.moveSel readers hreaders) (T.outSelL readers hreaders OUTL) k g ρ h tu) eu ev col))
    (hrepR : ∀ (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters)) (hv : ls = R₀.signature.output k)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (occReadExpr (S := R₀.signature) k ls hv))
      (ρ : H) (tu : TSel readers) (col : Fin M.blocks) (eu : tu.map Sigma.fst = R₀.signature.input k)
      (ev : (T.outSelL readers hreaders OUTL ρ (occReadExpr k ls hv) ℓ tu).map Sigma.fst = ls),
      routeOccROK M T readers mat A act k ls hv ℓ ρ tu →
      ∃ x : Tb.Entry, Tb.Represents x (W.fullRowOfL T readers hreaders mat A hsize ρ (occReadExpr k ls hv) ℓ 1 1 tu
        (T.outSelL readers hreaders OUTL ρ (occReadExpr k ls hv) ℓ tu) eu ev col))
    (couponSel : CouponSelL laws couponOut carries M.isLine)
    (hbankT : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e) (h : RT.Perms) (su sv : SelWord RT)
      (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      RT.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) → InLines Tb.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (hleafT : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e) (h : RT.Perms) (su sv : SelWord RT)
      (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      e.IsLeaf carries → RT.ConsistentNode laws e ℓ → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) →
        Tb.Represents (leaf e ℓ h su c) (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (hHO : TypedHandleRepOn laws T I lo₀ hd₀ table₀ WS P D Tb couponOut hr code W Or Qw Cw
      (memoHOS laws T I lo₀ table₀ WS lo' hd' hF' P D Tb couponOut carries leaf letterH cl tr trLabel hr Pt Rd gateE
        idE Or Ir))
    (ML : MultLines M hsize)
    (tableP : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
    {Q : CExpr R₀.signature → (decoAlg P D).Sel → Prop} {Pi : ProbeTables M hsize Λ val}
    (Ri : ReadTables Pi Tb) {K : ℕ} {LH : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → Pi.LEntry}
    {SH : CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → List (Fin d) → ℕ →
      H → RT.Perms → H → (AM).Sel → Fin M.blocks → (Fin M.blocks → Pi.Entry) → Pi.Entry}
    {PH : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (AM).Sel → Fin M.blocks → Pi.Entry}
    (hinPP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail tableP) WS c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
    (houtPP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail tableP) WS c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
    (hK : 1 ≤ K) (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (hreadT : ∀ (x : Σ a : Fin RT.letters, Fin (RT.readerCount a)) (c' : Fin M.blocks) (r : Fin Pi.n),
      InLines Tb.rep (M.readRow hsize [x] rfl c' (Pi.rep r)))
    (hmate : ∀ x, T.σ (lo₀ (dualLetter x)) = (T.σ (lo₀ x))⁻¹)
    (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws) (hR : TwistsReaders A T readers hreaders)
    (hact : ∀ g, act 1 g = g)
    (hlet : ∀ (l : H) (g : RT.Perms) (s : H) (x : Σ a : Fin R₀.letters, Fin (readers a)) (c : Fin M.blocks),
      (∀ l' : H, M.isLine (T.lo l' x.1)) →
      Tb.Represents (letE l g s x c) (W.idRowL T readers hreaders R₀.signature mat A hsize l g s [x] c))
    (hemp : ∀ (l : H) (g : RT.Perms) (s : H) (c : Fin M.blocks),
      Tb.Represents (emptyE l g s c) (W.idRowL T readers hreaders R₀.signature mat A hsize l g s [] c))
    (hinI : ∀ (l : H) (g : RT.Perms) (s : H) (tu : TSel readers) (c : Fin M.blocks),
      (∀ (l' : H), ∀ a ∈ tu.letters, M.isLine (T.lo l' a)) →
      InLines Tb.rep (W.idRowL T readers hreaders R₀.signature mat A hsize l g s tu c))
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars XR WS c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars XR WS c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
    (SL : LiftedSelLaws T.σ act (T.moveSel readers hreaders)
      (fun ρ {_u _v} e ℓ => RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ)
      (T.outSelL readers hreaders OUTL))
    (htop : ∀ c : CExpr R₀.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R₀.signature u v}
      {ps : List ℕ}, CExpr.expandVars XR WS c = some (E, ps) →
        ∀ (ρ : H) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E.2.2),
          RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ →
            SymPlGH.Evaluation.Odd.Record.Expr.top E.2.2 ℓ = 1)
    (hwb : ∀ c : CExpr R₀.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars XR WS c = some (E, ps) →
        ∀ p ∈ turnCoords XR (letterCupOf lo₀ hd₀) WS c, p < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2)
    (OI : CExpr R₀.signature → List (Fin d) → ℕ → H → (AL).Sel → Prop)
    (hOIc : ∀ (f g : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (AL).Sel),
      OI (.comp f g) y off ρ σ → OI f (y.take (nVars f)) off ρ σ ∧
        OI g (y.drop (nVars f)) (off + nWord f) ρ (outOL code act inProgram outP WS (AM) HoutL f (y.take (nVars f)) off ρ σ))
    (hOIt : ∀ (f g : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (AL).Sel),
      OI (.tensor f g) y off ρ σ →
      OI f (y.take (nVars f)) off (permLift (outP g) ρ)
          ((AM).move (topCL code act inProgram outP g (y.drop (nVars f)) ρ) (permLift (inProgram f) (permLift (outP g) ρ))
            ((AM).take (inLen WS f) σ)) ∧
        OI g (y.drop (nVars f)) (off + nWord f) ρ ((AM).drop (inLen WS f) σ))
    (hout : ∀ (c : CExpr R₀.signature), IsLeafC c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars XR WS c = some (E, ps) →
        ∀ (ρ : H) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E.2.2) (y : List (Fin d))
          (off : ℕ), RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ →
          Agrees code hrL E.2.2 ℓ ps y → OracleFits (turnCoords XR (letterCupOf lo₀ hd₀) WS) (decoAlg P D) Or Q c off →
          Agrees code hrL E.2.2 ℓ (wordCoords WS XR (turnCoords XR (letterCupOf lo₀ hd₀) WS) c)
            (oracleTurns hr (decoAlg P D) Or c off) →
          ∀ (σ : (AL).Sel) (tu : List (Σ a : Fin R₀.letters, Fin (readers a))), (AL).den σ = tu →
            tu.map Sigma.fst = E.1 → OI c y off ρ σ →
              (AL).den (HoutL c y off ρ σ) = T.outSelL readers hreaders OUTL ρ E.2.2 ℓ tu)
    {Flow : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (AL).Sel → Prop}
    (hF : RouteLeafFlowML Tb R₀ d T readers hreaders un hun act P D hunlo hS hcons I couponOut W A lo₀ hd₀ table₀ rail
      P₀ carriesC isIslandC inProgram Qw Cw mv Flow)
    (text : CExpr R₀.signature)
    (HPA : ∃ matP : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K,
      (ProbeHypsL code hr hrL outP WS (turnCoords (datumExpansionAt lo₀ hd₀ rail tableP) (letterCupOf lo₀ hd₀) WS)
      (decoAlg P D) T.σ (AM) Pi (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) LH SH PH
      (datumExpansionAt lo₀ hd₀ rail tableP) Or Q K
      (fun ρ {_u _v} e ℓ => RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) matP A act readers ρ e ℓ)
      (T.outSelL readers hreaders OUTL) (fun w l => T.word w l) (fun tw l => T.selWord readers hreaders tw l)
      (fun ρ {u v} e ℓ h s tv ev c => ML.mrow (T.typedVal laws matP A readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s)
        (T.selWord readers hreaders tv (leftLift T.σ v ρ)) (T.letters_selWord readers hreaders tv _ ev) c)
      (fun ρ {u _v} e ℓ h s => ML.lmatM (T.typedVal laws matP A readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s))) ∧
      (∀ c : CExpr R₀.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R₀.signature u v}
      {ps : List ℕ}, CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail tableP) WS c = some (E, ps) →
        ∀ (ρ : H) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E.2.2),
          RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) matP A act readers ρ E.2.2 ℓ →
            SymPlGH.Evaluation.Odd.Record.Expr.top E.2.2 ℓ = 1) ∧
      ∀ c : CExpr R₀.signature, RouteWalkNode carriesC isIslandC text c → IsEvalLeaf carriesC isIslandC c →
        isIslandC c = true → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
          CExpr.expandVars XR WS c = some (E, ps) → Bend.CouponsIn (fun k => matP k = mat k) E.2.2)
    (hreach : ∀ c y off ρ h s σ, IsEvalLeaf carriesC isIslandC c → Flow c y off ρ h s σ →
      RouteWalkNode carriesC isIslandC text c)
    (hcf : ∀ c, RouteWalkNode carriesC isIslandC text c → IsEvalLeaf carriesC isIslandC c →
      CoreFactsL XR WS isIslandC closeL localL stripL leafL c)
    (hbrP : text.TablesAll (fun l s t => tableP l (portWordAt WS s) (portWordAt WS t) =
      table₀ l (portWordAt WS s) (portWordAt WS t)))
    (hOIleaf : ∀ c y off ρ h s σ, IsEvalLeaf carriesC isIslandC c → Flow c y off ρ h s σ →
      OI c y off ρ (mv h (permLift (inProgram c) ρ) σ))
    (OR : CExpr R₀.signature → Prop) :
    ∀ (c : CExpr R₀.signature), IsEvalLeaf carriesC isIslandC c → OR c →
      ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars XR WS c = some (E, ps) →
      ∀ (ρ : H) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E.2.2) (y : List (Fin d)) (off : ℕ),
        RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ →
        Agrees code hrL E.2.2 ℓ ps y → OracleFits (turnCoords XR (letterCupOf lo₀ hd₀) WS) (decoAlg P D) Or Q c off →
        Agrees code hrL E.2.2 ℓ (wordCoords WS XR (turnCoords XR (letterCupOf lo₀ hd₀) WS) c)
          (oracleTurns hr (decoAlg P D) Or c off) →
        ∀ (h : RT.Perms) (s : H) (σ : (AL).Sel) (tu : List (Σ a : Fin R₀.letters, Fin (readers a))),
        (AL).den σ = tu → Flow c y off ρ h s σ →
        ∀ (eu : tu.map Sigma.fst = E.1) (tv : List (Σ a : Fin R₀.letters, Fin (readers a)))
          (ev : tv.map Sigma.fst = E.2.1) (col : Fin M.blocks),
          tv = T.outSelL readers hreaders OUTL ρ E.2.2 ℓ (T.moveSel readers hreaders h (leftLift T.σ E.1 ρ) tu) →
          Tb.Represents
            (blockHLS (AM) Tb inProgram (routeOccH Tb R₀ d T readers hreaders un hun act P D hunlo hS hcons OUTL ROWL
                (routeOccOK M T readers hreaders OUTL mat A act) hrep code)
              (tdIdCol T readers hreaders un hun act P D hunlo hS hcons Tb letE emptyE)
              (tdH11A Tb R₀ d T readers hreaders act (AM) code inProgram outP WS isIslandC
                (routeIHL Tb T readers hreaders act code inProgram outP WS (AM) Pi Ri closeL localL stripL LH SH PH)
                (tdBH T readers hreaders un hun act P D hunlo hS hcons I lo₀ table₀ WS lo' hd' hF' Tb couponOut carries
                leaf letterH cl tr trLabel hr Pt Rd gateE idE Or Ir
                (routeRdH Tb R₀ d T readers hreaders un hun act P D hunlo hS hcons couponOut carries leaf I OUTL ROWL
                  (routeOccROK M T readers mat A act) hrepR code))
              HoutL) c y off ρ h s σ col)
            (W.fullRowOfL T readers hreaders mat A hsize ρ E.2.2 ℓ h s tu tv eu ev col) := by
  intro c hl _ E ps hE ρ ℓ y off hcon hy hfit hw h s σ tu htu hflow eu tv ev col htv
  subst htu
  obtain ⟨hs, hlu, hlv⟩ := hF.lines c y off ρ h s σ hl hflow hE
  refine routeHLM_rep T readers hreaders un hun act P D hunlo hS hcons I lo₀ table₀ WS lo' hd' hF' Tb couponOut carries
    leaf letterH cl tr trLabel hr Pt Rd gateE idE Or Ir W A code OUTL inProgram outP isIslandC
    (routeIHL Tb T readers hreaders act code inProgram outP WS (AM) Pi Ri closeL localL stripL LH SH PH)
    (routeRdH Tb R₀ d T readers hreaders un hun act P D hunlo hS hcons couponOut carries leaf I OUTL ROWL
      (routeOccROK M T readers mat A act) hrepR code) HoutL mv hmvd letE emptyE
    (routeOccH Tb R₀ d T readers hreaders un hun act P D hunlo hS hcons OUTL ROWL
      (routeOccOK M T readers hreaders OUTL mat A act) hrep code)
    XR carriesC hA hT hR hlet hemp hinI hinP hl hE ρ ℓ hcon hs y off h s σ eu hlu hlv tv ev col htv
    (hF.bank c y off ρ h s σ hl hflow hE ℓ _ tv eu ev col hcon htv) ?_ ?_ ?_ ?_
  · exact routeHL_occ Tb R₀ d T readers hreaders un hun act P D hunlo hS hcons I couponOut W A code hrL hrep XR WS hE
      ρ ℓ hcon hs hlv y hy off h s σ eu tv ev col htv
  · intro em ev' c' hi
    obtain ⟨matP, HP, htopP, hsupp⟩ := HPA
    have hsv := outOL_spec_on code act inProgram outP WS (AM) HoutL hr hrL SL hinP houtP htop hwb OI hOIc hOIt hout c hE ρ ℓ
      y off hcon hy hfit hw (mv h (permLift (inProgram c) ρ) σ) _ rfl em (hOIleaf c y off ρ h s σ hl hflow)
    have hrc := hreach c y off ρ h s σ hl hflow
    have hsE := hsupp c hrc hl hi hE
    have hconP : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) matP A act readers ρ E.2.2 ℓ :=
      (RT.liftConsistentNode_iff_of_couponsIn laws T.dim T.σ (T.passage laws) matP mat A act readers ρ E.2.2 ℓ
        hsE).mpr hcon
    have hTA := tablesAll_of_routeWalkNode hrc hbrP
    have hEP : CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail tableP) WS c = some (E, ps) :=
      (expandVars_congr_tables lo₀ hd₀ rail table₀ tableP WS c hTA).trans hE
    have hfitP := (oracleFits_congr_tables lo₀ hd₀ rail table₀ tableP WS (letterCupOf lo₀ hd₀) (decoAlg P D) Or Q c
      off hTA).mpr hfit
    have hwP : Agrees code hrL E.2.2 ℓ (wordCoords WS (datumExpansionAt lo₀ hd₀ rail tableP)
        (turnCoords (datumExpansionAt lo₀ hd₀ rail tableP) (letterCupOf lo₀ hd₀) WS) c)
        (oracleTurns hr (decoAlg P D) Or c off) := by
      rw [wordCoords_congr_tables lo₀ hd₀ rail table₀ tableP WS (letterCupOf lo₀ hd₀) c hTA]
      exact hw
    have key := routeHL_islL Tb T readers hreaders act code inProgram outP WS (AM) Pi Ri W ML hA hT hS OUTL
      (letters_couponOutLOf T readers hreaders un hun I couponOut hunlo couponLetters) hrL HP hinPP houtPP htopP hK
      hdisj hreadT isIslandC hi hEP ρ ℓ y off
      (coreFactsL_congr_tables lo₀ hd₀ rail table₀ tableP WS isIslandC closeL localL stripL leafL c hTA (hcf c hrc hl))
      hconP hy hfitP hwP hlu hlv _ _ hsv em ev' c'
    rwa [W.fullRowOfL_eq_of_couponsIn T readers hreaders matP mat A hsize ρ E.2.2 ℓ 1 1 _ _ em ev' c' hsE] at key
  · intro em ev' c' _ hwn
    exact routeHL_word Tb R₀ d T readers hreaders un hun act P D hunlo hS hcons I couponOut couponLetters W A code hrL
      lo₀ hd₀ table₀ rail WS lo' hd' hF' carries leaf letterH cl tr trLabel hr Pt Rd gateE idE Or Ir hHO hA hact hmate
      hwn hE ρ ℓ hcon hlu hlv off (hF.word c y off ρ h s σ hwn hflow) hw _ (hF.input c y off ρ h s σ hwn hflow)
      (hF.wordIn c y off ρ h s σ hwn hflow hE) em ev' c'
  · intro em ev' c' _ hrb
    exact routeHL_rd Tb R₀ d T readers hreaders un hun act P D hunlo hS hcons I couponOut couponLetters W A code hrL
      carries leaf couponSel hbankT hleafT hrepR XR WS carriesC isIslandC hA hact hrb hE ρ ℓ y hy hcon hlu hlv off _ em
      ev' c'


end Leaf

end Leaves

end SymPlGH.Record.Direct
