module

public import SymPlGH.Even.Direct.Route.RouteLeafFlowR
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryVisit

/-!
# The facts of an entry at a tuple from the walk at the relift and the leaves of the route

See Lemmas 14.34, 14.36 and 14.37, at the lifts of the
letters (Lemmas 13.25 and 13.27).

At a tuple of the domain of an entry the facts of the entry (`TDEntryTuple`) are those of the walk at the relifting
algebra of the typed decorated program (`liftSelReliftTD`) at an environment, with the facts of the evaluator at the
lifts at the flow condition of the walk at the nodes it reaches (`EntryEvalFacts.ofFlowLIR`). When the handle of the
blocks of the walk is the handle of the leaves of the route (`blockHLS` with the occurrences `routeOccH`, the island
cores by their hook at the lifts `routeIHL` and the readers `routeRdH`), the leaves of the evaluator represent their
rows (`routeHLeafML`), the flow condition being fit for the leaves (`routeLeafFlowML_of`); the flow condition holds at
the root by the condition of the walk there and the good nodes of the walk (`visitOKLI_lines_keepsOI`): the
evaluator facts and so the facts of the entry at the tuple follow (`routeEntryTupleOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  WRes wgRsBits)

section Visit

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers)
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
  (ws : WordProgram) (carries : Fin S.coupons → Bool) (isIslandC : CExpr S → Bool)
  (X : CompressedExpansion S)

/-- **At the lifts every node reached by the walk is good where the reached leaves of the evaluator have line letters
on their port words and keep the selected parts where the island-aware condition of the occurrences holds**
(Lemmas 13.27, 14.34 and 14.37): the line words and the kept selected parts pass to composites and tensor products
(`keepsSelL_comp`, `keepsSelL_tensor`). -/
theorem visitOKLI_lines_keepsOI (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k →
      (couponOutL ρ k g tu).letters = S.output k) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (c : CExpr S)
    (hleaf : ∀ g, RouteWalkNode carries isIslandC c g → IsEvalLeaf carries isIslandC g →
      ∀ {E : Σ u v, OExpr S u v} {qs : List ℕ}, CExpr.expandVars X ws g = some (E, qs) →
        (CExpr.OccReadOI carries isIslandC g → T.KeepsSelL readers hreaders couponOutL laws mat A act E.2.2) ∧
          (∀ a ∈ E.1, ∀ l, M.isLine (T.lo l a)) ∧ ∀ a ∈ E.2.1, ∀ l, M.isLine (T.lo l a)) :
    VisitOKLI ws carries isIslandC X
      (fun (_ : H) {u v} _ => (∀ a ∈ u, ∀ l, M.isLine (T.lo l a)) ∧ ∀ a ∈ v, ∀ l, M.isLine (T.lo l a))
      (fun (_ : H) {_u _v} e => T.KeepsSelL readers hreaders couponOutL laws mat A act e) c := by
  refine visitOKLI_of_reached ws carries isIslandC X _ _ c (fun g hg hev {E} {qs} hE ρ => ?_) ?_ ?_ ?_ ?_ c
    RouteWalkNode.root
  · obtain ⟨hk, hu, hv⟩ := hleaf g hg hev hE
    exact ⟨⟨hu, hv⟩, hk⟩
  · intro u v w e e' he he' ρ
    exact ⟨(he ρ).1, (he' ρ).2⟩
  · intro u v w e e' he he' ρ
    exact T.keepsSelL_comp couponLetters hA (he ρ) (he' ρ)
  · intro u v u' v' e e' he he' ρ
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rcases List.mem_append.mp ha with ha | ha
      · exact (he ρ).1 a ha
      · exact (he' ρ).1 a ha
    · rcases List.mem_append.mp ha with ha | ha
      · exact (he ρ).2 a ha
      · exact (he' ρ).2 a ha
  · intro u v u' v' e e' he he' ρ
    exact T.keepsSelL_tensor couponLetters hA hT hR (he ρ) (he' ρ)

end Visit

section Tuple

variable {L : ExactFieldPresentation} {RT : RecordDatum L} [RT.PrincipalReaders] {laws : RT.Laws}
  {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (leafRP leafOP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (WRes (Fin M.blocks → Tb.Entry) (List (Tok RT × (H × H))))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H)))
    (wgRsBits (aToksBits RT H) Tb LB))
  (islandColP : Program (WEnvL Tb Gl R₀ H d × (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))) ×
      List (Tok RT × (H × H)))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H))
      (aToksBits RT H))) (colBits Tb LB))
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
  (mvProgram : ATokMoveEP T readers hreaders un hun act (wenvLBits Tb LB Gl R₀ H d)) (Cw ew : ℕ) (c₀ : Fin M.blocks)
  (hrL : ∀ a, readers a ≤ d)
  (wsOf : I → WordProgram) (cOf : I → CExpr R₀.signature)
  (xl : Letter → Fin R₀.letters) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  {Am : H → Matrix RT.Reg RT.Reg L.K} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T Am act readers hreaders τ) (P₁ : DecoProgram) (D₀ : DecoReading R₀)
  (hcount : ∀ a, R₀.readerCount (un a) = RT.readerCount a) (vz : ℕ → RT.Perms) (κ : ℕ → H)
  (hunlo : ∀ l a, un (T.lo l a) = a) (hlo : ∀ x l, loT (tl x l) = T.lo l (xl x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (xl x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (xl (dualLetter x)) = (T.σ (xl x))⁻¹) (hS : T.ActsOnSorts readers hreaders act)
  (P₀ : DecoProgram)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (Im : T.CouponImage mat) (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (couponLetters : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
    (couponOut k g su).letters = RT.signature.output k)
  (WL : WordLines M) (Aw : H → Matrix RT.Reg RT.Reg L.K)
  (lo' : Letter → Fin RT.letters) (hd' : ∀ a, lo' (dualLetter a) = RT.dual (lo' a))
  (hF' : ∀ a, Forced RT laws (letterCapOf lo' hd' a)) (carries : Fin RT.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e → RT.Perms → SelWord RT → Fin M.blocks →
      Tb.Entry)
  (cl : ℕ → Fin RT.letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) (hr : ∀ a, RT.readerCount a ≤ d)
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb) (gateE : Letter → ℕ → RT.Perms → Pt.LEntry)
  (idE : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → RT.Perms → Fin M.blocks → Pt.Entry)
  (Or Ir : ℕ → DecoSel RT RT.Perms) (Qw : CExpr R₀.signature → H → ℕ → Prop)
  (closeL localL stripL leafL : ℕ → Bool)

local notation "PT" => typedDecoProgram T xl tl P₁
set_option quotPrecheck false in
local notation "DT" => tdReading D₀ loT un hcount vz P₁ act κ
set_option quotPrecheck false in
local notation "HC" => refCons_typed T un xl tl P₁ (DT) hmate hdual
  (hlo : ∀ x l, (DT).lo (tl x l) = T.lo l (xl x)) hunlo
set_option quotPrecheck false in
local notation "ART" => liftSelReliftTD xl tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS
set_option quotPrecheck false in
/-- The typed terms of the typed decorated program. -/
local notation "AL" => liftSelTyped T readers hreaders un hun act (PT) (DT) hunlo hS (HC)
set_option quotPrecheck false in
/-- The typed terms with the move of the relifting algebra. -/
local notation "AM" => LiftSelAlg.withMove (AL) (ART).move (ART).den_move
local notation "EL" => WEnvL Tb Gl R₀ H d
/-- The expansion of the route, with unread rail caps. -/
local notation "XR" => datumExpansionAt lo₀ hd₀ rail table₀
/-- The word program of the environment. -/
local notation "WS" => eraseDecorated P₀
local notation "IP" => EvenProg.inPC T (XR) (WS)
local notation "OP" => EvenProg.outPC T (XR) (WS)
/-- The coupon outputs at the lifts read from the coupon outputs of the typed datum. -/
local notation "OUTL" => couponOutLOf T readers hreaders un hun Im couponOut
set_option quotPrecheck false in
/-- The consistent labellings at the lifts. -/
local notation "CONS" => fun (ρ : H) {_u _v : List (Fin R₀.letters)}
  (e : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature _u _v) ℓ =>
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers ρ e ℓ
set_option quotPrecheck false in
/-- The line words at the lifts: the letters of the port words are lines at every lift. -/
local notation "LINE" => fun (_ : H) {u v : List (Fin R₀.letters)}
  (_ : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature u v) =>
    (∀ a ∈ u, ∀ l, M.isLine (T.lo l a)) ∧ ∀ a ∈ v, ∀ l, M.isLine (T.lo l a)
set_option quotPrecheck false in
/-- The selected parts kept at the lifts. -/
local notation "KEEPS" => fun (_ : H) {_u _v : List (Fin R₀.letters)}
  (e : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature _u _v) => T.KeepsSelL readers hreaders (OUTL) laws mat Aw act e
set_option quotPrecheck false in
/-- The full rows at the lifts, the rows of the walk. -/
local notation "ROWL" => fun ρ {_u _v} e ℓ h s tu tv eu ev c =>
  WL.fullRowOfL T readers hreaders mat Aw hsize ρ e ℓ h s tu tv eu ev c

include couponLetters in
/-- **The facts of an entry at a tuple from the walk at the relift and the leaves of the route**
(Lemmas 13.25, 13.27, 14.34, 14.36 and 14.37): at a tuple `z` of the listed coordinates of the
closed expansion `E`, with the environment
program reading off the expression `c`, the program `P₀` and a base, and walk facts `W` at the relifting algebra of the
typed decorated program of `P₁` whose handle of the blocks is the handle of the leaves of the route (`hHL`), the facts
of the entry hold with the evaluator at the lifts at the flow condition of the walk at the nodes it reaches from `c`:
its leaves represent their rows by `routeHLeafML` (the flow fit for the leaves by `routeLeafFlowML_of`, the island cores
reached by the walk with the facts of an island core `hcf`, the probe hypotheses over an expansion whose tables agree
with those of the route at the table nodes of the text, `hbrP`), and the flow at the condition `CE` of the evaluator
holds at the root (`hflE`) and the good nodes reached by the walk (`visitOKLI_lines_keepsOI` from `hvis`). -/
def routeEntryTupleOf (x : I) {E : OExpr R₀.signature [] []} {ps : List ℕ} (z : Fin ps.length → Fin d)
    (rec : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E → L.K)
    (c : CExpr R₀.signature) (b : EvenProg.TDBase Tb Gl)
    (henv : envInP.run (x, List.ofFn z) = (((c, P₀), List.ofFn z), b)) (hy : (List.ofFn z).length ≤ nVars c)
    (e : EL)
    (he : (EvenProg.envLP Tb LB Gl T (XR) letterP letter_run code act code₀).run (((c, P₀), List.ofFn z), b) = e)
    (hexp : CExpr.expandVars (XR) (WS) c = CExpr.expandVars (XR) (wsOf x) (cOf x))
    (HoutL : CExpr R₀.signature → List (Fin d) → ℕ → H → (ART).Sel → (ART).Sel)
    (isIslandC : CExpr R₀.signature → Bool)
    (W : TDLegWalk Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC (XR)
      code mvProgram (fun _ : Unit => ART) (fun _ σ => σ.1) Cw ew (List.ofFn z) c P₀ () (fun _ => HoutL) isIslandC e)
    (CE : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (ART).Sel → Prop)
    (letterH : Letter → RT.Perms → (decoAlg (PT) (DT)).Sel → Fin M.blocks → Tb.Entry)
    (CwH : CExpr R₀.signature → H → ℕ → RT.Perms → (decoAlg (PT) (DT)).Sel → Prop)
    (letE : H → RT.Perms → H → (Σ a : Fin R₀.letters, Fin (readers a)) → Fin M.blocks → Tb.Entry)
    (emptyE : H → RT.Perms → H → Fin M.blocks → Tb.Entry)
    (hrep : ∀ (k : Fin R₀.signature.coupons) (g : RT.Perms) (ρ : H) (h : RT.Perms) (s : H)
      (tu : List (Σ a : Fin R₀.letters, Fin (readers a))) (col : Fin M.blocks)
      (eu : tu.map Sigma.fst = R₀.signature.input k)
      (ev : (EvenProg.occOutL T.σ (T.moveSel readers hreaders) (T.outSelL readers hreaders (OUTL)) k g ρ h
        tu).map Sigma.fst = R₀.signature.output k), routeOccOK M T readers hreaders (OUTL) mat Aw act k g ρ h s tu →
      ∃ x : Tb.Entry, Tb.Represents x (WL.fullRowOfL T readers hreaders mat Aw hsize ρ
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g h s tu
        (EvenProg.occOutL T.σ (T.moveSel readers hreaders) (T.outSelL readers hreaders (OUTL)) k g ρ h tu) eu ev col))
    (hrepR : ∀ (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters)) (hv : ls = R₀.signature.output k)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (occReadExpr (S := R₀.signature) k ls hv))
      (ρ : H) (tu : TSel readers) (col : Fin M.blocks) (eu : tu.map Sigma.fst = R₀.signature.input k)
      (ev : (T.outSelL readers hreaders (OUTL) ρ (occReadExpr k ls hv) ℓ tu).map Sigma.fst = ls),
      routeOccROK M T readers mat Aw act k ls hv ℓ ρ tu →
      ∃ x : Tb.Entry, Tb.Represents x (WL.fullRowOfL T readers hreaders mat Aw hsize ρ (occReadExpr k ls hv) ℓ 1 1 tu
        (T.outSelL readers hreaders (OUTL) ρ (occReadExpr k ls hv) ℓ tu) eu ev col))
    (couponSel : CouponSelL laws couponOut carries M.isLine)
    (hbankT : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e) (h : RT.Perms) (su sv : SelWord RT)
      (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      RT.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) → InLines Tb.rep (WL.fullRowOf hsize e ℓ h su sv eu ev c))
    (hleafT : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e) (h : RT.Perms) (su sv : SelWord RT)
      (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      e.IsLeaf carries → RT.ConsistentNode laws e ℓ → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) →
        Tb.Represents (leaf e ℓ h su c) (WL.fullRowOf hsize e ℓ h su sv eu ev c))
    (hHO : TypedHandleRepOn laws T Im lo₀ hd₀ table₀ (WS) (PT) (DT) Tb couponOut hr code WL Or Qw CwH
      (memoHOS laws T Im lo₀ table₀ (WS) lo' hd' hF' (PT) (DT) Tb couponOut carries leaf letterH cl tr trLabel hr Pt
        Rd gateE idE Or Ir))
    (ML : MultLines M hsize)
    (tableP : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
    {Q : CExpr R₀.signature → (decoAlg (PT) (DT)).Sel → Prop}
    {Pi : ProbeTables M hsize Λ val} (Ri : ReadTables Pi Tb) {K : ℕ}
    {LH : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → Pi.LEntry}
    {SH : CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → List (Fin d) → ℕ →
      H → RT.Perms → H → (AM).Sel → Fin M.blocks → (Fin M.blocks → Pi.Entry) → Pi.Entry}
    {PH : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (AM).Sel → Fin M.blocks → Pi.Entry}
    (HP : ProbeHypsL code hr hrL (OP) (WS)
      (turnCoords (datumExpansionAt lo₀ hd₀ rail tableP) (letterCupOf lo₀ hd₀) (WS)) (decoAlg (PT) (DT)) T.σ (AM) Pi
      (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) LH SH PH (datumExpansionAt lo₀ hd₀ rail tableP) Or Q K
      (fun ρ {_u _v} e ℓ => RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers ρ e ℓ)
      (T.outSelL readers hreaders (OUTL)) (fun w l => T.word w l) (fun tw l => T.selWord readers hreaders tw l)
      (fun ρ {u v} e ℓ h s tv ev c => ML.mrow (T.typedVal laws mat Aw readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h
        s) (T.selWord readers hreaders tv (leftLift T.σ v ρ)) (T.letters_selWord readers hreaders tv _ ev) c)
      (fun ρ {u _v} e ℓ h s => ML.lmatM (T.typedVal laws mat Aw readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s)))
    (hinPP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail tableP) (WS) c = some (E, ps) → (IP) c = wordPerm T.σ E.1)
    (houtPP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail tableP) (WS) c = some (E, ps) → (OP) c = wordPerm T.σ E.2.1)
    (htopP : ∀ c : CExpr R₀.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R₀.signature u v}
      {ps : List ℕ}, CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail tableP) (WS) c = some (E, ps) →
        ∀ (ρ : H) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E.2.2),
          RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers ρ E.2.2 ℓ →
            SymPlGH.Evaluation.Odd.Record.Expr.top E.2.2 ℓ = 1)
    (hK : 1 ≤ K) (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (hreadT : ∀ (x : Σ a : Fin RT.letters, Fin (RT.readerCount a)) (c' : Fin M.blocks) (r : Fin Pi.n),
      InLines Tb.rep (M.readRow hsize [x] rfl c' (Pi.rep r)))
    (hmate₀ : ∀ x, T.σ (lo₀ (dualLetter x)) = (T.σ (lo₀ x))⁻¹)
    (hA : TwistLaws RT Aw act) (hT : TwistsLetters Aw T laws) (hR : TwistsReaders Aw T readers hreaders)
    (hact : ∀ g, act 1 g = g)
    (hlet : ∀ (l : H) (g : RT.Perms) (s : H) (x : Σ a : Fin R₀.letters, Fin (readers a)) (c : Fin M.blocks),
      (∀ l' : H, M.isLine (T.lo l' x.1)) →
      Tb.Represents (letE l g s x c) (WL.idRowL T readers hreaders R₀.signature mat Aw hsize l g s [x] c))
    (hemp : ∀ (l : H) (g : RT.Perms) (s : H) (c : Fin M.blocks),
      Tb.Represents (emptyE l g s c) (WL.idRowL T readers hreaders R₀.signature mat Aw hsize l g s [] c))
    (hinI : ∀ (l : H) (g : RT.Perms) (s : H) (tu : TSel readers) (c : Fin M.blocks),
      (∀ (l' : H), ∀ a ∈ tu.letters, M.isLine (T.lo l' a)) →
      InLines Tb.rep (WL.idRowL T readers hreaders R₀.signature mat Aw hsize l g s tu c))
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (XR) (WS) c = some (E, ps) → (IP) c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (XR) (WS) c = some (E, ps) → (OP) c = wordPerm T.σ E.2.1)
    (SL : LiftedSelLaws T.σ act (T.moveSel readers hreaders)
      (fun ρ {_u _v} e ℓ => RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers ρ e ℓ)
      (T.outSelL readers hreaders (OUTL)))
    (htop : ∀ c : CExpr R₀.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R₀.signature u v}
      {ps : List ℕ}, CExpr.expandVars (XR) (WS) c = some (E, ps) →
        ∀ (ρ : H) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E.2.2),
          RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers ρ E.2.2 ℓ →
            SymPlGH.Evaluation.Odd.Record.Expr.top E.2.2 ℓ = 1)
    (hwb : ∀ c : CExpr R₀.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (XR) (WS) c = some (E, ps) →
        ∀ p ∈ turnCoords (XR) (letterCupOf lo₀ hd₀) (WS) c, p < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2)
    (OI : CExpr R₀.signature → List (Fin d) → ℕ → H → (ART).Sel → Prop)
    (hOIc : ∀ (f g : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (ART).Sel),
      OI (.comp f g) y off ρ σ → OI f (y.take (nVars f)) off ρ σ ∧
        OI g (y.drop (nVars f)) (off + nWord f) ρ (outOL code act (IP) (OP) (WS) (ART) HoutL f (y.take (nVars f)) off ρ
          σ))
    (hOIt : ∀ (f g : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (ART).Sel),
      OI (.tensor f g) y off ρ σ →
      OI f (y.take (nVars f)) off (permLift ((OP) g) ρ)
          ((ART).move (topCL code act (IP) (OP) g (y.drop (nVars f)) ρ) (permLift ((IP) f) (permLift ((OP) g) ρ))
            ((ART).take (inLen (WS) f) σ)) ∧
        OI g (y.drop (nVars f)) (off + nWord f) ρ ((ART).drop (inLen (WS) f) σ))
    (hout : ∀ (c : CExpr R₀.signature), IsLeafC c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (XR) (WS) c = some (E, ps) →
        ∀ (ρ : H) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E.2.2) (y : List (Fin d))
          (off : ℕ), RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers ρ E.2.2 ℓ →
          Agrees code hrL E.2.2 ℓ ps y →
          OracleFits (turnCoords (XR) (letterCupOf lo₀ hd₀) (WS)) (decoAlg (PT) (DT)) Or Q c off →
          Agrees code hrL E.2.2 ℓ (wordCoords (WS) (XR) (turnCoords (XR) (letterCupOf lo₀ hd₀) (WS)) c)
            (oracleTurns hr (decoAlg (PT) (DT)) Or c off) →
          ∀ (σ : (AL).Sel) (tu : List (Σ a : Fin R₀.letters, Fin (readers a))), (AL).den σ = tu →
            tu.map Sigma.fst = E.1 → OI c y off ρ σ →
              (AL).den (HoutL c y off ρ σ) = T.outSelL readers hreaders (OUTL) ρ E.2.2 ℓ tu)
    (hflow_oi : ∀ (f g : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : RT.Perms) (s : H)
      (σ : (ART).Sel) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (XR) (WS) (.comp f g) = some (E, ps) →
      (isIslandC (.comp f g) || occReadNode carriesC f g) = false →
      FlowLI code act (IP) (OP) (WS) (ART) HoutL carriesC isIslandC (XR) (LINE) (KEEPS) CE W.C' T.σ (.comp f g) y off
        ρ h s σ →
        OI f (y.take (nVars f)) off ρ ((ART).move h (permLift ((IP) f) ρ) σ))
    (hOIleaf : ∀ c y off ρ h s σ, IsEvalLeaf carriesC isIslandC c →
      FlowLI code act (IP) (OP) (WS) (ART) HoutL carriesC isIslandC (XR) (LINE) (KEEPS) CE W.C' T.σ c y off ρ h s σ →
        OI c y off ρ ((ART).move h (permLift ((IP) c) ρ) σ))
    (hHL : W.HL = blockHLS (AM) Tb (IP)
      (routeOccH Tb R₀ d T readers hreaders un hun act (PT) (DT) hunlo hS (HC) (OUTL) (ROWL)
        (routeOccOK M T readers hreaders (OUTL) mat Aw act) hrep code)
      (tdIdCol T readers hreaders un hun act (PT) (DT) hunlo hS (HC) Tb letE emptyE)
      (tdH11A Tb R₀ d T readers hreaders act (AM) code (IP) (OP) (WS) isIslandC
        (routeIHL Tb T readers hreaders act code (IP) (OP) (WS) (AM) Pi Ri closeL localL stripL LH SH PH)
        (tdBH T readers hreaders un hun act (PT) (DT) hunlo hS (HC) Im lo₀ table₀ (WS) lo' hd' hF' Tb couponOut carries
          leaf letterH cl tr trLabel hr Pt Rd gateE idE Or Ir
          (routeRdH Tb R₀ d T readers hreaders un hun act (PT) (DT) hunlo hS (HC) couponOut carries leaf Im (OUTL)
            (ROWL) (routeOccROK M T readers mat Aw act) hrepR code))
        HoutL))
    (hcf : ∀ c', RouteWalkNode carriesC isIslandC c c' → IsEvalLeaf carriesC isIslandC c' →
      CoreFactsL (XR) (WS) isIslandC closeL localL stripL leafL c')
    (hbrP : c.TablesAll (fun l s t => tableP l (portWordAt (WS) s) (portWordAt (WS) t) =
      table₀ l (portWordAt (WS) s) (portWordAt (WS) t)))
    (hbank : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (XR) (WS) c = some (E, ps) →
      ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (h : RT.Perms) (s : H) (σ : (ART).Sel),
        FlowLI code act (IP) (OP) (WS) (ART) HoutL carriesC isIslandC (XR) (LINE) (KEEPS) CE W.C' T.σ c y off ρ h s σ →
      ∀ (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E.2.2)
        (tu tv : List (Σ a : Fin R₀.letters, Fin (readers a))) (eu : tu.map Sigma.fst = E.1)
        (ev : tv.map Sigma.fst = E.2.1) (col : Fin M.blocks),
        RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers ρ E.2.2 ℓ →
        T.KeepsSelL readers hreaders (OUTL) laws mat Aw act E.2.2 →
        tv = T.outSelL readers hreaders (OUTL) ρ E.2.2 ℓ (T.moveSel readers hreaders h (leftLift T.σ E.1 ρ) tu) →
          InLines Tb.rep (WL.fullRowOfL T readers hreaders mat Aw hsize ρ E.2.2 ℓ h s tu tv eu ev col))
    (hCw : ∀ c y off ρ h s σ, IsWordNode c → CE c y off ρ h s σ →
      WordBlockFacts M T (XR) (WS) lo₀ hd₀ table₀ Qw c ρ off)
    (hCin : ∀ c y off ρ h s σ, IsWordNode c → CE c y off ρ h s σ →
      CwH c ρ off 1 ((ART).move h (permLift ((IP) c) ρ) σ).1)
    (hCL : ∀ c y off ρ h s σ, IsWordNode c → CE c y off ρ h s σ → ∀ {E : Σ u v, OExpr R₀.signature u v}
      {ps : List ℕ}, CExpr.expandVars (XR) (WS) c = some (E, ps) → ((ART).den σ).map Sigma.fst = E.1)
    (hvis : ∀ g, RouteWalkNode carriesC isIslandC c g → IsEvalLeaf carriesC isIslandC g →
      ∀ {E : Σ u v, OExpr R₀.signature u v} {qs : List ℕ}, CExpr.expandVars (XR) (WS) g = some (E, qs) →
        (CExpr.OccReadOI carriesC isIslandC g → T.KeepsSelL readers hreaders (OUTL) laws mat Aw act E.2.2) ∧
          (∀ a ∈ E.1, ∀ l, M.isLine (T.lo l a)) ∧ ∀ a ∈ E.2.1, ∀ l, M.isLine (T.lo l a))
    (RL : LiftedRowLaws hsize T.σ act (T.moveSel readers hreaders) (CONS) (LINE) (KEEPS)
      (T.outSelL readers hreaders (OUTL)) (ROWL))
    (ho : CExpr.OccReadOI carriesC isIslandC c)
    (hroot : ∀ ℓ, RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers 1 E ℓ →
      rec ℓ = M.rootRead hsize c₀ (WL.fullRowOfL T readers hreaders mat Aw hsize 1 E ℓ 1 1 [] [] rfl rfl c₀))
    (hcons : ∀ ℓ, rec ℓ ≠ 0 → RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers 1 E ℓ)
    (huniq : ∀ (ℓ ℓ' : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E) (y τ : List (Fin d)),
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers 1 E ℓ →
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers 1 E ℓ' →
      Agrees code hrL E ℓ ps y → Agrees code hrL E ℓ' ps y →
      Agrees code hrL E ℓ (wordCoords (WS) (XR) (turnCoords (XR) (letterCupOf lo₀ hd₀) (WS)) c) τ →
      Agrees code hrL E ℓ' (wordCoords (WS) (XR) (turnCoords (XR) (letterCupOf lo₀ hd₀) (WS)) c) τ → ℓ = ℓ')
    (hfit : OracleFits (turnCoords (XR) (letterCupOf lo₀ hd₀) (WS)) (decoAlg (PT) (DT)) Or Q c 0)
    (hdef : ∃ ℓ, RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers 1 E ℓ ∧
      Agrees code hrL E ℓ ps (List.ofFn z) ∧
      Agrees code hrL E ℓ (wordCoords (WS) (XR) (turnCoords (XR) (letterCupOf lo₀ hd₀) (WS)) c)
        (oracleTurns hr (decoAlg (PT) (DT)) Or c 0))
    (hlive : ∀ ℓ, RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers 1 E ℓ →
      Agrees code hrL E ℓ ps (List.ofFn z) → rec ℓ ≠ 0 →
      Agrees code hrL E ℓ (wordCoords (WS) (XR) (turnCoords (XR) (letterCupOf lo₀ hd₀) (WS)) c)
        (oracleTurns hr (decoAlg (PT) (DT)) Or c 0))
    (hflE : EvenProg.FlowIL code act (IP) (OP) (WS) (ART) HoutL carriesC isIslandC CE W.C' T.σ c (List.ofFn z) 0 1 1 1
      ((ART).lit [])) :
    TDEntryTuple Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP
      (XR) letterP letter_run code code₀ mvProgram Cw ew c₀ hrL wsOf cOf x z rec where
  c := c
  P₀ := P₀
  b := b
  henv := henv
  hy := hy
  e := e
  he := he
  hexp := hexp
  AT := ART
  tmT := fun σ => σ.1
  hlitT := rfl
  HoutL := fun _ => HoutL
  isIslandC := isIslandC
  W := W
  hr := hr
  A := decoAlg (PT) (DT)
  tw := Or
  wp := turnCoords (XR) (letterCupOf lo₀ hd₀) (WS)
  Q := Q
  lift := T.σ
  Cons := CONS
  Line := LINE
  Keeps := KEEPS
  outSelL := T.outSelL readers hreaders (OUTL)
  rowL := ROWL
  OR := CExpr.OccReadOI carriesC isIslandC
  Flow := fun c' y off ρ h s σ => RouteWalkNode carriesC isIslandC c c' ∧
    FlowLI code act (IP) (OP) (WS) (ART) HoutL carriesC isIslandC (XR) (LINE) (KEEPS) CE W.C' T.σ c' y off ρ h s σ
  eval := by
    have hF := routeLeafFlowML_of Tb R₀ d T readers hreaders un hun act (PT) (DT) hunlo hS (HC) Im couponOut WL Aw
      code lo₀ hd₀ table₀ rail P₀ carriesC isIslandC (IP) (OP) HoutL Qw CwH xl P₁
      (untypeSel_den_retypeRef xl tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual) c CE W.C'
      (letters_den_retypeRef xl tl loT P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate) hinP hbank hCw hCin hCL
    have hL := routeHLeafML Tb R₀ d T readers hreaders un hun act (PT) (DT) hunlo hS (HC) Im couponOut couponLetters
      WL Aw code hrL lo₀ hd₀ table₀ rail P₀ lo' hd' hF' carries leaf letterH cl tr trLabel hr Pt Rd gateE idE Or Ir
      carriesC isIslandC (IP) (OP) HoutL Qw CwH closeL localL stripL leafL (ART).move (ART).den_move letE emptyE hrep
      hrepR couponSel hbankT hleafT hHO ML tableP Ri HP hinPP houtPP htopP hK hdisj hreadT hmate₀ hA hT hR hact hlet
      hemp hinI hinP houtP SL htop hwb OI hOIc hOIt hout hF c (fun _ _ _ _ _ _ _ _ hf => hf.2.1) hcf hbrP
      (fun c y off ρ h s σ hl hf => hOIleaf c y off ρ h s σ hl hf.2.2) (CExpr.OccReadOI carriesC isIslandC)
    have hvisit := visitOKLI_lines_keepsOI T readers hreaders (OUTL) (WS) carriesC isIslandC (XR)
      (letters_couponOutLOf T readers hreaders un hun Im couponOut hunlo couponLetters) hA hT hR c hvis
    refine EntryEvalFacts.ofFlowLIR code act (IP) (OP) (WS) (ART) Tb carriesC isIslandC hr hrL (XR)
      (turnCoords (XR) (letterCupOf lo₀ hd₀) (WS)) Q T.σ (CONS) (LINE) (KEEPS) (T.outSelL readers hreaders (OUTL))
      (ROWL) CE W.C' (tw := Or) (HoutL := HoutL) (HL := W.HL) RL hinP houtP htop hwb OI hOIc hOIt hout hflow_oi hbank
      ?_ ho hroot hcons
      huniq hfit ⟨hflE, hvisit⟩ hdef hlive
    intro c' hl hor E' ps' hE ρ ℓ y off hc hy' hfit' hw h s σ tu htu hf eu tv ev col htv
    rw [hHL]
    exact hL c' hl hor hE ρ ℓ y off hc hy' hfit' hw h s σ tu htu ⟨hor, hf⟩ eu tv ev col htv

end Tuple

end SymPlGH.Record.Direct
