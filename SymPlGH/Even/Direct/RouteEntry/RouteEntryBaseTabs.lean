module

public import SymPlGH.Util.KernelRw
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryEnvBase
public import SymPlGH.Even.Direct.Route.RouteEnvBaseTabs
public import SymPlGH.Util.KernelTactics

/-!
# The tables of the base of an entry of the route at the walk of the input

Lemma 14.37: the base of the environment of an
entry of the route on the input has the tables of the typed program of the walk of the input at the typed reading of
the tuple (`routeEntry_hT`; `routeEnvIn_baseTabsS` with the parts of the environment computed at the input:
`routeEnv_expr`, `routeEnv_pc`, `routeEnv_positions`, `routeEnv_marks`), when the fallbacks of the tables are the
fixed tables over an alphabet holding the typed letters and the oracle values are read off the two typed tables of
the base.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB NodeTablePrograms)
open SymPlGH.Record.Direct.KeyRuns (KeySLP keySLPBits compactDecoW phiTableW slpChains)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps letterBits permsBits swBits colBits eBits TDBase envLInBits)

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Record.Direct.CutGraph SymPlGH.Record.Direct.StrandProg

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

set_option quotPrecheck false
set_option hygiene false

/-- The typed datum of the route. -/
local notation "RT" => routeTDatum X
/-- The lifted letters of the route. -/
local notation "TLr" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
/-- The typed letters of the route. -/
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)
/-- The action of the twists on the slot permutations of the route. -/
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
/-- The rows of list `1` of the table side of the route. -/
local notation "LO" => (routeTableSide X).NT.listOne
/-- The letters of the transport at the core of the route. -/
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
/-- The transport label of the route. -/
local notation "TL" => (routeTable X (routeTyping X)).transportLabel
/-- The cores of the route. -/
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
/-- The final state of the replay of the design at an input. -/
local notation "PF" x:max => ((routeDesignAt X d Cp finite).replay.run x).1
/-- The final states of the replay of the design. -/
local notation "PFf" => fun x => ((routeDesignAt X d Cp finite).replay.run x).1
/-- The readers of the letters of the route are positive. -/
local notation "HP" => routeReaders_pos X (routeML X)
/-- The table pieces of the letters of the route. -/
local notation "TPr" => letterSrcTablePieces (transportLabel := TL) (coreOf := CO) LO
/-- The compressed program of the walk at an input. -/
local notation "PFX" x:max => routeFamPf X PFf HP (fun _ => TPr) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
  (routeEnvS X d Cp finite) x
/-- The expression of the walk at an input. -/
local notation "CFX" x:max => routeFamCf X PFf HP (routeEnvS X d Cp finite) x
/-- The shared words of the walk at an input. -/
local notation "WSX" x:max => routeFamWs X PFf HP (fun _ => TPr) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) x
/-- The values of the shared group words at the leaves of a tuple. -/
local notation "VZX" x:max y:max => fun h => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (WSX x)
  (liftLeaf TLr (textLabelCode RT) (EvenProg.outPC TLr (routeEx X) (eraseDecorated (PFX x))) (CFX x) y) h).left
/-- The twists of the decorations from the typing table of the start marks. -/
local notation "KAX" x:max => routeKappaL TLr (routeEx X) (eraseDecorated (PFX x)) (CFX x) (routeFamMk X PFf x) (WSX x)
  (PFX x)
/-- The program of the typing starts of the family. -/
local notation "MKP" => routeTypingMarksFamilyProgram (routeNTPrograms X) (routeEnvQ X) (routeEx X)
  (routeNTPrograms X).readLetter (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (routeEnvLegsRP X)
  (routeEnvNslProgram X) (routeEnvTtProgram X) (routeEnvTbProgram X) (routeNTPrograms X).listOne (InputBits D)
  (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1 (routeEnvCE X d Cp finite).2


/-- The ledger group of the environment tables is commutative. -/
local instance routeETComm (ET : RouteEnvTables X) : CommGroup ET.Λ := ET.instΛ

set_option maxHeartbeats 1000000 in
open SymPlGH.Evaluation.Odd.Record.EvenProg in
/-- **The base of an entry of the route at an input has the tables of the typed program of the walk** (Lemma 14.37):
at the typed reading of the tuple (the reading of the start marks of the walk, the values of the shared group words
at the leaves of the tuple, the twists of the typing table), over tables `ET` whose fallbacks are the fixed tables
of the read cups, the read caps and the transports over an alphabet holding the typed letters, whose leaves,
transports and currents are read by their programs, and whose oracle values `Or`, `Ir` are held by the two typed
tables of the base. The field `hT` of the premises of an entry at a tuple. -/
theorem routeEntry_hT (ET : RouteEnvTables X)
    (hloP : ∀ a, ET.loProgram.run a = (routeEx X).letterOf a) (hKs : 1 ≤ ET.Ks) (x : Input D)
    (y : List (Fin (textLabelCount RT))) (alpha : List Letter) (htlA : ∀ a l, 𝐭𝐥 a l ∈ alpha)
    (lo' : Letter → Fin (RT).letters) (hd' : ∀ a, lo' (dualLetter a) = (RT).dual (lo' a))
    (hF' : ∀ a, Forced (RT) ET.lawsE (letterCapOf lo' hd' a))
    (table : ℕ → (u v : Word) → Option (OExpr (RT).signature (u.map lo') (v.map lo')))
    (lo : ℕ → Letter → Fin (RT).letters) (cl : ℕ → Fin (RT).letters) (tr : Letter → ℕ → ℕ)
    (tp : Letter → ℕ → Fin (RT).signature.coupons)
    (tin : ∀ x M, (RT).signature.input (tp x M) = [lo M x, cl M])
    (tout : ∀ x M, (RT).signature.output (tp x M) = [cl (tr x M), lo M x])
    (couponOut : Fin (RT).signature.coupons → (RT).Perms → SelWord (RT) → SelWord (RT))
    (carries : Fin (RT).signature.coupons → Bool)
    (leaf : ∀ {u v : List (Fin (RT).letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr (RT).signature u v),
      SymPlGH.Evaluation.Odd.Record.Expr.Labels (RT).Perms (RT).readerCount e →
      (RT).Perms → SelWord (RT) → Fin ET.ME.blocks → ET.Tb.Entry)
    (hcup : letI := ET.instΛ; ET.cupFbP = cupTableProgram (datumExpansion lo' hd' table) (letterCupOf lo' hd') ET.Tb couponOut
      carries leaf (letterCupH lo' (SelAlg.explicit (RT)) ET.Tb leaf) ET.LB alpha)
    (hcap : letI := ET.instΛ; ET.capFbP = capTableProgram (R := RT) (laws := ET.lawsE) (M := ET.ME)
      (datumExpansion lo' hd' table) (letterCapOf lo' hd') hF' ET.Tb
      couponOut carries leaf ET.LB alpha)
    (htrFb : letI := ET.instΛ; ET.trFbP = trTablePS lo cl tr tp tin tout ET.Tb couponOut carries leaf ET.LB alpha ET.Gl)
    (hFbW : letI := ET.instΛ; ET.FbW = fbWTyped (laws := ET.lawsE) (M := ET.ME)
      alpha lo' hd' hF' table lo cl tr tp tin tout ET.Tb couponOut carries
      leaf ET.LB ET.Gl)
    {leafCol : (RT).Perms → SelWord (RT) → Fin ET.ME.blocks → ET.Tb.Entry}
    (hleafP : ∀ h s, ET.leafP.run (h, s) = leafCol h s)
    (hleafW : letI := ET.instΛ; ∀ h s, cw ET.Tb ET.LB (leafCol h s) ≤ ET.LK * ((swBits (R := RT)).size s + 1))
    (hleafCol : ∀ h s, leafCol h s = fun col =>
      leaf (SymPlGH.Evaluation.Odd.Record.Expr.id (SelWord.letters s)) (1 : (RT).Perms) h s col)
    (hG : ∀ x N, N ∈ ET.Gl → tr x N ∈ ET.Gl) (htrP : ∀ x N, ET.trProgram.run (x, N) = tr x N)
    (hlast : ∀ (P : DecoProgram) (i : ℕ), i < (typedDecoProgram TLr (routeEx X).letterOf 𝐭𝐥 P).length →
      ∀ b, lastCur (pw (eraseDecorated (typedDecoProgram TLr (routeEx X).letterOf 𝐭𝐥 P)) i b) ∈ ET.Gl)
    (hcl : ∀ N ∈ ET.Gl, ET.clP.run N = cl N) (Or Ir : ℕ → DecoSel (RT) (RT).Perms)
    (hor : ∀ off, otAt ((routeEnvIn X d Cp finite ET).run (x, y)).2.2.2.1 off = (Or off).tokens)
    (hir : ∀ off, otAt ((routeEnvIn X d Cp finite ET).run (x, y)).2.2.2.2 off = (Ir off).tokens) :
    letI := ET.instΛ
    BaseTabsS (datumExpansion lo' hd' table) lo cl tr tp tin tout
      (typedDecoProgram TLr (routeEx X).letterOf 𝐭𝐥 (PFX x))
      (tdReading (marksReading (routeEx X).letterOf ET.slot0 (routeFamMarks X (PF x)) y (routeFamVals X))
        (routeTD X (routeTyping X)).lo (routeUntyped X (routeTyping X))
        (routeUntyped_readerCount X (routeTyping X) _ _) (VZX x y) (PFX x) 𝔞 (KAX x))
      (letterCupOf lo' hd') (letterCapOf lo' hd') hF' ET.Tb couponOut carries leaf
      (letterCupH lo' (decoAlg (typedDecoProgram TLr (routeEx X).letterOf 𝐭𝐥 (PFX x))
        (tdReading (marksReading (routeEx X).letterOf ET.slot0 (routeFamMarks X (PF x)) y (routeFamVals X))
          (routeTD X (routeTyping X)).lo (routeUntyped X (routeTyping X))
          (routeUntyped_readerCount X (routeTyping X) _ _) (VZX x y) (PFX x) 𝔞 (KAX x))) ET.Tb leaf)
      lo cl tr tp tin tout Or Ir ET.Gl ET.K ((routeEnvIn X d Cp finite ET).run (x, y)).2 := by
  letI := ET.instΛ
  have h := routeEnvIn_baseTabsS (R₀ := routeRd X) (laws := ET.lawsE) (M := ET.ME)
    (Tb := ET.Tb) (LB := ET.LB) (Gl := ET.Gl) (code := textLabelCode RT)
    (trProgram := ET.trProgram) (leafP := ET.leafP) (LK := ET.LK) (cupFbP := ET.cupFbP) (capFbP := ET.capFbP) (clP := ET.clP)
    (trFbP := ET.trFbP) (FbW := ET.FbW) (Ks := ET.Ks) (K := ET.K) (T := TLr)
    (hreaders := routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (X := routeEx X)
    (letterP := (routeNTPrograms X).readLetter) (letter_run := readLetter_run_route X (routeNTPrograms X))
    (tl := 𝐭𝐥) (tlP := ET.tlP) (htl := ET.htl) (act := 𝔞) (slot0 := ET.slot0) (loProgram := ET.loProgram)
    (railP := routeRailP X) (hrail := routeRailProgram_dual X) (leafFlagP := ET.leafFlagP) (eI := InputBits D)
    (exprP := (routeExprFP (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
      (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (routeRailP X) (routeNTPrograms X).listOne
      (kdOfTagProgram (routeEnvTagProgram X)) TL (routeTableXt X HP) (routeTableBw X) (routeLeafBound X) (routeEnvStsProgram X)
      (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1 (routeEnvCE X d Cp finite).2).comp
        (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount RT)))))
    (PcP := (routePcFP (routeEnvO X) (routeEnvKeyProgram X) (InputBits D) (routeEnvStProgram X d Cp finite)
      (routeEnvCE X d Cp finite).1 (routeEnvCE X d Cp finite).2).comp
        (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount RT)))))
    (phiP := (routePhiFP (routeEnvO X) (routeEnvKeyProgram X) (InputBits D) (routeEnvStProgram X d Cp finite)
      (routeEnvCE X d Cp finite).1 (routeEnvCE X d Cp finite).2).comp
        (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount RT)))))
    (sharedP := (positionsFamilyProgram (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
      (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (couponBound X) (routeEnvNsProgram X) (routeEnvRsProgram X)
      (routeEnvCutsRP X) (routeEnvLegsRP X) slsProgram (routeEnvTtProgram X) (routeEnvTbProgram X) (routeRailP X) (routeEnvPiecesProgram X)
      (routeNTPrograms X).listOne (routeNTPrograms X).listOne (kdOfTagProgram (routeEnvTagProgram X)) TL (routeTableXt X HP)
      (routeTableBw X) (routeLeafBound X) (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1
      (routeEnvCE X d Cp finite).2).comp
        (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount RT)))))
    (origTP := (routeOrigTFP (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
      (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (couponBound X) (routeEnvNsProgram X) (routeEnvRsProgram X)
      (routeEnvCutsRP X) (routeEnvLegsRP X) slsProgram (routeEnvTtProgram X) (routeEnvTbProgram X) (routeRailP X) (routeEnvPiecesProgram X)
      (routeNTPrograms X).listOne (routeNTPrograms X).listOne (kdOfTagProgram (routeEnvTagProgram X)) TL (routeTableXt X HP)
      (routeTableBw X) (routeLeafBound X) (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1
      (routeEnvCE X d Cp finite).2).comp
        (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount RT)))))
    (origIP := (routeOrigIFP (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
      (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (couponBound X) (routeEnvNsProgram X) (routeEnvRsProgram X)
      (routeEnvCutsRP X) (routeEnvLegsRP X) slsProgram (routeEnvTtProgram X) (routeEnvTbProgram X) (routeRailP X) (routeEnvPiecesProgram X)
      (routeNTPrograms X).listOne (routeNTPrograms X).listOne TL (routeTableBw X) (InputBits D)
      (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1 (routeEnvCE X d Cp finite).2).comp
        (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount RT)))))
    (marksProgram := (MKP).comp (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount RT)))))
    (trLabel := TL) (stripLP := routeStripLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
    ET.c₀ (x, y) hloP
    (routeUntyped_readerCount X (routeTyping X) _ _) (fun _ => 1) (routeWord_hlo X)
    (routeUntyped_lo X (routeTyping X) _ _ (routePerm X)) (routeWord_hdual X) (routeWord_hmate X) hKs
    (routeFamVals X) alpha htlA lo' hd' hF' table lo cl tr tp tin tout couponOut carries leaf hcup hcap htrFb hFbW
    hleafP hleafW hleafCol hG htrP (hlast _) hcl Or Ir (by kernel_exact hor)
    (by kernel_exact hir)
  have hw := routeWordVals_getD (R₀ := routeRd X) (code := textLabelCode RT) (T := TLr) (X := routeEx X) (act := 𝔞)
    (hact := (routeSlotTwistR X).act) (hmul := (routeSlotTwistR X).mul)
  simp only [Program.comp_run, projectFirst_run] at h
  rw [routeEnv_positions X d Cp finite x, (routeEnv_pc X d Cp finite x).1, (routeEnv_pc X d Cp finite x).2,
    routeEnv_expr X d Cp finite x, routeEnv_marks X d Cp finite x] at h
  revert h
  rw_kernel_fun hw (eraseDecorated (PFX x)) (CFX x) y (WSX x)
  first | rw_kernel_fun hw (eraseDecorated (PFX x)) (CFX x) y (WSX x) | skip
  rw_kernel (routeEnvKappa_eq (R₀ := routeRd X) (code := textLabelCode RT) (T := TLr) (X := routeEx X) (act := 𝔞)
    (eraseDecorated (PFX x)) (CFX x) y
    (cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X (PF x)) HP TL CO
      (routeRail X) LO TS (respellState (PF x)) TPr (routeEnvSs X d Cp finite x) (routeEnvRd X d Cp finite x)).build
    (PFX x) (routeFamMarks X (PF x)))
  first
  | rw_kernel (routeEnvKappa_eq (R₀ := routeRd X) (code := textLabelCode RT) (T := TLr) (X := routeEx X) (act := 𝔞)
        (eraseDecorated (PFX x)) (CFX x) y
        (cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X (PF x)) HP TL CO
          (routeRail X) LO TS (respellState (PF x)) TPr (routeEnvSs X d Cp finite x) (routeEnvRd X d Cp finite x)).build
        (PFX x) (routeFamMarks X (PF x)))
  | skip
  intro h
  kernel_exact h

end Route

end SymPlGH.Record.Direct
