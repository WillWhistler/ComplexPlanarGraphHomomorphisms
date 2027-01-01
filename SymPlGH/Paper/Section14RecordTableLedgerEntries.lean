module

public import SymPlGH.Paper.Section14RecordPlusEntryProgramLedger
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryTupleData
public import SymPlGH.Paper.Section14RecordPlusEntryPrivHPTupleData

/-!
# The programs and facts of an entry on one ledger from the data of the entry (Lemma 14.37)

On one ledger, the programs and facts of an entry of the table of the expansion `D⁺` (`PlusEntryLedger`) come from its
data (`PlusEntryLedgerData`): a typed datum with its lifted letters and the record of the expansion on its lists, the
expansion of the data being that of a datum (`datumExpansionAt`); the lines, the tables, the programs of the leaves of
the walk at the relift and their facts; the programs of the expression with its decorated program and of the base; the
domain with the vanishing of the marginal off it and off the carried positions; at every tuple of the domain the data
of an entry there (`TDEntryTupleDataA`) and, where its positions are carried, its root data (`TDEntryRootDataA`). The
leaf programs are those of the walk at the relift (`tdLeafRP`, `tdLeafOPKR`, `islandColTD`, with the move `moveRtProgram`),
so the facts at every tuple of the domain are `TDEntryTupleDataA.tuple` (`PlusEntryLedger.ofData`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.UnitEquation SymPlGH.TwoSorted
open SymPlGH.Evaluation.Odd.Record SymPlGH.Record SymPlGH.Core SymPlGH.Bridge
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  permsBits swBits occKeyLBits slotLBits idColLetterBits TDBase tdBaseBits)
open scoped BigOperators

open Classical in
/-- **The data of an entry of the table on one ledger** (Lemma 14.37): a typed datum `RT` with its lifted letters over
the datum of the expansion and the record `recOf` of a closed expression on its lists, whose record on tuples is that of
the expansion; the expansion of the data is the expansion `datumExpansionAt lo₀ hd₀ rail table₀` of a datum; the lines,
the tables of the ledger, the twists of the lifts, the programs of the leaves of the walk at the relift with the
coupons, the tables and the handles they compute, the programs of the expression with its decorated program
(`exprDecoP`, reading `cOf`), of the base, of the domain and of the test of the carried positions (`zstarProgram`); the
vanishing of the marginal of the record off the domain and off the carried positions (`off`, `offZ`); at every tuple of
the domain the data of an entry there (`tup`) and, where its positions are carried, its root data (`root`). -/
structure PlusEntryLedgerData (Q : PlusData) {Ctx : Type} (cb : BitEncoding Ctx) (wsOf : Ctx → WordProgram)
    (cOf : Ctx → CExpr Q.R.signature) (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* Q.L.Kˣ) : Type 1 where
  RT : RecordDatum Q.L
  [principal : RT.PrincipalReaders]
  laws : RT.Laws
  H : Type
  [group : Group H]
  [fintype : Fintype H]
  [decEq : DecidableEq H]
  T : LiftedLetters RT Q.R.letters H
  hreaders : ∀ l a, RT.readerCount (T.lo l a) = Q.readers a
  code : RT.Perms ↪ Fin Q.labels
  recOf : ∀ E : OExpr Q.R.signature [] [], SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms Q.readers E → Q.L.K
  hrec : ∀ E : OExpr Q.R.signature [] [],
    SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord code (recOf E) =
      SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord Q.code (Q.recOf E)
  lo₀ : Letter → Fin Q.R.letters
  hd₀ : ∀ a, lo₀ (dualLetter a) = Q.R.dual (lo₀ a)
  rail : Letter → Bool
  table₀ : ℕ → (u v : Word) → Option (OExpr Q.R.signature (u.map lo₀) (v.map lo₀))
  hX : Q.X = datumExpansionAt lo₀ hd₀ rail table₀
  M : MoritaLines RT laws
  hsize : ∀ b, 0 < M.size b
  Tb : EvenTables M hsize (ScalarLedger Γ k) val
  Gl : List ℕ
  un : Fin RT.letters → Fin Q.R.letters
  hun : ∀ x, RT.readerCount x = Q.readers (un x)
  act : H → RT.Perms → RT.Perms
  xl : Letter → Fin Q.R.letters
  tl : Letter → H → Letter
  loT : Letter → Fin RT.letters
  Am : H → Matrix RT.Reg RT.Reg Q.L.K
  τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))
  hτ : SlotTwist T Am act Q.readers hreaders τ
  hcount : ∀ a, Q.R.readerCount (un a) = RT.readerCount a
  hunlo : ∀ l a, un (T.lo l a) = a
  hlo : ∀ x l, loT (tl x l) = T.lo l (xl x)
  hdual : ∀ x l, tl (dualLetter x) (T.σ (xl x) * l) = dualLetter (tl x l)
  hmate : ∀ x, T.σ (xl (dualLetter x)) = (T.σ (xl x))⁻¹
  hS : T.ActsOnSorts Q.readers hreaders act
  leafP : Program (RT.Perms × SelWord RT) (Fin M.blocks → Tb.Entry) (prodBitEncoding permsBits swBits)
    (colBits Tb (EvenProg.scalarLedgerOps Γ k))
  LK : ℕ
  cupFbP : Program (Word × RT.Perms × SelWord RT × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding EvenProg.letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (EvenProg.eBits Tb (EvenProg.scalarLedgerOps Γ k))
  capFbP : Program (Word × RT.Perms × SelWord RT × SelWord RT × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding EvenProg.letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (EvenProg.eBits Tb (EvenProg.scalarLedgerOps Γ k))
  Pt : ProbeTables M hsize (ScalarLedger Γ k) val
  Rd : ReadTables Pt Tb
  clP : Program ℕ (Fin RT.letters) NB (finBitEncoding RT.letters)
  trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding EvenProg.letterBits NB) NB
  gateEP : Program (Letter × ℕ × RT.Perms) Pt.LEntry
    (prodBitEncoding EvenProg.letterBits (prodBitEncoding NB permsBits))
      (EvenProg.plBits Pt (EvenProg.scalarLedgerOps Γ k))
  idEP : Program ((Σ a : Fin RT.letters, Fin (RT.readerCount a)) × RT.Perms × Fin M.blocks) Pt.Entry
    (prodBitEncoding EvenProg.slotBits (prodBitEncoding permsBits (finBitEncoding M.blocks)))
      (EvenProg.peBits Pt (EvenProg.scalarLedgerOps Γ k))
  s₀ : Σ a : Fin RT.letters, Fin (RT.readerCount a)
  WG : ℕ
  WI : ℕ
  trLabel : ℕ
  letProgram : Program ((H × RT.Perms × H) × (Σ a : Fin Q.R.letters, Fin (Q.readers a))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H)))
      (idColLetterBits Q.readers)) (colBits Tb (EvenProg.scalarLedgerOps Γ k))
  emptyP : Program (H × RT.Perms × H) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H))) (colBits Tb (EvenProg.scalarLedgerOps Γ k))
  LKi : ℕ
  occTP : Program (ℕ × Option (Fin Q.labels) × H × RT.Perms × H × List (Σ a : Fin Q.R.letters, Fin (Q.readers a)))
    ((Fin M.blocks → Tb.Entry) × List (Σ a : Fin Q.R.letters, Fin (Q.readers a)))
    (occKeyLBits RT Q.R.letters Q.readers Q.labels)
    (prodBitEncoding (colBits Tb (EvenProg.scalarLedgerOps Γ k)) (listBitEncoding (slotLBits Q.R.letters Q.readers)))
  mI : ℕ
  rdP : Program (WEnvL Tb Gl Q.R H Q.labels × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb (EvenProg.scalarLedgerOps Γ k) Gl Q.R H Q.labels)
      (wgFrBits (liftStBits RT H) (aToksBits RT H))) (colBits Tb (EvenProg.scalarLedgerOps Γ k))
  rdOP : Program (WEnvL Tb Gl Q.R H Q.labels × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (List (Tok RT × (H × H)))
    (prodBitEncoding (wenvLBits Tb (EvenProg.scalarLedgerOps Γ k) Gl Q.R H Q.labels)
      (wgFrBits (liftStBits RT H) (aToksBits RT H))) (aToksBits RT H)
  islP : Program (WEnvL Tb Gl Q.R H Q.labels × (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))) ×
      List (Tok RT × (H × H)))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb (EvenProg.scalarLedgerOps Γ k) Gl Q.R H Q.labels)
      (prodBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H)) (aToksBits RT H)))
    (colBits Tb (EvenProg.scalarLedgerOps Γ k))
  rtP : Program (WEnvL Tb Gl Q.R H Q.labels × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (WEnvL Tb Gl Q.R H Q.labels × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (prodBitEncoding (wenvLBits Tb (EvenProg.scalarLedgerOps Γ k) Gl Q.R H Q.labels)
      (wgFrBits (liftStBits RT H) (aToksBits RT H)))
    (prodBitEncoding (wenvLBits Tb (EvenProg.scalarLedgerOps Γ k) Gl Q.R H Q.labels)
      (wgFrBits (liftStBits RT H) (aToksBits RT H)))
  tabOP : Program (WEnvL Tb Gl Q.R H Q.labels × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (List (Tok RT × (H × H)))
    (prodBitEncoding (wenvLBits Tb (EvenProg.scalarLedgerOps Γ k) Gl Q.R H Q.labels)
      (wgFrBits (liftStBits RT H) (aToksBits RT H))) (aToksBits RT H)
  islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB
  carriesC : Fin Q.R.signature.coupons → Bool
  exprDecoP : Program Ctx (CExpr Q.R.signature × DecoProgram) cb (prodBitEncoding compressBits decoProgramBits)
  BaseP : Program (Ctx × List (Fin Q.labels)) (TDBase Tb Gl)
    (prodBitEncoding cb (listBitEncoding (finBitEncoding Q.labels))) (tdBaseBits Tb (EvenProg.scalarLedgerOps Γ k) Gl)
  hexpr : ∀ x, (exprDecoP.run x).1 = cOf x
  letterP : Program (ℕ × Bool) ℕ PB NB
  letter_run : ∀ x, letterP.run x = ((datumExpansionAt lo₀ hd₀ rail table₀).letterOf x).val
  d₀ : ℕ
  code₀ : Q.R.Perms ↪ Fin d₀
  mat : ∀ k, Matrix (WordIdx T.dim (Q.R.signature.output k)) (WordIdx T.dim (Q.R.signature.input k)) Q.L.K
  Im : T.CouponImage mat
  couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT
  couponLetters : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
    (couponOut k g su).letters = RT.signature.output k
  cl : ℕ → Fin RT.letters
  tr : Letter → ℕ → ℕ
  hr : ∀ a, RT.readerCount a ≤ Q.labels
  stripL : ℕ → Bool
  carries : Fin RT.signature.coupons → Bool
  leaf : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e → RT.Perms → SelWord RT → Fin M.blocks →
      Tb.Entry
  gateE : Letter → ℕ → RT.Perms → Pt.LEntry
  idE : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → RT.Perms → Fin M.blocks → Pt.Entry
  leafCol : RT.Perms → SelWord RT → Fin M.blocks → Tb.Entry
  letE : H → RT.Perms → H → (Σ a : Fin Q.R.letters, Fin (Q.readers a)) → Fin M.blocks → Tb.Entry
  emptyE : H → RT.Perms → H → Fin M.blocks → Tb.Entry
  lo' : Letter → Fin RT.letters
  hd' : ∀ a, lo' (dualLetter a) = RT.dual (lo' a)
  hF' : ∀ a, Forced RT laws (letterCapOf lo' hd' a)
  WL : WordLines M
  Aw : H → Matrix RT.Reg RT.Reg Q.L.K
  closeL : ℕ → Bool
  localL : ℕ → Bool
  leafL : ℕ → Bool
  KT : ℕ
  Cw : ℕ
  ew : ℕ
  c₀ : Fin M.blocks
  domP : Program (Ctx × List (Fin Q.labels)) Bool (prodBitEncoding cb (listBitEncoding (finBitEncoding Q.labels))) BB
  zstarProgram : Program (Ctx × List (Fin Q.labels)) Bool (prodBitEncoding cb (listBitEncoding (finBitEncoding Q.labels)))
    BB
  off : ∀ (x : Ctx) {E : OExpr Q.R.signature [] []} {ps : List ℕ},
    CExpr.expandVars Q.X (wsOf x) (cOf x) = some (⟨[], [], E⟩, ps) → ∀ z : Fin ps.length → Fin Q.labels,
      domP.run (x, List.ofFn z) = false →
        Finset.sum (@Finset.univ _ (Expr.labelsFintype (G := RT.Perms) Q.readers E)) (fun ℓ =>
          if Agrees code Q.readers_le E ℓ ps (List.ofFn z) then recOf E ℓ else 0) = 0
  offZ : ∀ (x : Ctx) {E : OExpr Q.R.signature [] []} {ps : List ℕ},
    CExpr.expandVars Q.X (wsOf x) (cOf x) = some (⟨[], [], E⟩, ps) → ∀ z : Fin ps.length → Fin Q.labels,
      domP.run (x, List.ofFn z) = true → zstarProgram.run (x, List.ofFn z) = false →
        Finset.sum (@Finset.univ _ (Expr.labelsFintype (G := RT.Perms) Q.readers E)) (fun ℓ =>
          if Agrees code Q.readers_le E ℓ ps (List.ofFn z) then recOf E ℓ else 0) = 0
  tup : ∀ (x : Ctx) {E : OExpr Q.R.signature [] []} {ps : List ℕ},
    CExpr.expandVars Q.X (wsOf x) (cOf x) = some (⟨[], [], E⟩, ps) → ∀ z : Fin ps.length → Fin Q.labels,
      domP.run (x, List.ofFn z) = true →
        TDEntryTupleDataA (RT := RT) (laws := laws) (M := M) (hsize := hsize) (val := val) Tb
          (EvenProg.scalarLedgerOps Γ k) Gl Q.R H Q.labels T Q.readers hreaders un hun act
          xl tl loT hτ hcount hunlo hlo hdual hmate hS leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI
          trLabel letProgram emptyP LKi occTP mI rdP rdOP islP rtP tabOP islandTokProgram carriesC cb
          (plusEnvInP Tb (EvenProg.scalarLedgerOps Γ k) Gl cb exprDecoP BaseP) lo₀ hd₀ rail table₀ letterP letter_run
          code code₀ Im couponOut cl tr hr stripL carries leaf gateE idE leafCol letE emptyE lo' hd' hF' WL Aw closeL
          localL leafL KT Cw ew Q.readers_le wsOf cOf x (List.ofFn z)
  root : ∀ (x : Ctx) {E : OExpr Q.R.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars Q.X (wsOf x) (cOf x) = some (⟨[], [], E⟩, ps)) (z : Fin ps.length → Fin Q.labels)
    (hd : domP.run (x, List.ofFn z) = true), zstarProgram.run (x, List.ofFn z) = true →
      TDEntryRootDataA (RT := RT) (laws := laws) (M := M) (hsize := hsize) (val := val) Tb
          (EvenProg.scalarLedgerOps Γ k) Gl Q.R H Q.labels T Q.readers hreaders un hun act
          xl tl loT hτ hcount hunlo hlo hdual hmate hS leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI
          trLabel letProgram emptyP LKi occTP mI rdP rdOP islP rtP tabOP islandTokProgram carriesC cb
          (plusEnvInP Tb (EvenProg.scalarLedgerOps Γ k) Gl cb exprDecoP BaseP) lo₀ hd₀ rail table₀ letterP letter_run
          code code₀ Im couponOut cl tr hr stripL carries leaf gateE idE leafCol letE emptyE lo' hd' hF' WL Aw closeL
          localL leafL KT Cw ew c₀ Q.readers_le wsOf cOf x z (recOf E) (tup x hE z hd)

attribute [instance] PlusEntryLedgerData.principal PlusEntryLedgerData.group PlusEntryLedgerData.fintype
  PlusEntryLedgerData.decEq

namespace PlusEntryLedgerData

variable {Q : PlusData} {Ctx : Type} {cb : BitEncoding Ctx} {wsOf : Ctx → WordProgram}
  {cOf : Ctx → CExpr Q.R.signature} {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
  {val : ScalarLedger Γ k →* Q.L.Kˣ}

/-- The letters of the expansion of the data are read by the program of the letters. -/
theorem letter_runX (LD : PlusEntryLedgerData Q cb wsOf cOf Γ k val) (x : ℕ × Bool) :
    LD.letterP.run x = (Q.X.letterOf x).val := by
  rw [LD.hX]
  exact LD.letter_run x

end PlusEntryLedgerData

variable {Q : PlusData} {Ctx : Type} {cb : BitEncoding Ctx} {wsOf : Ctx → WordProgram}
  {cOf : Ctx → CExpr Q.R.signature} {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
  {val : ScalarLedger Γ k →* Q.L.Kˣ}

/-- **The programs and facts of an entry on one ledger from its data** (Lemma 14.37): the leaf programs of the walk
at the relift (`tdLeafRP`, `tdLeafOPKR`, `islandColTD`, the move `moveRtProgram`), the domain and the test of the carried
positions with the vanishing off them, and on them the facts of the entry at every tuple from its data and its root
data (`TDEntryTupleDataA.tuple`). -/
def PlusEntryLedger.ofData (LD : PlusEntryLedgerData Q cb wsOf cOf Γ k val) :
    PlusEntryLedger Q cb wsOf cOf Γ k val where
  RT := LD.RT
  laws := LD.laws
  H := LD.H
  T := LD.T
  hreaders := LD.hreaders
  code := LD.code
  recOf := LD.recOf
  hrec := LD.hrec
  M := LD.M
  hsize := LD.hsize
  Tb := LD.Tb
  Gl := LD.Gl
  un := LD.un
  hun := LD.hun
  act := LD.act
  leafRP := tdLeafRP LD.Tb (EvenProg.scalarLedgerOps Γ k) LD.Gl Q.R Q.labels LD.T Q.readers LD.hreaders LD.un LD.hun
    LD.act (EvenProg.liftInPP (EvenProg.elLRecs LD.Tb (EvenProg.scalarLedgerOps Γ k) LD.Gl Q.R LD.H Q.labels))
    LD.leafP LD.LK LD.cupFbP LD.capFbP LD.Pt LD.Rd LD.clP LD.trProgram LD.gateEP LD.idEP LD.s₀ LD.WG LD.WI LD.trLabel
    LD.letProgram LD.emptyP LD.LKi LD.occTP LD.mI LD.rdP LD.rdOP (moveRtProgram LD.T Q.readers LD.hreaders LD.un LD.hun LD.act)
    (rtAToksProgram LD.T Q.readers LD.hreaders LD.un LD.hun LD.act)
  leafOP := tdLeafOPKR LD.Tb (EvenProg.scalarLedgerOps Γ k) LD.Gl Q.R Q.labels LD.T Q.readers LD.hreaders LD.un
    LD.hun LD.clP LD.s₀ LD.trLabel LD.occTP LD.mI LD.rdOP (rtAToksProgram LD.T Q.readers LD.hreaders LD.un LD.hun LD.act)
    LD.rtP LD.tabOP
  islandColP := islandColTD LD.Tb (EvenProg.scalarLedgerOps Γ k) LD.Gl Q.R Q.labels LD.T Q.readers LD.hreaders LD.un
    LD.hun LD.act LD.letProgram LD.emptyP LD.LKi
    (EvenProg.liftInPP (EvenProg.elLRecs LD.Tb (EvenProg.scalarLedgerOps Γ k) LD.Gl Q.R LD.H Q.labels)) LD.islP
    (moveRtProgram LD.T Q.readers LD.hreaders LD.un LD.hun LD.act)
  islandTokProgram := LD.islandTokProgram
  carriesC := LD.carriesC
  exprDecoP := LD.exprDecoP
  BaseP := LD.BaseP
  hexpr := LD.hexpr
  domP := LD.domP
  zstarProgram := LD.zstarProgram
  letterP := LD.letterP
  letter_run := LD.letter_runX
  d₀ := LD.d₀
  code₀ := LD.code₀
  mvProgram := moveRtProgram LD.T Q.readers LD.hreaders LD.un LD.hun LD.act
  Cw := LD.Cw
  ew := LD.ew
  c₀ := LD.c₀
  ledger :=
    { off := LD.off
      offZ := LD.offZ
      on := fun x {_E} {_ps} hE z hd hz => by
        have t := TDEntryTupleDataA.tuple (couponLetters := LD.couponLetters) (Dt := LD.tup x hE z hd)
          (Dr := LD.root x hE z hd hz)
        revert t
        generalize LD.letter_runX = lr
        revert lr
        have hX := LD.hX
        generalize Q.X = Xq at hX ⊢
        subst hX
        intro _ t
        exact ⟨t⟩ }

end SymPlGH.Paper.Section14Record
