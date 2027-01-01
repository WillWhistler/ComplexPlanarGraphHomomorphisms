module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryWalk
public import SymPlGH.Even.Direct.Route.RouteKeptBridge
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryLeafShort
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryLetIn
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkCondsR
public import SymPlGH.Even.Direct.Route.RouteFlowParts
public import SymPlGH.Even.Direct.TD.TDWalkRelifts
public import SymPlGH.Even.Direct.TD.TDWalkInputs
public import SymPlGH.Util.WithoutInfoTrees

/-!
# The walk facts at the relift at the conditions of the walk at the typed datum

See Lemmas 14.34, 14.36 and 14.37, at the lifts of the letters (Lemma 13.25).

The walk at the relift (`TDLegWalk.ofKRRS`) asks a condition `C` at the blocks and `C'` along the outputs of the
island cores. At the conditions of the walk at the typed datum, `C` the condition `TDWalkC`, `C'` the condition
`TDWalkC'`, with the condition at
the nodes outside the island cores excluding the strip coupons and making the table entries there transports, the
premises on the conditions follow (`TDLegWalk.ofTDWalkC`): the blocks are fit for the leaf programs
(`tdLeafOK_of_tdWalkC`), the handle at the lifts of the nodes is the output handle on the moved input
(`tdHoutLR_eq_of_tdWalkC`), the outputs of the first arms keep the re-lift (`compRelifts_tdWalk`, `compRelifts_mono`),
the conditions hold along the walk from the root (`flowIL_tdWalk`; with the inputs at their oracle words,
`flowIL_root_inputs`), the programs of the occurrences and the readers read no word node
(`not_isWordNode_of_readerBlock`), and the explicit
outputs of the leaves and blocks are short (`hshO_relift`, `hshF₁_relift`, `hshF₂_relift`).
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

section Mono

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (ws : WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : LiftSelAlg n readers R.Perms H mv) (HoutL : CExpr S → List (Fin d) → ℕ → H → AL.Sel → AL.Sel)
  (carries : Fin S.coupons → Bool) (isIslandC : CExpr S → Bool) (lift : Fin n → H)

/-- **The condition along the outputs of the island cores holds with a weaker condition where it holds.** -/
theorem flowOutL_mono (C₁ C₂ : CExpr S → List (Fin d) → ℕ → H → AL.Sel → Prop)
    (hC : ∀ c y off ρ τ, C₁ c y off ρ τ → C₂ c y off ρ τ) :
    ∀ (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (τ : AL.Sel),
      EvenProg.FlowOutL code act inProgram outP ws AL HoutL C₁ c y off ρ τ →
        EvenProg.FlowOutL code act inProgram outP ws AL HoutL C₂ c y off ρ τ
  | .comp f g, y, off, ρ, τ, h => And.intro
      (flowOutL_mono C₁ C₂ hC f _ _ _ _ (And.left h))
      (flowOutL_mono C₁ C₂ hC g _ _ _ _ (And.right h))
  | .tensor f g, y, off, ρ, τ, h => And.intro
      (flowOutL_mono C₁ C₂ hC f _ _ _ _ (And.left h))
      (flowOutL_mono C₁ C₂ hC g _ _ _ _ (And.right h))
  | .occ _, _, _, _, _, h => hC _ _ _ _ _ h
  | .read _, _, _, _, _, h => hC _ _ _ _ _ h
  | .select _, _, _, _, _, h => hC _ _ _ _ _ h
  | .table _ _ _, _, _, _, _, h => hC _ _ _ _ _ h
  | .identity _, _, _, _, _, h => hC _ _ _ _ _ h
  | .cup _, _, _, _, _, h => hC _ _ _ _ _ h
  | .cap _, _, _, _, _, h => hC _ _ _ _ _ h

/-- **The flow condition of the walk at the lifts holds with weaker conditions where it holds** (at the blocks and
along the outputs of the island cores). -/
theorem flowIL_mono (C₁ C₂ : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Prop)
    (C₁' C₂' : CExpr S → List (Fin d) → ℕ → H → AL.Sel → Prop)
    (hC : ∀ c y off ρ h s σ, C₁ c y off ρ h s σ → C₂ c y off ρ h s σ)
    (hC' : ∀ c y off ρ τ, C₁' c y off ρ τ → C₂' c y off ρ τ) :
    ∀ (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (σ : AL.Sel),
      EvenProg.FlowIL code act inProgram outP ws AL HoutL carries isIslandC C₁ C₁' lift c y off ρ h s σ →
        EvenProg.FlowIL code act inProgram outP ws AL HoutL carries isIslandC C₂ C₂' lift c y off ρ h s σ
  | .comp f g, y, off, ρ, h, s, σ, h₁ => by
      cases hi : isIslandC (.comp f g) with
      | true =>
          simp only [EvenProg.FlowIL, hi, ↓reduceIte] at h₁ ⊢
          exact flowOutL_mono code act inProgram outP ws AL HoutL C₁' C₂' hC' _ _ _ _ _ h₁
      | false =>
          cases ho : occReadNode carries f g with
          | true =>
              simp only [EvenProg.FlowIL, hi, ho, Bool.false_eq_true, ↓reduceIte] at h₁ ⊢
              exact hC _ _ _ _ _ _ _ h₁
          | false =>
              simp only [EvenProg.FlowIL, hi, ho, Bool.false_eq_true, ↓reduceIte] at h₁ ⊢
              exact And.intro (flowIL_mono C₁ C₂ C₁' C₂' hC hC' f _ _ _ _ _ _ (And.left h₁))
                (flowIL_mono C₁ C₂ C₁' C₂' hC hC' g _ _ _ _ _ _ (And.right h₁))
  | .tensor f g, y, off, ρ, h, s, σ, h₁ => And.intro (And.left h₁) (And.intro
      (flowIL_mono C₁ C₂ C₁' C₂' hC hC' f _ _ _ _ _ _ (And.left (And.right h₁)))
      (flowIL_mono C₁ C₂ C₁' C₂' hC hC' g _ _ _ _ _ _ (And.right (And.right h₁))))
  | .occ _, _, _, _, _, _, _, h₁ => hC _ _ _ _ _ _ _ h₁
  | .read _, _, _, _, _, _, _, h₁ => hC _ _ _ _ _ _ _ h₁
  | .select _, _, _, _, _, _, _, h₁ => hC _ _ _ _ _ _ _ h₁
  | .table _ _ _, _, _, _, _, _, _, h₁ => hC _ _ _ _ _ _ _ h₁
  | .identity _, _, _, _, _, _, _, h₁ => hC _ _ _ _ _ _ _ h₁
  | .cup _, _, _, _, _, _, _, h₁ => hC _ _ _ _ _ _ _ h₁
  | .cap _, _, _, _, _, _, _, h₁ => hC _ _ _ _ _ _ _ h₁

/-- **The outputs of the first arms keep the re-lift under stronger conditions where they keep it.** -/
theorem compRelifts_mono (Inv : AL.Sel → Prop)
    {C₁ C₂ : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Prop}
    {C₁' C₂' : CExpr S → List (Fin d) → ℕ → H → AL.Sel → Prop}
    (h₂ : EvenProg.CompRelifts code act inProgram outP ws AL HoutL carries isIslandC Inv C₂ C₂' lift)
    (hC : ∀ c y off ρ h s σ, C₁ c y off ρ h s σ → C₂ c y off ρ h s σ)
    (hC' : ∀ c y off ρ τ, C₁' c y off ρ τ → C₂' c y off ρ τ) :
    EvenProg.CompRelifts code act inProgram outP ws AL HoutL carries isIslandC Inv C₁ C₁' lift :=
  fun f g y off ρ h t σ hI hi ho hF => h₂ f g y off ρ h t σ hI hi ho
    (flowIL_mono code act inProgram outP ws AL HoutL carries isIslandC lift C₁ C₂ C₁' C₂' hC hC' (.comp f g) y off ρ h t σ
      hF)

end Mono

section Run

variable {L : ExactFieldPresentation} {RT : RecordDatum L} [RT.PrincipalReaders] {laws : RT.Laws}
  {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (xl : Letter → Fin R₀.letters) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  {Am : H → Matrix RT.Reg RT.Reg L.K} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T Am act readers hreaders τ) (P₁ : DecoProgram) (D₀ : DecoReading R₀)
  (hcount : ∀ a, R₀.readerCount (un a) = RT.readerCount a) (vz : ℕ → RT.Perms) (κ : ℕ → H)
  (hunlo : ∀ l a, un (T.lo l a) = a) (hlo : ∀ x l, loT (tl x l) = T.lo l (xl x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (xl x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (xl (dualLetter x)) = (T.σ (xl x))⁻¹) (hS : T.ActsOnSorts readers hreaders act)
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
  (letProgram : Program ((H × RT.Perms × H) × (Σ a : Fin R₀.letters, Fin (readers a))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H)))
      (idColLetterBits readers)) (colBits Tb LB))
  (emptyP : Program (H × RT.Perms × H) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H))) (colBits Tb LB)) (LKi : ℕ)
  (occTP : Program (ℕ × Option (Fin d) × H × RT.Perms × H × List (Σ a : Fin R₀.letters, Fin (readers a)))
    ((Fin M.blocks → Tb.Entry) × List (Σ a : Fin R₀.letters, Fin (readers a))) (occKeyLBits RT R₀.letters readers d)
    (prodBitEncoding (colBits Tb LB) (listBitEncoding (slotLBits R₀.letters readers)))) (mI : ℕ)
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
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin R₀.signature.coupons → Bool)
  {I : Type} (eI : BitEncoding I)
  (envInP : Program (I × List (Fin d)) (((CExpr R₀.signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (EvenProg.envLInBits Tb LB Gl (R₀ := R₀) (d := d)))
  (domP : Program (I × List (Fin d)) Bool (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) BB)
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d) {d₀ : ℕ}
  (code₀ : R₀.Perms ↪ Fin d₀) (P₀ : DecoProgram)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (Im : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT) (cl : ℕ → Fin RT.letters)
  (tr : Letter → ℕ → ℕ) (hr : ∀ a, RT.readerCount a ≤ d) (Or Ir : ℕ → DecoSel RT RT.Perms)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers) (stripL : ℕ → Bool)
  {carries : Fin RT.signature.coupons → Bool}
  {leaf : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e → RT.Perms → SelWord RT → Fin M.blocks →
      Tb.Entry}
  {letterH : Letter → RT.Perms → (decoAlg (typedDecoProgram T xl tl P₁) (tdReading D₀ loT un hcount vz P₁ act κ)).Sel
    → Fin M.blocks → Tb.Entry}
  {gateE : Letter → ℕ → RT.Perms → Pt.LEntry}
  {idE : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → RT.Perms → Fin M.blocks → Pt.Entry}
  {vals : List RT.Perms} {Ks : ℕ} {leafCol : RT.Perms → SelWord RT → Fin M.blocks → Tb.Entry}
  {letE : H → RT.Perms → H → (Σ a : Fin R₀.letters, Fin (readers a)) → Fin M.blocks → Tb.Entry}
  {emptyE : H → RT.Perms → H → Fin M.blocks → Tb.Entry}


without_info_trees
local notation "PT" => typedDecoProgram T xl tl P₁
without_info_trees
set_option quotPrecheck false in
local notation "DT" => tdReading D₀ loT un hcount vz P₁ act κ
without_info_trees
set_option quotPrecheck false in
local notation "ART" => liftSelReliftTD xl tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS
without_info_trees
set_option quotPrecheck false in
local notation "HC" => refCons_typed T un xl tl P₁ (DT) hmate hdual
  (hlo : ∀ x l, (DT).lo (tl x l) = T.lo l (xl x)) hunlo
without_info_trees
set_option quotPrecheck false in
local notation "HO" => rtOut xl tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS
without_info_trees
local notation "EL" => WEnvL Tb Gl R₀ H d
without_info_trees
local notation "INP" => EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)
without_info_trees
local notation "IP" => EvenProg.inPC T X (eraseDecorated P₀)
without_info_trees
local notation "OP" => EvenProg.outPC T X (eraseDecorated P₀)
without_info_trees
set_option quotPrecheck false in
/-- The output handle of the walk at the lifts of the nodes at the typed program of `P₁`. -/
local notation "HR" => tdHoutLR laws T readers hreaders un hun act (PT) (DT) hunlo hS (HC) Im lo₀ table₀
  (eraseDecorated P₀) couponOut cl tr trLabel hr couponOutL code xl P₁ stripL Or Ir
without_info_trees
set_option quotPrecheck false in
/-- Retyping keeps the untyped selected words at the typed program. -/
local notation "RTD" => untypeSel_den_retypeRef xl tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual
without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
/-- The condition at the nodes outside the island cores: `Q`, no strip coupons, the table entries transports. -/
local notation "QT" => fun (s : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) =>
  Q s y off ρ ∧ isStripT stripL trLabel s = false ∧ TDLeafOK trLabel s
without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
/-- The condition of the walk at the typed datum at the blocks. -/
local notation "TDW" => TDWalkC T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ (RTD) X
  (eraseDecorated P₀) (OP) carriesC isIslandC (QT) Qb Qo
without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
/-- The inputs of the read caps and the transports at their oracle words. -/
local notation "INW" => InputW T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ (RTD) (IP) Or Ir trLabel
without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
/-- The condition of the walk at the blocks: `TDWalkC` with the inputs at their oracle words. -/
local notation "CC" => fun (s : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : RT.Perms) (t : H)
  (σ : (ART).Sel) => (TDW) s y off ρ h t σ ∧ (INW) s y off ρ h t σ
without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
/-- The condition of the walk along the outputs of the island cores. -/
local notation "CC'" => TDWalkC' T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ (RTD) X
  (eraseDecorated P₀) (OP) Qo

/-- **The conditions of the walk with the inputs at their oracle words hold along the walk from the root**
(Section 12): the condition of the walk at the root (`hC0`) holds along the walk by its laws
(`flowIL_tdWalk`), and with the inputs of the read caps and the transports at their oracle words along the walk
(`hflIn`) the two hold together (`flowIL_and`, `flowIL_mono`). -/
theorem flowIL_root_inputs (y : List (Fin d)) (c : CExpr R₀.signature) (isIslandC : CExpr R₀.signature → Bool)
    (Q Qb Qo : CExpr R₀.signature → List (Fin d) → ℕ → H → Prop)
    (TL : TDWalkLaws T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ (RTD) X (eraseDecorated P₀) (IP) (OP)
      (HO (HR)) (QT) Qo)
    (hC0 : TDWalkC T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ (RTD) X (eraseDecorated P₀) (OP)
      carriesC isIslandC (QT) Qb Qo c y 0 1 1 1 ((ART).lit []))
    (hflIn : EvenProg.FlowIL code act (IP) (OP) (eraseDecorated P₀) (ART) (HO (HR)) carriesC isIslandC
      (InputW T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ (RTD) (IP) Or Ir trLabel)
      (fun _ _ _ _ _ => True) T.σ c y 0 1 1 1 ((ART).lit [])) :
    EvenProg.FlowIL code act (IP) (OP) (eraseDecorated P₀) (ART) (HO (HR)) carriesC isIslandC (CC) (CC') T.σ c y 0 1 1
      1 ((ART).lit []) :=
  flowIL_mono code act (IP) (OP) (eraseDecorated P₀) (ART) (HO (HR)) carriesC isIslandC T.σ (CC) (CC)
    (fun s y off ρ τ => (CC') s y off ρ τ ∧ True) (CC') (fun _ _ _ _ _ _ _ hC => hC) (fun _ _ _ _ _ hC => hC.1)
    c y 0 1 1 1 ((ART).lit [])
    (flowIL_and code act (IP) (OP) (eraseDecorated P₀) (ART) (HO (HR)) carriesC isIslandC T.σ (TDW) (INW) (CC')
      (fun _ _ _ _ _ => True) c y 0 1 1 1 ((ART).lit []) (flowIL_tdWalk TL c y 0 1 1 1 ((ART).lit []) hC0) hflIn)

/-- **The walk facts at an environment at the relift at the conditions of the walk at the typed
datum** (Lemmas 13.25, 14.34, 14.36 and 14.37): `TDLegWalk.ofKRRS` at `C` the condition
`TDWalkC` and `C'` the condition `TDWalkC'`, the condition at the nodes outside the island cores being `Q` with no
strip coupons and the table entries transports: under the laws of the walk (`TL`), from the condition at the root
(`hC0`), with the output words of the coupons, the layers of
readers and the output port words of the table entries other than the transports and the strips at most the cap of
the explicit words, those of the strips at most the cap and the two runs of their oracle values (`hLWout`, `hLWls`,
`hLWtab`, `hLWstrip`). -/
def TDLegWalk.ofTDWalkC (KT Cw ew : ℕ)
    (y : List (Fin d))
    (c : CExpr R₀.signature)
    (b : EvenProg.TDBase Tb Gl)
    (e : EL)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    (lo' : Letter → Fin RT.letters)
    (hd' : ∀ a, lo' (dualLetter a) = RT.dual (lo' a))
    (hF' : ∀ a, Forced RT laws (letterCapOf lo' hd' a))
    {lo : ℕ → Letter → Fin RT.letters}
    {tp : Letter → ℕ → Fin RT.signature.coupons}
    {tin : ∀ x M, RT.signature.input (tp x M) = [lo M x, cl M]}
    {tout : ∀ x M, RT.signature.output (tp x M) = [cl (tr x M), lo M x]}
    {K : ℕ}
    (isIslandC : CExpr R₀.signature → Bool)
    (hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s)
    (Q Qb Qo : CExpr R₀.signature → List (Fin d) → ℕ → H → Prop)
    (TL : TDWalkLaws T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ (RTD) X (eraseDecorated P₀) (IP) (OP)
      (HO (HR)) (QT) Qo)
    (hinP : ∀ (s : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X (eraseDecorated P₀) s = some (E, ps) → (IP) s = wordPerm T.σ E.1)
    (hC0 : TDWalkC T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ (RTD) X (eraseDecorated P₀) (OP)
      carriesC isIslandC (QT) Qb Qo c y 0 1 1 1 ((ART).lit []))
    (couponLettersL : ∀ ρ k g (tu : TSel readers), TSel.letters tu = R₀.signature.input k →
      TSel.letters (couponOutL ρ k g tu) = R₀.signature.output k)
    (couponLetters : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
      (couponOut k g su).letters = RT.signature.output k)
    (hX : X.letterOf = lo₀)
    (hLWout : ∀ k, (R₀.signature.output k).length ≤ tdCapLWK Tb LB Gl R₀ H d KT e)
    (hLWls : ∀ ls q v, EvenProg.SubAt c 0 0 (.select ls) q v → ls.length ≤ tdCapLWK Tb LB Gl R₀ H d KT e)
    (hLWtab : ∀ l a b q v, EvenProg.SubAt c 0 0 (.table l a b) q v → l ≠ trLabel → stripL l = false → ∀ e',
      table₀ l (portWordAt (eraseDecorated P₀) a) (portWordAt (eraseDecorated P₀) b) = some e' →
        (portWordAt (eraseDecorated P₀) b).length ≤ tdCapLWK Tb LB Gl R₀ H d KT e)
    (hLWstrip : ∀ l a b q v, EvenProg.SubAt c 0 0 (.table l a b) q v → l ≠ trLabel → stripL l = true →
      ∀ off (ρ : H) (τ : (ART).Sel), (CC') (.table l a b) (EvenProg.yseg y v (CExpr.table (S := R₀.signature) l a b))
        off ρ τ →
      ∀ e', table₀ l (portWordAt (eraseDecorated P₀) a) (portWordAt (eraseDecorated P₀) b) = some e' →
        ∃ x y', Or off = .cat x y' ∧ (portWordAt (eraseDecorated P₀) b).length ≤
          DecoSel.len (PT) x + DecoSel.len (PT) y' + tdCapLWK Tb LB Gl R₀ H d KT e)
    (occH : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (ART).Sel → Fin M.blocks → Tb.Entry)
    (IH : CExpr R₀.signature → List (Fin d) → ℕ → H → (ART).Sel → (ART).Sel → Fin M.blocks → Tb.Entry)
    (rdH : CExpr R₀.signature → List (Fin d) → ℕ → H → (ART).Sel → Fin M.blocks → Tb.Entry)
    (tabOP : Program (EL × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))) (List (Tok RT × (H × H)))
      (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))) (aToksBits RT H))
    (rtP : Program (EL × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
      (EL × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
      (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H)))
      (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))))
    (rt : CExpr R₀.signature → H → (ART).Sel → (ART).Sel)
    (htab : TabReads T un (PT) (DT) e.2.1.2)
    (hT : EvenProg.BaseTabsS (datumExpansion lo' hd' fun _ _ _ => none) lo cl tr tp tin tout (PT) (DT) (letterCupOf
      lo' hd')
      (letterCapOf lo' hd') hF' Tb couponOut carries leaf letterH lo cl tr tp tin tout Or Ir Gl K e.2.2)
    (hctx : e.2.2.1.1.1 = ((PT), lensOf (PT), vals))
    (hfits : EvenProg.DCtx.Fits ((PT), lensOf (PT), vals) (DT))
    (hvals : ∀ k, (DT).decoVal k = vals.getD k 1)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks (DT) ((PT).word j))
    (hks : 1 ≤ Ks)
    (hOr : ∀ off, NoDupRef (Or off))
    (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl)
    (hlast : ∀ x, x < (PT).length → ∀ b, lastCur (pw (eraseDecorated (PT)) x b) ∈ Gl)
    (hfbC : ∀ j b g h col, EvenProg.Late (PT) j → cupFbP.run (pw (eraseDecorated (PT)) j b, h,
        DecoSel.den (PT) (DT) (cupSel (j, b) g), col) =
      readCupL lo' (letterCupOf lo' hd') (decoAlg (typedDecoProgram T xl tl P₁) (tdReading D₀ loT un hcount vz P₁ act
        κ)) Tb couponOut carries leaf letterH (pw (eraseDecorated
        (PT)) j b) h
        (cupSel (j, b) g) col)
    (hfbA : ∀ j b g h col, EvenProg.Late (PT) j → capFbP.run (pw (eraseDecorated (PT)) j b, h,
        DecoSel.den (PT) (DT) (capSel (j, b) (h⁻¹ * g)), DecoSel.den (PT) (DT) (capSel (j, b) g), col) =
      capFallback lo' (letterCapOf lo' hd') hF' (decoAlg (typedDecoProgram T xl tl P₁) (tdReading D₀ loT un hcount vz
        P₁ act κ)) Tb couponOut carries leaf (pw (eraseDecorated
        (PT)) j b) h
        (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col)
    (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, EvenProg.cw Tb LB (leafCol h s) ≤ LK * ((swBits (R := RT)).size s + 1))
    (hleafCol : ∀ h s, leafCol h s = fun col =>
      leaf (SymPlGH.Evaluation.Odd.Record.Expr.id (SelWord.letters s)) (1 : RT.Perms) h s col)
    (hcl : ∀ N, N ∈ Gl → clP.run N = cl N)
    (hcl0 : clP.run 0 = cl 0)
    (htrP : ∀ a N, trProgram.run (a, N) = tr a N)
    (hgate : ∀ a N h, gateEP.run (a, N, h) = gateE a N h)
    (hid : ∀ s t c, idEP.run (s, t, c) = idE s t c)
    (hGw : ∀ a N h, Pt.plw LB.wt (gateE a N h) ≤ WG)
    (hIw : ∀ s t c, Pt.pew LB.wt (idE s t c) ≤ WI)
    (hletP : ∀ l h s x, letProgram.run ((l, h, s), x) = letE l h s x)
    (hempP : ∀ ρ h s, emptyP.run (ρ, h, s) = emptyE ρ h s)
    (hletW : ∀ l h s x, EvenProg.cw Tb LB (letE l h s x) ≤ LKi)
    (hempW : ∀ ρ h s, EvenProg.cw Tb LB (emptyE ρ h s) ≤ LKi)
    (hact : ∀ g, act 1 g = g)
    (hislLeaf : ∀ s : CExpr R₀.signature, IsLeafC s → isIslandC s = false)
    (hHoutW : ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsLeafC s → IsWordNode s → (∀ l a b, s ≠ .table l a b) →
      ∀ off (ρ : H) (τ : (ART).Sel), (CC') s (EvenProg.yseg y v s) off ρ τ →
        (HR) s (EvenProg.yseg y v s) off ρ τ = tdHoutL (laws := laws) T readers hreaders un hun act (PT) (DT) hunlo hS
          (HC)
          Im lo₀ table₀ (eraseDecorated P₀) couponOut cl tr trLabel hr couponOutL code Or Ir s (EvenProg.yseg y v s) off
          ρ (rt s ρ τ))
    (hrtP : ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsLeafC s → IsWordNode s → (∀ l a b, s ≠ .table l a b) →
      ∀ off (ρ t : H) (τ : (ART).Sel), (CC') s (EvenProg.yseg y v s) off ρ τ →
        rtP.run (e, (5, EvenProg.rootAt q s, v, off, (ρ, 1, t), encTyped T un e.2.1.2 τ.1)) =
          (e, (5, EvenProg.rootAt q s, v, off, (ρ, 1, t), encTyped T un e.2.1.2 (rt s ρ τ).1)))
    (htabO : ∀ l a b q v, EvenProg.SubAt c 0 0 (.table l a b) q v → ∀ off (ρ : H) (t : H) (τ : (ART).Sel),
      (CC') (.table l a b) (EvenProg.yseg y v (CExpr.table (S := R₀.signature) l a b)) off ρ τ →
        (rtAToksProgram T readers hreaders un hun act).run ((ρ, e.2.2.1.1.1.2.1), tabOP.run (e, (5, EvenProg.rootAt q
          (CExpr.table (S :=
          R₀.signature) l a b), v, off, (ρ, 1, t),
            encTyped T un e.2.1.2 τ.1))) =
          encTyped T un e.2.1.2 (outOL code act IP OP (eraseDecorated P₀) (ART) (HO (HR)) (.table l a b)
            (EvenProg.yseg y v (CExpr.table (S := R₀.signature) l a b)) off ρ τ).1)
    (hoccC : ∀ k q v, EvenProg.SubAt c 0 0 (.occ k) q v → ∀ off (st : LiftSt H RT.Perms) (σ : (ART).Sel),
      (CC) (.occ k) (EvenProg.yseg y v (.occ k)) off st.1 st.2.1 st.2.2 σ →
        (occBPL Tb LB Gl R₀ d readers un hun occTP mI).run
            (e, (0, EvenProg.rootAt q (.occ k), v, off, st, encTyped T un e.2.1.2 σ.1)) =
          fun col => occH (.occ k) (EvenProg.yseg y v (.occ k)) off st.1 st.2.1 st.2.2 σ col)
    (hoccO : ∀ k q v, EvenProg.SubAt c 0 0 (.occ k) q v → ∀ off (st : LiftSt H RT.Perms) (σ : (ART).Sel),
      (CC) (.occ k) (EvenProg.yseg y v (.occ k)) off st.1 st.2.1 st.2.2 σ →
        (rtAToksProgram T readers hreaders un hun act).run ((st.1, e.2.2.1.1.1.2.1), (occOutLP Tb LB Gl R₀ d T readers
          hreaders un hun occTP
          mI).run
            (e, (0, EvenProg.rootAt q (.occ k), v, off, st, encTyped T un e.2.1.2 σ.1))) =
          encTyped T un e.2.1.2 ((HO (HR)) (.occ k) (EvenProg.yseg y v (.occ k)) off st.1
            ((ART).move st.2.1 (permLift (IP (.occ k)) st.1) σ)).1)
    (hoccO' : ∀ k q v, EvenProg.SubAt c 0 0 (.occ k) q v → ∀ off (ρ : H) (t : H) (τ : (ART).Sel),
      (CC') (.occ k) (EvenProg.yseg y v (.occ k)) off ρ τ →
        (rtAToksProgram T readers hreaders un hun act).run ((ρ, e.2.2.1.1.1.2.1), (occOutLP Tb LB Gl R₀ d T readers hreaders
          un hun occTP mI).run
            (e, (5, EvenProg.rootAt q (.occ k), v, off, (ρ, 1, t), encTyped T un e.2.1.2 τ.1))) =
          encTyped T un e.2.1.2 ((HO (HR)) (.occ k) (EvenProg.yseg y v (.occ k)) off ρ τ).1)
    (hrdC : ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsReaderBlock carriesC isIslandC s →
      ∀ off (st : LiftSt H RT.Perms) (σ : (ART).Sel), (CC) s (EvenProg.yseg y v s) off st.1 st.2.1 st.2.2 σ →
        rdP.run (e, (0, EvenProg.rootAt q s, v, off, (st.1, 1, 1),
            encTyped T un e.2.1.2 ((ART).move st.2.1 (permLift (IP s) st.1) σ).1)) =
          fun col => rdH s (EvenProg.yseg y v s) off st.1 ((ART).move st.2.1 (permLift (IP s) st.1) σ) col)
    (hrdO : ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsReaderBlock carriesC isIslandC s →
      ∀ off (st : LiftSt H RT.Perms) (σ : (ART).Sel), (CC) s (EvenProg.yseg y v s) off st.1 st.2.1 st.2.2 σ →
        (rtAToksProgram T readers hreaders un hun act).run ((st.1, e.2.2.1.1.1.2.1), rdOP.run (e, (0, EvenProg.rootAt q s, v,
          off, (st.1, 1, 1),
            encTyped T un e.2.1.2 ((ART).move st.2.1 (permLift (IP s) st.1) σ).1))) =
          encTyped T un e.2.1.2 (outOL code act IP OP (eraseDecorated P₀) (ART) (HO (HR)) s (EvenProg.yseg y v s) off
            st.1
            ((ART).move st.2.1 (permLift (IP s) st.1) σ)).1)
    (hrdO' : ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsLeafC s → IsReaderBlock carriesC isIslandC s →
      ∀ off (ρ : H) (t : H) (τ : (ART).Sel), (CC') s (EvenProg.yseg y v s) off ρ τ →
        (rtAToksProgram T readers hreaders un hun act).run ((ρ, e.2.2.1.1.1.2.1), rdOP.run (e, (5, EvenProg.rootAt q s, v,
          off, (ρ, 1, t),
          encTyped T un e.2.1.2 τ.1))) =
          encTyped T un e.2.1.2 ((HO (HR)) s (EvenProg.yseg y v s) off ρ τ).1)
    (hislP : ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isIslandC (.comp f g) = true →
      ∀ off (ρ : H) (τ : (ART).Sel),
        islP.run (e, ((10, EvenProg.rootAt q (.comp f g), v, off, (ρ, 1, 1), encTyped T un e.2.1.2 τ.1),
            encTyped T un e.2.1.2 (outOL code act IP OP (eraseDecorated P₀) (ART) (HO (HR)) (.comp f g)
              (EvenProg.yseg y v (.comp f g)) off ρ τ).1)) =
          fun col => IH (.comp f g) (EvenProg.yseg y v (.comp f g)) off ρ τ
            (outOL code act IP OP (eraseDecorated P₀) (ART) (HO (HR)) (.comp f g) (EvenProg.yseg y v (.comp f g)) off
              ρ τ)
            col)
    (hCw : Cw = walkFoldCL RT Tb LB H (tdCapK0 RT R₀)
      (EvenProg.progOutC (tdLeafRP Tb LB Gl R₀ d T readers hreaders un hun act INP leafP LK cupFbP capFbP Pt Rd clP
        trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP (moveRtProgram T readers hreaders un hun act)
          (rtAToksProgram T readers hreaders un hun act)))
      (EvenProg.progOutE (tdLeafRP Tb LB Gl R₀ d T readers hreaders un hun act INP leafP LK cupFbP capFbP Pt Rd clP
        trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP (moveRtProgram T readers hreaders un hun act)
          (rtAToksProgram T readers hreaders un hun act)))
      (EvenProg.progOutC (islandColTD Tb LB Gl R₀ d T readers hreaders un hun act letProgram emptyP LKi INP islP (moveRtProgram T
        readers hreaders un hun act)))
      (EvenProg.progOutE (islandColTD Tb LB Gl R₀ d T readers hreaders un hun act letProgram emptyP LKi INP islP (moveRtProgram T
        readers hreaders un hun act))) *
      (tdCapK1R RT H + KT + 1 + 1) ^ walkFoldEL RT Tb LB H (tdCapK0 RT R₀)
        (EvenProg.progOutC (tdLeafRP Tb LB Gl R₀ d T readers hreaders un hun act INP leafP LK cupFbP capFbP Pt Rd clP
          trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP (moveRtProgram T readers hreaders un hun act)
            (rtAToksProgram T readers hreaders un hun act)))
        (EvenProg.progOutE (tdLeafRP Tb LB Gl R₀ d T readers hreaders un hun act INP leafP LK cupFbP capFbP Pt Rd clP
          trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP (moveRtProgram T readers hreaders un hun act)
            (rtAToksProgram T readers hreaders un hun act)))
        (EvenProg.progOutC (islandColTD Tb LB Gl R₀ d T readers hreaders un hun act letProgram emptyP LKi INP islP
          (moveRtProgram T readers hreaders un hun act)))
        (EvenProg.progOutE (islandColTD Tb LB Gl R₀ d T readers hreaders un hun act letProgram emptyP LKi INP islP
          (moveRtProgram T readers hreaders un hun act))))
    (hew : ew = walkFoldEL RT Tb LB H (tdCapK0 RT R₀)
      (EvenProg.progOutC (tdLeafRP Tb LB Gl R₀ d T readers hreaders un hun act INP leafP LK cupFbP capFbP Pt Rd clP
        trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP (moveRtProgram T readers hreaders un hun act)
          (rtAToksProgram T readers hreaders un hun act)))
      (EvenProg.progOutE (tdLeafRP Tb LB Gl R₀ d T readers hreaders un hun act INP leafP LK cupFbP capFbP Pt Rd clP
        trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP (moveRtProgram T readers hreaders un hun act)
          (rtAToksProgram T readers hreaders un hun act)))
      (EvenProg.progOutC (islandColTD Tb LB Gl R₀ d T readers hreaders un hun act letProgram emptyP LKi INP islP (moveRtProgram T
        readers hreaders un hun act)))
      (EvenProg.progOutE (islandColTD Tb LB Gl R₀ d T readers hreaders un hun act letProgram emptyP LKi INP islP (moveRtProgram T
        readers hreaders un hun act))))
    (hturns : ∀ off, ∃ o, EvenProg.otAt e.2.2.2.2.1 o = (Or off).tokens) :
    TDLegWalk Tb LB Gl R₀ H d T readers hreaders un hun act
      (tdLeafRP Tb LB Gl R₀ d T readers hreaders un hun act INP leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀
        WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP (moveRtProgram T readers hreaders un hun act) (rtAToksProgram T readers
          hreaders un hun act))
      (tdLeafOPKR Tb LB Gl R₀ d T readers hreaders un hun clP s₀ trLabel occTP mI rdOP (rtAToksProgram T readers hreaders un
        hun act) rtP tabOP)
      (islandColTD Tb LB Gl R₀ d T readers hreaders un hun act letProgram emptyP LKi INP islP (moveRtProgram T readers hreaders un
        hun act)) islandTokProgram carriesC X code
      (moveRtProgram T readers hreaders un hun act)
      (fun _ : Unit => ART) (fun _ σ => σ.1) Cw ew y c P₀ () (fun _ => (HO (HR))) isIslandC e :=
  TDLegWalk.ofKRRS (KT := KT) (Cw := Cw) (ew := ew) (y := y) (c := c) (b := b) (e := e) (he := he) (lo' := lo')
    (hd' := hd') (hF' := hF') (lo := lo) (tp := tp) (tin := tin) (tout := tout) (K := K) (isIslandC := isIslandC)
    (hisl := hisl) (occH := occH) (IH := IH) (rdH := rdH) (tabOP := tabOP) (rtP := rtP) (rt := rt) (htab := htab)
    (hT := hT) (hctx := hctx) (hfits := hfits) (hvals := hvals) (hsl := hsl) (hks := hks) (hOr := hOr) (hG := hG)
    (hlast := hlast) (hfbC := hfbC) (hfbA := hfbA) (hleafP := hleafP) (hleafW := hleafW) (hleafCol := hleafCol)
    (hcl := hcl) (hcl0 := hcl0) (htrP := htrP) (hgate := hgate) (hid := hid) (hGw := hGw) (hIw := hIw)
    (hletP := hletP) (hempP := hempP) (hletW := hletW) (hempW := hempW) (hact := hact) (hislLeaf := hislLeaf)
    (hHoutW := hHoutW) (hrtP := hrtP) (htabO := htabO)
    (hoccC := fun k q v hs off st σ hC => hoccC k q v hs off st σ ⟨hC, fun hw => False.elim hw⟩)
    (hoccO := fun k q v hs off st σ hC => hoccO k q v hs off st σ ⟨hC, fun hw => False.elim hw⟩) (hoccO' := hoccO')
    (hrdC := fun s q v hs hb off st σ hC => hrdC s q v hs hb off st σ
      ⟨hC, fun hw => absurd hw (not_isWordNode_of_readerBlock hb)⟩)
    (hrdO := fun s q v hs hb off st σ hC => hrdO s q v hs hb off st σ
      ⟨hC, fun hw => absurd hw (not_isWordNode_of_readerBlock hb)⟩) (hrdO' := hrdO') (hislP := hislP) (hCw := hCw)
    (hew := hew) (hturns := hturns)
    (C := TDW) (C' := CC')
    (hCk := fun s q v _ _ off st σ hC => tdLeafOK_of_tdWalkC T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl
      P₁ (RTD) X (eraseDecorated P₀) (OP) carriesC isIslandC stripL trLabel s _ off st.1 st.2.1 st.2.2 σ hC)
    (hHoutB := fun s q v _ _ _ off st σ hC => by
      apply tdHoutLR_eq_of_tdWalkC (hQt := fun s' y' off' ρ' hq => ⟨hq.2.1, TL.expands s' y' off' ρ' hq⟩)
        (hinP := hinP) (Qt := QT) (Qb := Qb) (Qo := Qo)
      exact hC)
    (hone := compRelifts_mono code act (IP) (OP) (eraseDecorated P₀) (ART) (HO (HR)) carriesC isIslandC T.σ
      (fun _ => True) (compRelifts_tdWalk xl tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS X
        (eraseDecorated P₀) code (IP) (OP) carriesC isIslandC (HR) (Qb := Qb) TL (fun _ => True))
      (fun _ _ _ _ _ _ _ hC => hC) (fun _ _ _ _ _ hC => hC))
    (hfl := flowIL_tdWalk TL c y 0 1 1 1 ((ART).lit []) hC0)
    (hshO := hshO_relift T readers hreaders un hun act xl tl loT hτ P₁ D₀ hcount vz κ hunlo hlo hdual hmate hS Im lo₀
      table₀ (eraseDecorated P₀) couponOut trLabel hr couponOutL code stripL Or y c X couponLettersL couponLetters hX
      (CC')
      (hletO_of_tdWalkC' T readers hreaders un hun act xl tl loT hτ P₁ D₀ hcount vz κ hunlo hlo hdual hmate hS X
        (eraseDecorated P₀) (OP) y c Qo TL.expandsO) hLWout hLWls hLWtab hLWstrip)
    (hshF₁ := hshF₁_relift T readers hreaders un hun act xl tl loT hτ P₁ D₀ hcount vz κ hunlo hlo hdual hmate hS Im lo₀
      table₀ (eraseDecorated P₀) couponOut trLabel hr couponOutL code stripL Or (IP) carriesC isIslandC y c X
      couponLettersL
      couponLetters hX (TDW)
      (fun s q v hs hl hb off ρ h t σ hC => hletF₁_of_tdWalkC T readers hreaders un hun act xl tl loT hτ P₁ D₀ hcount
        vz κ hunlo hlo hdual hmate hS X (eraseDecorated P₀) (OP) carriesC isIslandC y c (QT) Qb Qo TL.expands s q v hs
        hl hb off ρ h t σ hC) hLWout hLWls hLWtab
      (fun l a b _ _ _ off ρ h t σ hC => tdLeafOK_of_tdWalkC T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl
        P₁ (RTD) X (eraseDecorated P₀) (OP) carriesC isIslandC stripL trLabel (.table l a b) _ off ρ h t σ hC))
    (hshF₂ := hshF₂_relift T readers hreaders un hun act xl tl loT hτ P₁ D₀ hcount vz κ hunlo hlo hdual hmate hS Im lo₀
      table₀ (eraseDecorated P₀) couponOut cl tr trLabel hr couponOutL code stripL Or Ir (IP) y c couponLettersL (TDW)
      (fun k ls q v hs off ρ h t σ hC => hletF₂_of_tdWalkC T readers hreaders un hun act xl tl loT hτ P₁ D₀ hcount vz
        κ hunlo hlo hdual hmate hS X (eraseDecorated P₀) (OP) carriesC isIslandC y c (QT) Qb Qo TL.expands k ls q v hs
        off ρ h t σ hC) hLWout) ..

end Run

end SymPlGH.Record.Direct
