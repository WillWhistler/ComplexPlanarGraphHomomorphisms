module

public import SymPlGH.Paper.Section14RecordTableLedgerEntriesPrivate
public import SymPlGH.Paper.Section14RecordPlusEntrySlotFlowReached

/-!
# The labellings at the root of an entry of `D⁺` through the private expression (Section 14.10; Lemma 14.37)

At the expansion of `D⁺` with a table `tbl` and a rail `rail` (the private expression), the root data of an entry at a
tuple read off the labellings of the closed expansion at the root lift:

* the lifted record of `D⁺` is the root reading of its full row at the reading block of the lines (`privRoot_hroot`),
  and it is nonzero only at consistent labellings (`privRoot_hcons`);
* when every entry of the table is forced at the typed datum, two consistent labellings agreeing with one tuple at the
  variables and with one list at the turn coordinates are equal (`privRoot_huniq`), every coordinate being a variable,
  a turn coordinate or fixed by consistency;
* at a tuple of the domain, a fitting oracle whose values at the word nodes read slots of the readers of the letters
  there has a consistent labelling agreeing with the tuple and with its turns (`privRoot_hdef`).

At the kit the table of the island data is forced (`plusIslandI_forced`), which is the hypothesis of the uniqueness.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB PB)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The typed datum of the expansion. -/
local notation "𝐑𝐓" => plusTDatum X R ex
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the letters of the datum of the expansion. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The matrices of the coupons of the datum of the expansion. -/
local notation "𝐦𝐚𝐭" => routeMat (plusCore X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
/-- The number of labels. -/
local notation "𝐝" => textLabelCount (plusTDatum X R ex)
/-- The code of the lists by the labels. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X R ex)
/-- The datum letters of the expansion are dual to their duals. -/
local notation "𝐡𝐝₀" => (plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
/-- The consistent labellings at the root lift. -/
local notation "𝐂𝐎𝐍𝐒" => (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
  ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (𝐦𝐚𝐭) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) 1

/-! ## The record at the root -/

/-- **The lifted record of `D⁺` is the root reading of its full row at the reading block** (the field
`hroot` of the root data), at every labelling. -/
theorem privRoot_hroot (E : SymPlGH.Evaluation.Odd.Record.Expr (plusRD X R ex).signature [] [])
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) E) :
    plusRecord X R ex E ℓ = (plusML X R ex).rootRead (plusML_size_pos X R ex) (plusML X R ex).readingBlock
      ((plusWL X R ex).fullRowOfL (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐦𝐚𝐭) (plusTwist X R ex) (plusML_size_pos X R ex) 1 E ℓ 1 1 [] []
        rfl rfl (plusML X R ex).readingBlock) :=
  routeLift_eq_rootRead (plusTD X R ex) (routePerm X) (plusCore X R ex) (plusTD_laws X R ex) (𝐫𝐝) (𝐡𝐫)
    (plusWL X R ex) (plusML_size_pos X R ex) (plusTwist_lawsAct X R ex)
    (fun c hc => (plusML X R ex).readOf_blockUnit_ne c hc) E ℓ

/-- **A nonzero lifted record of `D⁺` is at a consistent labelling** (the field `hcons` of the root
data). -/
theorem privRoot_hcons (E : SymPlGH.Evaluation.Odd.Record.Expr (plusRD X R ex).signature [] [])
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) E)
    (h : plusRecord X R ex E ℓ ≠ 0) : (𝐂𝐎𝐍𝐒) E ℓ :=
  routeLift_cons_of_ne_zero (plusTD X R ex) (routePerm X) (plusCore X R ex) (plusTD_laws X R ex) (𝐫𝐝) (𝐡𝐫)
    (plusTwist_lawsAct X R ex)
    (plusTD_twistsLetters X R ex (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite)) E ℓ h

/-! ## Uniqueness -/

/-- **The tuple and the turns determine a consistent labelling of the private expression** (the field `huniq` of the root data), when every entry of the table is forced at the typed datum at every lift: every
coordinate of the closed expansion is a variable, a turn coordinate or fixed by consistency (`routeExpansion_cover`). -/
theorem privRoot_huniq (rail : Letter → Bool)
    (tbl : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))))
    (forced : ∀ l us vs e', tbl l us vs = some e' → ForcedRBy (RouteLiftNat (plusCore X R ex) (plusTD X R ex) 𝐟 𝐜
      (routePerm X) (plusTD_laws X R ex) (plusTwist X R ex)) e')
    (ws : WordProgram) (c : CExpr (plusRD X R ex).signature) {E : OExpr (plusRD X R ex).signature [] []}
    {ps : List ℕ} (hE : CExpr.expandVars (datumExpansionAt (plusLo X R ex) (𝐡𝐝₀) rail tbl) ws c =
      some (⟨[], [], E⟩, ps))
    (ℓ ℓ' : SymPlGH.Evaluation.Odd.Record.Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) E) (y τ : List (Fin 𝐝))
    (hc : (𝐂𝐎𝐍𝐒) E ℓ) (hc' : (𝐂𝐎𝐍𝐒) E ℓ')
    (hy : Agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X R ex) E ℓ ps y) (hy' : Agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X R ex) E ℓ' ps y)
    (hτ : Agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X R ex) E ℓ (wordCoords ws (datumExpansionAt (plusLo X R ex) (𝐡𝐝₀) rail tbl)
      (turnCoords (datumExpansionAt (plusLo X R ex) (𝐡𝐝₀) rail tbl) (letterCupOf (plusLo X R ex) (𝐡𝐝₀)) ws) c) τ)
    (hτ' : Agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X R ex) E ℓ' (wordCoords ws (datumExpansionAt (plusLo X R ex) (𝐡𝐝₀) rail tbl)
      (turnCoords (datumExpansionAt (plusLo X R ex) (𝐡𝐝₀) rail tbl) (letterCupOf (plusLo X R ex) (𝐡𝐝₀)) ws) c) τ) :
    ℓ = ℓ' :=
  (𝐓𝐋𝐔).eq_of_cons_of_agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X R ex) 1 E ps _
    (routeExpansion_cover (plusCore X R ex) (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusTD_laws X R ex) (plusTwist X R ex)
      rail tbl (plusCore_rangeSection X R ex) (plusTD_rangeSection X R ex)
      (tablePerm_dual D DL DR C X.fixed X.finite) (plusTwist_laws X R ex).one forced ws c 1 hE)
    ℓ ℓ' y τ hc hc' hy hy' hτ hτ'

/-! ## The oracle is reached -/

/-- **A fitting oracle reading the slots of the readers is reached at a tuple of the domain** (the
field `hdef` of the root data): at the private expression, the domain of the closed expansion of the decorated program
of the input at the tuple `z`, and an oracle fitting the turn coordinates whose values at the word nodes read slots of
the readers of the letters of the kinds there, some consistent labelling agrees with the tuple at the variables and
with the turns of the oracle at the turn coordinates (`exists_consistent_agrees`). -/
theorem privRoot_hdef (rail : Letter → Bool)
    (tbl : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))))
    (ws : WordProgram) (c : CExpr (plusRD X R ex).signature) (A : SelAlg (plusTDatum X R ex)) (tw : ℕ → A.Sel)
    (Q : CExpr (plusRD X R ex).signature → A.Sel → Prop) {E : OExpr (plusRD X R ex).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (datumExpansionAt (plusLo X R ex) (𝐡𝐝₀) rail tbl) ws c = some (⟨[], [], E⟩, ps))
    (hfit : OracleFits (turnCoords (datumExpansionAt (plusLo X R ex) (𝐡𝐝₀) rail tbl)
      (letterCupOf (plusLo X R ex) (𝐡𝐝₀)) ws) A tw Q c 0)
    (hQ : ∀ g : CExpr (plusRD X R ex).signature, IsWordNode g → ∀ {E : Σ u v, OExpr (plusRD X R ex).signature u v}
      {qs : List ℕ}, CExpr.expandVars (datumExpansionAt (plusLo X R ex) (𝐡𝐝₀) rail tbl) ws g = some (E, qs) →
        ∀ σt : A.Sel, (A.den σt).length = (turnCoords (datumExpansionAt (plusLo X R ex) (𝐡𝐝₀) rail tbl)
          (letterCupOf (plusLo X R ex) (𝐡𝐝₀)) ws g).length → Q g σt →
        List.Forall₂ (fun p t => ∃ a, (Expr.kindIdx E.2.2)[p]? = some a.succ ∧ t.val < (plusRD X R ex).readerCount a)
          (turnCoords (datumExpansionAt (plusLo X R ex) (𝐡𝐝₀) rail tbl) (letterCupOf (plusLo X R ex) (𝐡𝐝₀)) ws g)
          (selTurns (readerCount_le_textLabelCount (𝐑𝐓)) (A.den σt)))
    (z : Fin ps.length → Fin 𝐝)
    (hz : RouteDom (𝐫𝐝) (𝐜𝐨𝐝𝐞)
      (fun k ρ => (plusTDatum X R ex).LiftNatural (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
        ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (𝐦𝐚𝐭) (plusTwist X R ex) ρ k)
      (fun g => wordPerm (𝐓𝐋𝐔).σ (outLettersC (datumExpansionAt (plusLo X R ex) (𝐡𝐝₀) rail tbl) ws g)) c
      (List.ofFn z)) :
    ∃ ℓ, (𝐂𝐎𝐍𝐒) E ℓ ∧ Agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X R ex) E ℓ ps (List.ofFn z) ∧
      Agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X R ex) E ℓ (wordCoords ws (datumExpansionAt (plusLo X R ex) (𝐡𝐝₀) rail tbl)
        (turnCoords (datumExpansionAt (plusLo X R ex) (𝐡𝐝₀) rail tbl) (letterCupOf (plusLo X R ex) (𝐡𝐝₀)) ws) c)
        (oracleTurns (readerCount_le_textLabelCount (𝐑𝐓)) A tw c 0) :=
  exists_consistent_agrees (plusTDatum X R ex) (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
    ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (𝐦𝐚𝐭) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝)
    (plusRD_readerCount_pos X R ex) (𝐜𝐨𝐝𝐞) (plusReaders_le X R ex)
    (datumExpansionAt (plusLo X R ex) (𝐡𝐝₀) rail tbl) ws
    (turnCoords (datumExpansionAt (plusLo X R ex) (𝐡𝐝₀) rail tbl) (letterCupOf (plusLo X R ex) (𝐡𝐝₀)) ws)
    (fun g => wordPerm (𝐓𝐋𝐔).σ (outLettersC (datumExpansionAt (plusLo X R ex) (𝐡𝐝₀) rail tbl) ws g))
    (fun g _ _ hg => outPC_eq_wordPerm (𝐓𝐋𝐔) (datumExpansionAt (plusLo X R ex) (𝐡𝐝₀) rail tbl) ws g hg)
    (turnCoords_lt (fun _ => rfl)) (fun g _ => turnCoords_nodup _ _ ws g) hE hz
    (forall₂_kindIdx_oracleTurns (readerCount_le_textLabelCount (𝐑𝐓))
      (datumExpansionAt (plusLo X R ex) (𝐡𝐝₀) rail tbl) ws (𝐫𝐝) (turnCoords_lt (fun _ => rfl)) hQ c hE 0 hfit)

end SymPlGH.Paper.Section14Record
