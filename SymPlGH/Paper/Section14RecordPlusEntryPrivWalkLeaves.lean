module

public import SymPlGH.Paper.Section14RecordPlusEntryTablesFacts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkFacts
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDomP
public import SymPlGH.Even.Direct.Route.RouteIslandCore

/-!
# The leaves of the walk of a private expression of `D⁺` (Lemma 14.37)

At a table `tbl` whose entries are forced by the natural laws of the lifts (the entries of the island data of the
expansion, `RouteIslandC.forced`):

* the leaves other than the occurrences carry the label `1` at every consistent labelling at the lifts
  (`privHtop`, the field `htop`, from `routeLeaf_htop`);
* the tables of the entries hold the full rows at the lifts of the consistent nodes keeping their selected parts with
  output words of line letters (`plusTabs_inLinesL_letters`, the field `hbank` with the line letters of the walk).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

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

local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
local notation "𝐑𝐓" => plusTDatum X R ex
local notation "𝐟" => rangeSection (routeLetters X).K
local notation "𝐜" => starRingEnd (routeLetters X).K.K
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐚𝐭" => routeMat (plusCore X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))

/-- **The leaves of an expression of `D⁺` other than its occurrences carry the label `1` at every consistent labelling
at the lifts** (the field `htop`), the expression expanded by a table of the island
data of the expansion, with the rail `rail` (`routeLeaf_htop`: its entries are forced by the natural laws of the
lifts). -/
theorem privHtop {rail : Letter → Bool}
    {tbl : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex)))}
    {M : MoritaLines (𝐑𝐓) (plusTD_laws X R ex)} {Tr : ReplayTable (routeLetters X).K.K}
    {NT : NodeTables (plusRD X R ex).signature} {states : Set MacroState}
    (Dp : RouteIslandC (plusCore X R ex) (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusTD_laws X R ex) (plusTwist X R ex) M
      rail tbl Tr NT states)
    (ws : WordProgram) :
    ∀ c : CExpr (plusRD X R ex).signature, IsLeafC c → (∀ k, c ≠ .occ k) →
      ∀ {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ},
        CExpr.expandVars (datumExpansionAt (plusLo X R ex) ((plusCore X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜))
          rail tbl) ws c = some (E, ps) →
        ∀ (ρ : 𝐇) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (𝐑𝐓).Perms (𝐫𝐝) E.2.2),
          (𝐑𝐓).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (𝐦𝐚𝐭)
            (plusTwist X R ex) 𝐚𝐜𝐭 (𝐫𝐝) ρ E.2.2 ℓ →
          SymPlGH.Evaluation.Odd.Record.Expr.top E.2.2 ℓ = 1 :=
  routeLeaf_htop (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusTD_laws X R ex) (plusCore X R ex) rail tbl
    (tablePerm_dual D DL DR C X.fixed X.finite) (plusTwist_laws X R ex) (copySlotConj_apply_one _ _)
    (plusCore_rangeSection X R ex) (plusTD_rangeSection X R ex) Dp.forced (𝐫𝐝) ws

variable {mG : ℕ} (Gx : Fin mG → Σ u v, OExpr (𝐑𝐓).signature u v)
  {Λ : Type} [CommGroup Λ] (val : Λ →* (routeLetters X).K.Kˣ)
  (hval : ∀ c ∈ plusEntryF X R ex Gx, ∃ g : Λ, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)

/-- The chosen tables. -/
local notation "𝐓𝐛" => plusTabsAt X R ex Gx val hval

/-- **The tables of the entries hold the full rows at the lifts of the consistent nodes keeping the selected parts
whose output letters are lines at every lift** (the field `hbank`, the output letters of a node reached by the walk
being lines, `flowLI_line`). -/
theorem plusTabs_inLinesL_letters {couponOutL : 𝐇 → Fin (plusRD X R ex).signature.coupons → (𝐑𝐓).Perms →
      TSel (𝐫𝐝) → TSel (𝐫𝐝)} :
    ∀ (ρ : 𝐇) {u v : List (Fin (plusRD X R ex).letters)}
      (e : SymPlGH.Evaluation.Odd.Record.Expr (plusRD X R ex).signature u v)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (𝐑𝐓).Perms (𝐫𝐝) e) (h : (𝐑𝐓).Perms) (s : 𝐇)
      (tu tv : TSel (𝐫𝐝)) (eu : tu.letters = u) (ev : tv.letters = v) (c : Fin (plusML X R ex).blocks),
      (𝐑𝐓).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (𝐦𝐚𝐭)
        (plusTwist X R ex) 𝐚𝐜𝐭 (𝐫𝐝) ρ e ℓ →
      (𝐓𝐋𝐔).KeepsSelL (𝐫𝐝) (𝐡𝐫) couponOutL (plusTD_laws X R ex) (𝐦𝐚𝐭) (plusTwist X R ex) 𝐚𝐜𝐭 e →
      (∀ a ∈ v, ∀ l : 𝐇, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l a)) →
      tv = (𝐓𝐋𝐔).outSelL (𝐫𝐝) (𝐡𝐫) couponOutL ρ e ℓ ((𝐓𝐋𝐔).moveSel (𝐫𝐝) (𝐡𝐫) h (leftLift (𝐓𝐋𝐔).σ u ρ) tu) →
      InLines (𝐓𝐛).rep ((plusWL X R ex).fullRowOfL (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐦𝐚𝐭) (plusTwist X R ex)
        (plusML_size_pos X R ex) ρ e ℓ h s tu tv eu ev c) := by
  intro ρ u v e ℓ h s tu tv eu ev c hc hk hl htv
  exact plusTabs_inLinesL X R ex Gx val hval ρ e ℓ h s tu tv eu ev c hc hk
    (LiftedLetters.isLine_of_mem_selWord (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) tv (fun a ha l => hl a (ev ▸ ha) l) _) htv

end SymPlGH.Paper.Section14Record
