module

public import SymPlGH.Decision.Compile.Bal.OddCol.DecOK
public import SymPlGH.Decision.Compile.Bal.OddCol.DecSlotsOK

/-!
# The checks of the decoding through the bridges pass at a completion with decoding slots

Section 44 with Section 43, completeness direction. At a completion
whose appended slots after `N₀` are those of a graded table whose input letters are the cut letters of its bridges,
whose appended slots before `N₀` end with the decoding slots of the columns and of the tested word of
the layout (`GradTab.decTl`), and whose further identities contain the identities of the decoding checks
(`GradTab.decEx`) and of the decoding slots (`decIds`), the decoding checks pass (`decOK`) when the queries of the
tested spaces of the decoding entries are listed (`GradTab.decOK_slots`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Graded SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

universe u v

section OK

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}
  {prm : PairInts} {bnd : SkelInts → ℕ} {hs : List DSlot} {s₀ : Shape} {A₀ : ℕ → FM}

set_option maxHeartbeats 4000000 in
/-- The identities of the decoding slots do not read the requests of the grading part. -/
theorem decIds_withMems (S : Shape) (A : ℕ → FM) (g : GPart) (l : List MemC) (lay : Cols.ColsLayout) (b m : ℕ) :
    decIds S A (g.withMems l) lay b m = decIds S A g lay b m := rfl

namespace GradTab

/-- The identities of the decoding slots do not read the requests. -/
theorem decIds_mems (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0) (S : Shape) (A : ℕ → FM) (k N₀ : ℕ) (ms : List MemC)
    (lay : Cols.ColsLayout) (b m : ℕ) :
    decIds S A (T.gpartOf hz k N₀ ms) lay b m = decIds S A (T.gpartOf hz k N₀ []) lay b m := by
  rw [T.gpartOf_mems hz k N₀ ms, decIds_withMems]

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0) {pre : List DSlot}
  {N₀ : ℕ} (hN : s₀.mats.length + pre.length ≤ N₀) (ex : List (List MTok × List MTok)) (MS : List MemC)
  (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) (hT : T.Fits) (hci : T.CutIns)
  (gens : List (OrigGen G R D z O)) {lay : Cols.ColsLayout} {tl₀ : List DSlot}
  {ex₀ : List (List MTok × List MTok)} {bas : List ℕ}
  (hb₀ : RowsEnc.BasisOK (s := s₀.extend tl₀ ex₀) (A := s₀.extendA A₀ tl₀) bas)

local notation "SS" => Shape.fillUniv (Shape.extend s₀ (padSlots s₀.mats.length N₀ pre
  (T.gtlOf hz F.k [])) ex)
local notation "AA" => Shape.extendA s₀ A₀ (padSlots s₀.mats.length N₀ pre
  (T.gtlOf hz F.k []))
local notation "GP" => GradTab.gpartOf T hz F.k N₀ MS
local notation "Rd" => Reads (BalData.flatCat (extData G R D hz O)) (Shape.mat (SS) (AA)) (Shape.rows (SS))
  (Shape.cols (SS))
local notation "FC" => BalData.flatCat (extData G R D hz O)
local notation "WR" => real (gl (woR G R D z O) (woD G R D z O))

include hN hF hk hT in
/-- **The decoding checks pass** (`decOK`) at a completion with decoding slots (Section 44): when the
grading part requests the memberships of the answer tests of the decoding, the further identities of the decoding checks
and of the decoding slots are further identities of the completion, the appended slots before `N₀` end with the
decoding slots of the columns and of the tested word of the layout, the decoding slot and the columns of the layout
hold `M_ℓ` and `c_v` with the sizes of its words, the completion has the basis columns of the layout, and the queries
of the tested spaces of the decoding entries are listed. -/
theorem decOK_slots (hcs : ∀ c ∈ origCodes lay, ∃ x, carrierCode G R D z x = c)
    (hgens : ∀ e ∈ origGens lay, ∃ og ∈ gens, og.lx.map (optCode (carrierCode G R D z)) = olc e.1 ∧
      og.ly.map (optCode (carrierCode G R D z)) = olc e.2.1 ∧ Rd (LTab.tslot (olc e.1) (olc e.2.1) e.2.2) og.φ)
    (hv0 : ∀ i, T.inp.v (hci.ιc (.inr (i, i))) = [])
    (hvan : ∀ og ∈ gens, ∀ (i k : T.br.I) (p q : List T.br.I), p.length = (Cut.flatW (rnest og.lx)).length - 1 →
      q.length = (Cut.flatW (rnest og.ly)).length - 1 →
      (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest og.lx)) i k p).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 ≠
      (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest og.ly)) i k q).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 →
      GradRd.tildeI T.br i k p q (Cut.listc (d := BalObj.monoidalDagger (extA G R D z O)) og.φ) = 0)
    (hW : ∀ t ∈ ansTestsAll (SS) (GP) lay, ∀ m ∈ t.1, packRequest m ∈ MS)
    (hex : ∀ e ∈ T.decEx hz (SS) F.k N₀ MS lay, e ∈ ex)
    (hb : RowsEnc.BasisOK (s := s₀.extend (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k [])) ex)
      (A := AA) bas)
    {pre₀ : List DSlot} {rℓ : ℕ} {Mℓ : FM} {cv : ℕ → FM} {cols : List (ℕ × List ℕ)} {yw : List ℕ}
    (hpre : pre = pre₀ ++ T.decTl hz hci hF hk hb₀ rℓ Mℓ cv cols yw)
    (hcols : lay.2.1 = cols) (hyw : lay.toRows.2.2.1 = yw) (hbas : lay.1.2.2.2.1 = bas)
    (hℓr : (SS).rows lay.1.2.1 = rℓ) (hℓc : (SS).cols lay.1.2.1 = (FC).osz (WR (rnest (carrierWord G R D z yw))))
    (hℓm : (SS).mat (AA) lay.1.2.1 = Mℓ)
    (hcol : ∀ y ∈ cols, (SS).rows y.1 = (FC).osz (WR (rnest (carrierWord G R D z y.2))) ∧ (SS).cols y.1 = 1 ∧
      (SS).mat (AA) y.1 = cv y.1)
    (hexd : ∀ e ∈ decIds (SS) (AA) (GP) lay (s₀.mats.length + pre₀.length)
      (T.decTl hz hci hF hk hb₀ rℓ Mℓ cv cols yw).length, e ∈ ex)
    (hqp : ∀ e ∈ decEntsLay (SS) (GP) lay, queriesPresent (SS) e.1 = true) :
    decOK (SS) (GP) lay = true := by
  have hcw : ∀ y ∈ cols, ∀ c ∈ y.2, ∃ x, carrierCode G R D z x = c := fun y hy c hc =>
    hcs c (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨y, hcols ▸ hy, hc⟩)))
  have hcy : ∀ c ∈ yw, ∃ x, carrierCode G R D z x = c := by
    intro c hc
    rw [← hyw] at hc
    simp only [Cols.ColsLayout.toRows, Cols.litCodes, Cols.sortW, List.mem_flatMap] at hc
    obtain ⟨a, -, hca⟩ := hc
    by_cases ha : a < lay.1.2.2.2.2.length
    · rw [List.getD_eq_getElem _ _ ha] at hca
      exact hcs c (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.getElem_mem ha, hca⟩))
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt ha)] at hca
      exact absurd hca List.not_mem_nil
  refine T.decOK_gpart hz hN ex MS hF hk hT hci gens hcs hgens hv0 hvan hW hex ?_
  rw [List.all_eq_true]
  intro e he
  obtain ⟨h1, h2⟩ := T.decSlots_some hz [] hN ex MS hF hk hT hci hb₀ hb hpre hcols hyw hbas hcw hcy
    hℓr hℓc hℓm hcol hexd e he
  simp only [hqp e he, h1, h2, Bool.and_self]

end GradTab

end OK

end SymPlGH.Decision.Compile.Bal.OddCol
