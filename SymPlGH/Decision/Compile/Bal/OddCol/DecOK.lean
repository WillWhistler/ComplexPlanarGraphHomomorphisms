module

public import SymPlGH.Decision.Compile.Bal.OddCol.DecTests

/-!
# The checks of the decoding through the bridges at a completion

Section 44 with Section 43, completeness direction. At a completion
whose appended slots after `N₀` are those of a graded table whose input letters are the cut letters of its bridges,
and whose original generators are read by their slots:

* `GradTab.decEx`: the further identities of the decoding checks (the map tests of the original generators and the
  identities of the answer tests), which hold (`idOK_decEx`);
* `GradTab.decOK_gpart`: when they are further identities of the completion, the grading part requests the
  memberships of the answer tests and the decoding entries have their queries and slots, the decoding checks pass
  (`decOK`).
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

section Ex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

set_option maxHeartbeats 4000000 in
/-- The decoding entries of a layout do not read the requests of the grading part. -/
theorem decEntsLay_withMems (S : Shape) (g : GPart) (l : List MemC) (lay : Cols.ColsLayout) :
    decEntsLay S (g.withMems l) lay = decEntsLay S g lay := rfl

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0)

/-- **The further identities of the decoding checks** at a shape: the map tests of the original generators of the
layout and the identities of the answer tests of the decoding. -/
def decEx (S : Shape) (k N₀ : ℕ) (ms : List MemC) (lay : Cols.ColsLayout) :
    List (List MTok × List MTok) :=
  (origGens lay).flatMap (fun e => rdIds (ltabOf S (T.gpartOf hz k N₀ ms)) (olc e.1) (olc e.2.1) e.2.2) ++
    (ansTestsAll S (T.gpartOf hz k N₀ ms) lay).flatMap Prod.snd

/-- The grading part of the table with the requests `ms`. -/
theorem gpartOf_mems (k N₀ : ℕ) (ms : List MemC) :
    T.gpartOf hz k N₀ ms = (T.gpartOf hz k N₀ []).withMems ms := rfl

/-- The completion of the grading part of the table by its requests is the grading part with these requests. -/
theorem fillReq_gpartOf (S : Shape) (k N₀ : ℕ) :
    fillReq S (T.gpartOf hz k N₀ []) = T.gpartOf hz k N₀ (reqTable S (T.gpartOf hz k N₀ [])) :=
  (T.gpartOf_mems hz k N₀ _).symm

/-- The identities of the decoding checks do not read the requests. -/
theorem decEx_mems (S : Shape) (k N₀ : ℕ) (ms : List MemC) (lay : Cols.ColsLayout) :
    T.decEx hz S k N₀ ms lay = T.decEx hz S k N₀ [] lay := rfl

/-- The memberships of the grading part do not read the requests. -/
theorem reqList_mems (S : Shape) (k N₀ : ℕ) (ms : List MemC) :
    reqList S (T.gpartOf hz k N₀ ms) = reqList S (T.gpartOf hz k N₀ []) := by
  rw [T.gpartOf_mems hz k N₀ ms, reqList_withMems]

/-- The decoding entries do not read the requests. -/
theorem decEntsLay_mems (S : Shape) (k N₀ : ℕ) (ms : List MemC) (lay : Cols.ColsLayout) :
    decEntsLay S (T.gpartOf hz k N₀ ms) lay = decEntsLay S (T.gpartOf hz k N₀ []) lay := by
  rw [T.gpartOf_mems hz k N₀ ms, decEntsLay_withMems]

/-- The identities of the grading part do not read the requests. -/
theorem gradEx_mems (S : Shape) (k N₀ : ℕ) (ms : List MemC) :
    T.gradEx hz S k N₀ ms = T.gradEx hz S k N₀ [] := rfl

end GradTab

end Ex

section OK

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}
  {prm : PairInts} {bnd : SkelInts → ℕ} {hs : List DSlot} {s₀ : Shape} {A₀ : ℕ → FM}

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0) {pre : List DSlot}
  {N₀ : ℕ} (hN : s₀.mats.length + pre.length ≤ N₀) (ex : List (List MTok × List MTok)) (MS : List MemC)
  (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) (hT : T.Fits) (hci : T.CutIns)
  (gens : List (OrigGen G R D z O)) {lay : Cols.ColsLayout}

local notation "SS" => Shape.fillUniv (Shape.extend s₀ (padSlots s₀.mats.length N₀ pre
  (T.gtlOf hz F.k [])) ex)
local notation "AA" => Shape.extendA s₀ A₀ (padSlots s₀.mats.length N₀ pre
  (T.gtlOf hz F.k []))
local notation "GP" => GradTab.gpartOf T hz F.k N₀ MS
local notation "Rd" => Reads (BalData.flatCat (extData G R D hz O)) (Shape.mat (SS) (AA)) (Shape.rows (SS))
  (Shape.cols (SS))

include hN hF hk hT in
/-- **The further identities of the decoding checks hold** at the completion. -/
theorem idOK_decEx (hcs : ∀ c ∈ origCodes lay, ∃ x, carrierCode G R D z x = c)
    (hgens : ∀ e ∈ origGens lay, ∃ og ∈ gens, og.lx.map (optCode (carrierCode G R D z)) = olc e.1 ∧
      og.ly.map (optCode (carrierCode G R D z)) = olc e.2.1 ∧ Rd (LTab.tslot (olc e.1) (olc e.2.1) e.2.2) og.φ)
    (hv0 : ∀ i, T.inp.v (hci.ιc (.inr (i, i))) = [])
    (hvan : ∀ og ∈ gens, ∀ (i k : T.br.I) (p q : List T.br.I), p.length = (Cut.flatW (rnest og.lx)).length - 1 →
      q.length = (Cut.flatW (rnest og.ly)).length - 1 →
      (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest og.lx)) i k p).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 ≠
      (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest og.ly)) i k q).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 →
      GradRd.tildeI T.br i k p q (Cut.listc (d := BalObj.monoidalDagger (extA G R D z O)) og.φ) = 0) :
    ∀ e ∈ T.decEx hz (SS) F.k N₀ MS lay, (SS).IdOK (AA) e := by
  have H := T.brg_rd hz [] hN ex MS hF hk hT
  have hw : GradRd.WordRd (extData G R D hz O).flatCat (nO (SS) (GP)) (woR G R D z O) (woD G R D z O)
      (carrierCode G R D z) := ⟨H.letter, H.letter_good⟩
  intro e he
  unfold decEx at he
  rcases List.mem_append.1 he with he | he
  · obtain ⟨x, hx, he⟩ := List.mem_flatMap.1 he
    obtain ⟨og, -, -, -, h3⟩ := hgens x hx
    exact T.idOK_rdIds_of hz [] hN ex MS hF hk (hw.good_real H.tab.unit _)
      (hw.good_real H.tab.unit _) h3 e he
  · obtain ⟨t, ht, he⟩ := List.mem_flatMap.1 he
    exact (T.ansTestsAll_ok hz [] hN ex MS hF hk hT hci gens hcs hgens hv0 hvan t ht).2 e he

include hN hF hk hT in
/-- **The decoding checks pass** (`decOK`) at the completion, when the grading part requests the memberships of the
answer tests of the decoding, the further identities of the decoding checks are further identities of the completion,
and the decoding entries have their queries and their two decoding slots. -/
theorem decOK_gpart (hcs : ∀ c ∈ origCodes lay, ∃ x, carrierCode G R D z x = c)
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
    (hdecE : (decEntsLay (SS) (GP) lay).all (fun e => queriesPresent (SS) e.1 && (decSlot (SS) e.2.2.1).isSome &&
      (decSlot (SS) e.2.2.2).isSome) = true) :
    decOK (SS) (GP) lay = true := by
  have hO := T.nO_gpart hz [] s₀ hN ex MS (by rw [hF.dims])
  unfold decOK
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨⟨T.cutsCovered_gpart hz MS hci hcs, ?_⟩, ?_⟩, hdecE⟩
  · unfold mapOK
    rw [List.all_eq_true]
    intro e he
    rw [Bool.and_eq_true, List.all_eq_true]
    refine ⟨?_, fun x hx => memE_of_mem' (hex x ?_)⟩
    · unfold codesIn
      rw [List.all_eq_true]
      intro c hc
      obtain ⟨x, rfl⟩ := hcs c (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨e, he, hc⟩)))
      rcases x with b | e'
      · have h1 := hT.two
        have h2 := Bool.toNat_le b
        have h3 : carrierCode G R D z (.inl b) ≠ 0 := by simp [carrierCode]
        have h4 : carrierCode G R D z (.inl b) ≤ nO (SS) (GP) := by
          rw [hO]
          simp only [carrierCode]
          omega
        simp [h3, h4]
      · exact e'.elim
    · unfold decEx
      exact List.mem_append_left _ (List.mem_flatMap.2 ⟨e, he, hx⟩)
  · rw [List.all_eq_true]
    intro t ht
    unfold testB
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
    refine ⟨fun m hmt => memE_of_mem' (hW t ht m hmt), fun e he => memE_of_mem' (hex e ?_)⟩
    unfold decEx
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨t, ht, he⟩)

end GradTab

end OK

end SymPlGH.Decision.Compile.Bal.OddCol
