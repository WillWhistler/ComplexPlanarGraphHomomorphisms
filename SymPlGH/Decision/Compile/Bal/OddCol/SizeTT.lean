module

public import SymPlGH.Decision.Compile.Bal.OddCol.SizeInts

/-!
# The entries of the appended slots of a completion within the size integers

Theorem 45.2 with Lemma 43.8: the appended slots of a completion of a
skeleton within `B` by the column table and a graded table within the size parameters `oTab x N` are within the
bound `oSlotX x B N` with literal entries within `oSlotLt x B`, so their entries have size at most `oTL x B N`
(`tlNorm_le_oTL`). The decoding slots are those of `slotLe_decTlAt` at every column word and the tested word
(`slotLe_decTl`); a skeleton within `B` has blocks of at most `B` tokens and sizes of codes at most `B`
(`eall_tok_le`, `cdim_le_of_strip`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents Matrix
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Compile.Bal.Cols
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat PObj
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Branch SymPlGH.Decision.Run
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-! ### Skeletons within a bound -/

/-- When the stripped shape has largest number at most `B`, every code dimension is at most `B`. -/
theorem cdim_le_of_strip {s : Shape} {B : ℕ} (h : tyMax Bal.Prog.shapeT (Shape.strip s) ≤ B) :
    ∀ c, s.cdim c ≤ B := by
  obtain ⟨-, hk, -, hd, -⟩ := strip_bounds h
  intro c
  unfold Shape.cdim
  split_ifs
  · exact hk
  · unfold Shape.dim
    rcases Nat.lt_or_ge (c - 1) s.dims.length with hc | hc
    · rw [List.getD_eq_getElem _ _ hc]
      exact hd _ (List.getElem_mem hc)
    · rw [List.getD_eq_default _ _ hc]
      exact Nat.zero_le _

/-! ### The decoding slots -/

section Dec

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0) (hci : T.CutIns) {prm : PairInts} {bnd : SkelInts → ℕ}
  {hs : List DSlot} {s₀ : Shape} {A₀ : ℕ → FM} (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k)
  {tl₀ : List DSlot} {ex₀ : List (List MTok × List MTok)} {bas : List ℕ}
  (hb₀ : RowsEnc.BasisOK (s := s₀.extend tl₀ ex₀) (A := s₀.extendA A₀ tl₀) bas)

/-- **The decoding slots of the columns and the tested word** are within the bound of `slotLe_decTlAt`. -/
theorem slotLe_decTl {Dm B Be Wa E S : ℕ} (hd : ∀ c, (extData G R D hz O).dimU c ≤ Dm)
    (hcd : ∀ c, s₀.cdim c ≤ B) (hBe : 1 ≤ Be) (he : ∀ e ∈ s₀.eall, e.2.1.length ≤ Be)
    (hv : ∀ z, (T.inp.v z).length ≤ S) (rℓ : ℕ) (Mℓ : FM) (cv : ℕ → FM) (cols : List (ℕ × List ℕ))
    (yw : List ℕ)
    (hE : ∀ y ∈ cols, ∀ (i k : T.br.I) (p : List T.br.I),
      (GradRd.cutLsI T.br (Cut.flatW (rnest (carrierWord G R D z y.2))) i k p).length ≤ E)
    (hWa : ∀ y ∈ cols, ∀ (i k : T.br.I) (p q : List T.br.I),
      p.length = (Cut.flatW (rnest (carrierWord G R D z y.2))).length - 1 →
      q.length = (Cut.flatW (rnest (carrierWord G R D z yw))).length - 1 →
      ∀ h : (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest (carrierWord G R D z y.2))) i k p).map hci.ιc))).map
          (FactorsC.cl T.gc.Φ))).2 =
        (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
          ((GradRd.cutLsI T.br (Cut.flatW (rnest (carrierWord G R D z yw))) i k q).map hci.ιc))).map
            (FactorsC.cl T.gc.Φ))).2,
      (∀ u, wleaves ((T.ansSrc (T.ansPaths h)).P u) ≤ Wa) ∧ ∀ v, wleaves ((T.ansTgt (T.ansPaths h)).P v) ≤ Wa) :
    ∀ sl ∈ T.decTl hz hci hF hk hb₀ rℓ Mℓ cv cols yw,
      SlotLe (rℓ + (Dm + 1) * ((B + 1) ^ (2 + Wa * (Be + 1)) * (Dm + 1) ^ (S * E + 2))) 0 sl := by
  intro sl hsl
  unfold decTl at hsl
  obtain ⟨y, hy, hsl⟩ := List.mem_flatMap.1 hsl
  obtain ⟨ik, -, hsl⟩ := List.mem_flatMap.1 hsl
  obtain ⟨p, hp, hsl⟩ := List.mem_flatMap.1 hsl
  obtain ⟨q, hq, hsl⟩ := List.mem_flatMap.1 hsl
  exact T.slotLe_decTlAt hz hci hF hk hb₀ hd hcd hBe he hv rℓ Mℓ (cv y.1) _ _ ik.1 ik.2 p q
    (hE y hy ik.1 ik.2 p) (hWa y hy ik.1 ik.2 p q (T.length_of_mem_idxLists hp) (T.length_of_mem_idxLists hq))
    sl hsl

end GradTab

end Dec

/-! ### The appended slots of a completion -/

section Completion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (Od : OddDetectorData d) (G₀ : BimFunctor d F)
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (gc : GradedChecks (d := DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) e.hom))
    (symMoveGens e R D (listedGens Gs)))
  (inp : GradedInputs (symMoveGens e R D (listedGens Gs)) gc) [Fintype inp.ι]
  {x : OddInts} {c : SheetCode} {w : PrimCert} (I : OddColumnInputs x c w Od G₀)
  (UB : UnitBridges (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs))
    (𝟙 (𝟙_ (TargetRanges (naturalDagger Od.Xs)))))
  (hz : 𝟙 z = 0)
  (hO2 : 2 ≤ (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))).length)
  (RT : I.RealTable)
  (T : GradTab (tcSymReal Od G₀ e) R D z
    (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))) Gs)
  (hci : T.CutIns)
  (hk : 0 < F.k) (N₀ : ℕ) {prm : PairInts} {bnd : SkelInts → ℕ} (s₀ : Shape) (A₀ : ℕ → FM)
  (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀)

local notation "TL" => tlOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
local notation "CP" => colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀
local notation "DP" => decPart Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
local notation "LAY" => colLayOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀ s₀
local notation "CT" => CarrierLetters.flatTab RT
  (ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl) hk
local notation "CW" => carrierWord (tcSymReal Od G₀ e) R D z

/-- **The entries of the appended slots of a completion are within `oTL x B N`** for a skeleton within `B`, a
graded table within `oTab x N`, and the column table and the decoding within the integers of `x`. -/
theorem tlNorm_le_oTL {dd LL B N : ℕ} (hW : ∀ h ∈ oddDecl I.cc I.iota, h.Within dd LL) (hB : bnd prm.skel ≤ B)
    (hH : T.Sizes (oTab x N)) (hq : litQ I.cc ≤ oQ x) (hU : ∀ a ∈ (CT).cols, a.1.length ≤ oU x)
    (hrc : ∀ dd', (rowCodes I.cc (ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl
      rfl).cL (CT).cols dd').length ≤ 2 * oU x + 2)
    (hE : ∀ y ∈ (LAY).2.1, ∀ (i k : T.br.I) (p : List T.br.I),
      (GradRd.cutLsI T.br (Cut.flatW (rnest (CW y.2))) i k p).length ≤ oDA x + 4)
    (hWa : ∀ y ∈ (LAY).2.1, ∀ (i k : T.br.I) (p q : List T.br.I),
      p.length = (Cut.flatW (rnest (CW y.2))).length - 1 →
      q.length = (Cut.flatW (rnest (CW (LAY).toRows.2.2.1))).length - 1 →
      ∀ h : (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest (CW y.2))) i k p).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 =
        (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
          ((GradRd.cutLsI T.br (Cut.flatW (rnest (CW (LAY).toRows.2.2.1))) i k q).map hci.ιc))).map
            (FactorsC.cl T.gc.Φ))).2,
      (∀ u, wleaves ((T.ansSrc (T.ansPaths h)).P u) ≤ oWa x N) ∧
        ∀ v, wleaves ((T.ansTgt (T.ansPaths h)).P v) ≤ oWa x N)
    (hN : s₀.mats.length + ((CP) ++ (DP)).length ≤ N₀) (hN0 : N₀ ≤ oN0 x B N) :
    tyNorm (.list Bal.Prog.slotT) ((TL).map DSlot.entry) ≤ oTL x B N := by
  have hstrip : tyMax Bal.Prog.shapeT (Shape.strip s₀) ≤ B := (hF.within hW).1.trans hB
  have hkd : s₀.kdim ≤ B := (strip_bounds hstrip).2.1
  have hdm : ∀ c, (extData (tcSymReal Od G₀ e) R D hz
      (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB)))).dimU c ≤ oDm x :=
    T.dimU_le hz hH
  have hLt1 : s₀.kdim * (numC01 + 3) ≤ oSlotLt x B := Nat.mul_le_mul_right _ (by omega)
  have hLt2 : (oTab x N).Dm * (numC01 + 3) ≤ oSlotLt x B := Nat.mul_le_mul_right _ (by
    show oDm x ≤ B + oDm x
    omega)
  have hq2 : litQ I.cc * litQ I.cc ≤ oQ x * oQ x := Nat.mul_le_mul hq hq
  have hCP : ∀ h ∈ CP, SlotLe (oSlotX x B N) (oSlotLt x B) h := fun h hh =>
    (slotLe_colTl (CT) hdm hq (le_of_eq I.period_eq.symm) hU hrc s₀.kdim (s₀.trL A₀) h hh).mono
      (by unfold oSlotX; omega) hLt1
  have hDP : ∀ h ∈ DP, SlotLe (oSlotX x B N) (oSlotLt x B) h := fun h hh =>
    (T.slotLe_decTl hz hci hF hk (basisOK_colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀) hdm
      (cdim_le_of_strip hstrip) (Be := B + 1) (by omega)
      (fun e he => (eall_tok_le hstrip he).trans (Nat.le_succ B)) hH.strV (litQ I.cc * litQ I.cc) (CT).dec
      (colVal Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀) (LAY).2.1 (LAY).toRows.2.2.1 hE hWa h hh).mono
      (by unfold oSlotX; simp only [show B + 1 + 1 = B + 2 from rfl]; omega) (Nat.zero_le _)
  have hGT : ∀ h ∈ GradTab.gtlOf T hz F.k [], SlotLe (oSlotX x B N) (oSlotLt x B) h :=
    fun h hh => (T.slotLe_gtlOf hz hH [] h hh).mono
      (by unfold oSlotX; simp only [show (oTab x N).Dm = oDm x from rfl]; omega) hLt2
  have hGl : (GradTab.gtlOf T hz F.k []).length ≤ oGl x N := by
    rw [GradTab.length_gtlOf]
    have h1 := T.offS_le hH hH.k
    unfold oGl
    simpa using h1
  refine (tlNorm_le Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF hCP hDP hGT hGl hN).trans ?_
  unfold oTL
  exact Nat.mul_le_mul_right _ (by omega)

end Completion

end SymPlGH.Decision.Compile.Bal.OddCol
