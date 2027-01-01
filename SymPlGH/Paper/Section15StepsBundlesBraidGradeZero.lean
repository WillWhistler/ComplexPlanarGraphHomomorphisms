module

public import SymPlGH.Paper.Section15StepsBundlesBraidFine
public import SymPlGH.Core.DoubleHadamardNeutralPassage
public import SymPlGH.Core.ProbeHalfBraidRestriction
public import SymPlGH.Core.CarrierPassageTensorBlocks

/-!
# Section 15.11, Lemmas 15.57 and 15.59: wires that the fine classes pass and objects of grade zero, renumbered

A renumbering `β : 𝒩_A → 𝒩_B` of the lists (`ListIso`, `ListPassNatural`), realisable in both directions, carries
every wire that the fine classes pass at a place `p_A` (Lemma 15.39) to one at `p_B = β p_A`, the passages transported
by `W_T = β ⊗ 1` (`FinePasses.renumber`). So an object of grade zero at `p_A` is one at `p_B`, with the same string
and range (`GradeZeroRange.renumber`), and `W_T` carries its passages through the padded strings into each other
(`GradeZeroRange.pass_renumber`).

* `ListIso.adjoint'`, `ListPassNatural.adjoint`: the inverse renumbering;
* `assocMat_natural`, `assocMat_adjoint_natural`, `leftActMap_listIso`, `rightActMap_listIso`: the actions as maps;
* `PassageOnRange.transport`, `commutesPass_of_conj`, `passageBlock_successive_transport`: transported passages;
* `FinePasses.renumber`;
* `passesUnchanged_listIso`, `QMap.renumber`, `AnchorVector.renumber`, `Anchored.renumber`;
* `GradeZeroRange.renumber`, `GradeZeroRange.pass_renumber`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Inverse

variable {F : CodeFamily Bool} {N : ℕ} {sA sB : Fin N → Bool} {β : Matrix (F.Tup sB) (F.Tup sA) ℂ}

/-- **The inverse renumbering** `β^* : 𝒩_B → 𝒩_A`. -/
theorem ListIso.adjoint' (hβ : ListIso β) : ListIso βᴴ where
  iso := by rw [conjTranspose_conjTranspose, hβ.coiso]
  coiso := by rw [conjTranspose_conjTranspose, hβ.iso]
  mul := by
    have h1 : (β ⊗ₖ β) * (βᴴ ⊗ₖ βᴴ) = 1 := by rw [← mul_kronecker_mul, hβ.coiso, one_kronecker_one]
    calc βᴴ * F.frameMul sB = βᴴ * (F.frameMul sB * ((β ⊗ₖ β) * (βᴴ ⊗ₖ βᴴ))) := by rw [h1, Matrix.mul_one]
      _ = βᴴ * (β * F.frameMul sA) * (βᴴ ⊗ₖ βᴴ) := by rw [hβ.mul]; simp only [Matrix.mul_assoc]
      _ = F.frameMul sA * (βᴴ ⊗ₖ βᴴ) := by rw [← Matrix.mul_assoc, hβ.iso, Matrix.one_mul]
  unit := by rw [← hβ.unit, Matrix.mulVec_mulVec, hβ.iso, Matrix.one_mulVec]

/-- **The inverse renumbering is natural for the passages through the lists.** -/
theorem ListPassNatural.adjoint (hβ : ListIso β) (hn : ListPassNatural β) : ListPassNatural βᴴ :=
  fun P => (hn P).adjoint_of_unitary hβ.iso hβ.coiso

theorem listIso_place_adjoint (hβ : ListIso β) {pA : F.Tup sA → ℂ} {pB : F.Tup sB → ℂ} (hplace : β *ᵥ pA = pB) :
    βᴴ *ᵥ pB = pA := by
  rw [← hplace, Matrix.mulVec_mulVec, hβ.iso, Matrix.one_mulVec]

end Inverse

section Assoc

variable {X Y Z X' Y' Z' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y'] [Fintype Z'] [DecidableEq Z']

/-- **The associator is natural.** -/
theorem assocMat_natural (A : Matrix X' X ℂ) (B : Matrix Y' Y ℂ) (E : Matrix Z' Z ℂ) :
    ((A ⊗ₖ B) ⊗ₖ E) * Carrier.assocMat X Y Z = Carrier.assocMat X' Y' Z' * (A ⊗ₖ (B ⊗ₖ E)) := by
  ext ⟨⟨x, y⟩, z⟩ ⟨x', y', z'⟩
  rw [Carrier.mul_assocMat_apply, Carrier.assocMat_mul_apply]
  simp only [kroneckerMap_apply, mul_assoc]

theorem assocMat_adjoint_natural (A : Matrix X' X ℂ) (B : Matrix Y' Y ℂ) (E : Matrix Z' Z ℂ) :
    (Carrier.assocMat X' Y' Z')ᴴ * ((A ⊗ₖ B) ⊗ₖ E) = (A ⊗ₖ (B ⊗ₖ E)) * (Carrier.assocMat X Y Z)ᴴ := by
  have h := congrArg Matrix.conjTranspose (assocMat_natural Aᴴ Bᴴ Eᴴ)
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_conjTranspose] at h
  exact h

end Assoc

section Actions

variable {F : CodeFamily Bool} {N : ℕ} {sA sB : Fin N → Bool} {β : Matrix (F.Tup sB) (F.Tup sA) ℂ}

/-- **The left action as a map, renumbered**: `W l_A = l_B (β ⊗ W)`. -/
theorem leftActMap_listIso (hβ : ListIso β) (Y : Type) [Fintype Y] [DecidableEq Y] :
    (β ⊗ₖ (1 : Matrix Y Y ℂ)) * leftActMap (F := F) sA Y =
      leftActMap (F := F) sB Y * (β ⊗ₖ (β ⊗ₖ (1 : Matrix Y Y ℂ))) := by
  rw [leftActMap_eq (F := F) sA (Z := Y), leftActMap_eq (F := F) sB (Z := Y), ← Matrix.mul_assoc,
    ← mul_kronecker_mul, Matrix.one_mul, hβ.mul, Matrix.mul_assoc, ← assocMat_natural,
    ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one]

/-- **The right action as a map, renumbered**: `W r_A = r_B (W ⊗ β)`. -/
theorem rightActMap_listIso (hβ : ListIso β) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)
    (hn : CommutesPass (listRhoPass F sA P) (listRhoPass F sB P) β) :
    (β ⊗ₖ (1 : Matrix Y Y ℂ)) * rightActMap (F := F) sA P =
      rightActMap (F := F) sB P * ((β ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ β) := by
  unfold CommutesPass listRhoPass at hn
  have e1 : ((1 : Matrix (F.Tup sB) (F.Tup sB) ℂ) ⊗ₖ (F.framePassage P sB)ᴴ) *
      (β ⊗ₖ ((1 : Matrix Y Y ℂ) ⊗ₖ β)) =
      (β ⊗ₖ (β ⊗ₖ (1 : Matrix Y Y ℂ))) * ((1 : Matrix (F.Tup sA) (F.Tup sA) ℂ) ⊗ₖ (F.framePassage P sA)ᴴ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hn]
  rw [rightActMap_eq (F := F) sA P, rightActMap_eq (F := F) sB P]
  calc (β ⊗ₖ (1 : Matrix Y Y ℂ)) * (leftActMap (F := F) sA Y *
        (((1 : Matrix (F.Tup sA) (F.Tup sA) ℂ) ⊗ₖ (F.framePassage P sA)ᴴ) *
          (Carrier.assocMat (F.Tup sA) Y (F.Tup sA))ᴴ))
      = leftActMap (F := F) sB Y * ((β ⊗ₖ (β ⊗ₖ (1 : Matrix Y Y ℂ))) *
          ((1 : Matrix (F.Tup sA) (F.Tup sA) ℂ) ⊗ₖ (F.framePassage P sA)ᴴ)) *
          (Carrier.assocMat (F.Tup sA) Y (F.Tup sA))ᴴ := by
        rw [← Matrix.mul_assoc, leftActMap_listIso hβ Y]; simp only [Matrix.mul_assoc]
    _ = leftActMap (F := F) sB Y * ((1 : Matrix (F.Tup sB) (F.Tup sB) ℂ) ⊗ₖ (F.framePassage P sB)ᴴ) *
          ((β ⊗ₖ ((1 : Matrix Y Y ℂ) ⊗ₖ β)) * (Carrier.assocMat (F.Tup sA) Y (F.Tup sA))ᴴ) := by
        rw [← e1]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← assocMat_adjoint_natural]; simp only [Matrix.mul_assoc]

end Actions

section Transport

variable {D X Y X' Y' : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y']

/-- **Maps of passages, conjugated**: if `f` commutes with `c_X`, `c_X'`, and the passages `c_Y`, `c_Y'` are the
conjugates of those by isometries `U`, `V`, then `V f U^*` commutes with `c_Y`, `c_Y'`. -/
theorem commutesPass_of_conj {cX : Matrix (X × D) (D × X) ℂ} {cX' : Matrix (X' × D) (D × X') ℂ} {f : Matrix X' X ℂ}
    (h : CommutesPass cX cX' f) {cY : Matrix (Y × D) (D × Y) ℂ} {cY' : Matrix (Y' × D) (D × Y') ℂ}
    (U : Matrix Y X ℂ) (V : Matrix Y' X' ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hb : ∀ a b, passageBlock cY a b = U * passageBlock cX a b * Uᴴ)
    (hb' : ∀ a b, passageBlock cY' a b = V * passageBlock cX' a b * Vᴴ) :
    CommutesPass cY cY' (V * f * Uᴴ) := by
  rw [commutesPass_iff_block] at h ⊢
  intro a b
  rw [hb, hb']
  calc V * passageBlock cX' a b * Vᴴ * (V * f * Uᴴ) = V * (passageBlock cX' a b * f) * Uᴴ := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
    _ = V * (f * passageBlock cX a b) * Uᴴ := by rw [h a b]
    _ = V * f * Uᴴ * (U * passageBlock cX a b * Uᴴ) := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]

/-- The transported passage commutes with the transporting isometry. -/
theorem commutesPass_transport (U : Matrix Y X ℂ) (hU : Uᴴ * U = 1) (c : Matrix (X × D) (D × X) ℂ) :
    CommutesPass c (transportCodePassage U c) U := by
  rw [commutesPass_iff_block]
  intro a b
  rw [transportCodePassage_block, Matrix.mul_assoc, hU, Matrix.mul_one]

/-- **The blocks of a successive passage of transported passages** are the conjugates by `U ⊗ V`. -/
theorem passageBlock_successive_transport (U : Matrix Y X ℂ) (V : Matrix Y' X' ℂ) (l : Matrix (X × D) (D × X) ℂ)
    (r : Matrix (X' × D) (D × X') ℂ) (a b : D) :
    passageBlock (successiveCarrierPassage (transportCodePassage U l) (transportCodePassage V r)) a b =
      (U ⊗ₖ V) * passageBlock (successiveCarrierPassage l r) a b * (U ⊗ₖ V)ᴴ := by
  rw [passageBlock_successiveCarrierPassage, passageBlock_successiveCarrierPassage, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [transportCodePassage_block, transportCodePassage_block, conjTranspose_kronecker, mul_kronecker_mul,
    mul_kronecker_mul]

/-- **A passage on the range of a projection, transported by a unitary**, is a passage on the range of the
conjugated projection. -/
theorem PassageOnRange.transport {Q : Matrix X X ℂ} {c : Matrix (X × D) (D × X) ℂ} (h : PassageOnRange Q c)
    (U : Matrix Y X ℂ) (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) :
    PassageOnRange (U * Q * Uᴴ) (transportCodePassage U c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have k1 : ∀ (Z : Type) [Fintype Z] (Mz : Matrix (X × D) Z ℂ),
      (Uᴴ ⊗ₖ (1 : Matrix D D ℂ)) * ((U ⊗ₖ (1 : Matrix D D ℂ)) * Mz) = Mz := by
    intro Z _ Mz
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, hU, Matrix.one_mul, one_kronecker_one, Matrix.one_mul]
  have k2 : ∀ (Z : Type) [Fintype Z] (Mz : Matrix (D × X) Z ℂ),
      ((1 : Matrix D D ℂ) ⊗ₖ Uᴴ) * (((1 : Matrix D D ℂ) ⊗ₖ U) * Mz) = Mz := by
    intro Z _ Mz
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, hU, Matrix.one_mul, one_kronecker_one, Matrix.one_mul]
  have tadj : (transportCodePassage U c)ᴴ =
      ((1 : Matrix D D ℂ) ⊗ₖ U) * (cᴴ * (Uᴴ ⊗ₖ (1 : Matrix D D ℂ))) := by
    rw [transportCodePassage, conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker,
      conjTranspose_one, conjTranspose_conjTranspose]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tadj, transportCodePassage]
    simp only [Matrix.mul_assoc]
    rw [k1, ← Matrix.mul_assoc cᴴ c, h1, ← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_assoc]
  · rw [tadj, transportCodePassage]
    simp only [Matrix.mul_assoc]
    rw [k2, ← Matrix.mul_assoc c cᴴ, h2, ← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc]
  · intro a b
    rw [transportCodePassage_block]
    constructor
    · calc U * passageBlock c a b * Uᴴ * (U * Q * Uᴴ) = U * (passageBlock c a b * Q) * Uᴴ := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
        _ = U * passageBlock c a b * Uᴴ := by rw [(h3 a b).1]
    · calc U * Q * Uᴴ * (U * passageBlock c a b * Uᴴ) = U * (Q * passageBlock c a b) * Uᴴ := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
        _ = U * passageBlock c a b * Uᴴ := by rw [(h3 a b).2]
  · intro x a b
    simp only [transportCodePassage_block]
    calc U * passageBlock c a x * Uᴴ * (U * passageBlock c b x * Uᴴ)
        = U * (passageBlock c a x * passageBlock c b x) * Uᴴ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
      _ = _ := by
          rw [h4 x a b]
          split_ifs
          · rfl
          · rw [Matrix.mul_zero, Matrix.zero_mul]
  · intro a
    simp only [transportCodePassage_block]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, h5 a]
  · intro x
    simp only [transportCodePassage_block]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, h6 x]

end Transport

/-! ### Wires that the fine classes pass, renumbered -/

section FinePassesRenumber

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  {K : KindCharts R F q} {Fw : FineWires R} {N : ℕ} {sA sB : Fin N → Bool} {β : Matrix (F.Tup sB) (F.Tup sA) ℂ}

/-- A realisable passage through `𝒩_A ⊗ T`, transported by `W_T = β ⊗ 1`, is realisable through `𝒩_B ⊗ T`. -/
theorem realisable_transport {T : List Bool} {S : Type} [Fintype S] [DecidableEq S] (E : WordChart R S)
    (hreal : (K.listChart sA).Realisable (K.listChart sB) β)
    (hrealH : (K.listChart sB).Realisable (K.listChart sA) βᴴ)
    (hleg : (K.legString T).Realisable (K.legString T) 1) (hE : E.Realisable E 1)
    {c : Matrix ((F.Tup sA × strType q T) × S) (S × (F.Tup sA × strType q T)) ℂ}
    (hc : (((K.listChart sA).tensor (K.legString T)).tensor E).Realisable
      (E.tensor ((K.listChart sA).tensor (K.legString T))) cᴴ) :
    (((K.listChart sB).tensor (K.legString T)).tensor E).Realisable
      (E.tensor ((K.listChart sB).tensor (K.legString T)))
      (transportCodePassage (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) c)ᴴ := by
  have hf : (((K.listChart sB).tensor (K.legString T)).tensor E).Realisable
      (((K.listChart sA).tensor (K.legString T)).tensor E)
      ((β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))ᴴ ⊗ₖ (1 : Matrix S S ℂ)) := by
    rw [conjTranspose_kronecker, conjTranspose_one]
    exact (hrealH.tensor hleg).tensor hE
  have hg : (E.tensor ((K.listChart sA).tensor (K.legString T))).Realisable
      (E.tensor ((K.listChart sB).tensor (K.legString T)))
      ((1 : Matrix S S ℂ) ⊗ₖ (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))) :=
    hE.tensor (hreal.tensor hleg)
  have e : (transportCodePassage (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) c)ᴴ =
      ((1 : Matrix S S ℂ) ⊗ₖ (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))) *
        (cᴴ * ((β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))ᴴ ⊗ₖ (1 : Matrix S S ℂ))) := by
    rw [transportCodePassage, conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker (β ⊗ₖ _),
      conjTranspose_kronecker (1 : Matrix S S ℂ), conjTranspose_one, conjTranspose_conjTranspose]
  rw [e]
  exact (hf.comp hc).comp hg

variable (hβ : ListIso β) (hn : ListPassNatural β) {pA : F.Tup sA → ℂ} {pB : F.Tup sB → ℂ}
  (hplace : β *ᵥ pA = pB) {T : List Bool}
  (hreal : (K.listChart sA).Realisable (K.listChart sB) β)
  (hrealH : (K.listChart sB).Realisable (K.listChart sA) βᴴ)
  (hleg : (K.legString T).Realisable (K.legString T) 1) (hwL : Fw.wordL.Realisable Fw.wordL 1)
  (hwR : Fw.wordR.Realisable Fw.wordR 1)

/-- The projection onto the string returning to `p_B` is the conjugate of that at `p_A`. -/
theorem returning_eq_conj (hβ : ListIso β) (hn : ListPassNatural β) (hplace : β *ᵥ pA = pB) :
    returning K sB pB T = (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) * returning K sA pA T *
      (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))ᴴ := by
  rw [returning_listIso hβ hn K hplace T, Matrix.mul_assoc, listIso_kron_coiso hβ, Matrix.mul_one]

include hβ hn hplace hreal hrealH hleg hwL hwR in
/-- **A wire that the fine classes pass, renumbered** (Lemmas 15.57, 15.59): the passages of a wire `T^{p_A}` that
the fine classes pass, transported by `W_T = β ⊗ 1`, make `T^{p_B}` a wire that the fine classes pass. -/
def FinePasses.renumber (Wp : FinePasses K sA Fw pA T) : FinePasses K sB Fw pB T where
  cL := transportCodePassage (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) Wp.cL
  cR := transportCodePassage (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) Wp.cR
  realL := realisable_transport Fw.wordL hreal hrealH hleg hwL Wp.realL
  realR := realisable_transport Fw.wordR hreal hrealH hleg hwR Wp.realR
  onRangeL := by
    rw [returning_eq_conj hβ hn hplace]
    exact Wp.onRangeL.transport _ (listIso_kron_iso hβ _) (listIso_kron_coiso hβ _)
  onRangeR := by
    rw [returning_eq_conj hβ hn hplace]
    exact Wp.onRangeR.transport _ (listIso_kron_iso hβ _) (listIso_kron_coiso hβ _)
  blocks_hermL a b := by
    rw [transportCodePassage_block, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Wp.blocks_hermL, Matrix.mul_assoc]
  blocks_hermR a b := by
    rw [transportCodePassage_block, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Wp.blocks_hermR, Matrix.mul_assoc]
  ρL := transportCodePassage β Wp.ρL
  ρR := transportCodePassage β Wp.ρR
  actionsL := by
    have hW := listIso_kron_iso hβ (strType q T)
    have hWW : (β ⊗ₖ (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)))ᴴ *
        (β ⊗ₖ (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))) = 1 := by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, hβ.iso, hW, one_kronecker_one]
    have hWW' : (β ⊗ₖ (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))) *
        (β ⊗ₖ (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)))ᴴ = 1 := by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, hβ.coiso, listIso_kron_coiso hβ, one_kronecker_one]
    have hWWr : ((β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) ⊗ₖ β)ᴴ *
        ((β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) ⊗ₖ β) = 1 := by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, hβ.iso, hW, one_kronecker_one]
    have hWWr' : ((β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) ⊗ₖ β) *
        ((β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) ⊗ₖ β)ᴴ = 1 := by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, hβ.coiso, listIso_kron_coiso hβ, one_kronecker_one]
    have eL : leftActMap (F := F) sB (strType q T) =
        (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) * leftActMap (F := F) sA (strType q T) *
          (β ⊗ₖ (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)))ᴴ := by
      rw [leftActMap_listIso hβ, Matrix.mul_assoc, hWW', Matrix.mul_one]
    have eR : rightActMap (F := F) sB (K.strCarrier T) =
        (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) * rightActMap (F := F) sA (K.strCarrier T) *
          ((β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) ⊗ₖ β)ᴴ := by
      rw [rightActMap_listIso hβ (K.strCarrier T) (hn (K.strCarrier T)), Matrix.mul_assoc, hWWr', Matrix.mul_one]
    refine ⟨?_, ?_⟩
    · rw [eL]
      exact commutesPass_of_conj Wp.actionsL.1 _ _ hWW hW (passageBlock_successive_transport _ _ _ _)
        (transportCodePassage_block _ _)
    · rw [eR]
      exact commutesPass_of_conj Wp.actionsL.2 _ _ hWWr hW (passageBlock_successive_transport _ _ _ _)
        (transportCodePassage_block _ _)
  actionsR := by
    have hW := listIso_kron_iso hβ (strType q T)
    have hWW : (β ⊗ₖ (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)))ᴴ *
        (β ⊗ₖ (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))) = 1 := by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, hβ.iso, hW, one_kronecker_one]
    have hWW' : (β ⊗ₖ (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))) *
        (β ⊗ₖ (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)))ᴴ = 1 := by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, hβ.coiso, listIso_kron_coiso hβ, one_kronecker_one]
    have hWWr : ((β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) ⊗ₖ β)ᴴ *
        ((β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) ⊗ₖ β) = 1 := by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, hβ.iso, hW, one_kronecker_one]
    have hWWr' : ((β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) ⊗ₖ β) *
        ((β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) ⊗ₖ β)ᴴ = 1 := by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, hβ.coiso, listIso_kron_coiso hβ, one_kronecker_one]
    have eL : leftActMap (F := F) sB (strType q T) =
        (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) * leftActMap (F := F) sA (strType q T) *
          (β ⊗ₖ (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)))ᴴ := by
      rw [leftActMap_listIso hβ, Matrix.mul_assoc, hWW', Matrix.mul_one]
    have eR : rightActMap (F := F) sB (K.strCarrier T) =
        (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) * rightActMap (F := F) sA (K.strCarrier T) *
          ((β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) ⊗ₖ β)ᴴ := by
      rw [rightActMap_listIso hβ (K.strCarrier T) (hn (K.strCarrier T)), Matrix.mul_assoc, hWWr', Matrix.mul_one]
    refine ⟨?_, ?_⟩
    · rw [eL]
      exact commutesPass_of_conj Wp.actionsR.1 _ _ hWW hW (passageBlock_successive_transport _ _ _ _)
        (transportCodePassage_block _ _)
    · rw [eR]
      exact commutesPass_of_conj Wp.actionsR.2 _ _ hWWr hW (passageBlock_successive_transport _ _ _ _)
        (transportCodePassage_block _ _)
  braid := by
    refine Wp.braid.restrict (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))ᴴ
      (by rw [conjTranspose_conjTranspose]; exact listIso_kron_coiso hβ _) (fun a b => ?_) (fun a b => ?_)
    · rw [transportCodePassage_block, ← Matrix.mul_assoc, ← Matrix.mul_assoc, listIso_kron_iso hβ, Matrix.one_mul]
    · rw [transportCodePassage_block, ← Matrix.mul_assoc, ← Matrix.mul_assoc, listIso_kron_iso hβ, Matrix.one_mul]
  seed := (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) *ᵥ Wp.seed
  seed_mem := by
    rw [Matrix.mulVec_mulVec, ← returning_listIso hβ hn K hplace T, ← Matrix.mulVec_mulVec, Wp.seed_mem]
  seed_ne := by
    intro h0
    apply Wp.seed_ne
    have := congrArg (fun v => (β ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))ᴴ *ᵥ v) h0
    simpa only [Matrix.mulVec_mulVec, listIso_kron_iso hβ, Matrix.one_mulVec, Matrix.mulVec_zero] using this
  seed_transparentL a b := by
    rw [transportCodePassage_block, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, listIso_kron_iso hβ,
      Matrix.mul_one, ← Matrix.mulVec_mulVec, Wp.seed_transparentL a b]
    split_ifs
    · rfl
    · rw [Matrix.mulVec_zero]
  seed_transparentR a b := by
    rw [transportCodePassage_block, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, listIso_kron_iso hβ,
      Matrix.mul_one, ← Matrix.mulVec_mulVec, Wp.seed_transparentR a b]
    split_ifs
    · rfl
    · rw [Matrix.mulVec_zero]

end FinePassesRenumber

section Unchanged

variable {Tw Tw' S : Type} [Fintype Tw] [DecidableEq Tw] [Fintype Tw'] [DecidableEq Tw'] [Fintype S] [DecidableEq S]

/-- **A vector passing a cut space unchanged, carried by a unitary map of the passages.** -/
theorem passesUnchanged_conj {c : Matrix (Tw × S) (S × Tw) ℂ} {c' : Matrix (Tw' × S) (S × Tw') ℂ}
    {Q : Matrix Tw Tw ℂ} {Q' : Matrix Tw' Tw' ℂ} {U : Matrix Tw' Tw ℂ} (iso : Uᴴ * U = 1) (coiso : U * Uᴴ = 1)
    (hc : CommutesPass c c' U) (hQ : U * Q = Q' * U) {x₀ : S → ℂ} (h : PassesUnchanged c Q x₀) :
    PassesUnchanged c' Q' x₀ := by
  intro t ht
  have hQA : Q = Uᴴ * Q' * U := by rw [Matrix.mul_assoc, ← hQ, ← Matrix.mul_assoc, iso, Matrix.one_mul]
  have htA : Q *ᵥ (Uᴴ *ᵥ t) = Uᴴ *ᵥ t := by
    rw [hQA, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, coiso, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, ht]
  have hUt : U *ᵥ (Uᴴ *ᵥ t) = t := by rw [Matrix.mulVec_mulVec, coiso, Matrix.one_mulVec]
  have hin : (fun p : S × Tw' => x₀ p.1 * t p.2) =
      ((1 : Matrix S S ℂ) ⊗ₖ U) *ᵥ (fun p : S × Tw => x₀ p.1 * (Uᴴ *ᵥ t) p.2) := by
    rw [brd_kron_mulVec, Matrix.one_mulVec, hUt]
  unfold CommutesPass at hc
  rw [hin, Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, h _ htA, brd_kron_mulVec, Matrix.one_mulVec, hUt]

/-- **A projection commuting with the passages of a string, carried by a unitary map of the passages.** -/
theorem comm_string_of_conj {s : Matrix (Tw × S) (S × Tw) ℂ} {s' : Matrix (Tw' × S) (S × Tw') ℂ}
    {V : Matrix Tw Tw' ℂ} (hV : Vᴴ * V = 1) (hs : CommutesPass s' s V) (e : Matrix S S ℂ)
    (h : ((1 : Matrix Tw Tw ℂ) ⊗ₖ e) * s = s * (e ⊗ₖ (1 : Matrix Tw Tw ℂ))) :
    ((1 : Matrix Tw' Tw' ℂ) ⊗ₖ e) * s' = s' * (e ⊗ₖ (1 : Matrix Tw' Tw' ℂ)) := by
  unfold CommutesPass at hs
  have hs' : s' = (Vᴴ ⊗ₖ (1 : Matrix S S ℂ)) * s * ((1 : Matrix S S ℂ) ⊗ₖ V) := by
    rw [Matrix.mul_assoc, hs, ← Matrix.mul_assoc, ← mul_kronecker_mul, hV, Matrix.one_mul, one_kronecker_one,
      Matrix.one_mul]
  have e1 : ((1 : Matrix Tw' Tw' ℂ) ⊗ₖ e) * (Vᴴ ⊗ₖ (1 : Matrix S S ℂ)) =
      (Vᴴ ⊗ₖ (1 : Matrix S S ℂ)) * ((1 : Matrix Tw Tw ℂ) ⊗ₖ e) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  have e2 : ((1 : Matrix S S ℂ) ⊗ₖ V) * (e ⊗ₖ (1 : Matrix Tw' Tw' ℂ)) =
      (e ⊗ₖ (1 : Matrix Tw Tw ℂ)) * ((1 : Matrix S S ℂ) ⊗ₖ V) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  rw [hs', ← Matrix.mul_assoc, ← Matrix.mul_assoc, e1, Matrix.mul_assoc _ ((1 : Matrix Tw Tw ℂ) ⊗ₖ e), h,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, e2]

end Unchanged

/-! ### Objects of grade zero at the renumbered place -/

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {N : ℕ} {sA sB : Fin (N + 1) → Bool} {β : Matrix ((shoreFamily M).Tup sB) ((shoreFamily M).Tup sA) ℂ}
  (hβ : ListIso β) (hn : ListPassNatural β) {pA : (shoreFamily M).Tup sA → ℂ} {pB : (shoreFamily M).Tup sB → ℂ}
  (hpA : IsPlace M sA pA) (hpB : IsPlace M sB pB) (hplace : β *ᵥ pA = pB)
  (hreal : ((shoreKindCharts M).listChart sA).Realisable ((shoreKindCharts M).listChart sB) β)
  (hrealH : ((shoreKindCharts M).listChart sB).Realisable ((shoreKindCharts M).listChart sA) βᴴ)

namespace Corner

include hβ hn hplace

/-- **The vectors passing every padded string unchanged, at the renumbered place.** -/
theorem passesUnchanged_listIso (L : List FineLetter) (x₀ : stringWire d L → ℂ)
    (h : ∀ T, PassesUnchanged
      (stringThrough M d sA pA (fun T => bothSidesFP M xfer roots conj keep positive d sA hpA (padded T)) T L)
      (returning (shoreKindCharts M) sA pA (padded T)) x₀) (T : List Bool) :
    PassesUnchanged
      (stringThrough M d sB pB (fun T => bothSidesFP M xfer roots conj keep positive d sB hpB (padded T)) T L)
      (returning (shoreKindCharts M) sB pB (padded T)) x₀ :=
  passesUnchanged_conj (listIso_kron_iso hβ _) (listIso_kron_coiso hβ _)
    (stringThrough_listIso M xfer roots conj keep positive d hβ hn hpA hpB hplace T L)
    (returning_listIso hβ hn (shoreKindCharts M) hplace (padded T)) (h T)

/-- **The maps of the kinds (Q1) to (Q3) at the renumbered place.** -/
theorem QMap.renumber {L L' : List FineLetter} {f : Matrix (stringWire d L') (stringWire d L) ℂ}
    (h : QMap M d sA pA (fun T => bothSidesFP M xfer roots conj keep positive d sA hpA (padded T)) L L' f) :
    QMap M d sB pB (fun T => bothSidesFP M xfer roots conj keep positive d sB hpB (padded T)) L L' f := by
  induction h with
  | pass i j => exact QMap.pass i j
  | mul b => exact QMap.mul b
  | mulAdj b => exact QMap.mulAdj b
  | unit b => exact QMap.unit b
  | unitAdj b => exact QMap.unitAdj b
  | cup b df => exact QMap.cup b df
  | cupAdj b df => exact QMap.cupAdj b df
  | proj L e h1 h2 h3 h4 => exact QMap.proj L e h1 h2 h3 h4
  | id L => exact QMap.id L
  | comp _ _ ih1 ih2 => exact QMap.comp ih1 ih2
  | juxt _ _ ih1 ih2 => exact QMap.juxt ih1 ih2

/-- **The vectors of an anchor at the renumbered place.** -/
theorem AnchorVector.renumber {L : List FineLetter} {x : stringWire d L → ℂ}
    (h : AnchorVector M d sA pA (fun T => bothSidesFP M xfer roots conj keep positive d sA hpA (padded T)) L x) :
    AnchorVector M d sB pB (fun T => bothSidesFP M xfer roots conj keep positive d sB hpB (padded T)) L x := by
  induction h with
  | ones L => exact AnchorVector.ones L
  | cup b df => exact AnchorVector.cup b df
  | map _ hq ih => exact AnchorVector.map ih (QMap.renumber M xfer roots conj keep positive d hβ hn hpA hpB hplace hq)
  | juxt _ _ ih1 ih2 => exact AnchorVector.juxt ih1 ih2

/-- **Anchored projections at the renumbered place.** -/
theorem Anchored.renumber {L : List FineLetter} {e : Matrix (stringWire d L) (stringWire d L) ℂ}
    (h : Anchored M d sA pA (fun T => bothSidesFP M xfer roots conj keep positive d sA hpA (padded T)) L e) :
    Anchored M d sB pB (fun T => bothSidesFP M xfer roots conj keep positive d sB hpB (padded T)) L e := by
  obtain ⟨h1, h2, h3, x₀, hne, hfix, hx⟩ := h
  exact ⟨h1, h2, h3, x₀, hne, hfix, AnchorVector.renumber M xfer roots conj keep positive d hβ hn hpA hpB hplace hx⟩

include hreal hrealH

/-- **An object of grade zero at the renumbered place** (Lemmas 15.57, 15.59): the same string, range and inclusion;
(O2) asks for the same commutation, through every wire that the fine classes pass. -/
def GradeZeroRange.renumber
    (X : GradeZeroRange M d sA pA (fun T => bothSidesFP M xfer roots conj keep positive d sA hpA (padded T))) :
    GradeZeroRange M d sB pB (fun T => bothSidesFP M xfer roots conj keep positive d sB hpB (padded T)) where
  word := X.word
  Xo := X.Xo
  incl := X.incl
  iso := X.iso
  part := X.part
  admitted := X.admitted

theorem GradeZeroRange.renumber_word
    (X : GradeZeroRange M d sA pA (fun T => bothSidesFP M xfer roots conj keep positive d sA hpA (padded T))) :
    (GradeZeroRange.renumber M xfer roots conj keep positive d (hpA := hpA) (hpB := hpB) X).word = X.word :=
  rfl

theorem GradeZeroRange.renumber_Xo
    (X : GradeZeroRange M d sA pA (fun T => bothSidesFP M xfer roots conj keep positive d sA hpA (padded T))) :
    (GradeZeroRange.renumber M xfer roots conj keep positive d (hpA := hpA) (hpB := hpB) X).Xo = X.Xo :=
  rfl

theorem GradeZeroRange.renumber_incl
    (X : GradeZeroRange M d sA pA (fun T => bothSidesFP M xfer roots conj keep positive d sA hpA (padded T))) :
    (GradeZeroRange.renumber M xfer roots conj keep positive d (hpA := hpA) (hpB := hpB) X).incl = X.incl :=
  rfl

theorem GradeZeroRange.pass_renumber_aux
    (X : GradeZeroRange M d sA pA (fun T => bothSidesFP M xfer roots conj keep positive d sA hpA (padded T)))
    (T : List Bool) :
    ((β ⊗ₖ (1 : Matrix (strType q (padded T)) (strType q (padded T)) ℂ)) ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * X.pass T =
      ((1 : Matrix ((shoreFamily M).Tup sB × strType q (padded T)) ((shoreFamily M).Tup sB × strType q (padded T)) ℂ) ⊗ₖ X.inclᴴ) *
        stringThrough M d sB pB (fun T => bothSidesFP M xfer roots conj keep positive d sB hpB (padded T)) T X.word *
        (X.incl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup sB × strType q (padded T)) ((shoreFamily M).Tup sB × strType q (padded T)) ℂ)) *
        ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sB pB (padded T)) *
        ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ (β ⊗ₖ (1 : Matrix (strType q (padded T)) (strType q (padded T)) ℂ))) := by
  have hs := stringThrough_listIso M xfer roots conj keep positive d hβ hn hpA hpB hplace T X.word
  unfold CommutesPass at hs
  have hr := returning_listIso hβ hn (shoreKindCharts M) hplace (padded T)
  set W := β ⊗ₖ (1 : Matrix (strType q (padded T)) (strType q (padded T)) ℂ) with hW
  have e1 : ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sB pB (padded T)) *
      ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ W) =
      ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ W) * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sA pA (padded T)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, hr]
  have e2 : ∀ {Z : Type} [Fintype Z] (Mz : Matrix (X.Xo × ((shoreFamily M).Tup sA × strType q (padded T))) Z ℂ),
      (X.incl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup sB × strType q (padded T)) ((shoreFamily M).Tup sB × strType q (padded T)) ℂ)) *
        (((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ W) * Mz) =
      ((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ W) *
        ((X.incl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup sA × strType q (padded T)) ((shoreFamily M).Tup sA × strType q (padded T)) ℂ)) * Mz) := by
    intro Z _ Mz
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  have e3 : ∀ {Z : Type} [Fintype Z] (Mz : Matrix (((shoreFamily M).Tup sA × strType q (padded T)) ×
        stringWire d X.word) Z ℂ),
      ((1 : Matrix ((shoreFamily M).Tup sB × strType q (padded T)) ((shoreFamily M).Tup sB × strType q (padded T)) ℂ) ⊗ₖ X.inclᴴ) *
        ((W ⊗ₖ (1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ)) * Mz) =
      (W ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) *
        (((1 : Matrix ((shoreFamily M).Tup sA × strType q (padded T)) ((shoreFamily M).Tup sA × strType q (padded T)) ℂ) ⊗ₖ X.inclᴴ) * Mz) := by
    intro Z _ Mz
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  have e4 : ∀ {Z : Type} [Fintype Z] (Mz : Matrix (stringWire d X.word × ((shoreFamily M).Tup sA × strType q (padded T))) Z ℂ),
      stringThrough M d sB pB (fun T => bothSidesFP M xfer roots conj keep positive d sB hpB (padded T)) T X.word *
        (((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ W) * Mz) =
      (W ⊗ₖ (1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ)) *
        (stringThrough M d sA pA (fun T => bothSidesFP M xfer roots conj keep positive d sA hpA (padded T)) T X.word * Mz) := by
    intro Z _ Mz
    rw [← Matrix.mul_assoc, hs, Matrix.mul_assoc]
  unfold GradeZeroRange.pass
  simp only [Matrix.mul_assoc]
  rw [e1, e2, e4, e3]

/-- **The passages of an object of grade zero through `T⁺`, at the renumbered place** (Lemmas 15.57, 15.59):
`(W ⊗ 1) c_{X,A} = c_{X,B} (1 ⊗ W)` with `W = β ⊗ 1` on `𝒩 ⊗ T⁺`. -/
theorem GradeZeroRange.pass_renumber
    (X : GradeZeroRange M d sA pA (fun T => bothSidesFP M xfer roots conj keep positive d sA hpA (padded T)))
    (T : List Bool) :
    ((β ⊗ₖ (1 : Matrix (strType q (padded T)) (strType q (padded T)) ℂ)) ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * X.pass T =
      (GradeZeroRange.renumber M xfer roots conj keep positive d (hpA := hpA) (hpB := hpB) X).pass T *
        ((1 : Matrix (GradeZeroRange.renumber M xfer roots conj keep positive d (hpA := hpA) (hpB := hpB) X).Xo
          (GradeZeroRange.renumber M xfer roots conj keep positive d (hpA := hpA) (hpB := hpB) X).Xo ℂ) ⊗ₖ
          (β ⊗ₖ (1 : Matrix (strType q (padded T)) (strType q (padded T)) ℂ))) :=
  GradeZeroRange.pass_renumber_aux M xfer roots conj keep positive d hβ hn hpA hpB hplace hreal hrealH X T

end Corner

end SymPlGH.Paper.Section15Steps
