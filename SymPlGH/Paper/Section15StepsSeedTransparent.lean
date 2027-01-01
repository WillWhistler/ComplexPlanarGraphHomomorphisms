module

public import SymPlGH.Paper.Section15StepsLegCupFacts
public import SymPlGH.Paper.Section15StepsStringsCorner

/-!
# Section 15.11, Lemmas 15.32 and 15.39: the seed of a string is transparent for the coarse label wires

The seed `w̃ = U_m f̄` of the leg is a multiple of the seed state `w` of the shores, which every block of
the passages of the coarse label wires through `V` passes literally; the conjugate seed is transparent
for the mates, the passages through `Vᵛ`; and the seed of a string, the seeds of its letters side by
side, is transparent for the passages letter by letter. Hence the list algebra passes `ξ ⊗ w̃_T`
unchanged: `(ξ ⊗ w̃_T) · η = ξ η ⊗ w̃_T` (`seedCoarse`).

* `legSeed_transparent`: `w̃` on `V` and `w̃̄` on `Vᵛ` are transparent.
* `strSeed_transparent`: the seed of every string is transparent for the passages through it.
* `cableBlocks_adjoint_transparent`: a transparent vector of a cable of hermitian blocks is passed
  back by the adjoint blocks.
* `seedCoarse`: **`seedCoarse_statement`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Opened SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Cable

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **A transparent vector of a cable of hermitian blocks is passed back by the adjoint blocks.** -/
theorem cableBlocks_adjoint_transparent (v : Y → ℂ) :
    ∀ {k : ℕ} {D : Fin k → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
      (P : ∀ i, Matrix (Y × D i) (D i × Y) ℂ),
      (∀ i a c, (passageBlock (P i) a c)ᴴ = passageBlock (P i) a c) → (∀ i, Transparent (P i) v) →
      ∀ a c, (cableBlocks P a c)ᴴ *ᵥ v = if a = c then v else 0
  | 0, D, _, _, P, _, _, a, c => by
    have : a = c := funext fun i => i.elim0
    simp [cableBlocks, this]
  | k + 1, D, _, _, P, hh, ht, a, c => by
    have ih := cableBlocks_adjoint_transparent v (fun i => P i.succ) (fun i => hh i.succ) (fun i => ht i.succ)
      (fun i => a i.succ) (fun i => c i.succ)
    rw [cableBlocks_succ, Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec, hh, ht 0 (a 0) (c 0)]
    have e : a = c ↔ a 0 = c 0 ∧ (fun i : Fin k => a i.succ) = fun i : Fin k => c i.succ := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, ht'⟩
        funext i
        refine Fin.cases h0 (fun j => ?_) i
        exact congrFun ht' j
    by_cases h0 : a 0 = c 0
    · rw [if_pos h0, ih]
      by_cases h1 : (fun i : Fin k => a i.succ) = fun i : Fin k => c i.succ
      · rw [if_pos h1, if_pos (e.mpr ⟨h0, h1⟩)]
      · rw [if_neg h1, if_neg (fun h => h1 (e.mp h).2)]
    · rw [if_neg h0, Matrix.mulVec_zero, if_neg (fun h => h0 (e.mp h).1)]

/-- A passage with the trivial blocks passes every vector. -/
theorem transparent_of_trivial {X D : Type} [Fintype X] [DecidableEq X] [DecidableEq D]
    {c : Matrix (X × D) (D × X) ℂ} (hc : ∀ a b, passageBlock c a b = if a = b then 1 else 0) (v : X → ℂ) :
    Transparent c v := by
  intro a b
  rw [hc]
  split_ifs <;> simp

/-- **Transparency passes to passages letter by letter.** -/
theorem transparent_successiveCarrier {X Z D : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    [Fintype D] [DecidableEq D] {c : Matrix (X × D) (D × X) ℂ} {c' : Matrix (Z × D) (D × Z) ℂ} {v : X → ℂ}
    {w : Z → ℂ} (hv : Transparent c v) (hw : Transparent c' w) :
    Transparent (successiveCarrierPassage c c') (fun p => v p.1 * w p.2) := by
  intro a a'
  rw [passageBlock_successiveCarrierPassage]
  funext ⟨x, z⟩
  have term : ∀ h, ((passageBlock c h a' ⊗ₖ passageBlock c' a h) *ᵥ (fun p : X × Z => v p.1 * w p.2)) (x, z) =
      (passageBlock c h a' *ᵥ v) x * (passageBlock c' a h *ᵥ w) z := by
    intro h
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [Matrix.sum_mulVec, Finset.sum_apply, term, hv _ a', hw a _]
  rw [Finset.sum_eq_single a' (fun h _ hh => by simp [hh]) (by simp)]
  by_cases haa : a = a'
  · subst haa; simp
  · simp [haa]

end Cable

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

/-- The seed state `w` of the shores is a nonzero multiple of the column of the seed `w̃` of the leg. -/
theorem w_eq_legSeed (M : pair.ShoreMatrices C finite charts) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ y, M.w y () = a * Corner.legSeed M y := by
  have := M.nonemptyS
  have := M.nonemptyT
  obtain ⟨-, -, -, ⟨-, -, a, ha⟩, -⟩ := Corner.corner_wire M 1 0
  refine ⟨a, ?_, fun y => ?_⟩
  · rintro rfl
    have hn := M.w_norm
    rw [ha, zero_smul] at hn
    simp at hn
  · rw [ha]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul, Corner.legSeed, Matrix.mulVec,
      dotProduct]

/-- **The seed of the leg is transparent**: `w̃` for the passages through `V`, `w̃̄` through `Vᵛ`. -/
theorem legSeed_transparent (M : pair.ShoreMatrices C finite charts) (b : Bool) (s : Bool) :
    Transparent (((shoreKindCharts M).legCarrier b).pass s)
      (fun x => if b then Corner.legSeed M x else star (Corner.legSeed M x)) := by
  have htrue : Transparent (((shoreKindCharts M).legCarrier true).pass s) (Corner.legSeed M) := by
    obtain ⟨a, ha, hw⟩ := w_eq_legSeed M
    intro x x'
    have e := M.w_literal s x x'
    funext y
    have ey := congrFun (congrFun e y) ()
    simp only [Matrix.mul_apply, hw] at ey
    simp only [Matrix.mulVec, dotProduct]
    have : ∑ z, passageBlock (((shoreKindCharts M).legCarrier true).pass s) x x' y z * Corner.legSeed M z =
        a⁻¹ * ∑ z, passageBlock (M.L1.pass s) x x' y z * (a * Corner.legSeed M z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [show ∀ (u v : ℂ), a⁻¹ * (u * (a * v)) = u * v from fun u v => by field_simp]
      rfl
    rw [this, ey]
    split_ifs
    · rw [hw y, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    · simp
  cases b
  · have hm := (shoreKindCharts M).legMate s
    show Transparent _ (star (Corner.legSeed M))
    rw [hm]
    exact htrue.star_mate
  · exact htrue

/-- **The seed of a string is transparent** for the passages through the string, letter by letter. -/
theorem strSeed_transparent (M : pair.ShoreMatrices C finite charts) :
    ∀ (T : List Bool) (s : Bool), Transparent (((shoreKindCharts M).strCarrier T).pass s) (Corner.strSeed M T)
  | [], s => transparent_of_trivial (fun a b => CodeFamily.Carrier.unitC_block (F := shoreFamily M) s a b) _
  | b :: T, s => transparent_successiveCarrier (c := ((shoreKindCharts M).legCarrier b).pass s)
      (c' := ((shoreKindCharts M).strCarrier T).pass s)
      (v := fun x => if b then Corner.legSeed M x else star (Corner.legSeed M x)) (w := Corner.strSeed M T)
      (legSeed_transparent M b s) (strSeed_transparent M T s)

/-- **`seedCoarse_statement`**: the seed of every string of legs is transparent for the coarse label
wires, `(ξ ⊗ w̃_T) · η = ξ η ⊗ w̃_T`. -/
theorem seedCoarse (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool) :
    seedCoarse_statement M sort := by
  intro T ξ η
  have hh : ∀ (i : Fin N) (a c : (shoreFamily M).X (sort i)),
      (passageBlock (((shoreKindCharts M).strCarrier T).pass (sort i)) a c)ᴴ =
        passageBlock (((shoreKindCharts M).strCarrier T).pass (sort i)) a c :=
    fun i a c => ((((shoreKindCharts M).strCarrier T).magic (sort i)).hermitian a c).eq
  have hc := cableBlocks_adjoint_transparent (Corner.strSeed M T)
    (fun i => ((shoreKindCharts M).strCarrier T).pass (sort i)) hh
    (fun i => strSeed_transparent M T (sort i))
  funext ⟨g, z⟩
  simp only [adjRight, rightActM, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, CodeFamily.frameProd]
  have key : ∀ (s b : CodeFamily.Tup (shoreFamily M) sort),
      ∑ z', star ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) sort (z', b) (s, z)) *
        Corner.strSeed M T z' = if b = s then Corner.strSeed M T z else 0 := by
    intro s b
    have e := congrFun (hc b s) z
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply] at e
    refine e.trans ?_
    split_ifs <;> rfl
  calc ∑ x, ∑ z', (∑ s, (shoreFamily M).frameMul sort g (x, s) *
        ∑ b, star ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) sort (z', b) (s, z)) * η b) *
          (ξ x * Corner.strSeed M T z')
      = ∑ x, ∑ s, ∑ b, (shoreFamily M).frameMul sort g (x, s) * ξ x * η b *
          ∑ z', star ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) sort (z', b) (s, z)) *
            Corner.strSeed M T z' := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z' _ => by ring
    _ = _ := by
        simp only [key, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ite_true]

end Shores

end SymPlGH.Paper.Section15Steps
