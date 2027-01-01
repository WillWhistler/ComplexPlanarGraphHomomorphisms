module

public import SymPlGH.Paper.Section15SameKindLiftMaps

/-!
# Lemma 15.75 (T2e): the closure of the last letter from the right leaves a map of the lifts

For `T = T₁ y`, the closure of the last letter `y` from the right (`closeRightStr T₁ [y]`) is `J^* (Y ⊗ 1_y) J` for
the cup `J` of the doubled wire of `y` with a second copy, placed after `T₁`: the partial trace over the last doubled
wire is its closure by the nested cups of its two legs on the right, `𝒩` remaining on the left. The cup placed after
`T₁`, its adjoint and `Y ⊗ 1` are maps of the lifts, so the closure is one.

* `placeBetween_cup_eq`: the cup placed after `T₁` in the coordinates `numSplit`;
* `closeRightStr_single_eq`: **the closure of the last letter from the right is `J^* (Y ⊗ 1) J`**;
* `stringLiftOp_closeRight_single`: **the closure of the last letter from the right of a map of the lifts on a string
  is a map of the lifts**.

Paper: Lemma 15.75 (T2e), *closures in any order*; the letters closed from the right, `𝒩` remaining on the left.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "DWn" => fun (n : ℕ) => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SLO" => StringLiftOp M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PS" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Nr" => numRightString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LA" => leftMulR (frobRegAlg R)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cZ" Z:max => R.carrierPass (bundleJointCarrier lxfer Wc Z)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρS" Z:max n:max => bundlePassB M xfer roots conj keep positive d Z (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cup" => ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ doubledCup (q := q))

set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {κ : Type}

/-- **The cup of the doubled wire of `y` with a second copy, placed after `T₁`**, in the coordinates `numSplit`. -/
theorem placeBetween_cup_eq (T₁ : List κ) (y : κ) :
    placeBetween (cP) T₁ [y, y] [] [] Cup =
      ((1 : Matrix (Fin k × (DWn) T₁.length) (Fin k × (DWn) T₁.length) ℂ) ⊗ₖ
        ((doubledCup (q := q) ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)).submatrix (dwSplit [y, y] [])
          (dwSplit [] []))).submatrix (numSplit T₁ ([y, y] ++ [])) (numSplit T₁ ([] ++ [])) := by
  have hc := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  rw [placeBetween_eq_passOver]
  refine congrArg (fun A => Matrix.submatrix A (numSplit T₁ ([y, y] ++ [])) (numSplit T₁ ([] ++ []))) ?_
  have e : placeBetween (cP) [] [y, y] [] [] Cup =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ((doubledCup (q := q) ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)).submatrix
        (dwSplit [y, y] []) (dwSplit [] [])) := by
    ext ⟨i, t⟩ ⟨i', u⟩
    simp only [placeBetween, numSplit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.trans_apply,
      Equiv.prodCongr_apply, Equiv.prodAssoc_symm_apply, Equiv.coe_refl, Prod.map_apply, id]
    ring
  rw [e, passOver_one_kron (numPassString_unitary hc T₁).1]

set_option maxHeartbeats 1600000 in
/-- **The closure of the last letter from the right is `J^* (Y ⊗ 1) J`**, `J` the cup of the doubled wire of the
last letter with a second copy placed after `T₁` (Lemma 15.75 (T2e): the letter closed from the right by the nested cups
of the two legs of its doubled wire, `𝒩` remaining on the left). -/
theorem closeRightStr_single_eq (T₁ : List κ) (y : κ)
    (Y : Matrix (Fin k × (DWn) (T₁ ++ [y]).length) (Fin k × (DWn) (T₁ ++ [y]).length) ℂ)
    (hn : (T₁ ++ ([y, y] ++ [])).length = (T₁ ++ [y, y]).length) (hm : (T₁ ++ ([] ++ [])).length = T₁.length)
    (hl : ([] ++ ((T₁ ++ [y]) ++ [y])).length = (T₁ ++ [y, y]).length) :
    closeRightStr T₁ [y] Y =
      ((placeBetween (cP) T₁ [y, y] [] [] Cup).submatrix (Prod.map id (Equiv.cast (congrArg (DWn) hn.symm)))
          (Prod.map id (Equiv.cast (congrArg (DWn) hm.symm))))ᴴ *
        (placeBetween (cP) [] (T₁ ++ [y]) (T₁ ++ [y]) [y] Y).submatrix
          (Prod.map id (Equiv.cast (congrArg (DWn) hl.symm))) (Prod.map id (Equiv.cast (congrArg (DWn) hl.symm))) *
        (placeBetween (cP) T₁ [y, y] [] [] Cup).submatrix (Prod.map id (Equiv.cast (congrArg (DWn) hn.symm)))
          (Prod.map id (Equiv.cast (congrArg (DWn) hm.symm))) := by
  set e : ((Fin k × strType q (doubledWord T₁.length)) × strType q (doubledWord [y, y].length)) ≃ ((Fin k × strType q (doubledWord T₁.length)) × DW) × DW :=
    (Equiv.prodCongr (Equiv.refl (Fin k × strType q (doubledWord T₁.length))) (dwSplit (q := q) [y] [y])).trans (Equiv.prodAssoc _ _ _).symm with he
  set N := numSplit (k := k) (q := q) T₁ [y, y] with hN
  set E : Matrix ((Fin k × strType q (doubledWord T₁.length)) × DW) ((Fin k × strType q (doubledWord T₁.length)) × DW) ℂ := Y.submatrix (numSplit T₁ [y]).symm (numSplit T₁ [y]).symm with hE
  set J1 := (placeBetween (cP) T₁ [y, y] [] [] Cup).submatrix (Prod.map id (Equiv.cast (congrArg (DWn) hn.symm)))
    (Prod.map id (Equiv.cast (congrArg (DWn) hm.symm))) with hJ1
  set Y1 := (placeBetween (cP) [] (T₁ ++ [y]) (T₁ ++ [y]) [y] Y).submatrix
    (Prod.map id (Equiv.cast (congrArg (DWn) hl.symm))) (Prod.map id (Equiv.cast (congrArg (DWn) hl.symm))) with hY1
  have hJ : J1.submatrix N.symm id = (cupBesideR (X := (Fin k × strType q (doubledWord T₁.length))) (q := q)).submatrix e id := by
    ext ⟨⟨j, u⟩, ⟨v₁, v₂, v₃, v₄, ⟨⟩⟩⟩ ⟨i, a⟩
    have hc : dwSplit T₁ ([] ++ [] : List κ) (Equiv.cast (congrArg (DWn) hm.symm) a) = (a, ()) :=
      dwSplit_nil_cast T₁ _ a
    simp only [hJ1, Matrix.submatrix_apply, Prod.map_apply, id, hN, numSplit_symm_apply, placeBetween_cup_eq]
    simp only [numSplit, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id,
      Equiv.prodAssoc_symm_apply]
    rw [hc]
    have hr : dwSplit T₁ ([y, y] ++ []) (Equiv.cast (congrArg (DWn) hn.symm)
        ((dwSplit T₁ [y, y]).symm (u, ((v₁, v₂, v₃, v₄, ()) : strType q (doubledWord [y, y].length))))) =
        (u, ((v₁, v₂, v₃, v₄, ()) : strType q (doubledWord [y, y].length))) := by
      rw [Equiv.cast_apply, cast_eq]
      exact Equiv.apply_symm_apply _ _
    rw [hr]
    have hg : ((doubledCup (q := q) ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)).submatrix (dwSplit [y, y] [])
        (dwSplit ([] : List κ) [])) ((v₁, v₂, v₃, v₄, ()) : strType q (doubledWord ([y, y] ++ ([] : List κ)).length)) () =
        doubledCup (q := q) (v₁, v₂, v₃, v₄, ()) () := by
      rw [Matrix.submatrix_apply, show dwSplit [y, y] ([] : List κ) ((v₁, v₂, v₃, v₄, ()) : strType q (doubledWord ([y, y] ++ ([] : List κ)).length)) =
        (((v₁, v₂, v₃, v₄, ()) : strType q (doubledWord [y, y].length)), ()) from rfl,
        show dwSplit ([] : List κ) ([] : List κ) (() : strType q (doubledWord (([] : List κ) ++ ([] : List κ)).length)) = ((), ()) from rfl,
        Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
    rw [Matrix.kroneckerMap_apply, hg]
    rw [show e ((j, u), ((v₁, v₂, v₃, v₄, ()) : strType q (doubledWord [y, y].length))) =
      (((j, u), ((v₁, v₂, ()) : DW)), ((v₃, v₄, ()) : DW)) from rfl]
    simp only [cupBesideR, doubledCup, dwSwap, Matrix.of_apply, Equiv.coe_fn_mk, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : (j, u) = (i, a) <;> by_cases h2 : v₁ = v₄ <;> by_cases h3 : v₂ = v₃ <;> simp_all <;>
      first
      | (split_ifs <;> simp_all [Prod.ext_iff] <;> done)
      | (intro h; exact h3 (congrArg (fun p : strType q [false, true] => p.2.1) h))
      | (intro h; exact h2 (congrArg (fun p : strType q [false, true] => p.1) h))
      | (intro h; exact h3 (congrArg (fun p : strType q [false, true] => p.2.1) h).symm)
      | (intro h; exact h2 (congrArg (fun p : strType q [false, true] => p.1) h).symm)
  have hYe : Y1.submatrix N.symm N.symm =
      (E ⊗ₖ (1 : Matrix DW DW ℂ)).submatrix e e := by
    have hcast : ∀ t, Equiv.cast (congrArg (DWn) hl.symm) t = (dwAssoc (q := q) T₁ [y] [y]).symm t := by
      intro t
      rw [dwAssoc_eq_cast]
      rfl
    have hsplit : ∀ (u : (DWn) T₁.length) (s₁ s₂ : (DWn) [y].length),
        (dwAssoc (q := q) T₁ [y] [y]).symm ((dwSplit T₁ ([y] ++ [y])).symm (u, (dwSplit [y] [y]).symm (s₁, s₂))) =
          (dwSplit (T₁ ++ [y]) [y]).symm ((dwSplit T₁ [y]).symm (u, s₁), s₂) := by
      intro u s₁ s₂
      rw [Equiv.symm_apply_eq, dwSplit_assoc_symm]
    ext ⟨⟨j, u⟩, v⟩ ⟨⟨j', u'⟩, v'⟩
    obtain ⟨⟨s₁, s₂⟩, rfl⟩ := (dwSplit (q := q) [y] [y]).symm.surjective v
    obtain ⟨⟨s₁', s₂'⟩, rfl⟩ := (dwSplit (q := q) [y] [y]).symm.surjective v'
    simp only [hY1, Matrix.submatrix_apply, Prod.map_apply, id, hN, numSplit_symm_apply, hcast]
    have h1 := hsplit u s₁ s₂
    have h2 := hsplit u' s₁' s₂'
    change (dwAssoc (q := q) T₁ [y] [y]).symm ((dwSplit T₁ ([y] ++ [y])).symm (u, (dwSplit [y] [y]).symm (s₁, s₂))) =
      _ at h1
    rw [show (dwSplit T₁ [y, y]).symm (u, (dwSplit [y] [y]).symm (s₁, s₂)) =
      (dwSplit T₁ ([y] ++ [y])).symm (u, (dwSplit [y] [y]).symm (s₁, s₂)) from rfl, h1,
      show (dwSplit T₁ [y, y]).symm (u', (dwSplit [y] [y]).symm (s₁', s₂')) =
      (dwSplit T₁ ([y] ++ [y])).symm (u', (dwSplit [y] [y]).symm (s₁', s₂')) from rfl, h2]
    simp only [placeBetween, Matrix.submatrix_apply, numSplit, Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.coe_refl, Prod.map_apply, id, Equiv.apply_symm_apply, Equiv.prodAssoc_symm_apply,
      Matrix.kroneckerMap_apply, he, hE, Equiv.symm_trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_symm,
      Equiv.refl_symm]
    rfl
  have hJN : J1 = ((cupBesideR (X := (Fin k × strType q (doubledWord T₁.length))) (q := q)).submatrix e id).submatrix N id := by
    rw [← hJ, Matrix.submatrix_submatrix, Equiv.symm_comp_self, Function.id_comp, Matrix.submatrix_id_id]
  have hYN : Y1 = ((E ⊗ₖ (1 : Matrix DW DW ℂ)).submatrix e e).submatrix N N := by
    rw [← hYe, Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]
  rw [hJN, hYN, closeRightStr_eq_ptrR, ← hE, ptrR_eq_cup (E := E), Matrix.conjTranspose_submatrix,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  simp only [Matrix.submatrix_id_id]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  simp only [Matrix.submatrix_id_id]

/-- **The closure of the last letter from the right of a map of the lifts on a string is a map of the lifts**
(Lemma 15.75 (T2e), *closures in any order*): it is `J^* (Y ⊗ 1) J`, with `Y ⊗ 1` the map placed in front of a doubled
wire and `J` the cup of the doubled wire placed after `T₁`, maps of the lifts. -/
theorem stringLiftOp_closeRight_single (T₁ : List κ) (y : κ)
    {Y : Matrix (Fin k × (DWn) (T₁ ++ [y]).length) (Fin k × (DWn) (T₁ ++ [y]).length) ℂ}
    (hY : SLO (T₁ ++ [y]).length Y) : SLO T₁.length (closeRightStr T₁ [y] Y) := by
  have hn : (T₁ ++ ([y, y] ++ ([] : List κ))).length = (T₁ ++ [y, y]).length := rfl
  have hm : (T₁ ++ (([] : List κ) ++ [])).length = T₁.length := by simp
  have hl : (([] : List κ) ++ ((T₁ ++ [y]) ++ [y])).length = (T₁ ++ [y, y]).length := by simp
  have hcup : StringLiftMap M xfer roots conj keep positive d lxfer hpc hper R [y, y].length ([] : List κ).length
      Cup := stringLiftMap_cup M xfer roots conj keep positive d lxfer hpc hper R
  have hJ1 := (hcup.placeBetween M xfer roots conj keep positive d lxfer hpc hper R T₁ [y, y] [] []).cast
    M xfer roots conj keep positive d lxfer hpc hper R hn hm
  have hYm : StringLiftMap M xfer roots conj keep positive d lxfer hpc hper R (T₁ ++ [y]).length (T₁ ++ [y]).length Y :=
    (stringLiftMap_iff M xfer roots conj keep positive d lxfer hpc hper R _ Y).2 hY
  have hY1 := (hYm.placeBetween M xfer roots conj keep positive d lxfer hpc hper R [] (T₁ ++ [y]) (T₁ ++ [y]) [y]).cast
    M xfer roots conj keep positive d lxfer hpc hper R hl hl
  rw [← stringLiftMap_iff, closeRightStr_single_eq M xfer roots conj keep positive d lxfer hpc R T₁ y Y hn hm hl]
  exact ((hJ1.adjoint M xfer roots conj keep positive d lxfer hpc hper R).mul M xfer roots conj keep positive d lxfer
    hpc hper R hY1).mul M xfer roots conj keep positive d lxfer hpc hper R hJ1

end SymPlGH.Paper.Section15Steps
