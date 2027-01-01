module

public import SymPlGH.Paper.Section14PlusSideChainMoves
public import SymPlGH.Paper.Section14PlusRotDenCalcClosure
public import SymPlGH.Paper.Section14PlusDetachedNatural
public import SymPlGH.Paper.Section14PlusRotDenBlocks

/-!
# Readers and natural local tensors with keys (proof of Lemma 14.36, with Lemma 14.43)

For data of the summed terms with the reader laws, a reader with one key is right-linear and commutes with the left
action at every lift and valuation (`rLc_read`, `lCc_read`). A local tensor natural at every lift, with one key, has at
the unit its completed value or zero (`den_occ_cases`), so it is right-linear (`rLc_occ`), and it commutes with the left
action when its node is untwisted (`lCc_occ`). An expression whose expansions go from a word to itself keeps the
permutation of its words (`UTc.of_words`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum

attribute [local instance] Classical.propDecidable
attribute [local instance] PTData.grp

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} {Dt : PTData S d} {X : CompressedExpansion S} {ws : WordProgram}

/-! ## The codes of a reader and of a local tensor with one key -/

theorem keyCodesL_read_one (ρ : Dt.H) (a : Fin n) (α : PlusVarKey → Option (Fin d)) (κ : PlusVarKey) :
    Dt.keyCodesL ρ (Expr.read (S := S) a) α [κ] [1] = fun j => if j = 1 then α κ else none := by
  funext j
  rw [keyCodesL_eq]
  by_cases hj : j = 1
  · subst hj
    rw [if_pos rfl, coordKey_of_get (by simp) (show [1][0]? = some 1 from rfl)]
    have e : ([κ][0]?).bind α = α κ := rfl
    rw [e]
    cases α κ <;> rfl
  · rw [if_neg hj, coordKey_of_not (fun m hm => by
      rcases m with _ | m
      · exact hj (by simpa using hm.symm)
      · simp at hm)]
    rfl

theorem keyCodesL_occ_one (ρ : Dt.H) (k : Fin S.coupons) (α : PlusVarKey → Option (Fin d)) (κ : PlusVarKey) :
    Dt.keyCodesL ρ (Expr.coupon (S := S) k) α [κ] [0] = fun j => if j = 0 then (α κ).map (Dt.occMove ρ) else none := by
  funext j
  rw [keyCodesL_eq]
  by_cases hj : j = 0
  · subst hj
    rw [if_pos rfl, coordKey_of_get (by simp) (show [0][0]? = some 0 from rfl)]
    have e : ([κ][0]?).bind α = α κ := rfl
    rw [e]
    rfl
  · rw [if_neg hj, coordKey_of_not (fun m hm => by
      rcases m with _ | m
      · exact hj (by simpa using hm.symm)
      · simp at hm)]
    rfl

/-! ## Readers -/

/-- **A reader with one key is right-linear** at every lift and valuation. -/
theorem rLc_read (hB : Dt.ReaderLaws) (a : Fin n) (κ : PlusVarKey) : RLc Dt X ws (.read a) [κ] := by
  intro ρ α u v x p h
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  cases h1
  rw [keyCodesL_read_one]
  exact CodedE.RL.rdC hB a (α κ) ρ

/-- **A reader with one key commutes with the left action** at every lift and valuation. -/
theorem lCc_read (hB : Dt.ReaderLaws) (a : Fin n) (κ : PlusVarKey) : LCc Dt X ws (.read a) [κ] := by
  intro ρ α u v x p h
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  cases h1
  rw [keyCodesL_read_one]
  exact CodedE.LC.rdC hB a (α κ) ρ

/-! ## Natural local tensors -/

/-- **A natural local tensor with one prescribed code (or none) at the unit** is its completed value or zero. -/
theorem den_occ_cases (hB : ∀ t, Dt.B t * Dt.R.adj (Dt.B t) = 1) (k : Fin S.coupons) (ρ : Dt.H)
    (hk : Dt.R.LiftNatural Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B ρ k) (o : Option (Fin d)) :
    Dt.den ρ (Expr.coupon k) (fun j => if j = 0 then o else none) =
        conjugate (wordPassageAt Dt.σ Dt.P (S.input k) (leftLift Dt.σ (S.input k) ρ))
          (wordPassageAt Dt.σ Dt.P (S.output k) (leftLift Dt.σ (S.output k) ρ)) (Dt.mat k) ∨
      Dt.den ρ (Expr.coupon k) (fun j => if j = 0 then o else none) = 0 := by
  rcases o with _ | y
  · left
    have e : (fun j : ℕ => if j = 0 then (none : Option (Fin d)) else none) = noCodes := by
      funext j; split_ifs <;> rfl
    rw [e]
    exact partDen_free Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete Dt.readers_complete
      ρ (Expr.coupon k)
  · by_cases hy : ∃ g, Dt.code g = y
    · obtain ⟨g, rfl⟩ := hy
      have h := partDen_coupon_natural Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr hB ρ k hk
        (fun j => if j = 0 then some (Dt.code g) else none) g (by simp) (fun j hj => by simp [Nat.pos_iff_ne_zero.mp hj])
      unfold PTData.den
      rw [h]
      by_cases hg : g = 1
      · left; simp [hg]
      · right; simp [hg]
    · right
      push_neg at hy
      unfold PTData.den partDen
      have : partTerm Dt.code Dt.hr (Dt.R.regAlgebra Dt.laws) Dt.dim Dt.σ Dt.P Dt.mat
          (fun t g => Dt.R.conjResolution (Dt.B t) g) Dt.Θ ρ (Expr.coupon k)
          (fun j => if j = 0 then some y else none) = 0 := by
        unfold partTerm
        refine Finset.sum_eq_zero fun g _ => ?_
        rw [if_neg]
        intro ha
        have := ha 0 y (by simp)
        simp only [Expr.encode, List.getElem?_cons_zero, Option.some.injEq] at this
        exact hy g this
      rw [this]
      ext p q
      simp [atUnit]

theorem rightLin_zero' {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ] {Y V : Type} [Fintype Y]
    [DecidableEq Y] [Fintype V] [DecidableEq V] (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜)
    (PV : RefPassage Λ V 𝕜) : RightLin A PY PV 0 := by
  intro z
  rw [Matrix.zero_mul, Matrix.mul_zero]

/-- **A local tensor natural at every lift, with one key, is right-linear** at every lift and valuation. -/
theorem rLc_occ (hB : ∀ t, Dt.B t * Dt.R.adj (Dt.B t) = 1) (k : Fin S.coupons)
    (hk : ∀ ρ, Dt.R.LiftNatural Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B ρ k) (κ : PlusVarKey) :
    RLc Dt X ws (.occ k) [κ] := by
  intro ρ α u v x p h
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  cases h1
  rw [keyCodesL_occ_one]
  unfold DenRightLin
  rcases den_occ_cases hB k ρ (hk ρ) ((α κ).map (Dt.occMove ρ)) with h | h
  · change RightLin _ _ _ (Dt.den ρ (Expr.coupon k) _)
    rw [h]
    exact rightLin_conjugate _ _ _ _
  · change RightLin _ _ _ (Dt.den ρ (Expr.coupon k) _)
    rw [h]
    exact rightLin_zero' _ _ _

/-- **A local tensor natural at every lift whose node is untwisted, with one key, commutes with the left action** at
every lift and valuation. -/
theorem lCc_occ (hB : ∀ t, Dt.B t * Dt.R.adj (Dt.B t) = 1) (hB1 : Dt.B 1 = 1) (k : Fin S.coupons)
    (hk : ∀ ρ, Dt.R.LiftNatural Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B ρ k)
    (ht : ∀ ρ, nodeTwist Dt.σ (S.input k) (S.output k) ρ = 1) (κ : PlusVarKey) :
    LCc Dt X ws (.occ k) [κ] := by
  intro ρ α u v x p h
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  cases h1
  rw [keyCodesL_occ_one]
  rcases den_occ_cases hB k ρ (hk ρ) ((α κ).map (Dt.occMove ρ)) with h | h
  · rw [h]
    have t := hk ρ
    unfold LiftNatural at t
    rw [ht ρ, hB1] at t
    intro y
    have t' := t y
    rw [Matrix.one_mulVec] at t'
    exact t'.symm
  · rw [h]
    exact denLeftComm_zero Dt.R Dt.laws

/-! ## Expressions between equal words -/

/-- **An expression from a word to itself keeps the permutation of its words.** -/
theorem UTc.of_words {c : CExpr S} {W : List (Fin n)} (h : Words X ws c W W) : UTc Dt X ws c := by
  intro u v x p hx
  obtain ⟨rfl, rfl⟩ := h u v x p hx
  rfl

end SymPlGH.Paper.Section14Record
