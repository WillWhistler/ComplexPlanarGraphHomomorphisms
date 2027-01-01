module

public import SymPlGH.Paper.Section14StepsNumberedStringBound
public import SymPlGH.Paper.Section14StepsNumberedFactors

/-!
# Numbered strings (Lemma 14.48)

`lemma_14_48` states the three clauses of Lemma 14.48, with the matchings read as in the print: the part between
`ω` and `ω'` is zero unless `ω = λ(ω')`, and has multiplicity one then.

* (a) a factor with a number (`FactorNumber`) has a bijection `λ` of the simple summands preserving their sizes,
  and its dual letter has the inverse bijection (Lemmas 14.32 and 14.33);
* (b) the multiplicities of a string of two parts compose (`partMult_concat`), for parts with or without numbers;
* (c) a pure numbered string of letters (`SysLetter`: a factor with a number, or its dual) has the composite of the
  matchings of its letters, which preserves the sizes, and its dual has the inverse bijection; a numbered string with
  at most four colour factors has multiplicities at most `(#summands · n δ + 1)^4`, a constant that depends on the
  family and its algebra of numberings only (`numberedString_mult_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsNumberedStringsLemma

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsFamilyNumbering SymPlGH.Paper.StepsSingleParts
open SymPlGH.Paper.StepsFamilySingle SymPlGH.Paper.StepsNumberedPieces SymPlGH.Paper.StepsDualParts
open SymPlGH.Paper.StepsDualCarrier SymPlGH.Paper.StepsDualStrings SymPlGH.Paper.StepsNumberedFactors
open SymPlGH.Paper.StepsNumberedStrings SymPlGH.Paper.StepsStringsFamily SymPlGH.Paper.StepsNumberedMultiplicities
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)}
  {W : Wedderburn (famAlg R)}

/-- The matching of a factor with a number preserves the sizes of the simple summands. -/
theorem FactorNumber.size_lam (f : FactorNumber (full := full) W) (b : W.B) :
    W.size (f.toLetter.lam b) = W.size b :=
  ((fam_numberedParts_matching R full W f.D.s f.D.P f.D.θ f.D.hθ f.D.herm f.D.idem f.D.sum f.D.rank
    f.D.Q' f.D.carried f.D.rank' f.D.card).2.2 f.j).choose_spec.1 b

variable (full W) in
/-- **A letter of a pure numbered string**: a factor with a number, or its dual (`dual = true`). -/
structure SysLetter where
  f : FactorNumber (full := full) W
  dual : Bool

/-- The numbered letter of a letter: the numbered part of the factor, or its dual. -/
def SysLetter.toLetter (l : SysLetter full W) : NumLetter R W :=
  if l.dual then NumLetter.dual full l.f.toLetter else l.f.toLetter

theorem SysLetter.size_lam (l : SysLetter full W) (b : W.B) : W.size (l.toLetter.lam b) = W.size b := by
  unfold SysLetter.toLetter
  split
  · change W.size (l.f.toLetter.lam.symm b) = W.size b
    have h := FactorNumber.size_lam l.f (l.f.toLetter.lam.symm b)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  · exact FactorNumber.size_lam l.f b

theorem compMatching_size : ∀ (l : NumLetter R W) (L : List (NumLetter R W)),
    (∀ m ∈ l :: L, ∀ b, W.size (m.lam b) = W.size b) → ∀ b, W.size (compMatching l L b) = W.size b
  | l, [], h, b => h l List.mem_cons_self b
  | l, m :: rest, h, b => by
      change W.size (compMatching m rest (l.lam b)) = W.size b
      rw [compMatching_size m rest (fun x hx => h x (List.mem_cons_of_mem _ hx)), h l List.mem_cons_self]

theorem ite_swap_symm {B : Type} [DecidableEq B] (e : B ≃ B) (b c : B) :
    (if c = e b then (1 : ℚ) else 0) = if b = e.symm c then 1 else 0 := by
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (by rw [h1, Equiv.symm_apply_apply]) h2
  · exact absurd (by rw [h3, Equiv.apply_symm_apply]) h1
  · rfl

variable (full W) in
/-- **Lemma 14.48 (numbered strings).**
(a) For a numbered letter, a factor `X` with the number `j`, there is a bijection `λ` of the simple summands such
that the part of its space between `ω` and `ω'` is zero unless `ω = λ(ω')`, and has multiplicity one then; and
`δ_{λ(ω')} = δ_{ω'}`. For the dual factor with the same number the bijection is `λ⁻¹`.
(b) For two strings `S`, `S'` (parts with a projection commuting with both actions, with or without numbers) the
multiplicity of `(ω, ω'')` in `S S'` is the sum over `ω'` of the products of the multiplicities of `(ω, ω')` in `S`
and of `(ω', ω'')` in `S'`.
(c) A pure numbered string has a bijection `λ` as in (a), the composite of those of its letters, and its dual, the
string of the duals of its letters in the reverse order, each with the number of its letter, has the inverse
bijection; and a numbered string with at most four colour factors has multiplicities bounded by a constant that
depends on the family and its algebra of numberings only. -/
theorem lemma_14_48 :
    (∀ f : FactorNumber (full := full) W, ∃ lam : W.B ≃ W.B, (∀ b, W.size (lam b) = W.size b) ∧
      (∀ b c, pairMult (famAlg R) W (F.compPass f.D.P sort R.ι)
        (LinearMap.range ((famWires R full).Theta f.D.θ f.j).mulVecLin) b c = if b = lam c then 1 else 0) ∧
      ∀ b c, pairMult (famAlg R) W (F.compPass (dualCarrier f.D.P) sort R.ι)
        (LinearMap.range (cupMate (famAlg R) (F.compPass f.D.P sort R.ι)
          ((famWires R full).Theta f.D.θ f.j)).mulVecLin) b c = if b = lam.symm c then 1 else 0) ∧
    (∀ (l m : StringPart R) (b c : W.B),
      partMult W (l.concat full W m) b c = ∑ d, partMult W l b d * partMult W m d c) ∧
    (∀ (l : SysLetter full W) (L : List (SysLetter full W)),
      (∀ b, W.size ((compMatching l.toLetter (L.map SysLetter.toLetter)).symm b) = W.size b) ∧
      (∀ b c, pairMult (famAlg R) W
        (F.compPass (numString full l.toLetter (L.map SysLetter.toLetter)).P sort R.ι)
        (LinearMap.range (numString full l.toLetter (L.map SysLetter.toLetter)).Θ.mulVecLin) b c =
          if b = (compMatching l.toLetter (L.map SysLetter.toLetter)).symm c then 1 else 0) ∧
      ∀ b c, pairMult (famAlg R) W
        (F.compPass (dualNumString full l.toLetter (L.map SysLetter.toLetter)).P sort R.ι)
        (LinearMap.range (dualNumString full l.toLetter (L.map SysLetter.toLetter)).Θ.mulVecLin) b c =
          if b = (compMatching l.toLetter (L.map SysLetter.toLetter)).symm.symm c then 1 else 0) ∧
    ∀ (f : NumLetter R W ⊕ StringPart R) (fs : List (NumLetter R W ⊕ StringPart R)),
      (∀ p : StringPart R, Sum.inr p ∈ f :: fs → Fintype.card p.X ≤ familyColourCount F) →
      colourFactors W f fs ≤ 4 → ∀ b c,
        partMult W (factorString full W f fs) b c ≤ numberedBound W (familyColourCount F) := by
  refine ⟨fun f => ?_, fun l m b c => partMult_concat full W l m b c, fun l L => ?_,
    fun f fs hcol four b c => numberedString_mult_le full W f fs hcol four b c⟩
  · obtain ⟨lam, hsize, hlam, hdual⟩ := f.D.dual_parts W f.j
    refine ⟨lam.symm, fun b => ?_, fun b c => ?_, fun b c => ?_⟩
    · have h := hsize (lam.symm b); rw [Equiv.apply_symm_apply] at h; exact h.symm
    · rw [hlam, ite_swap_symm]
    · rw [hdual, Equiv.symm_symm, ← ite_swap_symm]
  · have hs : ∀ b, W.size (compMatching l.toLetter (L.map SysLetter.toLetter) b) = W.size b :=
      compMatching_size _ _ (fun m hm b => by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact l.size_lam b
        · obtain ⟨l', -, rfl⟩ := List.mem_map.mp hm; exact l'.size_lam b)
    refine ⟨fun b => ?_, fun b c => ?_, fun b c => ?_⟩
    · have h := hs ((compMatching l.toLetter (L.map SysLetter.toLetter)).symm b)
      rw [Equiv.apply_symm_apply] at h; exact h.symm
    · rw [numString_matching, ite_swap_symm]
    · rw [dualNumString_matching, Equiv.symm_symm, ← ite_swap_symm]

end SymPlGH.Paper.StepsNumberedStringsLemma
