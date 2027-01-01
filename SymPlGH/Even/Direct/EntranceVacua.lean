module

public import SymPlGH.Even.Direct.CompressedNaturality
public import SymPlGH.Even.Direct.EntranceLetters
public import SymPlGH.Problem.BankVacuumAtOppositeGate

/-!
# The vacua of the banks as table states

Lemma 14.13. The vacuum `ω_M` of a bank current is the
marked root atom of its occupied chart. It is transparent for the passage of the strand of the
other shore (Lemma 14.13, `NativeBankShoreData.opposite_gateVacuum_read`): the passage fixes it at
equal colours and kills it otherwise.

* `natural_transport_reindex`: a vector natural for a passage stays natural after the passage is
  read in other coordinates of the same letter and renumbered.
* `NativeBankShoreData.opposite_vacuum_natural`: the root vacuum is natural for the opposite passage
  of a selected bank current.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.CopyPartition SymPlGH.TwoSorted
open scoped BigOperators Matrix Kronecker

/-- **Naturality survives a change of coordinates of the letter** (Theorem 14.1): if `w` is fixed by
the diagonal blocks of `T` and killed by the others, then so is `B w` for the transported passage,
`B` an isometry, after renumbering. -/
theorem natural_transport_reindex {X S : Type} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S] {n d : ℕ}
    (T : Matrix (X × Fin n) (Fin n × X) ℂ) (B : Matrix S X ℂ) (iso : Bᴴ * B = 1) (eX : S ≃ Fin d)
    (w : X → ℂ) (nat : ∀ j i, passageBlock T j i *ᵥ w = if j = i then w else 0) (j i : Fin n) :
    passageBlock (reindexPassage eX (Equiv.refl (Fin n)) (transportCodePassage B T)) j i *ᵥ ((B *ᵥ w) ∘ eX.symm) =
      if j = i then (B *ᵥ w) ∘ eX.symm else 0 := by
  rw [passageBlock_reindexPassage, Matrix.submatrix_mulVec_equiv, transportCodePassage_block]
  simp only [Equiv.refl_symm, Equiv.refl_apply]
  have hc : ((B *ᵥ w) ∘ eX.symm) ∘ eX.symm.symm = B *ᵥ w := by
    funext a
    simp
  rw [hc]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (M := Bᴴ), iso, Matrix.one_mulVec, nat]
  split_ifs
  · rfl
  · funext a
    simp

/-- **A placed one-letter state is natural in the table** (Lemma 14.13): if the complex
read of a placed state `τ` on the physical word of a letter is a multiple of `chart *ᵥ w`, with `w`
natural for the passage `T` in the chart, then its compression by the letter coordinates (whose
complex read `J` has the same range as `chart`) is natural for the blocks of the table. -/
theorem isNaturalState_placed {q m d n : ℕ} {P : Presentation q q} {K' : Type} [Field K'] [StarRing K']
    {φ : K' →+* ℂ} (inj : Function.Injective φ) (starMap : ∀ z, φ (star z) = star (φ z))
    (ι : P.field.K →+* K') {embed : P.field.K →+* ℂ} (hι : ∀ z, φ (ι z) = embed z)
    {X S : Type} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
    (chart : Matrix (Fin m → Fin q ⊕ Fin q) X ℂ) (J : Matrix (Fin m → Fin q ⊕ Fin q) S ℂ) (eX : S ≃ Fin d)
    (iso : (Jᴴ * chart)ᴴ * (Jᴴ * chart) = 1)
    (embedL : ℕ → List (Fin q ⊕ Fin q) → K') (hembed : ∀ (a : Fin d) y, φ (embedL a (List.ofFn y)) = J y (eX.symm a))
    {dim : ℕ → ℕ} {x : Letter} (hd : dim x.1 = d) (h : Blocks K') (T : Matrix (X × Fin n) (Fin n × X) ℂ)
    (hpass : ∀ j i a b, φ (h x j i a b) =
      natBlock (reindexPassage eX (Equiv.refl (Fin n)) (transportCodePassage (Jᴴ * chart) T)) j i a b)
    (τ : (Fin m → Fin q ⊕ Fin q) → P.field.K) (c : ℂ) (w : X → ℂ) (hτ : ∀ y, embed (τ y) = c * (chart *ᵥ w) y)
    (nat : ∀ j i, passageBlock T j i *ᵥ w = if j = i then w else 0) :
    IsNaturalState dim n h [x]
      (fun l => ∑ y : Fin m → Fin q ⊕ Fin q, star (embedL (l.headD 0) (List.ofFn y)) * ι (τ y)) := by
  subst hd
  refine isNaturalState_single inj _ hpass _ (c • ((Jᴴ * chart) *ᵥ w) ∘ eX.symm) (fun a => ?_) (fun j i => ?_)
  · simp only [List.headD_cons, map_sum, map_mul, starMap, hembed, hι, hτ, Function.comp_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [← Matrix.mulVec_mulVec]
    generalize chart *ᵥ w = u
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  · have e := natural_transport_reindex T (Jᴴ * chart) iso eX w nat j i
    rw [show (c • ((Jᴴ * chart) *ᵥ w) ∘ eX.symm) = c • (((Jᴴ * chart) *ᵥ w) ∘ eX.symm) from rfl,
      Matrix.mulVec_smul, e]
    split_ifs <;> simp

end SymPlGH.Record.Direct

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side oppositeSide : Bool}
  {colour oppositeColour : I ↪ Fin l ⊕ Fin r}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)

/-- **The vacuum is transparent for the opposite strand** (Lemma 14.13): the opposite passage through a
selected bank current fixes the root atom at equal colours and kills it otherwise. -/
theorem opposite_vacuum_natural (probe : CheckerboardEncoderControl R oppositeSide oppositeColour embed)
    (x : D.Label) (source : PlacedCheckerboardSource R side oppositeSide colour oppositeColour embed) (j i : I) :
    let J := C.carriedAtomProbeChart x.selected.representative D.root
    let S := checkerboardSourceCrossing source.matrix
    let T := restrictProbePassage J (mixedProbePassage S S)
    passageBlock T j i *ᵥ (Pi.single D.root 1 : Fin C.split.blockCount → ℂ) =
      if j = i then Pi.single D.root 1 else 0 := by
  intro J S T
  have e := (D.opposite_gateVacuum_read probe x source).1
  have key : ∀ b, T (b, j) (i, D.root) = if b = D.root ∧ j = i then 1 else 0 := by
    intro b
    have entry := congrFun (congrFun e (b, j)) i
    erw [Matrix.mul_apply] at entry
    rw [Finset.sum_eq_single (i, D.root)] at entry
    · have one : cornerRegisterEmbedding (F := ℂ) (sourceVacuum (X := I) D.root) (i, D.root) i = 1 := by
        show (if (i, D.root) = (i, D.root) then (1 : ℂ) else 0) = 1
        simp
      rw [one, mul_one] at entry
      change T (b, j) (i, D.root) = _ at entry
      rw [entry]
      show (if (b, j) = (D.root, i) then (1 : ℂ) else 0) = _
      by_cases hb : b = D.root <;> by_cases hj : j = i <;> simp [Prod.ext_iff, hb, hj]
    · intro c _ hc
      have zero : cornerRegisterEmbedding (F := ℂ) (sourceVacuum (X := I) D.root) c i = 0 := by
        show (if c = (i, D.root) then (1 : ℂ) else 0) = 0
        simp [hc]
      rw [zero, mul_zero]
    · simp
  funext b
  change ∑ c, T (b, j) (i, c) * (Pi.single D.root 1 : Fin C.split.blockCount → ℂ) c = _
  rw [Finset.sum_eq_single D.root]
  · rw [key]
    by_cases hb : b = D.root <;> by_cases hj : j = i <;> simp [hb, hj]
  · intro c _ hc
    simp [hc]
  · simp

end SymPlGH.TwoSorted.NativeBankShoreData

namespace SymPlGH.Record.Direct

open SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open scoped BigOperators Matrix

variable {q : ℕ} [Nonempty (Fin q)] {P : Presentation q q} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {side oppositeSide : Bool} {colour oppositeColour : Fin q ↪ Fin q ⊕ Fin q}
  {C : NativeUniformCodeModel R side colour embed}

end SymPlGH.Record.Direct
