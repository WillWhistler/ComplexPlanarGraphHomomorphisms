module

public import SymPlGH.Paper.Section15StepsBundlesHostConc
public import SymPlGH.Paper.Section15StepsLiftsMoritaBlocks

/-!
# Section 15.11, group D10: the host modules of the lift over the longer lists, through `Γ`

For the proof of Lemma 15.56, (v), at a place of `𝒩` read as a place of `𝒩' = 𝒩 ⊗ ℛ`: the constituents of the
projection `Π` of the lift over `𝒩'` (Lemma 15.43(iv): the normalised cap, the insertion `ι`, the contraction `β`,
the insertion of the passage through the host and the blocks of `Π`) written through `Γ` in terms of the
constructions over `𝒩` beside `ℛ`.

* `legCapRaw`, `normCapRaw`, `normCapN_appended`: the (normalised) cap of the leg.
* `rightConcRaw`, `leftConcRaw`, `hostConcRaw`, `rightConc_appended`, `leftConc_appended`, `hostConc_appended`: the
  right and left actions on the legs and the concatenation onto the host.
* `eq_of_unitary_mul`: `U X = Y` with `U^* U = 1` gives `X = U^* Y`.
* `cupInsN_appended`, `cupIns_appended`, `capCon_appended`, `hostInsW_appended`, `hostPi_appended`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section HostModules

variable {q : ℕ} {Pq : Presentation q q} {R₀ : ResiduePalette Pq} {D : FramedProductData Pq R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) {n P : ℕ} (s : Fin (n + 2) → Bool) (t : Fin P → Bool)
  (pc : (shoreFamily M).Tup s → ℂ) (c : ℝ)

/-- The cap of the leg over the longer lists, read through `Γ` on its two legs (`legCap_appended`). -/
def legCapRaw : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s))
    ((((shoreFamily M).Tup s × strType q [false]) × (shoreFamily M).Tup t) ×
      (((shoreFamily M).Tup s × strType q [true]) × (shoreFamily M).Tup t)) ℂ :=
  ((cupMap (shoreFamily M) (q := q) s ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)).submatrix id
      ((shoreFamily M).tupJoinEquiv t s).symm)ᴴ *
    (longConcat (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false])
      ((shoreKindCharts M).strCarrier [true])).submatrix
      (fun p : ((shoreFamily M).Tup s × strType q [false, true]) × (shoreFamily M).Tup t =>
        ((p.1.1, strAppendEquiv [false] [true] p.1.2), p.2)) id *
    ((legHs (shoreKindCharts M) s pc ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) ⊗ₖ
      (legMs (q := q) s pc ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)))

/-- The normalised cap of the leg over the longer lists, read through `Γ` on its two legs. -/
def normCapRaw : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [])
    ((((shoreFamily M).Tup s × strType q [false]) × (shoreFamily M).Tup t) ×
      (((shoreFamily M).Tup s × strType q [true]) × (shoreFamily M).Tup t)) ℂ :=
  ((((Real.sqrt c)⁻¹ : ℝ) : ℂ) • legCapRaw M s t pc).submatrix Prod.fst id

/-- **The normalised cap of the leg over the longer lists, through `Γ`.** -/
theorem normCapN_appended (hpc : IsPlace M s pc) :
    normCapN M (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c =
      normCapRaw M s t pc c * (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]) ⊗ₖ
        longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) := by
  unfold normCapN normCapRaw
  rw [legCap_appended M s t hpc]
  rw [← Matrix.smul_mul]
  ext p p'
  simp only [submatrix_apply, Matrix.mul_apply, id, legCapRaw]

/-- The right action `M ⊗ 𝒩 → M` over the longer lists, read through `Γ`. -/
def rightConcRaw : Matrix (((shoreFamily M).Tup s × strType q [true]) × (shoreFamily M).Tup t)
    ((((shoreFamily M).Tup s × strType q [true]) × (shoreFamily M).Tup t) × (((shoreFamily M).Tup s × strType q []) × (shoreFamily M).Tup t)) ℂ :=
  (longConcat (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]) ((shoreKindCharts M).strCarrier [])).submatrix
    (fun p : ((shoreFamily M).Tup s × strType q [true]) × (shoreFamily M).Tup t => ((p.1.1, strAppendEquiv [true] [] p.1.2), p.2)) id

/-- The left action `𝒩 ⊗ H → H` over the longer lists, read through `Γ`. -/
def leftConcRaw : Matrix (((shoreFamily M).Tup s × strType q [false]) × (shoreFamily M).Tup t)
    ((((shoreFamily M).Tup s × strType q []) × (shoreFamily M).Tup t) × (((shoreFamily M).Tup s × strType q [false]) × (shoreFamily M).Tup t)) ℂ :=
  (longConcat (shoreFamily M) s t ((shoreKindCharts M).strCarrier []) ((shoreKindCharts M).strCarrier [false])).submatrix
    (fun p : ((shoreFamily M).Tup s × strType q [false]) × (shoreFamily M).Tup t => ((p.1.1, strAppendEquiv [] [false] p.1.2), p.2)) id

/-- The concatenation `ε : M ⊗ H → E` over the longer lists, read through `Γ`. -/
def hostConcRaw : Matrix (((shoreFamily M).Tup s × strType q (padded [])) × (shoreFamily M).Tup t)
    ((((shoreFamily M).Tup s × strType q [true]) × (shoreFamily M).Tup t) × (((shoreFamily M).Tup s × strType q [false]) × (shoreFamily M).Tup t)) ℂ :=
  (longConcat (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]) ((shoreKindCharts M).strCarrier [false])).submatrix
    (fun p : ((shoreFamily M).Tup s × strType q (padded [])) × (shoreFamily M).Tup t => ((p.1.1, strAppendEquiv [true] [false] p.1.2), p.2)) id

theorem eq_of_unitary_mul {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq β] [Fintype γ]
    {U : Matrix α β ℂ} {X : Matrix β γ ℂ} {Y : Matrix α γ ℂ} (hU : Uᴴ * U = 1) (h : U * X = Y) : X = Uᴴ * Y := by
  rw [← h, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- **The right action `M ⊗ 𝒩' → M` over the longer lists, through `Γ`.** -/
theorem rightConc_appended :
    strConcatTo (shoreKindCharts M) (CodeFamily.appendSort t s) [true] [] [true] rfl =
      ((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])))ᴴ * rightConcRaw M s t * ((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) ⊗ₖ (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier []))) := by
  rw [Matrix.mul_assoc]
  exact eq_of_unitary_mul (longOut_unitary _ s t _).2 (longOut_rightConc M s t)

/-- **The left action `𝒩' ⊗ H → H` over the longer lists, through `Γ`.** -/
theorem leftConc_appended :
    strConcatTo (shoreKindCharts M) (CodeFamily.appendSort t s) [] [false] [false] rfl =
      ((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false])))ᴴ * leftConcRaw M s t * ((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [])) ⊗ₖ (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))) := by
  rw [Matrix.mul_assoc]
  exact eq_of_unitary_mul (longOut_unitary _ s t _).2 (longOut_leftConc M s t)

/-- **The concatenation `ε : M ⊗ H → E` over the longer lists, through `Γ`.** -/
theorem hostConc_appended :
    strConcatTo (shoreKindCharts M) (CodeFamily.appendSort t s) [true] [false] (padded []) rfl =
      ((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded []))))ᴴ * hostConcRaw M s t * ((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) ⊗ₖ (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))) := by
  rw [Matrix.mul_assoc]
  exact eq_of_unitary_mul (longOut_unitary _ s t _).2 (longOut_hostConc M s t)

/-- **The insertion of the cup into `M` over the longer lists** (`cupInsN`), through `Γ`. -/
theorem cupInsN_appended (hpc : IsPlace M s pc) :
    cupInsN M (n := P + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c =
      ((1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true]) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true]) ℂ) ⊗ₖ (normCapRaw M s t pc c * ((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false])) ⊗ₖ (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))))ᴴ) *
        (((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])))ᴴ * rightConcRaw M s t * ((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) ⊗ₖ (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier []))))ᴴ := by
  unfold cupInsN rightConc
  rw [normCapN_appended M s t pc c hpc, rightConc_appended M s t]

/-- **The insertion `ι : M → E ⊗ M` over the longer lists** (`cupIns`), through `Γ`. -/
theorem cupIns_appended (hpc : IsPlace M s pc) :
    cupIns M (n := P + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c =
      ((((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded []))))ᴴ * hostConcRaw M s t * ((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) ⊗ₖ (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false])))) ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true]) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true]) ℂ)) *
        (((1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true]) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true]) ℂ) ⊗ₖ
            (normCapRaw M s t pc c * ((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false])) ⊗ₖ (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))))ᴴ) *
          (((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])))ᴴ * rightConcRaw M s t * ((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) ⊗ₖ (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier []))))ᴴ).submatrix
          (Equiv.prodAssoc ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true]) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false]) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true])) id := by
  unfold cupIns
  rw [hostConc_appended M s t, cupInsN_appended M s t pc c hpc]
  rfl

/-- **The contraction `β : H ⊗ E → H` over the longer lists** (`capCon`), through `Γ`. -/
theorem capCon_appended (hpc : IsPlace M s pc) :
    capCon M (n := P + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c =
      ((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false])))ᴴ * leftConcRaw M s t * ((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [])) ⊗ₖ (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))) *
        ((normCapRaw M s t pc c * ((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false])) ⊗ₖ (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])))) ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false]) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false]) ℂ)).submatrix id
          (Equiv.prodAssoc ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false]) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true]) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false])).symm *
        ((1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false]) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false]) ℂ) ⊗ₖ
          (((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded []))))ᴴ * hostConcRaw M s t * ((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) ⊗ₖ (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))))ᴴ) := by
  unfold capCon leftConc
  rw [leftConc_appended M s t, normCapN_appended M s t pc c hpc, hostConc_appended M s t]
  rfl

/-- **The passage of an object through the host, inserted into `M`, over the longer lists** (`hostInsW`). -/
theorem hostInsW_appended (hpc : IsPlace M s pc) {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    (s' : Matrix (((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded [])) × Xo) (Xo × ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded []))) ℂ) (y x : Xo) :
    hostInsW (M := M) (n := P + n) (sort := CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c s' y x =
      (passageBlock s' y x ⊗ₖ (1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true]) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true]) ℂ)) *
        (((((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded []))))ᴴ * hostConcRaw M s t * ((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) ⊗ₖ (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false])))) ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true]) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true]) ℂ)) *
        (((1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true]) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true]) ℂ) ⊗ₖ
            (normCapRaw M s t pc c * ((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false])) ⊗ₖ (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))))ᴴ) *
          (((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])))ᴴ * rightConcRaw M s t * ((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) ⊗ₖ (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier []))))ᴴ).submatrix
          (Equiv.prodAssoc ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true]) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false]) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true])) id) := by
  unfold hostInsW
  rw [cupIns_appended M s t pc c hpc]

/-- **The blocks of the projection `Π` of the lift over the longer lists** (`hostPi`), through `Γ` on its
constituents. -/
theorem hostPi_appended (hpc : IsPlace M s pc) {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    (s' : Matrix (((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded [])) × Xo) (Xo × ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded []))) ℂ) (y x : Xo) :
    hostPi (M := M) (n := P + n) (sort := CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c s' y x =
      (capCon M (n := P + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c ⊗ₖ (1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true]) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true]) ℂ)).submatrix id
          (Equiv.prodAssoc ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false]) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded [])) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true])).symm *
        ((1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false]) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false]) ℂ) ⊗ₖ hostInsW (M := M) (n := P + n) (sort := CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c s' y x) ∧
    capCon M (n := P + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c =
      ((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false])))ᴴ * leftConcRaw M s t * ((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [])) ⊗ₖ (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))) *
        ((normCapRaw M s t pc c * ((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false])) ⊗ₖ (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])))) ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false]) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false]) ℂ)).submatrix id
          (Equiv.prodAssoc ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false]) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true]) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false])).symm *
        ((1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false]) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false]) ℂ) ⊗ₖ
          (((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded []))))ᴴ * hostConcRaw M s t * ((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) ⊗ₖ (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))))ᴴ) :=
  ⟨rfl, capCon_appended M s t pc c hpc⟩

end HostModules

end SymPlGH.Paper.Section15Steps
