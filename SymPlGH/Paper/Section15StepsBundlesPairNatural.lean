module

public import SymPlGH.Paper.Section15StepsBundlesPairF2

/-!
# Section 15.11, Lemma 15.57: the passage of one bundle through another is natural

For a map `f : X → X₁` of `𝔉₀` between two bundles, with its lift `f̲` over `𝒪`, the lift of `f` at the first numbers
of `𝒜 = 𝒪 ⊗ 𝒪'` is `f̲ ⊗ 1` (Lemma 15.56(d)); the identifications `J_{X,Y}` and `J_{Y,X}`, which insert the units of
`𝒪'` and balance, carry `f̲` to it. So the passage `R̲_{X,Y}` of the bundles, read from the passage of the lifts, is
natural for `f̲` (Lemma 15.49 at `𝒜`).

* `kron_one_balanceWith_comm`, `one_kron_balanceWith_comm`: the product over the list algebra commutes with maps of
  modules;
* `pairJ_ones_natural_left`, `pairJ_ones_natural_right`: the balanced insertion of the units carries `f̲` to a map
  of modules that inserts the unit after `f̲`;
* `compress_natural_right`, `isLiftOf_renumber`: naturality in the second argument read through the
  identifications; a renumbering of the lists carries lifts of maps;
* `bundleCross_natural`, `bundleCross_natural_right`: **Lemma 15.57, `R̲_{X₁,Y} (f̲ ⊗ 1) = (1 ⊗ f̲) R̲_{X,Y}` and
  `R̲_{X,Y₁} (1 ⊗ g̲) = (g̲ ⊗ 1) R̲_{X,Y}`** for the lifts of the maps of `𝔉₀`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {F : CodeFamily Bool} {N : ℕ} (s : Fin N → Bool) {X X₁ Y Y₁ : Type} [Fintype X] [DecidableEq X]
  [Fintype X₁] [DecidableEq X₁] [Fintype Y] [DecidableEq Y] [Fintype Y₁] [DecidableEq Y₁]

/-- **The product over the list algebra commutes with a map of right modules on the first factor.** -/
theorem kron_one_balanceWith_comm {r : (F.Tup s → ℂ) → Matrix X X ℂ} {r₁ : (F.Tup s → ℂ) → Matrix X₁ X₁ ℂ}
    (l : (F.Tup s → ℂ) → Matrix Y Y ℂ) (A : Matrix X₁ X ℂ) (hA : ∀ η, A * r η = r₁ η * A) :
    (A ⊗ₖ (1 : Matrix Y Y ℂ)) * balanceWith s r l = balanceWith s r₁ l * (A ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← mul_kronecker_mul, hA, Matrix.one_mul, Matrix.mul_one]

/-- **The product over the list algebra commutes with a map of left modules on the second factor.** -/
theorem one_kron_balanceWith_comm (r : (F.Tup s → ℂ) → Matrix X X ℂ) {l : (F.Tup s → ℂ) → Matrix Y Y ℂ}
    {l₁ : (F.Tup s → ℂ) → Matrix Y₁ Y₁ ℂ} (A : Matrix Y₁ Y ℂ) (hA : ∀ η, A * l η = l₁ η * A) :
    ((1 : Matrix X X ℂ) ⊗ₖ A) * balanceWith s r l = balanceWith s r l₁ * ((1 : Matrix X X ℂ) ⊗ₖ A) := by
  simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← mul_kronecker_mul, hA, Matrix.one_mul, Matrix.mul_one]

variable {P : ℕ} (t : Fin P → Bool) {Lx Lx₁ Ly : Type} [Fintype Lx] [DecidableEq Lx] [Fintype Lx₁] [DecidableEq Lx₁]
  [Fintype Ly] [DecidableEq Ly]

/-- **The balanced insertion of the units carries `f̲` on the first factor**: if `F` intertwines the right actions and
`F (x ⊗ 𝟙) = f̲ x ⊗ 𝟙`, then `B₁ (ι ⊗ ι_Y)(f̲ ⊗ 1) = (F ⊗ 1) B (ι ⊗ ι_Y)`. -/
theorem pairJ_ones_natural_left {r : (F.Tup s → ℂ) → Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ}
    {r₁ : (F.Tup s → ℂ) → Matrix (Lx₁ × F.Tup t) (Lx₁ × F.Tup t) ℂ} (l : (F.Tup s → ℂ) → Matrix Y Y ℂ)
    (Fm : Matrix (Lx₁ × F.Tup t) (Lx × F.Tup t) ℂ) (fl : Matrix Lx₁ Lx ℂ) (hA : ∀ η, Fm * r η = r₁ η * Fm)
    (hι : Fm * pairOnesIns t Lx = pairOnesIns t Lx₁ * fl) (ιY : Matrix Y Ly ℂ) :
    balanceWith s r₁ l * (pairOnesIns t Lx₁ ⊗ₖ ιY) * (fl ⊗ₖ (1 : Matrix Ly Ly ℂ)) =
      (Fm ⊗ₖ (1 : Matrix Y Y ℂ)) * (balanceWith s r l * (pairOnesIns t Lx ⊗ₖ ιY)) := by
  rw [← Matrix.mul_assoc, kron_one_balanceWith_comm s l Fm hA, Matrix.mul_assoc, Matrix.mul_assoc,
    ← mul_kronecker_mul, ← mul_kronecker_mul, hι, Matrix.one_mul, Matrix.mul_one]

/-- **The balanced insertion of the units carries `f̲` on the second factor**: if `F` intertwines the left actions and
`F (x ⊗ 𝟙) = f̲ x ⊗ 𝟙`, then `(1 ⊗ F) B (ι_Y ⊗ ι) = B₁ (ι_Y ⊗ ι)(1 ⊗ f̲)`. -/
theorem pairJ_ones_natural_right (r : (F.Tup s → ℂ) → Matrix Y Y ℂ)
    {l : (F.Tup s → ℂ) → Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ}
    {l₁ : (F.Tup s → ℂ) → Matrix (Lx₁ × F.Tup t) (Lx₁ × F.Tup t) ℂ}
    (Fm : Matrix (Lx₁ × F.Tup t) (Lx × F.Tup t) ℂ) (fl : Matrix Lx₁ Lx ℂ) (hA : ∀ η, Fm * l η = l₁ η * Fm)
    (hι : Fm * pairOnesIns t Lx = pairOnesIns t Lx₁ * fl) (ιY : Matrix Y Ly ℂ) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ Fm) * (balanceWith s r l * (ιY ⊗ₖ pairOnesIns t Lx)) =
      balanceWith s r l₁ * (ιY ⊗ₖ pairOnesIns t Lx₁) * ((1 : Matrix Ly Ly ℂ) ⊗ₖ fl) := by
  rw [← Matrix.mul_assoc, one_kron_balanceWith_comm s r Fm hA, Matrix.mul_assoc, Matrix.mul_assoc,
    ← mul_kronecker_mul, ← mul_kronecker_mul, hι, Matrix.one_mul, Matrix.mul_one]

end Generic


section CompressRight

variable {A Bc Bc' Lx Ly Ly' : Type} [Fintype A] [DecidableEq A] [Fintype Bc] [DecidableEq Bc] [Fintype Bc']
  [DecidableEq Bc'] [Fintype Lx] [DecidableEq Lx] [Fintype Ly] [DecidableEq Ly] [Fintype Ly'] [DecidableEq Ly']

/-- **A passage natural in its second argument, read through identifications natural for the map**: if `J`, `J'`
carry `g̲` to `G`, `c` is natural for `G` and the range of `J'` contains that of `c`, then `J'_n^* c' J_n` is natural
for `g̲`. -/
theorem compress_natural_right (c : Matrix (Bc × A) (A × Bc) ℂ) (c' : Matrix (Bc' × A) (A × Bc') ℂ)
    (J : Matrix (A × Bc) (Lx × Ly) ℂ) (Jn : Matrix (A × Bc') (Lx × Ly') ℂ)
    (J' : Matrix (Bc × A) (Ly × Lx) ℂ) (J'n : Matrix (Bc' × A) (Ly' × Lx) ℂ)
    (Gm : Matrix Bc' Bc ℂ) (gl : Matrix Ly' Ly ℂ)
    (hJ : ((1 : Matrix A A ℂ) ⊗ₖ Gm) * J = Jn * ((1 : Matrix Lx Lx ℂ) ⊗ₖ gl))
    (hJ' : J'n * (gl ⊗ₖ (1 : Matrix Lx Lx ℂ)) = (Gm ⊗ₖ (1 : Matrix A A ℂ)) * J')
    (hc : c' * ((1 : Matrix A A ℂ) ⊗ₖ Gm) = (Gm ⊗ₖ (1 : Matrix A A ℂ)) * c)
    (hr : J' * J'ᴴ * c = c) (hn : J'nᴴ * J'n = 1) :
    (J'nᴴ * c' * Jn) * ((1 : Matrix Lx Lx ℂ) ⊗ₖ gl) = (gl ⊗ₖ (1 : Matrix Lx Lx ℂ)) * (J'ᴴ * c * J) := by
  calc (J'nᴴ * c' * Jn) * ((1 : Matrix Lx Lx ℂ) ⊗ₖ gl) = J'nᴴ * (c' * ((1 : Matrix A A ℂ) ⊗ₖ Gm)) * J := by
        rw [Matrix.mul_assoc, ← hJ]; simp only [Matrix.mul_assoc]
    _ = J'nᴴ * ((Gm ⊗ₖ (1 : Matrix A A ℂ)) * (J' * J'ᴴ * c)) * J := by rw [hc, hr]
    _ = J'nᴴ * ((Gm ⊗ₖ (1 : Matrix A A ℂ)) * J') * (J'ᴴ * c * J) := by simp only [Matrix.mul_assoc]
    _ = (gl ⊗ₖ (1 : Matrix Lx Lx ℂ)) * (J'ᴴ * c * J) := by
        rw [← hJ']
        simp only [← Matrix.mul_assoc]
        rw [hn, Matrix.one_mul]

end CompressRight

section RenumLift

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sA sB : Fin N → Bool}
  {β : Matrix ((shoreFamily M).Tup sB) ((shoreFamily M).Tup sA) ℂ} (hβ : ListIso β)
  (hP : ∀ T, RenumPasses β ((shoreKindCharts M).strCarrier T)) {pA : (shoreFamily M).Tup sA → ℂ}
  {Xo Xo' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo']
  {cXA : ∀ T : List Bool, Matrix (((shoreFamily M).Tup sA × strType q (padded T)) × Xo)
    (Xo × ((shoreFamily M).Tup sA × strType q (padded T))) ℂ}
  {cXB : ∀ T : List Bool, Matrix (((shoreFamily M).Tup sB × strType q (padded T)) × Xo)
    (Xo × ((shoreFamily M).Tup sB × strType q (padded T))) ℂ}
  {cXA' : ∀ T : List Bool, Matrix (((shoreFamily M).Tup sA × strType q (padded T)) × Xo')
    (Xo' × ((shoreFamily M).Tup sA × strType q (padded T))) ℂ}
  {cXB' : ∀ T : List Bool, Matrix (((shoreFamily M).Tup sB × strType q (padded T)) × Xo')
    (Xo' × ((shoreFamily M).Tup sB × strType q (padded T))) ℂ}
  (hcX : ∀ T, (renumW β (strType q (padded T)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cXA T =
    cXB T * ((1 : Matrix Xo Xo ℂ) ⊗ₖ renumW β (strType q (padded T))))
  (hcX' : ∀ T, (renumW β (strType q (padded T)) ⊗ₖ (1 : Matrix Xo' Xo' ℂ)) * cXA' T =
    cXB' T * ((1 : Matrix Xo' Xo' ℂ) ⊗ₖ renumW β (strType q (padded T))))

theorem kron_one_comm_one_kron_rect {a a' b b' : Type} [Fintype a] [Fintype a'] [Fintype b] [Fintype b']
    [DecidableEq a] [DecidableEq a'] [DecidableEq b] [DecidableEq b'] (U : Matrix a a' ℂ) (V : Matrix b b' ℂ) :
    (U ⊗ₖ (1 : Matrix b b ℂ)) * ((1 : Matrix a' a' ℂ) ⊗ₖ V) = ((1 : Matrix a a ℂ) ⊗ₖ V) * (U ⊗ₖ (1 : Matrix b' b' ℂ)) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

/-- **A renumbering of the lists carries lifts of maps**: a lift `f^♮` of `f` at `p_A` is a lift of `f` at
`p_B = β p_A` between the renumbered lifts. -/
theorem isLiftOf_renumber (Y : PlaceLift (M := M) (sort := sA) (pc := pA) Xo cXA)
    (Y' : PlaceLift (M := M) (sort := sA) (pc := pA) Xo' cXA') {f : Matrix Xo' Xo ℂ} {fl : Matrix Y'.Λ.L Y.Λ.L ℂ}
    (h : IsLiftOf Y Y' f fl) :
    IsLiftOf (Y.renumber hβ hP hcX) (Y'.renumber hβ hP hcX') f fl := by
  obtain ⟨hb, hφ, hψ⟩ := h
  refine ⟨fun η => hb (βᴴ *ᵥ η), ?_, ?_⟩
  · show (renumW β (strType q [true]) ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) * Y'.Λ.φ *
        ((1 : Matrix Xo' Xo' ℂ) ⊗ₖ (renumW β (strType q [true]))ᴴ) *
        (f ⊗ₖ (1 : Matrix ((shoreFamily M).Tup sB × strType q [true]) ((shoreFamily M).Tup sB × strType q [true]) ℂ)) =
      ((1 : Matrix ((shoreFamily M).Tup sB × strType q [true]) ((shoreFamily M).Tup sB × strType q [true]) ℂ) ⊗ₖ fl) *
        ((renumW β (strType q [true]) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.Λ.φ *
          ((1 : Matrix Xo Xo ℂ) ⊗ₖ (renumW β (strType q [true]))ᴴ))
    rw [Matrix.mul_assoc _ ((1 : Matrix Xo' Xo' ℂ) ⊗ₖ _), ← kron_one_comm_one_kron_rect, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ Y'.Λ.φ, hφ, ← Matrix.mul_assoc, kron_one_comm_one_kron_rect]
    simp only [Matrix.mul_assoc]
  · show (renumW β (strType q [false]) ⊗ₖ (1 : Matrix Xo' Xo' ℂ)) * Y'.Λ.ψ *
        ((1 : Matrix Y'.Λ.L Y'.Λ.L ℂ) ⊗ₖ (renumW β (strType q [false]))ᴴ) *
        (fl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup sB × strType q [false]) ((shoreFamily M).Tup sB × strType q [false]) ℂ)) =
      ((1 : Matrix ((shoreFamily M).Tup sB × strType q [false]) ((shoreFamily M).Tup sB × strType q [false]) ℂ) ⊗ₖ f) *
        ((renumW β (strType q [false]) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Y.Λ.ψ *
          ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (renumW β (strType q [false]))ᴴ))
    rw [Matrix.mul_assoc _ ((1 : Matrix Y'.Λ.L Y'.Λ.L ℂ) ⊗ₖ _), ← kron_one_comm_one_kron_rect, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ Y'.Λ.ψ, hψ, ← Matrix.mul_assoc, kron_one_comm_one_kron_rect]
    simp only [Matrix.mul_assoc]

end RenumLift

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B B' B₁ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

/-- **Lemma 15.57, the passage of one bundle through another is natural for the lifted maps of `𝔉₀`**: for a map
`f : X → X₁` of `𝔉₀` between bundles, with its lift `f̲` over `𝒪`, `R̲_{X₁,Y} (f̲ ⊗ 1) = (1 ⊗ f̲) R̲_{X,Y}`. -/
theorem bundleCross_natural (lxfer : LocalToFine D period M.X hl hr) {f : Matrix B₁.X.Xo B.X.Xo ℂ}
    (hf : F0Map B.X B₁.X f) (fl : Matrix B₁.L B.L ℂ) (hfl : IsLiftOf B.base B₁.base f fl) :
    bundleCrossB M xfer roots conj keep positive d B₁ B' * (fl ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) =
      ((1 : Matrix B'.L B'.L ℂ) ⊗ₖ fl) * bundleCrossB M xfer roots conj keep positive d B B' := by
  have hd := (longer_lists M xfer roots conj keep positive d bundleSort bundleSort hpc B.X B.i B.hi B.hii).2.2.2.1
    B₁.X B₁.i B₁.hi B₁.hii f hf
  have he : fl = B₁.iᴴ * (f ⊗ₖ (1 : Matrix (((shoreFamily M).Tup bundleSort × strType q [false]) ×
      ((shoreFamily M).Tup bundleSort × strType q [true])) (((shoreFamily M).Tup bundleSort × strType q [false]) ×
      ((shoreFamily M).Tup bundleSort × strType q [true])) ℂ)) * B.i :=
    isLiftOf_unique hpc hfl hd.1
  have hF : IsLiftOf B.first B₁.first f
      (fl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)) := by
    rw [he]; exact hd.2
  have hι := kron_one_mul_pairOnesIns (F := shoreFamily M) bundleSort fl
  refine bundleCrossB_natural M xfer roots conj keep positive d B B' lxfer B₁ hf fl _ hF ?_ ?_
  · unfold pairIsoL
    rw [bundlePairIso_eq_balance (B := B₁) (B' := B'), bundlePairIso_eq_balance (B := B) (B' := B')]
    exact pairJ_ones_natural_left (F := shoreFamily M) bundleSort4 bundleSort (r := B.first.Λ.bim.r)
      (r₁ := B₁.first.Λ.bim.r) B'.second.Λ.bim.l
      (fl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)) fl
      (fun η => (hF.1 η).2) hι (pairOnesIns bundleSort B'.L : Matrix B'.second.Λ.L B'.L ℂ)
  · unfold pairIsoSwapL
    rw [bundlePairIso_swap_eq_balance (B := B) (B' := B'), bundlePairIso_swap_eq_balance (B := B₁) (B' := B')]
    exact pairJ_ones_natural_right (F := shoreFamily M) bundleSort4 bundleSort B'.second.Λ.bim.r
      (l := B.first.Λ.bim.l) (l₁ := B₁.first.Λ.bim.l)
      (fl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)) fl
      (fun η => (hF.1 η).1) hι (pairOnesIns bundleSort B'.L : Matrix B'.second.Λ.L B'.L ℂ)

/-- **Lemma 15.57, the passage of one bundle through another is natural in the second argument**: for a map
`g : Y → Y₁` of `𝔉₀` between bundles, with its lift `g̲` over `𝒪`, `R̲_{X,Y₁} (1 ⊗ g̲) = (g̲ ⊗ 1) R̲_{X,Y}`. -/
theorem bundleCross_natural_right (lxfer : LocalToFine D period M.X hl hr) {g : Matrix B₁.X.Xo B'.X.Xo ℂ}
    (hg : F0Map B'.X B₁.X g) (gl : Matrix B₁.L B'.L ℂ) (hgl : IsLiftOf B'.base B₁.base g gl) :
    bundleCrossB M xfer roots conj keep positive d B B₁ * ((1 : Matrix B.L B.L ℂ) ⊗ₖ gl) =
      (gl ⊗ₖ (1 : Matrix B.L B.L ℂ)) * bundleCrossB M xfer roots conj keep positive d B B' := by
  have hd := (longer_lists M xfer roots conj keep positive d bundleSort bundleSort hpc B'.X B'.i B'.hi B'.hii).2.2.2.1
    B₁.X B₁.i B₁.hi B₁.hii g hg
  have he : gl = B₁.iᴴ * (g ⊗ₖ (1 : Matrix (((shoreFamily M).Tup bundleSort × strType q [false]) ×
      ((shoreFamily M).Tup bundleSort × strType q [true])) (((shoreFamily M).Tup bundleSort × strType q [false]) ×
      ((shoreFamily M).Tup bundleSort × strType q [true])) ℂ)) * B'.i :=
    isLiftOf_unique hpc hgl hd.1
  have hG1 : IsLiftOf B'.first B₁.first g
      (gl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)) := by
    rw [he]; exact hd.2
  have hG : IsLiftOf B'.second B₁.second g
      (gl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)) :=
    isLiftOf_renumber _ _ _ _ B'.first B₁.first hG1
  have hι := kron_one_mul_pairOnesIns (F := shoreFamily M) bundleSort gl
  have hR := Corner.stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := Corner.colCut_capConcat_place M xfer roots conj keep positive
  have hex := Corner.bothSides_lifts_exist M xfer roots conj keep positive d hR hC (pairPlace₂ M hpc)
  have hrd := Corner.bothSides_stringReadout M xfer roots conj keep positive d (pairPlace₂ M hpc) hex.2
  have hnat := (Corner.bothSides_liftNatural_yb M xfer roots conj keep positive d hR hC lxfer (pairPlace₂ M hpc)
    (pairPlace₁ M hpc) B'.second B₁.second B.first).2.1 (pairPlace₂ M hpc) (pairPlace₁ M hpc) hrd g
    (gl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ))
    ((F0Map.reindex_iff _).2 ((F0Map.reindex_iff _).2 hg)) hG
  obtain ⟨-, -, hr⟩ := bundleCrossL_hyps M xfer roots conj keep positive d B B' lxfer
  obtain ⟨hn, -⟩ := bundlePairIso_spec M xfer roots conj keep positive d B₁ B
  refine compress_natural_right _ _ _ _ _ _
    (gl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)) gl ?_ ?_ hnat hr hn
  · unfold pairIsoL
    rw [bundlePairIso_eq_balance (B := B) (B' := B'), bundlePairIso_eq_balance (B := B) (B' := B₁)]
    exact pairJ_ones_natural_right (F := shoreFamily M) bundleSort4 bundleSort B.first.Λ.bim.r
      (l := B'.second.Λ.bim.l) (l₁ := B₁.second.Λ.bim.l)
      (gl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)) gl
      (fun η => (hG.1 η).1) hι (pairOnesIns bundleSort B.L : Matrix B.first.Λ.L B.L ℂ)
  · unfold pairIsoSwapL
    rw [bundlePairIso_swap_eq_balance (B := B) (B' := B₁), bundlePairIso_swap_eq_balance (B := B) (B' := B')]
    exact pairJ_ones_natural_left (F := shoreFamily M) bundleSort4 bundleSort (r := B'.second.Λ.bim.r)
      (r₁ := B₁.second.Λ.bim.r) B.first.Λ.bim.l
      (gl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)) gl
      (fun η => (hG.1 η).2) hι (pairOnesIns bundleSort B.L : Matrix B.first.Λ.L B.L ℂ)

end SymPlGH.Paper.Section15Steps
