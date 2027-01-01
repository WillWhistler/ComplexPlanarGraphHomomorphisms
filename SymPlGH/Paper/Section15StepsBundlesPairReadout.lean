module

public import SymPlGH.Paper.Section15StepsBundlesRenumberLift
public import SymPlGH.Paper.Section15StepsBundlesBraidFine
public import SymPlGH.Paper.Section15StepsLiftsStringReadoutLifts
public import SymPlGH.Paper.Section15StepsBundlesBraidGradeZero

/-!
# Section 15.11, Lemmas 15.57 and 15.59: the readouts of the strings at the renumbered place

A renumbering `β : 𝒩_A → 𝒩_B` of the lists (`ListIso`, `ListPassNatural`) with `β p_A = p_B` carries the readouts of
the strings at `p_A` (Lemma 15.46) to those at `p_B`: with `W = β ⊗ 1` on every `𝒩 ⊗ S`,
`J_B (W ⊗ 1 ⊗ W) = W J_A` (`stringJ_renum`), the cap, the letters, the splitter and the juxtaposition being carried
one by one. With the encodings of the lifts carried in the same way, the realisation of the lift renumbered is the
realisation of the lift, renumbered: `ρ_B = W ρ_A` (`realOf_renumber`). Hence the passage of one lift through another
does not change when both are renumbered (proof of Lemma 15.57: the two bundles pass each other symmetrically).

* `juxtSplit_renum`, `hostSplitter_renum_of`: the splitter of a juxtaposition, generically;
* `strConcatTo_renum`, `strConcatTo_adj_renum`, `capVec_renum`, `stringHostPass_renum`, `hostSplitter_renum`;
* `capRow_renum`, `jmath_renum`, `letterReadout_renum`, `letterString_renum`, `juxtMat_renum`, `stringJ_renum`;
* `liftEncoding_renumber`, `realOf_renumber`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {Hh Mm Hh' Mm' W W₁ W₂ : Type} [Fintype Hh] [DecidableEq Hh] [Fintype Mm] [DecidableEq Mm]
  [Fintype Hh'] [DecidableEq Hh'] [Fintype Mm'] [DecidableEq Mm'] [Fintype W] [DecidableEq W] [Fintype W₁]
  [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]

/-- **The splitter of a juxtaposition is carried by maps of the legs** `Lh`, `Lm`, when the splitter `F` of the second
string is. -/
theorem juxtSplit_renum (F₂ : Matrix (Mm × (Hh × (W₂ × Mm))) (W₂ × Mm) ℂ)
    (F₂' : Matrix (Mm' × (Hh' × (W₂ × Mm'))) (W₂ × Mm') ℂ) (e : W ≃ W₁ × W₂) (Lh : Matrix Hh' Hh ℂ)
    (Lm : Matrix Mm' Mm ℂ)
    (hF : F₂' * ((1 : Matrix W₂ W₂ ℂ) ⊗ₖ Lm) = (Lm ⊗ₖ (Lh ⊗ₖ ((1 : Matrix W₂ W₂ ℂ) ⊗ₖ Lm))) * F₂) :
    juxtSplit F₂' e * (Lh ⊗ₖ ((1 : Matrix W W ℂ) ⊗ₖ Lm)) =
      ((Lh ⊗ₖ ((1 : Matrix W₁ W₁ ℂ) ⊗ₖ Lm)) ⊗ₖ (Lh ⊗ₖ ((1 : Matrix W₂ W₂ ℂ) ⊗ₖ Lm))) * juxtSplit F₂ e := by
  ext ⟨⟨h₁, w₁, m₀⟩, ⟨h₂, w₂, m₂⟩⟩ ⟨h, w, m⟩
  have k := congrFun (congrFun hF (m₀, (h₂, (w₂, m₂)))) ((e w).2, m)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at k
  simp only [juxtSplit, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  split_ifs
  · rw [show (∑ x, F₂' (m₀, h₂, w₂, m₂) ((e w).2, x) * (Lh h₁ h * Lm x m)) =
        Lh h₁ h * ∑ x, F₂' (m₀, h₂, w₂, m₂) ((e w).2, x) * Lm x m by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x2 _ => ?_
    ring
  · rfl

end Generic

section SplitGeneric

variable {Hh Mm Hh' Mm' W : Type} [Fintype Hh] [DecidableEq Hh] [Fintype Mm] [DecidableEq Mm]
  [Fintype Hh'] [DecidableEq Hh'] [Fintype Mm'] [DecidableEq Mm'] [Fintype W] [DecidableEq W]

theorem pair_sum4_swap {A B C E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype E] (f : A → B → C → E → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ c, ∑ e, ∑ a, ∑ b, f a b c e := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ p : (A × B) × (C × E), f p.1.1 p.1.2 p.2.1 p.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ c, ∑ e, ∑ a, ∑ b, f a b c e = ∑ p : (C × E) × (A × B), f p.2.1 p.2.2 p.1.1 p.1.2 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun _ => rfl)

/-- The splitter built from a vector `Ω` of `H ⊗ M` and a passage of a string through the host. -/
def splitOf (cap : Hh × Mm → ℂ) (SH : Matrix ((Mm × Hh) × W) (W × (Mm × Hh)) ℂ) :
    Matrix (Mm × (Hh × (W × Mm))) (W × Mm) ℂ :=
  Matrix.of fun o i => ∑ h, cap (h, o.2.2.2) * SH ((o.1, o.2.1), o.2.2.1) (i.1, (i.2, h))

/-- **The splitter is carried by maps of the legs** when `Ω` and the passage through the host are. -/
theorem splitOf_renum (capA : Hh × Mm → ℂ) (capB : Hh' × Mm' → ℂ) (SHA : Matrix ((Mm × Hh) × W) (W × (Mm × Hh)) ℂ)
    (SHB : Matrix ((Mm' × Hh') × W) (W × (Mm' × Hh')) ℂ) (Wh : Matrix Hh' Hh ℂ) (Wm : Matrix Mm' Mm ℂ)
    (hcap : capB = (Wh ⊗ₖ Wm) *ᵥ capA)
    (hSH : SHB * ((1 : Matrix W W ℂ) ⊗ₖ (Wm ⊗ₖ Wh)) = ((Wm ⊗ₖ Wh) ⊗ₖ (1 : Matrix W W ℂ)) * SHA) :
    splitOf capB SHB * ((1 : Matrix W W ℂ) ⊗ₖ Wm) =
      (Wm ⊗ₖ (Wh ⊗ₖ ((1 : Matrix W W ℂ) ⊗ₖ Wm))) * splitOf capA SHA := by
  ext ⟨o1, o2, o3, o4⟩ ⟨i1, i2⟩
  have k : ∀ h', ∑ m, ∑ h, SHB ((o1, o2), o3) (i1, (m, h)) * Wm m i2 * Wh h h' =
      ∑ o1', ∑ o2', Wm o1 o1' * Wh o2 o2' * SHA ((o1', o2'), o3) (i1, (i2, h')) := by
    intro h'
    have e := congrFun (congrFun hSH ((o1, o2), o3)) (i1, (i2, h'))
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
      mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at e
    rw [← e]
    refine Finset.sum_congr rfl fun m _ => ?_
    refine Finset.sum_congr rfl fun h _ => ?_
    ring
  simp only [splitOf, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, hcap, Matrix.mulVec, dotProduct, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [pair_sum4_swap]
  have e2 : ∀ (o1' : Mm) (o2' : Hh), ∑ m', ∑ h', Wm o1 o1' * (Wh o2 o2' * Wm o4 m') *
      (capA (h', m') * SHA ((o1', o2'), o3) (i1, (i2, h'))) =
      ∑ h', ∑ m', Wm o1 o1' * (Wh o2 o2' * Wm o4 m') * (capA (h', m') * SHA ((o1', o2'), o3) (i1, (i2, h'))) :=
    fun _ _ => Finset.sum_comm
  simp only [e2]
  conv_rhs => rw [pair_sum4_swap]
  refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun m' _ => ?_
  rw [show (∑ a, ∑ b, Wh b h' * Wm o4 m' * capA (h', m') * SHB ((o1, o2), o3) (i1, (a, b)) * Wm a i2) =
      Wm o4 m' * capA (h', m') * ∑ m, ∑ h, SHB ((o1, o2), o3) (i1, (m, h)) * Wm m i2 * Wh h h' by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    refine Finset.sum_congr rfl fun h _ => ?_
    ring, k h', Finset.mul_sum]
  refine Finset.sum_congr rfl fun o1' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun o2' _ => ?_
  ring

end SplitGeneric

section EncGeneric

variable {Hh Mm Hh' Mm' Xo L : Type} [Fintype Hh] [DecidableEq Hh] [Fintype Mm] [DecidableEq Mm]
  [Fintype Hh'] [DecidableEq Hh'] [Fintype Mm'] [DecidableEq Mm'] [Fintype Xo] [DecidableEq Xo] [Fintype L]
  [DecidableEq L]

theorem sum5_perm {A B C E G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype E] [Fintype G]
    (f : A → B → C → E → G → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ e, ∑ g, f a b c e g = ∑ e, ∑ c, ∑ g, ∑ b, ∑ a, f a b c e g := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ e, ∑ g, f a b c e g = ∑ p : A × B × C × E × G, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ e, ∑ c, ∑ g, ∑ b, ∑ a, f a b c e g = ∑ p : E × C × G × B × A, f p.2.2.2.2 p.2.2.2.1 p.2.1 p.1 p.2.2.1 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2.1, p.2.2.1, p.2.2.2.2, p.2.1, p.1)
      invFun := fun p => (p.2.2.2.2, p.2.2.2.1, p.2.1, p.1, p.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- The encoding built from a vector `Ω` of `H ⊗ M` and the adjoint of `φ`. -/
def encOf (cap : Hh × Mm → ℂ) (Φ : Matrix (Xo × Mm) (Mm × L) ℂ) : Matrix (Hh × (Xo × Mm)) L ℂ :=
  Matrix.of fun a x => ∑ m, cap (a.1, m) * Φ (a.2.1, a.2.2) (m, x)

/-- **The encoding is carried by unitary maps of the legs.** -/
theorem encOf_renum (capA : Hh × Mm → ℂ) (capB : Hh' × Mm' → ℂ) (ΦA : Matrix (Xo × Mm) (Mm × L) ℂ)
    (ΦB : Matrix (Xo × Mm') (Mm' × L) ℂ) (Wh : Matrix Hh' Hh ℂ) (Wm : Matrix Mm' Mm ℂ) (hW : Wmᴴ * Wm = 1)
    (hcap : capB = (Wh ⊗ₖ Wm) *ᵥ capA)
    (hΦ : ΦB = ((1 : Matrix Xo Xo ℂ) ⊗ₖ Wm) * ΦA * (Wmᴴ ⊗ₖ (1 : Matrix L L ℂ))) :
    encOf capB ΦB = (Wh ⊗ₖ ((1 : Matrix Xo Xo ℂ) ⊗ₖ Wm)) * encOf capA ΦA := by
  ext ⟨h, xo, g⟩ x
  have hd : ∀ m' m'' : Mm, ∑ m, star (Wm m m') * Wm m m'' = if m' = m'' then 1 else 0 := by
    intro m' m''
    have e := congrFun (congrFun hW m') m''
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at e
    exact e
  subst hcap hΦ
  simp only [encOf, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [sum5_perm]
  refine Finset.sum_congr rfl fun h' _ => ?_
  refine Finset.sum_congr rfl fun g' _ => ?_
  have e : ∀ m'' m' : Mm, ∑ m, Wh h h' * Wm m m'' * capA (h', m'') * (Wm g g' * ΦA (xo, g') (m', x) * star (Wm m m')) =
      Wh h h' * Wm g g' * (capA (h', m'') * ΦA (xo, g') (m', x)) * (if m' = m'' then 1 else 0) := by
    intro m'' m'
    rw [← hd m' m'', Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end EncGeneric

section Concat

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} {sA sB : Fin N → Bool} {β : Matrix (F.Tup sB) (F.Tup sA) ℂ} (hβ : ListIso β)

include hβ in
/-- **The concatenation onto a string `U = S S'` is carried by `β`.** -/
theorem strConcatTo_renum (S S' U : List Bool) (h : S ++ S' = U) (hS : RenumPasses β (K.strCarrier S)) :
    strConcatTo K sB S S' U h * (renumW β (strType q S) ⊗ₖ renumW β (strType q S')) =
      renumW β (strType q U) * strConcatTo K sA S S' U h := by
  subst h
  exact strConcat_renum K hβ S S' hS

include hβ in
/-- **The adjoint of the concatenation is carried by `β`.** -/
theorem strConcatTo_adj_renum (S S' U : List Bool) (h : S ++ S' = U) (hS : RenumPasses β (K.strCarrier S)) :
    (strConcatTo K sB S S' U h)ᴴ * renumW β (strType q U) =
      (renumW β (strType q S) ⊗ₖ renumW β (strType q S')) * (strConcatTo K sA S S' U h)ᴴ := by
  have e := congrArg Matrix.conjTranspose (strConcatTo_renum K hβ S S' U h hS)
  rw [conjTranspose_mul, conjTranspose_mul] at e
  have hWW : (renumW β (strType q S) ⊗ₖ renumW β (strType q S')) *
      (renumW β (strType q S) ⊗ₖ renumW β (strType q S'))ᴴ = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, renumW_coiso hβ, renumW_coiso hβ, one_kronecker_one]
  calc (strConcatTo K sB S S' U h)ᴴ * renumW β (strType q U)
      = (renumW β (strType q S) ⊗ₖ renumW β (strType q S')) *
          ((renumW β (strType q S) ⊗ₖ renumW β (strType q S'))ᴴ * (strConcatTo K sB S S' U h)ᴴ) *
          renumW β (strType q U) := by rw [← Matrix.mul_assoc, hWW, Matrix.one_mul]
    _ = (renumW β (strType q S) ⊗ₖ renumW β (strType q S')) * (strConcatTo K sA S S' U h)ᴴ *
          ((renumW β (strType q U))ᴴ * renumW β (strType q U)) := by rw [e]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [renumW_iso hβ, Matrix.mul_one]

end Concat

section Shore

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

namespace Corner

variable {N : ℕ} {sA sB : Fin (N + 1) → Bool} {β : Matrix ((shoreFamily M).Tup sB) ((shoreFamily M).Tup sA) ℂ}
  (hβ : ListIso β) (hn : ListPassNatural β) {pA : (shoreFamily M).Tup sA → ℂ} {pB : (shoreFamily M).Tup sB → ℂ}
  (hpA : IsPlace M sA pA) (hpB : IsPlace M sB pB) (hplace : β *ᵥ pA = pB)

local notation "WW" T => renumW β (strType q T)

include hn in
theorem strPasses_renum (T : List Bool) : RenumPasses β ((shoreKindCharts M).strCarrier T) :=
  ListPassNatural.strPassage hn (shoreKindCharts M) T

include hβ hn hplace in
/-- **The vector `Ω = ev^*(𝟙)` at the renumbered place.** -/
theorem capVec_renum :
    capVec M sB pB = (renumW β (strType q [false]) ⊗ₖ renumW β (strType q [true])) *ᵥ capVec M sA pA := by
  subst hplace
  have h := legCap_renum (shoreKindCharts M) hβ (strPasses_renum M hn) pA
  have hWW : (renumW β (strType q [false]) ⊗ₖ renumW β (strType q [true])) *
      (renumW β (strType q [false]) ⊗ₖ renumW β (strType q [true]))ᴴ = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, renumW_coiso hβ, renumW_coiso hβ, one_kronecker_one]
  have h2 : legCap (shoreKindCharts M) sB (β *ᵥ pA) = β * legCap (shoreKindCharts M) sA pA *
      (renumW β (strType q [false]) ⊗ₖ renumW β (strType q [true]))ᴴ := by
    rw [← h, Matrix.mul_assoc, hWW, Matrix.mul_one]
  unfold capVec
  rw [h2, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ListIso.unit_symm hβ]

include hβ hn hplace in
/-- **The passage of a string of fine classes through the host, at the renumbered place.** -/
theorem stringHostPass_renum (L : List FineLetter) :
    stringHostPass (fun T => bothSidesFP M xfer roots conj keep positive d sB hpB (padded T)) L *
        ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ
          (renumW β (strType q [true]) ⊗ₖ renumW β (strType q [false]))) =
      ((renumW β (strType q [true]) ⊗ₖ renumW β (strType q [false])) ⊗ₖ
          (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *
        stringHostPass (fun T => bothSidesFP M xfer roots conj keep positive d sA hpA (padded T)) L := by
  have hs := stringThrough_listIso M xfer roots conj keep positive d hβ hn hpA hpB hplace [] L
  unfold CommutesPass at hs
  have hc := strConcatTo_renum (shoreKindCharts M) hβ [true] [false] (padded []) rfl (strPasses_renum M hn [true])
  have hca := strConcatTo_adj_renum (shoreKindCharts M) hβ [true] [false] (padded []) rfl
    (strPasses_renum M hn [true])
  unfold stringHostPass
  rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hc, ← Matrix.mul_one (1 : Matrix (stringWire d L) _ ℂ),
    mul_kronecker_mul, Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (stringThrough _ _ _ _ _ _ _),
    show renumW β (strType q (padded [])) = β ⊗ₖ (1 : Matrix (strType q (padded [])) (strType q (padded [])) ℂ)
      from rfl, hs, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one,
    show (β ⊗ₖ (1 : Matrix (strType q (padded [])) (strType q (padded [])) ℂ)) = renumW β (strType q (padded []))
      from rfl, hca, ← Matrix.one_mul (1 : Matrix (stringWire d L) _ ℂ), mul_kronecker_mul, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

include hβ hn hplace in
/-- **The splitter at the renumbered place.** -/
theorem hostSplitter_renum (L : List FineLetter) :
    hostSplitter (fun T => bothSidesFP M xfer roots conj keep positive d sB hpB (padded T)) L *
        ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ renumW β (strType q [true])) =
      (renumW β (strType q [true]) ⊗ₖ (renumW β (strType q [false]) ⊗ₖ
        ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ renumW β (strType q [true])))) *
        hostSplitter (fun T => bothSidesFP M xfer roots conj keep positive d sA hpA (padded T)) L :=
  splitOf_renum _ _ _ _ _ _ (capVec_renum M hβ hn hplace)
    (stringHostPass_renum M xfer roots conj keep positive d hβ hn hpA hpB hplace L)

/-- The legs `H` and `M` of a readout renumbered: `W ⊗ 1 ⊗ W` on `H ⊗ W ⊗ M`. -/
abbrev legsRenum (L : List FineLetter) :
    Matrix (((shoreFamily M).Tup sB × strType q [false]) × (stringWire d L × ((shoreFamily M).Tup sB × strType q [true])))
      (((shoreFamily M).Tup sA × strType q [false]) × (stringWire d L × ((shoreFamily M).Tup sA × strType q [true]))) ℂ :=
  renumW β (strType q [false]) ⊗ₖ ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ renumW β (strType q [true]))

include hβ hn hplace in
/-- **The product of two readouts after the splitter, at the renumbered place**, when the two readouts are carried. -/
theorem juxtMat_renum (L₁ L₂ : List FineLetter)
    (J₁ : Matrix ((shoreFamily M).Tup sA × strType q (realPow (wordLen L₁)))
      (((shoreFamily M).Tup sA × strType q [false]) × (stringWire d L₁ × ((shoreFamily M).Tup sA × strType q [true]))) ℂ)
    (J₂ : Matrix ((shoreFamily M).Tup sA × strType q (realPow (wordLen L₂)))
      (((shoreFamily M).Tup sA × strType q [false]) × (stringWire d L₂ × ((shoreFamily M).Tup sA × strType q [true]))) ℂ)
    (J₁' : Matrix ((shoreFamily M).Tup sB × strType q (realPow (wordLen L₁)))
      (((shoreFamily M).Tup sB × strType q [false]) × (stringWire d L₁ × ((shoreFamily M).Tup sB × strType q [true]))) ℂ)
    (J₂' : Matrix ((shoreFamily M).Tup sB × strType q (realPow (wordLen L₂)))
      (((shoreFamily M).Tup sB × strType q [false]) × (stringWire d L₂ × ((shoreFamily M).Tup sB × strType q [true]))) ℂ)
    (h₁ : J₁' * legsRenum M (β := β) d L₁ = renumW β (strType q (realPow (wordLen L₁))) * J₁)
    (h₂ : J₂' * legsRenum M (β := β) d L₂ = renumW β (strType q (realPow (wordLen L₂))) * J₂) :
    juxtMat M d sB pB (fun T => bothSidesFP M xfer roots conj keep positive d sB hpB (padded T)) L₁ L₂ J₁' J₂' *
        legsRenum M (β := β) d (L₁ ++ L₂) =
      renumW β (strType q (realPow (wordLen (L₁ ++ L₂)))) *
        juxtMat M d sA pA (fun T => bothSidesFP M xfer roots conj keep positive d sA hpA (padded T)) L₁ L₂ J₁ J₂ := by
  have hA := readout_juxt_eq
    (juxtMat M d sA pA (fun T => bothSidesFP M xfer roots conj keep positive d sA hpA (padded T)) L₁ L₂ J₁ J₂)
    (strConcatTo (shoreKindCharts M) sA (realPow (wordLen L₁)) (realPow (wordLen L₂)) (realPow (wordLen (L₁ ++ L₂)))
      (by rw [realPow_append, wordLen, wordLen, wordLen, List.length_append]))
    J₁ J₂ (hostSplitter (fun T => bothSidesFP M xfer roots conj keep positive d sA hpA (padded T)) L₂)
    (stringAppendEquiv d L₁ L₂) (fun z h w m => rfl)
  have hB := readout_juxt_eq
    (juxtMat M d sB pB (fun T => bothSidesFP M xfer roots conj keep positive d sB hpB (padded T)) L₁ L₂ J₁' J₂')
    (strConcatTo (shoreKindCharts M) sB (realPow (wordLen L₁)) (realPow (wordLen L₂)) (realPow (wordLen (L₁ ++ L₂)))
      (by rw [realPow_append, wordLen, wordLen, wordLen, List.length_append]))
    J₁' J₂' (hostSplitter (fun T => bothSidesFP M xfer roots conj keep positive d sB hpB (padded T)) L₂)
    (stringAppendEquiv d L₁ L₂) (fun z h w m => rfl)
  have hs := juxtSplit_renum
    (hostSplitter (fun T => bothSidesFP M xfer roots conj keep positive d sA hpA (padded T)) L₂)
    (hostSplitter (fun T => bothSidesFP M xfer roots conj keep positive d sB hpB (padded T)) L₂)
    (stringAppendEquiv d L₁ L₂) (renumW β (strType q [false])) (renumW β (strType q [true]))
    (hostSplitter_renum M xfer roots conj keep positive d hβ hn hpA hpB hplace L₂)
  have hc := strConcatTo_renum (shoreKindCharts M) hβ (realPow (wordLen L₁)) (realPow (wordLen L₂))
    (realPow (wordLen (L₁ ++ L₂))) (by rw [realPow_append, wordLen, wordLen, wordLen, List.length_append])
    (strPasses_renum M hn _)
  rw [hB, hA, legsRenum, Matrix.mul_assoc, Matrix.mul_assoc, hs, ← Matrix.mul_assoc (J₁' ⊗ₖ J₂'),
    ← mul_kronecker_mul]
  rw [show J₁' * (renumW β (strType q [false]) ⊗ₖ ((1 : Matrix (stringWire d L₁) _ ℂ) ⊗ₖ renumW β (strType q [true])))
    = renumW β (strType q (realPow (wordLen L₁))) * J₁ from h₁,
    show J₂' * (renumW β (strType q [false]) ⊗ₖ ((1 : Matrix (stringWire d L₂) _ ℂ) ⊗ₖ renumW β (strType q [true])))
    = renumW β (strType q (realPow (wordLen L₂))) * J₂ from h₂, mul_kronecker_mul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hc]
  simp only [Matrix.mul_assoc]

include hβ hn hplace in
/-- **The readout of the empty string at the renumbered place.** -/
theorem capRow_renum (lam : ℂ) :
    capRow M d sB pB lam * legsRenum M (β := β) d [] =
      renumW β (strType q (realPow (wordLen ([] : List FineLetter)))) * capRow M d sA pA lam := by
  subst hplace
  have h := legCap_renum (shoreKindCharts M) hβ (strPasses_renum M hn) pA
  ext ⟨z, u⟩ ⟨hh, u0, mm⟩
  have k := congrFun (congrFun h z) (hh, mm)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at k
  simp only [capRow, legsRenum, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [show (∑ j, β z j * (lam⁻¹ * legCap (shoreKindCharts M) sA pA j (hh, mm))) =
      lam⁻¹ * ∑ j, β z j * legCap (shoreKindCharts M) sA pA j (hh, mm) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, ← k, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Finset.mul_sum, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro x1 _
  ring

include hβ hn hplace in
/-- **The action of a letter on the leg, at the renumbered place**: `ȷ_B = W ȷ_A`. -/
theorem jmath_renum (l : FineLetter) :
    jmath M d sB pB l = renumW β (strType q [true, false]) * jmath M d sA pA l := by
  have hr := returning_listIso hβ hn (shoreKindCharts M) hplace [true, false]
  have hU : renumW β (strType q [true, false]) *
      (Matrix.of fun (z : (shoreFamily M).Tup sA × strType q [true, false]) (φ : fineWire d l.1) =>
        (shoreFamily M).frameUnit sA z.1 * jmathVec M d l φ z.2) =
      Matrix.of fun (z : (shoreFamily M).Tup sB × strType q [true, false]) (φ : fineWire d l.1) =>
        (shoreFamily M).frameUnit sB z.1 * jmathVec M d l φ z.2 := by
    ext ⟨g, t⟩ φ
    rw [← hβ.unit]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  unfold jmath
  rw [← Matrix.mul_assoc, show renumW β (strType q [true, false]) = β ⊗ₖ (1 : Matrix (strType q [true, false])
    (strType q [true, false]) ℂ) from rfl, hr, Matrix.mul_assoc]
  congr 1
  exact hU.symm

include hβ hn hplace in
/-- **The readout of a letter at the renumbered place**: `J_B (W ⊗ 1 ⊗ W) = W J_A`. -/
theorem letterReadout_renum (l : FineLetter) :
    letterReadout M d sB pB l * (renumW β (strType q [false]) ⊗ₖ
        ((1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) ⊗ₖ renumW β (strType q [true]))) =
      renumW β (strType q realString) * letterReadout M d sA pA l := by
  have hj := jmath_renum M d hβ hn hplace l
  have h2 := strConcatTo_renum (shoreKindCharts M) hβ [false] [true, false] [false, true, false] rfl
    (strPasses_renum M hn [false])
  have h1 := strConcatTo_renum (shoreKindCharts M) hβ [false, true, false] [true] realString rfl
    (strPasses_renum M hn [false, true, false])
  have hXB : (strConcatTo (shoreKindCharts M) sB [false, true, false] [true] realString rfl *
      ((strConcatTo (shoreKindCharts M) sB [false] [true, false] [false, true, false] rfl *
        ((1 : Matrix ((shoreFamily M).Tup sB × strType q [false]) ((shoreFamily M).Tup sB × strType q [false]) ℂ) ⊗ₖ
          jmath M d sB pB l)) ⊗ₖ
        (1 : Matrix ((shoreFamily M).Tup sB × strType q [true]) ((shoreFamily M).Tup sB × strType q [true]) ℂ))) *
      ((renumW β (strType q [false]) ⊗ₖ (1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ)) ⊗ₖ
        renumW β (strType q [true])) =
      renumW β (strType q realString) *
        (strConcatTo (shoreKindCharts M) sA [false, true, false] [true] realString rfl *
          ((strConcatTo (shoreKindCharts M) sA [false] [true, false] [false, true, false] rfl *
            ((1 : Matrix ((shoreFamily M).Tup sA × strType q [false]) ((shoreFamily M).Tup sA × strType q [false]) ℂ) ⊗ₖ
              jmath M d sA pA l)) ⊗ₖ
            (1 : Matrix ((shoreFamily M).Tup sA × strType q [true]) ((shoreFamily M).Tup sA × strType q [true]) ℂ))) := by
    have s1 : ((1 : Matrix ((shoreFamily M).Tup sB × strType q [false]) ((shoreFamily M).Tup sB × strType q [false]) ℂ) ⊗ₖ
        jmath M d sB pB l) * (renumW β (strType q [false]) ⊗ₖ (1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ)) =
        (renumW β (strType q [false]) ⊗ₖ renumW β (strType q [true, false])) *
          ((1 : Matrix ((shoreFamily M).Tup sA × strType q [false]) ((shoreFamily M).Tup sA × strType q [false]) ℂ) ⊗ₖ
            jmath M d sA pA l) := by
      rw [hj, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
    have s2 : ∀ Y : Matrix ((shoreFamily M).Tup sA × strType q [false, true, false])
        (((shoreFamily M).Tup sA × strType q [false]) × fineWire d l.1) ℂ,
        (renumW β (strType q [false, true, false]) * Y) ⊗ₖ renumW β (strType q [true]) =
          (renumW β (strType q [false, true, false]) ⊗ₖ renumW β (strType q [true])) *
            (Y ⊗ₖ (1 : Matrix ((shoreFamily M).Tup sA × strType q [true]) ((shoreFamily M).Tup sA × strType q [true]) ℂ)) := by
      intro Y
      rw [← mul_kronecker_mul, Matrix.mul_one]
    rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc, s1, ← Matrix.mul_assoc, h2,
      Matrix.mul_assoc, s2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]
  unfold letterReadout
  rw [kron_kron_assoc', ← Matrix.submatrix_mul _ _ _ _ _ (Equiv.bijective _), hXB, mul_submatrix_id]

include hβ hn hplace in
/-- **The readout of the string of one letter at the renumbered place.** -/
theorem letterString_renum (l : FineLetter) :
    letterString M d sB pB l * legsRenum M (β := β) d [l] =
      renumW β (strType q (realPow (wordLen [l]))) * letterString M d sA pA l := by
  have hL := letterReadout_renum M d hβ hn hplace l
  have hW : legsRenum M (β := β) d [l] =
      (renumW β (strType q [false]) ⊗ₖ ((1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) ⊗ₖ
        renumW β (strType q [true]))).submatrix
        (letterIdx M d sB (Xo := stringWire d [l]) l (Equiv.prodPUnit (fineWire d l.1)))
        (letterIdx M d sA (Xo := stringWire d [l]) l (Equiv.prodPUnit (fineWire d l.1))) := by
    ext ⟨h, w, m⟩ ⟨h', w', m'⟩
    have e1 : (1 : Matrix (stringWire d [l]) (stringWire d [l]) ℂ) w w' =
        (1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) (Equiv.prodPUnit (fineWire d l.1) w)
          (Equiv.prodPUnit (fineWire d l.1) w') := by
      rw [Matrix.one_apply, Matrix.one_apply]
      by_cases hw : w = w'
      · subst hw
        simp
      · rw [if_neg hw, if_neg (fun h => hw ((Equiv.prodPUnit (fineWire d l.1)).injective h))]
    simp only [legsRenum, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    rw [e1]
    rfl
  unfold letterString letterReadoutAt
  erw [hW, Matrix.submatrix_mul_equiv, hL, mul_submatrix_id]
  rfl

include hβ hn hplace in
/-- **The readouts of the strings at the renumbered place**: `J_B (W ⊗ 1 ⊗ W) = W J_A`, letter by letter. -/
theorem stringJ_renum (lam : ℂ) : ∀ L : List FineLetter,
    stringJ M d sB pB (fun T => bothSidesFP M xfer roots conj keep positive d sB hpB (padded T)) lam L *
        legsRenum M (β := β) d L =
      renumW β (strType q (realPow (wordLen L))) *
        stringJ M d sA pA (fun T => bothSidesFP M xfer roots conj keep positive d sA hpA (padded T)) lam L
  | [] => capRow_renum M d hβ hn hplace lam
  | [l] => letterString_renum M d hβ hn hplace l
  | l :: l' :: L => by
    rw [stringJ_cons_cons, stringJ_cons_cons]
    exact juxtMat_renum M xfer roots conj keep positive d hβ hn hpA hpB hplace [l] (l' :: L) _ _ _ _
      (letterString_renum M d hβ hn hplace l) (stringJ_renum lam (l' :: L))

include hβ hn in
/-- **The encoding of a lift renumbered** is the encoding of the lift, renumbered on the legs. -/
theorem liftEncoding_renumber {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cXA : ∀ T : List Bool, Matrix (((shoreFamily M).Tup sA × strType q (padded T)) × Xo)
      (Xo × ((shoreFamily M).Tup sA × strType q (padded T))) ℂ}
    {cXB : ∀ T : List Bool, Matrix (((shoreFamily M).Tup sB × strType q (padded T)) × Xo)
      (Xo × ((shoreFamily M).Tup sB × strType q (padded T))) ℂ}
    (hcX : ∀ T, (renumW β (strType q (padded T)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cXA T =
      cXB T * ((1 : Matrix Xo Xo ℂ) ⊗ₖ renumW β (strType q (padded T))))
    (Y : PlaceLift (M := M) (sort := sA) (pc := pA) Xo cXA) :
    liftEncoding (Y.renumber hβ (strPasses_renum M hn) hcX) =
      (renumW β (strType q [false]) ⊗ₖ ((1 : Matrix Xo Xo ℂ) ⊗ₖ renumW β (strType q [true]))) * liftEncoding Y := by
  have hc := capVec_renum M hβ hn (pA := pA) rfl
  have e1 : ∀ Z : PlaceLift (M := M) (sort := sB) (pc := β *ᵥ pA) Xo cXB,
      liftEncoding Z = encOf (capVec M sB (β *ᵥ pA)) (Z.Λ.φ)ᴴ := fun Z => rfl
  have e2 : liftEncoding Y = encOf (capVec M sA pA) (Y.Λ.φ)ᴴ := rfl
  rw [e1, e2]
  refine encOf_renum _ _ _ _ _ _ (renumW_iso hβ) hc ?_
  show (conjLR (renumW β (strType q [true])) (renumW β (strType q [true])) Y.Λ.φ)ᴴ = _
  simp only [conjLR, renumW, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
    conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc]
  rfl

end Corner

namespace Corner

variable {N : ℕ} {sA sB : Fin (N + 1) → Bool} {β : Matrix ((shoreFamily M).Tup sB) ((shoreFamily M).Tup sA) ℂ}
  (hβ : ListIso β) (hn : ListPassNatural β) {pA : (shoreFamily M).Tup sA → ℂ}
  (hpA : IsPlace M sA pA) (hpB : IsPlace M sB (β *ᵥ pA))
  (hreal : ((shoreKindCharts M).listChart sA).Realisable ((shoreKindCharts M).listChart sB) β)
  (hrealH : ((shoreKindCharts M).listChart sB).Realisable ((shoreKindCharts M).listChart sA) βᴴ)

include hβ hn hreal hrealH in
/-- **The realisation read out of the string, for a lift renumbered**: `ρ_B = W ρ_A` (proofs of Lemmas 15.57 and
15.59). -/
theorem realOf_renumber
    (X : GradeZeroRange M d sA pA (fun T => bothSidesFP M xfer roots conj keep positive d sA hpA (padded T)))
    (Y : Lifted X) :
    realOf (placeReadout M d sB (β *ᵥ pA) (bothSidesFP M xfer roots conj keep positive d sB hpB))
        (Y.renumber hβ (strPasses_renum M hn) (fun T => GradeZeroRange.pass_renumber M xfer roots conj keep positive d
          hβ hn hpA hpB rfl hreal hrealH X T) :
          Lifted (GradeZeroRange.renumber M xfer roots conj keep positive d (hpA := hpA) (hpB := hpB) X)) =
      renumW β (strType q (realPow (wordLen X.word))) *
        realOf (placeReadout M d sA pA (bothSidesFP M xfer roots conj keep positive d sA hpA)) Y := by
  have hJ := stringJ_renum M xfer roots conj keep positive d hβ hn hpA hpB rfl
    (((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ) : ℂ) X.word
  unfold realOf
  erw [liftEncoding_renumber M hβ hn]
  have hk : ((1 : Matrix ((shoreFamily M).Tup sB × strType q [false]) ((shoreFamily M).Tup sB × strType q [false]) ℂ) ⊗ₖ
      (X.incl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup sB × strType q [true]) ((shoreFamily M).Tup sB × strType q [true]) ℂ))) *
      (renumW β (strType q [false]) ⊗ₖ ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ renumW β (strType q [true]))) =
      legsRenum M (β := β) d X.word *
        ((1 : Matrix ((shoreFamily M).Tup sA × strType q [false]) ((shoreFamily M).Tup sA × strType q [false]) ℂ) ⊗ₖ
          (X.incl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup sA × strType q [true]) ((shoreFamily M).Tup sA × strType q [true]) ℂ))) := by
    rw [legsRenum, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  have key : stringJ M d sB (β *ᵥ pA) (fun T => bothSidesFP M xfer roots conj keep positive d sB hpB (padded T))
      (((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ) : ℂ) X.word *
      (((1 : Matrix ((shoreFamily M).Tup sB × strType q [false]) ((shoreFamily M).Tup sB × strType q [false]) ℂ) ⊗ₖ
      (X.incl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup sB × strType q [true]) ((shoreFamily M).Tup sB × strType q [true]) ℂ))) *
      ((renumW β (strType q [false]) ⊗ₖ ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ renumW β (strType q [true]))) * liftEncoding Y)) =
      renumW β (strType q (realPow (wordLen X.word))) *
        (stringJ M d sA pA (fun T => bothSidesFP M xfer roots conj keep positive d sA hpA (padded T))
          (((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ) : ℂ) X.word *
          (((1 : Matrix ((shoreFamily M).Tup sA × strType q [false]) ((shoreFamily M).Tup sA × strType q [false]) ℂ) ⊗ₖ
          (X.incl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup sA × strType q [true]) ((shoreFamily M).Tup sA × strType q [true]) ℂ))) *
          liftEncoding Y)) := by
    rw [← Matrix.mul_assoc _ (renumW β (strType q [false]) ⊗ₖ _), hk, Matrix.mul_assoc, ← Matrix.mul_assoc,
      hJ, Matrix.mul_assoc]
  exact (Matrix.mul_assoc _ _ _).trans (key.trans (congrArg _ (Matrix.mul_assoc _ _ _).symm))

end Corner

end Shore

end SymPlGH.Paper.Section15Steps
