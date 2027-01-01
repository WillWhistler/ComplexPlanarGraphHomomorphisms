module

public import SymPlGH.Paper.Section15StepsLiftsJunctions

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.45 (10a): transparent vectors of the passages of strings

* `transparent_successive`: a vector transparent for two passages is transparent for the passage of
  the two wires one after the other.
* `transparent_letterPassDual`: a vector of the range of a passage on the range that is transparent for
  it is transparent for the passage of the dual wire.
* `transparent_stringPass`: a vector transparent for the passages of the fine classes of both sides is
  transparent for the passage of every string of fine classes.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder
open SymPlGH.Evaluation.Odd.Structure

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Transparent

variable {Tw U V : Type} [Fintype Tw] [DecidableEq Tw] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-- **Transparency for two passages one after the other.** -/
theorem transparent_successive {cU : Matrix (Tw × U) (U × Tw) ℂ} {cV : Matrix (Tw × V) (V × Tw) ℂ} {v : Tw → ℂ}
    (hU : Transparent cU v) (hV : Transparent cV v) : Transparent (successiveCablePassage cU cV) v := by
  rintro ⟨a, a'⟩ ⟨b, b'⟩
  rw [passageBlock_successiveCablePassage, ← Matrix.mulVec_mulVec, hV]
  by_cases h' : a' = b'
  · rw [if_pos h', hU]
    by_cases h : a = b <;> simp [h, h']
  · rw [if_neg h', Matrix.mulVec_zero]
    simp [h']

/-- The blocks of the passage of the dual wire are the adjoints of the blocks of the passage. -/
theorem letterPassDual_block (c : Matrix (Tw × U) (U × Tw) ℂ) (a b : U) :
    passageBlock (letterPassDual c) a b = (passageBlock c a b)ᴴ := by
  ext t t'
  rfl

/-- `∑ₖ (B_{k a})^* B_{k b} = δ_{ab} Q` for a passage with `c^* c = 1 ⊗ Q`. -/
theorem sum_block_adjoint_mul {c : Matrix (Tw × U) (U × Tw) ℂ} {Q : Matrix Tw Tw ℂ}
    (h : cᴴ * c = (1 : Matrix U U ℂ) ⊗ₖ Q) (a b : U) :
    ∑ k, (passageBlock c k a)ᴴ * passageBlock c k b = if a = b then Q else 0 := by
  ext t t'
  have e := congrFun (congrFun h (a, t)) (b, t')
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply] at e
  rw [Finset.sum_comm] at e
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock]
  rw [e]
  by_cases hab : a = b <;> simp [hab]

/-- **A transparent vector of the range is transparent for the passage of the dual wire.** -/
theorem transparent_letterPassDual {c : Matrix (Tw × U) (U × Tw) ℂ} {Q : Matrix Tw Tw ℂ} {v : Tw → ℂ}
    (h : cᴴ * c = (1 : Matrix U U ℂ) ⊗ₖ Q) (hQ : Q *ᵥ v = v) (hv : Transparent c v) :
    Transparent (letterPassDual c) v := by
  have hv' : ∀ a b, passageBlock c a b *ᵥ v = if a = b then v else 0 := hv
  intro a b
  rw [letterPassDual_block]
  have hs : ∑ k, (passageBlock c k b)ᴴ *ᵥ (passageBlock c k a *ᵥ v) = (passageBlock c a b)ᴴ *ᵥ v := by
    simp only [hv']
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  have e := congrArg (fun M => M *ᵥ v) (sum_block_adjoint_mul h b a)
  simp only [Matrix.sum_mulVec, ← Matrix.mulVec_mulVec] at e
  rw [← hs, e]
  by_cases hab : a = b
  · subst hab; simp [hQ]
  · simp [hab, Ne.symm hab]

end Transparent


section Strings

open SymPlGH.Evaluation.Odd.Fine SymPlGH.TwoSorted.MarkedRectangularOperator

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  {Tw : Type} [Fintype Tw] [DecidableEq Tw]

/-- **A vector transparent for the passages of the fine classes of both sides is transparent for the
passage of every string of fine classes**, the vector lying in the range of the passages. -/
theorem transparent_stringPass {c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ}
    {Q : Matrix Tw Tw ℂ} {v : Tw → ℂ} (hc : ∀ b, (c b)ᴴ * c b = (1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ Q)
    (hQ : Q *ᵥ v = v) (hv : ∀ b, Transparent (c b) v) : ∀ L : List FineLetter, Transparent (stringPass d c L) v
  | [] => by
    intro a b
    have ha : a = () := rfl
    have hb : b = () := rfl
    subst ha hb
    have e : passageBlock (stringPass d c []) () () = 1 := by
      ext t t'
      simp [stringPass, passageBlock, Matrix.one_apply]
    simp [e]; intro h; exact absurd rfl h
  | l :: L => by
    refine transparent_successive ?_ (transparent_stringPass hc hQ hv L)
    unfold letterPass
    split_ifs
    · exact transparent_letterPassDual (hc l.1) hQ (hv l.1)
    · exact hv l.1

end Strings

section Vectors

variable {Tw D A : Type} [Fintype Tw] [DecidableEq Tw] [Fintype D] [DecidableEq D]

/-- **A transparent vector is carried across**: `c (z ⊗ v) = v ⊗ z` for every `z`. -/
theorem transparent_mul {c : Matrix (Tw × D) (D × Tw) ℂ} {v : Tw → ℂ} (hv : Transparent c v) (Z : Matrix D A ℂ) :
    c * (Matrix.of fun (p : D × Tw) a => Z p.1 a * v p.2) = Matrix.of fun (p : Tw × D) a => v p.1 * Z p.2 a := by
  have hv' : ∀ a b, passageBlock c a b *ᵥ v = if a = b then v else 0 := hv
  ext ⟨t, a'⟩ a
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply]
  have e : ∀ b, ∑ t', c (t, a') (b, t') * (Z b a * v t') = Z b a * (passageBlock c a' b *ᵥ v) t := by
    intro b
    simp only [Matrix.mulVec, dotProduct, passageBlock, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [e, hv']
  rw [Finset.sum_eq_single a']
  · simp [mul_comm]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

end Vectors

section Cut

variable {F : CodeFamily Bool} {N : ℕ} {sort : Fin N → Bool} {L S Xo : Type} [Fintype L] [DecidableEq L]
  [Fintype S] [DecidableEq S] [Fintype Xo] [DecidableEq Xo]

/-- The vector `p_c ⊗ x` of `𝒩 ⊗ X`, as a map from `X`. -/
def cutIns (pc : F.Tup sort → ℂ) : Matrix (F.Tup sort × Xo) Xo ℂ :=
  Matrix.of fun p x => pc p.1 * if p.2 = x then 1 else 0

/-- The coordinate `ξ` of `𝒩 ⊗ X`, as a map onto `X`. -/
def coordSel (ξ : F.Tup sort) : Matrix Xo (F.Tup sort × Xo) ℂ :=
  Matrix.of fun x p => (if p.1 = ξ then 1 else 0) * if p.2 = x then 1 else 0

theorem sum_listLeft_cutIns_coordSel (pc : F.Tup sort → ℂ) :
    ∑ ξ, (listLeft F sort (Pi.single ξ 1) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cutIns pc * coordSel ξ =
      listRight F sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
  ext ⟨g, x⟩ ⟨g', x'⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, cutIns, coordSel, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, listLeft, listRight, leftMulM, rightMulM, Pi.single_apply]
  by_cases hx : x = x'
  · subst hx
    simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  · simp [hx]

/-- **Two maps out of a lift that intertwine the left actions, are unchanged by `l(p_c)`, and agree on the
vectors `W (p_c ⊗ x)`, agree**, where `W` is an isometry from `p_c 𝒩 ⊗ X` onto `l(p_c)` of the lift. -/
theorem eq_of_intertwine_cut (l : (F.Tup sort → ℂ) → Matrix L L ℂ) (aL : (F.Tup sort → ℂ) → Matrix S S ℂ)
    (pc : F.Tup sort → ℂ) (W : Matrix L (F.Tup sort × Xo) ℂ) (hWW : W * Wᴴ = l pc)
    (hWl : ∀ η, W * (listLeft F sort η ⊗ₖ (1 : Matrix Xo Xo ℂ)) = l η * W)
    (hWpc : W * (listRight F sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) = W)
    (Φ₁ Φ₂ : Matrix (S × L) L ℂ) (h₁ : ∀ η, Φ₁ * l η = (aL η ⊗ₖ (1 : Matrix L L ℂ)) * Φ₁)
    (h₂ : ∀ η, Φ₂ * l η = (aL η ⊗ₖ (1 : Matrix L L ℂ)) * Φ₂) (h₁c : Φ₁ * l pc = Φ₁) (h₂c : Φ₂ * l pc = Φ₂)
    (hcut : Φ₁ * W * cutIns (Xo := Xo) pc = Φ₂ * W * cutIns (Xo := Xo) pc) : Φ₁ = Φ₂ := by
  have hW : W = ∑ ξ, l (Pi.single ξ 1) * W * cutIns (Xo := Xo) pc * coordSel (Xo := Xo) ξ := by
    conv_lhs => rw [← hWpc, ← sum_listLeft_cutIns_coordSel pc, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hWl]
  have hΦW : ∀ Φ : Matrix (S × L) L ℂ, (∀ η, Φ * l η = (aL η ⊗ₖ (1 : Matrix L L ℂ)) * Φ) →
      Φ * W = ∑ ξ, (aL (Pi.single ξ 1) ⊗ₖ (1 : Matrix L L ℂ)) * (Φ * W * cutIns (Xo := Xo) pc) * coordSel (Xo := Xo) ξ := by
    intro Φ hΦ
    conv_lhs => rw [hW, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hΦ]
    simp only [Matrix.mul_assoc]
  have e : Φ₁ * W = Φ₂ * W := by rw [hΦW Φ₁ h₁, hΦW Φ₂ h₂, hcut]
  calc Φ₁ = Φ₁ * W * Wᴴ := by rw [Matrix.mul_assoc, hWW, h₁c]
    _ = Φ₂ * W * Wᴴ := by rw [e]
    _ = Φ₂ := by rw [Matrix.mul_assoc, hWW, h₂c]

end Cut

section Shores

open SymPlGH.Evaluation.Odd.Fine

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool}

/-- **A wire that the fine classes pass, with a transparent vector of its range**: the passage of a
string of fine classes carries the vector across. -/
theorem transparent_stringPass_finePasses {d : FineCodeData M.X charts.right charts.left}
    {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {T : List Bool}
    (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) (L : List FineLetter) :
    Transparent (stringPass d (finePassOf W) L) W.seed := by
  refine transparent_stringPass (Q := returning (shoreKindCharts M) sort pc T) ?_ W.seed_mem ?_ L
  · intro b; cases b
    · exact W.onRangeL.1
    · exact W.onRangeR.1
  · intro b; cases b
    · exact W.seed_transparentL
    · exact W.seed_transparentR

end Shores

section Entries

variable {A A' B B' X Y : Type} [Fintype A] [Fintype A'] [Fintype B] [Fintype B'] [Fintype X]
  [DecidableEq A] [DecidableEq A'] [DecidableEq B] [DecidableEq B'] [DecidableEq X]

theorem kron_mul_vecCol (P : Matrix A A' ℂ) (Q : Matrix B B' ℂ) (u : A' → ℂ) (Z : Matrix B' Y ℂ) :
    (P ⊗ₖ Q) * (Matrix.of fun (p : A' × B') (y : Y) => u p.1 * Z p.2 y) =
      Matrix.of fun (p : A × B) (y : Y) => (P *ᵥ u) p.1 * (Q * Z) p.2 y := by
  ext ⟨a, b⟩ y
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem kron_mul_vecCol' (P : Matrix A A' ℂ) (Q : Matrix B B' ℂ) (Z : Matrix A' Y ℂ) (u : B' → ℂ) :
    (P ⊗ₖ Q) * (Matrix.of fun (p : A' × B') (y : Y) => Z p.1 y * u p.2) =
      Matrix.of fun (p : A × B) (y : Y) => (P * Z) p.1 y * (Q *ᵥ u) p.2 := by
  ext ⟨a, b⟩ y
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Entries

section ShoresSeed

open SymPlGH.Evaluation.Odd.Fine

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool}

variable (M sort) in
/-- **The insertion of a seed cut by the place**, `η ↦ η p_c ⊗ w`, from `𝒩` to `𝒩 ⊗ T`. -/
def seedIns (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ) {T : List Bool} (w : strType q T → ℂ) :
    Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T) (CodeFamily.Tup (shoreFamily M) sort) ℂ :=
  Matrix.of fun a η => listRight (shoreFamily M) sort pc a.1 η * w a.2

set_option maxHeartbeats 1000000 in
/-- **The lift passes the seed of a string returning to its own place unchanged** (Lemma 15.45, proof):
by (L3) the passage of the lift, cut by `p_c`, is the passage of the object through the string `T^c`
returning to the place, for which the seed `w̃_T = p_c ⊗ w` is transparent; the seed being transparent
for the coarse classes as well, the lift passes `η ↦ η p_c ⊗ w` unchanged. -/
theorem lift_passes_seed {d : FineCodeData M.X charts.right charts.left}
    {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    {X : GradeZeroRange M d sort pc FP} (Y : Lifted X)
    (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) (hL3 : rule_L3 Y FPc)
    (hpc : RealisableCentralProjection M sort pc) (T : List Bool) (w : strType q T → ℂ)
    (hseed : ((FPc T).seed : CodeFamily.Tup (shoreFamily M) sort × strType q T → ℂ) = fun z => pc z.1 * w z.2)
    (hco : ∀ a, adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) (Pi.single a 1) *ᵥ
      (fun z => pc z.1 * w z.2) = fun z => (shoreFamily M).frameProd sort pc (Pi.single a 1) z.1 * w z.2) :
    LiftPassesUnchanged Y T (seedIns M sort pc w) := by
  obtain ⟨hcen, hidem, hpcadj, -⟩ := hpc
  obtain ⟨-, -, hplc, W, hWiso, hWW, hWl, hcut⟩ := hL3
  obtain ⟨hRR, -, hRl, -, -⟩ := Y.isPass T
  set R := Y.R T
  set g := seedIns M sort pc w with hg
  have hLR := listLeft_eq_listRight_of_central sort pc (fun η => hcen η)
  -- the insertion commutes with the left action, and `Y.Λ.bim.l(p_c)` fixes it
  have hgL : ∀ η, g * listLeft (shoreFamily M) sort η = adjLeft (Y := strType q T) (shoreFamily M) sort η * g := by
    intro η
    ext ⟨z, t⟩ η₀
    simp only [hg, seedIns, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, adjLeft,
      Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have e := congrFun (congrFun (listLeft_listRight_comm (shoreFamily M) sort η pc) z) η₀
    simp only [Matrix.mul_apply] at e
    rw [show (∑ x, listRight (shoreFamily M) sort pc z x * w t * listLeft (shoreFamily M) sort η x η₀) =
      (∑ x, listRight (shoreFamily M) sort pc z x * listLeft (shoreFamily M) sort η x η₀) * w t by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring, ← e, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hRpc : listRight (shoreFamily M) sort pc * listRight (shoreFamily M) sort pc =
      listRight (shoreFamily M) sort pc := by rw [← listRight_mul, hidem]
  have hgpc : adjLeft (Y := strType q T) (shoreFamily M) sort pc * g = g := by
    ext ⟨z, t⟩ η₀
    simp only [hg, seedIns, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, adjLeft,
      Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have e := congrFun (congrFun hRpc z) η₀
    rw [hLR] at *
    simp only [Matrix.mul_apply] at e
    rw [← e, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  -- the facts on `W` and on `R`
  have hP : (listLeft (shoreFamily M) sort pc ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) *
      (listLeft (shoreFamily M) sort pc ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) =
      listLeft (shoreFamily M) sort pc ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ) := by
    rw [← Matrix.mul_kronecker_mul, ← listLeft_mul, hidem, Matrix.mul_one]
  have hWpc : W * (listRight (shoreFamily M) sort pc ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) = W := by
    rw [← hLR]; exact mul_balance_of_gram W _ hWiso hP
  have hRB : R * balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort) = R :=
    mul_balance_of_gram R _ hRR (balanceWith_idem Y.Λ.bim.isRightActionOf isLeftActionOf_adjLeft)
  have hRl' : ∀ η, R * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T)
      (CodeFamily.Tup (shoreFamily M) sort × strType q T) ℂ)) =
      (adjLeft (Y := strType q T) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * R := fun η => hRl η
  -- the row sums of the two multiplications
  have hrowR : ∀ (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) z,
      ∑ g', listRight (shoreFamily M) sort η z g' = η z := by
    intro η z
    simp only [listRight, rightMulM, Matrix.of_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, (shoreFamily M).frame_unit_mul sort, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hrowL : ∀ (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) z,
      ∑ g', listLeft (shoreFamily M) sort η z g' = η z := by
    intro η z
    simp only [listLeft, leftMulM, Matrix.of_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, (shoreFamily M).frame_mul_unit sort, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hRJ : ∀ η, (listRight (shoreFamily M) sort η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * onesFirst (F := shoreFamily M) (L := Y.Λ.L) sort =
      (listLeft (shoreFamily M) sort η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * onesFirst (F := shoreFamily M) (L := Y.Λ.L) sort := by
    intro η
    ext ⟨z, x⟩ x'
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, onesFirst, Matrix.of_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    by_cases hx : x = x'
    · simp only [hx, ite_true]; rw [hrowR, hrowL]
    · simp [hx]
  -- the two maps
  set Φ₁ := R * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ g) * onesSecond (F := shoreFamily M) (L := Y.Λ.L) sort with hΦ₁
  set Φ₂ := (g ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort (listRight (shoreFamily M) sort) Y.Λ.bim.l *
    onesFirst (F := shoreFamily M) (L := Y.Λ.L) sort with hΦ₂
  have h₁' : ∀ η, Φ₁ * Y.Λ.bim.l η = R * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T)
      (CodeFamily.Tup (shoreFamily M) sort × strType q T) ℂ)) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ g) *
      onesSecond (F := shoreFamily M) (L := Y.Λ.L) sort := by
    intro η
    rw [hΦ₁, Matrix.mul_assoc, ← kron_one_onesSecond, ← Matrix.mul_assoc, Matrix.mul_assoc R,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      show Y.Λ.bim.l η ⊗ₖ g = (Y.Λ.bim.l η ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T)
        (CodeFamily.Tup (shoreFamily M) sort × strType q T) ℂ)) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ g) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]]
    simp only [Matrix.mul_assoc]
  have h₁ : ∀ η, Φ₁ * Y.Λ.bim.l η = (adjLeft (Y := strType q T) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Φ₁ := by
    intro η
    rw [h₁', hRl', hΦ₁]; simp only [Matrix.mul_assoc]
  have h₂ : ∀ η, Φ₂ * Y.Λ.bim.l η = (adjLeft (Y := strType q T) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Φ₂ := by
    intro η
    have hbal := balanceWith_balance isRightActionOf_listRight Y.Λ.bim.isLeftActionOf η (F := shoreFamily M)
    have hcl := balanceWith_commute_left (rX := listRight (shoreFamily M) sort) (lX' := Y.Λ.bim.l)
      (fun η' => listLeft_listRight_comm (shoreFamily M) sort η η')
    calc Φ₂ * Y.Λ.bim.l η = (g ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
          (balanceWith sort (listRight (shoreFamily M) sort) Y.Λ.bim.l *
            ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort) (CodeFamily.Tup (shoreFamily M) sort) ℂ) ⊗ₖ Y.Λ.bim.l η)) *
          onesFirst (F := shoreFamily M) (L := Y.Λ.L) sort := by
          rw [hΦ₂, Matrix.mul_assoc, ← kron_one_onesFirst]; simp only [Matrix.mul_assoc]
      _ = (g ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort (listRight (shoreFamily M) sort) Y.Λ.bim.l *
          ((listRight (shoreFamily M) sort η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
            onesFirst (F := shoreFamily M) (L := Y.Λ.L) sort) := by
          rw [← hbal]; simp only [Matrix.mul_assoc]
      _ = (g ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * ((listLeft (shoreFamily M) sort η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
            balanceWith sort (listRight (shoreFamily M) sort) Y.Λ.bim.l) * onesFirst (F := shoreFamily M) (L := Y.Λ.L) sort := by
          rw [hRJ, hcl]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hgL, hΦ₂,
            show (adjLeft (Y := strType q T) (shoreFamily M) sort η * g) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ) =
              (adjLeft (Y := strType q T) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
                (g ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]]
          simp only [Matrix.mul_assoc]
  have hbalR := balanceWith_balance Y.Λ.bim.isRightActionOf
    (isLeftActionOf_adjLeft (Y := strType q T) (F := shoreFamily M) (sort := sort)) pc
  have h₁c : Φ₁ * Y.Λ.bim.l pc = Φ₁ := by
    rw [h₁', show Y.Λ.bim.l pc = Y.Λ.bim.r pc from hplc]
    conv_lhs => rw [← hRB]
    rw [Matrix.mul_assoc R _ (Y.Λ.bim.r pc ⊗ₖ _), hbalR, ← Matrix.mul_assoc R,
      Matrix.mul_assoc _ _ ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ g), ← Matrix.mul_kronecker_mul, Matrix.one_mul, hgpc, hRB]
  have h₂c : Φ₂ * Y.Λ.bim.l pc = Φ₂ := by
    rw [h₂, hΦ₂, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hgpc]
  -- the agreement on `W (p_c ⊗ x)`
  set V := W * cutIns (Xo := X.Xo) pc with hV
  set sv : CodeFamily.Tup (shoreFamily M) sort × strType q T → ℂ := fun z => pc z.1 * w z.2 with hsv
  have hgsv : g *ᵥ (fun _ => (1 : ℂ)) = sv := by
    funext z
    simp only [hg, seedIns, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one, hsv]
    rw [← Finset.sum_mul, hrowR]
  have hret : returning (shoreKindCharts M) sort pc T *ᵥ sv = sv := by
    have := (FPc T).seed_mem; rw [hseed] at this; exact this
  have htr : Transparent (stringPass d (finePassOf (FPc T)) X.word) sv := by
    have := transparent_stringPass_finePasses (FPc T) X.word; rw [hseed] at this; exact this
  -- the left side, on `W (p_c ⊗ x)`
  have hJ2a : ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ g) * onesSecond (F := shoreFamily M) (L := Y.Λ.L) sort =
      Matrix.of fun (p : Y.Λ.L × (CodeFamily.Tup (shoreFamily M) sort × strType q T)) (y : Y.Λ.L) =>
        (1 : Matrix Y.Λ.L Y.Λ.L ℂ) p.1 y * sv p.2 := by
    ext ⟨y', s⟩ y
    rw [← hgsv]
    by_cases hy : y' = y
    · subst hy
      simp [Matrix.mul_apply, Fintype.sum_prod_type, onesSecond, Matrix.one_apply, Matrix.mulVec, dotProduct]
    · simp [Matrix.mul_apply, Fintype.sum_prod_type, onesSecond, Matrix.one_apply, hy]
  have hJ2 : ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ g) * onesSecond (F := shoreFamily M) (L := Y.Λ.L) sort * V =
      (V ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T)
        (CodeFamily.Tup (shoreFamily M) sort × strType q T) ℂ)) *
      (Matrix.of fun (p : X.Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q T)) (x : X.Xo) =>
        (1 : Matrix X.Xo X.Xo ℂ) p.1 x * sv p.2) := by
    rw [hJ2a, kron_mul_vecCol', Matrix.mul_one, Matrix.one_mulVec]
    ext ⟨y, s⟩ x
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    ring
  have hSV : ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc T) *
      (Matrix.of fun (p : X.Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q T)) (x : X.Xo) =>
        (1 : Matrix X.Xo X.Xo ℂ) p.1 x * sv p.2) =
      Matrix.of fun (p : X.Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q T)) (x : X.Xo) =>
        (1 : Matrix X.Xo X.Xo ℂ) p.1 x * sv p.2 := by
    rw [kron_mul_vecCol', hret, Matrix.one_mul]
  have hpass : X.passAt (FPc T) *
      (Matrix.of fun (p : X.Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q T)) (x : X.Xo) =>
        (1 : Matrix X.Xo X.Xo ℂ) p.1 x * sv p.2) =
      Matrix.of fun (p : (CodeFamily.Tup (shoreFamily M) sort × strType q T) × X.Xo) (x : X.Xo) =>
        sv p.1 * (1 : Matrix X.Xo X.Xo ℂ) p.2 x := by
    rw [GradeZeroRange.passAt, Matrix.mul_assoc, Matrix.mul_assoc, kron_mul_vecCol', Matrix.one_mulVec,
      Matrix.mul_one, transparent_mul htr, kron_mul_vecCol, Matrix.one_mulVec, X.iso]
  have hcutV : R * (balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort) *
      (V ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T)
        (CodeFamily.Tup (shoreFamily M) sort × strType q T) ℂ))) *
      ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc T) =
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y.Λ.bim.l *
        ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T)
          (CodeFamily.Tup (shoreFamily M) sort × strType q T) ℂ) ⊗ₖ V) * X.passAt (FPc T) *
        ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc T) := hcut T
  have hleft : Φ₁ * W * cutIns (Xo := X.Xo) pc =
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y.Λ.bim.l *
        (Matrix.of fun (p : (CodeFamily.Tup (shoreFamily M) sort × strType q T) × Y.Λ.L) (x : X.Xo) =>
          sv p.1 * V p.2 x) := by
    have e := congrArg (fun Mx => Mx * (Matrix.of fun (p : X.Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q T))
      (x : X.Xo) => (1 : Matrix X.Xo X.Xo ℂ) p.1 x * sv p.2)) hcutV
    simp only [Matrix.mul_assoc] at e
    rw [hSV, hpass, ← Matrix.mul_assoc R, hRB, kron_mul_vecCol, Matrix.one_mulVec, Matrix.mul_one] at e
    have e2 : Φ₁ * W * cutIns (Xo := X.Xo) pc =
        R * (((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ g) * onesSecond (F := shoreFamily M) (L := Y.Λ.L) sort * V) := by
      rw [hΦ₁, hV]; simp only [Matrix.mul_assoc]
    rw [e2, hJ2, e]
  -- the right side, on `W (p_c ⊗ x)`
  have hterm : ∀ a, g *ᵥ (listRight (shoreFamily M) sort (Pi.single a 1) *ᵥ fun _ => (1 : ℂ)) =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) (Pi.single a 1) *ᵥ sv := by
    intro a
    rw [hsv, hco a]
    have h1 : (listRight (shoreFamily M) sort (Pi.single a 1) *ᵥ fun _ => (1 : ℂ)) =
        fun z => if z = a then 1 else 0 := by
      funext z
      simp only [Matrix.mulVec, dotProduct, mul_one]
      exact listRight_single_rowSum sort a z
    rw [h1]
    funext z
    simp only [hg, seedIns, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have e := congrFun (congrFun hLR z.1) a
    rw [← e]
    simp only [listLeft, leftMulM, Matrix.of_apply, CodeFamily.frameProd, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hJV : onesFirst (F := shoreFamily M) (L := Y.Λ.L) sort * V =
      Matrix.of fun (p : CodeFamily.Tup (shoreFamily M) sort × Y.Λ.L) (x : X.Xo) =>
        (fun _ => (1 : ℂ)) p.1 * V p.2 x := by
    ext ⟨z, y⟩ x
    simp only [Matrix.mul_apply, onesFirst, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hright : Φ₂ * W * cutIns (Xo := X.Xo) pc =
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y.Λ.bim.l *
        (Matrix.of fun (p : (CodeFamily.Tup (shoreFamily M) sort × strType q T) × Y.Λ.L) (x : X.Xo) =>
          sv p.1 * V p.2 x) := by
    have e2 : Φ₂ * W * cutIns (Xo := X.Xo) pc = (g ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        (balanceWith sort (listRight (shoreFamily M) sort) Y.Λ.bim.l *
          (onesFirst (F := shoreFamily M) (L := Y.Λ.L) sort * V)) := by
      rw [hΦ₂, hV]; simp only [Matrix.mul_assoc]
    rw [e2, hJV, balanceWith, balanceWith, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, kron_mul_vecCol,
      kron_mul_vecCol (listRight (shoreFamily M) sort (Pi.single p.1 1)) (Y.Λ.bim.l (Pi.single p.2 1))
        (fun _ => (1 : ℂ)) V, kron_mul_vecCol, Matrix.one_mul, hterm]
  exact eq_of_intertwine_cut Y.Λ.bim.l (adjLeft (Y := strType q T) (shoreFamily M) sort) pc W hWW hWl hWpc
    Φ₁ Φ₂ h₁ h₂ h₁c h₂c (hleft.trans hright.symm)

end ShoresSeed

end SymPlGH.Paper.Section15Steps
