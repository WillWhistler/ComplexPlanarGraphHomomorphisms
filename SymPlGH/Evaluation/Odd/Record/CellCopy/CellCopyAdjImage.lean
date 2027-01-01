module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreIdem
public import SymPlGH.Evaluation.Odd.Codes.FrobMergeLaws
public import SymPlGH.Evaluation.Odd.Codes.FrobCopyPoints
public import SymPlGH.Evaluation.Odd.Record.ReferenceStar
public import SymPlGH.Evaluation.Odd.Record.Row.RowLineBank
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The coproduct of the unit carries the images of the centre to their involutions (Lemmas 13.19 and 15.17)

Lemma 13.19 (the adjoint law of the slot readers, `z_hᴴ = Σ_g cup(g, h) z_g`), Lemma 15.17 (the lifted block units).

* `RNatCell.cellEmb_rightMul`, `RNatCell.cellEmb_star`, `RNatCell.cellEmb_eq_rightMulM_mulVec`, `RNatCell.regEmb_*`:
  the right multiplications and the involution of the reference of the realized record, read in the complex numbers
  through the frame;
* `RNatCell.sum_prod_centreImageL_star`: **`Σ_i γ_i(k) γ_i(h)^* = δ_(h k)`**, the completeness of the slot readers;
* `RNatCell.sum_vec_centreImageL`: **`Σ_h (m^* η)(h, h') γ_i(h) = γ_i(h')^*`** for the lifted images of the
  coordinates of the centre at a slot: the right multiplication by `γ_i(h')` is the slot reader `z_(h', x_i)`, the
  adjoint of a right multiplication is the right multiplication by the involution, and the adjoint law of the slot
  readers combines them with the coproduct of the unit `cup = m^* η`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

/-- The cup of a Frobenius code is invariant under transport along an equality of codes. -/
theorem frobCode_cup_cast {A B : SymPlGH.Evaluation.Odd.Codes.FrobCode} (e : A = B) (j h : B.H) :
    A.cup (cast (congrArg (fun K' : SymPlGH.Evaluation.Odd.Codes.FrobCode => K'.H) e).symm j)
        (cast (congrArg (fun K' : SymPlGH.Evaluation.Odd.Codes.FrobCode => K'.H) e).symm h) = B.cup j h := by
  subst e
  rfl

/-- The projection of a Frobenius code is invariant under transport along an equality of codes. -/
theorem frobCode_P_cast {A B : SymPlGH.Evaluation.Odd.Codes.FrobCode} (e : A = B) (j h : B.H) :
    A.P (cast (congrArg (fun K' : SymPlGH.Evaluation.Odd.Codes.FrobCode => K'.H) e).symm j)
        (cast (congrArg (fun K' : SymPlGH.Evaluation.Odd.Codes.FrobCode => K'.H) e).symm h) = B.P j h := by
  subst e
  rfl

namespace RNatCell

open CategoryTheory MonoidalCategory SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')

open scoped Notation.LObjY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  (zs : N.τ) (hZ : N.G.code zs = K.codeR)
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

open scoped Notation.Rn Notation.RLaws

variable {N R' X E} in
/-- An element of the reference of the realized record, read in the complex numbers on the coordinates of the
frame. -/
def regEmb (x : (Rn).Reg → X.L.K) : (Rn).Reg → ℂ := fun s => X.L.complexEmbedding (x s)

/-- **The right multiplications of the realized record, read through the frame.** -/
theorem cellEmb_rightMul (x : (Rn).Reg → X.L.K) (j t : (Rn).Reg) :
    X.L.complexEmbedding ((Rn).rightMul x j t) = rightMulM R'.toSlotFrame.mul (regEmb x) j t := by
  simp only [RecordDatum.rightMul, rightMulM, Matrix.of_apply, map_sum, map_mul]
  exact Finset.sum_congr rfl fun b _ => congrArg₂ (· * ·) (realize_hm N R' X E j t b) rfl

/-- **An element of the realized record is its right multiplication applied to the unit**, read through the
frame. -/
theorem cellEmb_eq_rightMulM_mulVec (x : (Rn).Reg → X.L.K) (t : (Rn).Reg) :
    X.L.complexEmbedding (x t) = (rightMulM R'.toSlotFrame.mul (regEmb x) *ᵥ regEmb (Rn).unit) t := by
  have e : x = (Rn).rightMul x *ᵥ (Rn).unit := by
    rw [← (Rn).prod_eq_rightMul_mulVec, (Rn).prod_unit_left' (RLaws)]
  calc X.L.complexEmbedding (x t) = X.L.complexEmbedding (((Rn).rightMul x *ᵥ (Rn).unit) t) := by rw [← e]
    _ = ∑ j, X.L.complexEmbedding ((Rn).rightMul x t j) * X.L.complexEmbedding ((Rn).unit j) := by
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    _ = _ := Finset.sum_congr rfl fun j _ => congrArg (· * _) (cellEmb_rightMul N R' X E x t j)

/-- The conjugate of an entry of a right multiplication of the realized record, read through the frame. -/
theorem cellEmb_adj_rightMul (x : (Rn).Reg → X.L.K) (t j : (Rn).Reg) :
    X.L.complexEmbedding ((Rn).adj ((Rn).rightMul x) t j) = (rightMulM R'.toSlotFrame.mul (regEmb x))ᴴ t j := by
  simp only [RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply]
  rw [(RLaws).conj_embedding, cellEmb_rightMul N R' X E]
  rfl

/-- **The involution of the realized record, read through the frame**: the adjoint of the right multiplication
applied to the unit. -/
theorem cellEmb_star (x : (Rn).Reg → X.L.K) (t : (Rn).Reg) :
    X.L.complexEmbedding ((Rn).star x t) =
      ((rightMulM R'.toSlotFrame.mul (regEmb x))ᴴ *ᵥ regEmb (Rn).unit) t := by
  have e : (Rn).star x = (Rn).adj ((Rn).rightMul x) *ᵥ (Rn).unit := by
    rw [← (Rn).rightMulR_eq (RLaws), RecordDatum.adj_rightMul_star (RLaws), (Rn).rightMulR_eq (RLaws),
      ← (Rn).prod_eq_rightMul_mulVec, (Rn).prod_unit_left' (RLaws)]
  calc X.L.complexEmbedding ((Rn).star x t)
      = ∑ j, X.L.complexEmbedding ((Rn).adj ((Rn).rightMul x) t j) * X.L.complexEmbedding ((Rn).unit j) := by
        rw [e]
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    _ = _ := Finset.sum_congr rfl fun j _ => congrArg (· * _) (cellEmb_adj_rightMul N R' X E x t j)

/-- **The right multiplication by the involution of the realized record is the adjoint**, read through the
frame. -/
theorem rightMulM_emb_star (x : (Rn).Reg → X.L.K) :
    rightMulM R'.toSlotFrame.mul (regEmb ((Rn).star x)) = (rightMulM R'.toSlotFrame.mul (regEmb x))ᴴ := by
  ext j t
  refine (cellEmb_rightMul N R' X E ((Rn).star x) j t).symm.trans ?_
  rw [← (Rn).rightMulR_eq (RLaws), ← RecordDatum.adj_rightMul_star (RLaws), (Rn).rightMulR_eq (RLaws)]
  exact cellEmb_adj_rightMul N R' X E x j t

/-- **The product of the realized record, read through the frame.** -/
theorem cellEmb_prod (a b : (Rn).Reg → X.L.K) (t : (Rn).Reg) :
    X.L.complexEmbedding ((Rn).prod a b t) = (rightMulM R'.toSlotFrame.mul (regEmb b) *ᵥ regEmb a) t := by
  rw [(Rn).prod_eq_rightMul_mulVec]
  calc X.L.complexEmbedding (((Rn).rightMul b *ᵥ a) t)
      = ∑ j, X.L.complexEmbedding ((Rn).rightMul b t j) * X.L.complexEmbedding (a j) := by
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    _ = _ := Finset.sum_congr rfl fun j _ => congrArg (· * _) (cellEmb_rightMul N R' X E b t j)

/-- The complex embedding of regular vectors is injective. -/
theorem regEmb_injective {x y : (Rn).Reg → X.L.K} (h : regEmb x = regEmb y) : x = y :=
  funext fun t => X.L.complexEmbedding.injective (congrFun h t)

/-- The complex embedding of regular vectors is additive over finite sums. -/
theorem regEmb_sum {ι : Type} (s : Finset ι) (f : ι → (Rn).Reg → X.L.K) :
    regEmb (∑ i ∈ s, f i) = ∑ i ∈ s, regEmb (f i) := by
  funext t
  simp only [regEmb, Finset.sum_apply, map_sum]

/-- The complex embedding of a scalar multiple is the embedded scalar times the embedding. -/
theorem regEmb_smul (c : X.L.K) (x : (Rn).Reg → X.L.K) :
    regEmb (c • x) = X.L.complexEmbedding c • regEmb x := by
  funext t
  simp only [regEmb, Pi.smul_apply, smul_eq_mul, map_mul]

/-- An embedded regular vector is its right multiplication applied to the unit. -/
theorem regEmb_eq_rightMulM_mulVec (x : (Rn).Reg → X.L.K) :
    regEmb x = rightMulM R'.toSlotFrame.mul (regEmb x) *ᵥ regEmb (Rn).unit :=
  funext fun t => cellEmb_eq_rightMulM_mulVec N R' X E x t

/-- The embedding of the star is the adjoint right multiplication applied to the unit. -/
theorem regEmb_star (x : (Rn).Reg → X.L.K) :
    regEmb ((Rn).star x) = (rightMulM R'.toSlotFrame.mul (regEmb x))ᴴ *ᵥ regEmb (Rn).unit :=
  funext fun t => cellEmb_star N R' X E x t

/-- The embedding of a product `a b` is the right multiplication by the embedding of `b` applied to
    the embedding of `a`. -/
theorem regEmb_prod (a b : (Rn).Reg → X.L.K) :
    regEmb ((Rn).prod a b) = rightMulM R'.toSlotFrame.mul (regEmb b) *ᵥ regEmb a :=
  funext fun t => cellEmb_prod N R' X E a b t

variable {Y N R' K zs hZ X E}

/-- **The images of the coordinates of the centre over the slots are complete**: `Σ_i γ_i(k) γ_i(h)^* = δ_(h k)`,
the completeness of the slot readers `Σ_x z_(h,x)ᴴ z_(k,x) = P(h, k)` with `P = 1` on the range. -/
theorem sum_prod_centreImageL_star (hF : CentreCopyField Y N R' K zs hZ X) (h k : K.codeR.H) :
    ∑ i, (Rn).prod (centreImageL (E := E) hF i k) ((Rn).star (centreImageL (E := E) hF i h)) =
      if h = k then (Rn).unit else 0 := by
  have hP : K.codeR.P = 1 := FrobCode.compress_P K.code K.rangeIso K.rangeIso_iso K.rangeIso_range
  have hZ' : N.family.code (Sum.inr zs) = K.codeR := hZ
  have hsum := R'.sum_conjTranspose_z_mul (Sum.inr zs) (cast (centreH_eq Y N K zs hZ).symm h)
    (cast (centreH_eq Y N K zs hZ).symm k)
  rw [frobCode_P_cast hZ' h k, hP] at hsum
  have hs : ∑ i, (R'.z (Sum.inr zs) (cast (centreH_eq Y N K zs hZ).symm h)
        ((Fintype.equivFin (Cd.X (Sum.inr zs))).symm i))ᴴ *
      R'.z (Sum.inr zs) (cast (centreH_eq Y N K zs hZ).symm k)
        ((Fintype.equivFin (Cd.X (Sum.inr zs))).symm i) =
      (1 : Matrix K.codeR.H K.codeR.H ℂ) h k • (1 : Matrix (Fin k') (Fin k') ℂ) :=
    (Fintype.sum_equiv (Fintype.equivFin (Cd.X (Sum.inr zs))).symm _ _ fun _ => rfl).trans hsum
  have hγ : ∀ i h₁, regEmb (centreImageL (E := E) hF i h₁) =
      centreImage Y N R' K zs hZ i h₁ := fun i h₁ => funext (centreImageL_spec hF i h₁)
  have hzi : ∀ i h₁, rightMulM R'.toSlotFrame.mul (centreImage Y N R' K zs hZ i h₁) =
      R'.z (Sum.inr zs) (cast (centreH_eq Y N K zs hZ).symm h₁) ((Fintype.equivFin (Cd.X (Sum.inr zs))).symm i) :=
    fun i h₁ => R'.rightMulM_copyImage _ _ _
  have hv : ∀ i h₁, centreImage Y N R' K zs hZ i h₁ =
      rightMulM R'.toSlotFrame.mul (centreImage Y N R' K zs hZ i h₁) *ᵥ regEmb (Rn).unit := fun i h₁ => by
    have e := regEmb_eq_rightMulM_mulVec N R' X E (centreImageL (E := E) hF i h₁)
    rwa [hγ i h₁] at e
  have key : ∀ i, regEmb ((Rn).prod (centreImageL (E := E) hF i k) ((Rn).star (centreImageL (E := E) hF i h))) =
      ((R'.z (Sum.inr zs) (cast (centreH_eq Y N K zs hZ).symm h)
        ((Fintype.equivFin (Cd.X (Sum.inr zs))).symm i))ᴴ *
      R'.z (Sum.inr zs) (cast (centreH_eq Y N K zs hZ).symm k)
        ((Fintype.equivFin (Cd.X (Sum.inr zs))).symm i)) *ᵥ regEmb (Rn).unit := fun i => by
    rw [regEmb_prod N R' X E, rightMulM_emb_star N R' X E, hγ i h, hγ i k, hzi i h, hv i k, hzi i k]
    exact Matrix.mulVec_mulVec _ _ _
  apply regEmb_injective N R' X E
  rw [regEmb_sum N R' X E]
  refine (Finset.sum_congr rfl fun i _ => key i).trans (((Matrix.sum_mulVec _ _ _).symm.trans
    (congrArg (· *ᵥ regEmb (Rn).unit) hs)).trans ?_)
  split_ifs with hhk
  · subst hhk
    rw [Matrix.one_apply_eq, one_smul]
    exact Matrix.one_mulVec _
  · rw [Matrix.one_apply_ne hhk, zero_smul]
    exact (Matrix.zero_mulVec _).trans (funext fun t => (map_zero X.L.complexEmbedding).symm)

/-- **The coproduct of the unit carries the images of the centre at a slot to their involutions**:
`Σ_h (m^* η)(h, h') γ_i(h) = γ_i(h')^*`. -/
theorem sum_vec_centreImageL (hF : CentreCopyField Y N R' K zs hZ X) (i : Fin (Fintype.card (Cd.X (Sum.inr zs))))
    (h' : K.codeR.H) :
    ∑ h, (hF.vec h h').choose • centreImageL (E := E) hF i h = (Rn).star (centreImageL (E := E) hF i h') := by
  have hZ' : N.family.code (Sum.inr zs) = K.codeR := hZ
  have hz : ∀ h₁, (rightMulM R'.toSlotFrame.mul (centreImage Y N R' K zs hZ i h₁))ᴴ =
      ∑ g, K.codeR.cup g h₁ • rightMulM R'.toSlotFrame.mul (centreImage Y N R' K zs hZ i g) := fun h₁ => by
    simp only [centreImage, R'.rightMulM_copyImage]
    rw [R'.conjTranspose_z]
    refine Fintype.sum_equiv (Equiv.cast (centreH_eq Y N K zs hZ)) _ _ fun j => ?_
    have e := frobCode_cup_cast hZ' (cast (centreH_eq Y N K zs hZ) j) h₁
    simp only [cast_cast, cast_eq] at e
    rw [Equiv.cast_apply, ← e, cast_cast, cast_eq]
  have hγ : ∀ h, regEmb (centreImageL (E := E) hF i h) =
      centreImage Y N R' K zs hZ i h := fun h => funext (centreImageL_spec hF i h)
  have hvc : ∀ a b, X.L.complexEmbedding (hF.vec a b).choose = (K.codeR.mᴴ * K.codeR.η) (a, b) () :=
    fun a b => (hF.vec a b).choose_spec
  apply regEmb_injective N R' X E
  rw [regEmb_sum N R' X E, regEmb_star N R' X E, hγ h', hz h']
  refine (Finset.sum_congr rfl fun g _ => ?_).trans (Matrix.sum_mulVec _ _ _).symm
  have hv := regEmb_eq_rightMulM_mulVec N R' X E (centreImageL (E := E) hF i g)
  rw [hγ g] at hv
  rw [regEmb_smul N R' X E, hvc, hγ g]
  exact (congrArg (_ • ·) hv).trans (Matrix.smul_mulVec _ _ _).symm

end RNatCell

end SymPlGH.Evaluation.Odd.Record
