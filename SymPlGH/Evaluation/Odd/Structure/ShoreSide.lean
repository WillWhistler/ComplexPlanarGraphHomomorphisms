module

public import SymPlGH.Evaluation.Odd.Structure.ShoreMatrices
public import SymPlGH.Evaluation.Odd.Structure.CornerCarrierCentral
public import SymPlGH.Evaluation.Odd.Structure.HostTraceRange
public import SymPlGH.Evaluation.Odd.Structure.OuterChartMul
public import SymPlGH.Evaluation.Odd.Structure.OuterChartUnit
public import SymPlGH.Evaluation.Odd.Structure.OuterWireLaws
public import SymPlGH.Evaluation.Odd.Structure.CornerCarrier
public import SymPlGH.Evaluation.Odd.Structure.OuterWireTrace
public import SymPlGH.Evaluation.Odd.Structure.OuterPositionFull
public import SymPlGH.Evaluation.Odd.Fine.SHostAssembly
public import SymPlGH.Evaluation.Odd.Fine.ShoreHostMul
public import SymPlGH.Evaluation.Odd.Fine.TensorPassing
public import SymPlGH.Evaluation.Odd.Fine.WordPassing
public import SymPlGH.Evaluation.Odd.Fine.SHostCornerKeep
public import SymPlGH.Evaluation.Odd.Fine.CornerActNatural
public import SymPlGH.Evaluation.Odd.Fine.ShoreHostSeedCurry
public import SymPlGH.Evaluation.Odd.Fine.LetterFree
public import SymPlGH.Evaluation.Odd.Chains.BalancingProjection
public import SymPlGH.Evaluation.Odd.Chains.HostStatePass
public import SymPlGH.Evaluation.Odd.Chains.ShorePackages
public import SymPlGH.Even.Record.OpenedActionReader

@[expose] public section

attribute [local simp] Function.swap

/-!
# The data of one shore and its S-host, fixed seed line, actions and packages (Lemma 15.16)

Lemma 15.16 (the same steps on both shores).

The two shores of a support pair are the same construction on different data: the left shore uses the copied point
of `O_R`, the fine carrier `D_L`, the host factor `A_R`, the wire `V = V_(L,1)`, its dual and `N = F(A_L)`; the mirror
shore uses the copied point of `O_L`, `D_R`, `A_L`, `V_(R,-1)`, its dual and `N' = F(A_R)`, with the conjugate T-form
chart. `ShoreSide F e pt q` records the data of one shore at the level of matrices, over a code family `F` in which the
two outer codes are the sorts `e false`, `e true` with copied points `pt false`, `pt true` (the outer code family itself,
with `e = id`, or the outer codes with the new codes of Lemma 15.17, opened by the extended reference):

* the point flips of the two copied points (they make the positions central);
* the own code `s` (its copied point `pt s`; the point of the other code gives the own positions of the squares),
  the fine support `S` with its number of classes;
* the carriers `D`, `A`, `W`, `Wᵛ`, `N` with their COPY laws and the literal passages at the points;
* the S-host matrices `r`, `s`, `u` with their laws, the product of the host twisted by `u` and its unit;
* the chart `G : D ⊗ A → W ⊗ Wᵛ`, an isometry carrying the product and the unit of the host to the composition
  and the identity of `End W` (up to `a^(1/2) = |S|^(1/2)`), with the cap and the cup of `W`;
* the counts of the blocks of the own code at its point (traces and diagonals);
* the actions of `N` on `W` and the seed `w` of `W` with its host vector `t = G^*(w ⊗ w̄)` kept by the S-host.

At a support pair `OddSupportPair.ShoreMatrices.Side M` is the side over the outer code family with the points
`M.pt`. Over a side `σ` and an opening of the family on its full frame (at a support pair the joint old opening), at a
component passing the five carriers and at the position `p` of the copied point at a slot of the own code (namespace
`ShoreSide`):

* `pos`, `posUnit`, `pos_host`, `pos_calA`: the position, central, self-adjoint and idempotent, acting equally on
  both sides of the opened host and of `calA = F(D)`;
* `shoreEnd`, `shoreHost`, `shoreProbe`: the cut endomorphism algebra `E_p = M Mᵛ` of `M = pW`, the S-host and the
  descended probe;
* `shore_fixed`: the S-host fixes the seed line;
* `shoreN`, `shoreRW`, `shoreLamW`, `shoreSeed_central`, `shore_htrN`, `shore_full`, `shore_free`: the actions of `N`
  with their laws, the right trace, the fullness of `p` in `N` and the dimension count;
* `OppFixed`, `HcPi`: the two statements left as fields, and `shorePackages`, the packages of the shore.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker ComplexOrder

namespace OuterOpening

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (O : OuterOpening F)

/-- **A position whose point carries the point flips is self-adjoint**: being central, it is the right
multiplication by the slot image, which is Hermitian. -/
theorem position_herm {s : σ} {x : F.X s} (flips : F.PointFlips s x) (i : Fin (O.n + 2)) :
    ((O.position x i : O.res.refAlg) : Matrix (Fin O.k) (Fin O.k) ℂ)ᴴ = O.position x i := by
  have hc : ∀ a, frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x⟩ i) *
      frobeniusLeftAction O.mul a =
      frobeniusLeftAction O.mul a * frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x⟩ i) :=
    fun a => O.position_central flips i _ (frobeniusLeftAction_intertwines O.mul a O.laws.assoc)
  have e := eq_frobRight_of_comm O.laws _ hc
  rw [leftAction_unit O.laws] at e
  have hR : frobRight O.mul (F.compSlotImage O.sort O.res ⟨s, x⟩ i) =
      SymPlGH.Evaluation.Odd.Structure.rightMulM (F.compMulOf O.sort O.res.ι)
        (fun t => F.compSlotImage O.sort O.res ⟨s, x⟩ i t ()) := rfl
  change (frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x⟩ i))ᴴ =
    frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x⟩ i)
  rw [e, hR]
  exact SymPlGH.Even.Record.compSlotImage_rightMul_herm O.res ⟨s, x⟩ i

variable {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V)

/-- **The position in the corner is self-adjoint.** -/
theorem cornerPos_star {s : σ} {x : F.X s} (flips : F.PointFlips s x) (i : Fin (O.n + 2)) :
    star (O.cornerPos hV x i) = O.cornerPos hV x i := by
  have hT : star (O.position x i) = O.position x i := Subtype.ext (O.position_herm flips i)
  apply Subtype.ext
  rw [StarMemClass.coe_star]
  change star (cornerHom hV (O.position x i)) = cornerHom hV (O.position x i)
  rw [← map_star, hT]

/-- **The position in the corner is idempotent.** -/
theorem cornerPos_idem {s : σ} (x : F.X s) (i : Fin (O.n + 2)) :
    O.cornerPos hV x i * O.cornerPos hV x i = O.cornerPos hV x i := by
  rw [O.cornerPos_mul hV x i i]
  simp

end OuterOpening

section Gram

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The cap of `V` has the Gram `|V|`. -/
alias onesRow_copyAdj_gram := SymPlGH.Evaluation.Odd.copy_cap_gram

/-- The cup of `V` has the Gram `|V|`. -/
alias copy_onesRowAdj_gram := SymPlGH.Evaluation.Odd.copy_cup_gram

/-- **The bra of a vector through the cup is its conjugate**: `λ (wᴴ ⊗ 1) cup = w̄`. -/
theorem leftUnitor_bra_cup (w : Matrix Y Unit ℂ) :
    Carrier.leftUnitorMat Y * ((wᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (coordinateCopy (C := Y) * (Carrier.onesRow Y)ᴴ)) = w.map star := by
  have eu : coordinateCopy (C := Y) * (Carrier.onesRow Y)ᴴ =
      Matrix.of fun (p : Y × Y) (_ : Unit) => if p.1 = p.2 then (1 : ℂ) else 0 := by
    ext ⟨i, j⟩ u
    exact copy_mul_onesRowAdj i j
  rw [eu]
  ext y u
  cases u
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Carrier.leftUnitorMat, Matrix.one_apply,
    kroneckerMap_apply]

/-- **A coisometric compression of an isometry by a chart puts its range in the range of the chart**:
if `G^* G = 1`, `A^* A = 1` and `K = A^* G` has `K K^* = 1`, then `G G^* A = A`. -/
theorem chart_range_of_coisometry {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z] [DecidableEq I]
    [DecidableEq J] [DecidableEq Z] (G : Matrix I Z ℂ) (A : Matrix I J ℂ) (hG : Gᴴ * G = 1)
    (hA : Aᴴ * A = 1) (hK : (Aᴴ * G) * (Aᴴ * G)ᴴ = 1) : G * (Gᴴ * A) = A := by
  have hK' : Aᴴ * G * (Gᴴ * A) = 1 := by
    rw [← hK, conjTranspose_mul, conjTranspose_conjTranspose]
  have hz : (A - G * (Gᴴ * A))ᴴ * (A - G * (Gᴴ * A)) = 0 := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_conjTranspose]
    have e1 : (Aᴴ * G) * Gᴴ * A = 1 := by rw [Matrix.mul_assoc (Aᴴ * G), hK']
    have e2 : Aᴴ * (G * (Gᴴ * A)) = 1 := by rw [← Matrix.mul_assoc, hK']
    have e3 : Aᴴ * G * Gᴴ * (G * (Gᴴ * A)) = 1 := by
      rw [Matrix.mul_assoc (Aᴴ * G), ← Matrix.mul_assoc Gᴴ, hG, Matrix.one_mul, hK']
    rw [hA, e1, e2, e3]
    abel
  have h0 := Matrix.conjTranspose_mul_self_eq_zero.mp hz
  exact (sub_eq_zero.mp h0).symm

/-- **The curries against a state, applied to a column**: `T_f y = (y ⊗ f) r⁻¹`. -/
theorem seedColumns_mul_col (f : Y → ℂ) (y : Matrix Y Unit ℂ) :
    seedColumns f * y = (y ⊗ₖ Matrix.of fun (b : Y) (_ : Unit) => f b) *
      (Carrier.rightUnitorMat Unit)ᴴ := by
  ext ⟨a, b⟩ u
  cases u
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [seedColumns, Matrix.of_apply, kroneckerMap_apply, conjTranspose_apply,
    Carrier.rightUnitorMat, Fintype.univ_punit, Finset.sum_singleton, ite_true, star_one, mul_one]
  rw [Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
  simp only [ite_true]
  ring

/-- The entrywise conjugate of a product is the product of the entrywise conjugates. -/
theorem conjMap_mul {I J K : Type} [Fintype J] (A : Matrix I J ℂ) (B : Matrix J K ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i k
  simp only [Matrix.map_apply, Matrix.mul_apply, star_sum, star_mul']

/-- The entrywise conjugate of an isometry is an isometry. -/
theorem conjMap_isometry {I J : Type} [Fintype I] [DecidableEq J] (U : Matrix I J ℂ)
    (hU : Uᴴ * U = 1) : (U.map star)ᴴ * U.map star = 1 := by
  have e1 : (U.map star)ᴴ = Uᵀ := by
    ext i j
    simp
  have e2 : U.map star = (Uᴴ)ᵀ := by
    ext i j
    simp
  rw [e1, e2, ← Matrix.transpose_mul, hU, Matrix.transpose_one]

/-- The right unitor `Y ⊗ ℂ → Y` is a coisometry. -/
theorem rightUnitorMat_mul_adj :
    Carrier.rightUnitorMat Y * (Carrier.rightUnitorMat Y)ᴴ = 1 := by
  ext a b
  by_cases h : a = b
  · subst h
    simp [Matrix.mul_apply, Carrier.rightUnitorMat, Fintype.sum_prod_type]
  · simp [Matrix.mul_apply, Carrier.rightUnitorMat, Fintype.sum_prod_type, h, Ne.symm h]

end Gram

section Passes

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

include hV hp in
/-- **A component passing two carriers passes every word of the S-host squares.** -/
theorem shostPasses_of (P : F.Carrier X) (Q : F.Carrier Y) (pP : CPass R V P) (pQ : CPass R V Q) :
    SHostPasses R (V := V) P Q where
  pP := pP
  pQ := pQ
  pPQ := passesCarrier_tensor R hV hp P Q pP pQ
  pQP := passesCarrier_tensor R hV hp Q P pQ pP
  pPP := passesCarrier_tensor R hV hp P P pP pP
  pQQ := passesCarrier_tensor R hV hp Q Q pQ pQ
  pP_PP := passesCarrier_tensor R hV hp _ _ pP (passesCarrier_tensor R hV hp P P pP pP)
  pPP_P := passesCarrier_tensor R hV hp _ _ (passesCarrier_tensor R hV hp P P pP pP) pP
  pP_PQ := passesCarrier_tensor R hV hp _ _ pP (passesCarrier_tensor R hV hp P Q pP pQ)
  pPP_Q := passesCarrier_tensor R hV hp _ _ (passesCarrier_tensor R hV hp P P pP pP) pQ
  pP_QP := passesCarrier_tensor R hV hp _ _ pP (passesCarrier_tensor R hV hp Q P pQ pP)
  pPQ_P := passesCarrier_tensor R hV hp _ _ (passesCarrier_tensor R hV hp P Q pP pQ) pP
  pQ_PP := passesCarrier_tensor R hV hp _ _ pQ (passesCarrier_tensor R hV hp P P pP pP)
  pQP_P := passesCarrier_tensor R hV hp _ _ (passesCarrier_tensor R hV hp Q P pQ pP) pP
  pP_QQ := passesCarrier_tensor R hV hp _ _ pP (passesCarrier_tensor R hV hp Q Q pQ pQ)
  pPQ_Q := passesCarrier_tensor R hV hp _ _ (passesCarrier_tensor R hV hp P Q pP pQ) pQ
  pQ_PQ := passesCarrier_tensor R hV hp _ _ pQ (passesCarrier_tensor R hV hp P Q pP pQ)
  pQP_Q := passesCarrier_tensor R hV hp _ _ (passesCarrier_tensor R hV hp Q P pQ pP) pQ
  pQ_QP := passesCarrier_tensor R hV hp _ _ pQ (passesCarrier_tensor R hV hp Q P pQ pP)
  pQQ_P := passesCarrier_tensor R hV hp _ _ (passesCarrier_tensor R hV hp Q Q pQ pQ) pP
  pU := passesCarrier_unitC R hV hp
  pUP := passesCarrier_tensor R hV hp _ _ (passesCarrier_unitC R hV hp) pP
  pPU := passesCarrier_tensor R hV hp _ _ pP (passesCarrier_unitC R hV hp)
  pUQ := passesCarrier_tensor R hV hp _ _ (passesCarrier_unitC R hV hp) pQ
  pQU := passesCarrier_tensor R hV hp _ _ pQ (passesCarrier_unitC R hV hp)

end Passes

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts)

/-- The square root of a natural number squares to it in `ℂ`. -/
theorem star_sqrt_mul_self (x : ℕ) :
    star ((Real.sqrt x : ℝ) : ℂ) * ((Real.sqrt x : ℝ) : ℂ) = (x : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

/-- **The copied points of the two outer codes**: the reference classes of the left (`false`) and of the right
(`true`) chart. -/
abbrev pt (b : Bool) : (outerCodeFamily _ _ M.hL M.hR).X b :=
  Bool.rec (motive := fun b => (outerCodeFamily _ _ M.hL M.hR).X b) charts.left.referenceClass
    charts.right.referenceClass b

/-- The chosen points of the outer codes flip. -/
theorem flips_pt (b : Bool) : (outerCodeFamily _ _ M.hL M.hR).PointFlips b (M.pt b) := by
  cases b
  · exact M.flipsL
  · exact M.flipsR

end OddSupportPair.ShoreMatrices

/-- **The data of one shore** over a code family `F` in which the two outer codes are the sorts `e false`, `e true`
with the copied points `pt` (Lemmas 15.16 and 15.17 for a family containing the outer codes). -/
structure ShoreSide {σ' : Type} [Fintype σ'] [DecidableEq σ'] (F : CodeFamily σ') (e : Bool → σ')
    (pt : ∀ b, F.X (e b)) (q : ℕ) where
  /-- The copied points of the two outer codes carry the point flips of the family (Lemma 13.19, Theorem 15.11). -/
  flips : ∀ b, F.PointFlips (e b) (pt b)
  /-- The own outer code; the position of the shore is that of its copied point `pt s`. -/
  s : Bool
  /-- The fine support. -/
  S : Finset (Fin q)
  [nonemptyS : Nonempty S]
  [classes : Nonempty (Fin (Fintype.card (Fin q) / S.card))]
  card_mul : (S.card : ℂ) * ((Fintype.card (Fin q) / S.card : ℕ) : ℂ) = q
  /-- The fine carrier, the host factor, the wire carrier, its dual and the neutral carrier acting on the wire. -/
  D : F.Carrier S
  A : F.Carrier (Fin q)
  W : F.Carrier (Fin q)
  Wv : F.Carrier (Fin q)
  N : F.Carrier (Fin q)
  D_magic : ∀ t, CarrierMagic (D.pass t)
  D_rowUnit : ∀ t, CarrierRowUnit (D.pass t)
  A_magic : ∀ t, CarrierMagic (A.pass t)
  A_rowUnit : ∀ t, CarrierRowUnit (A.pass t)
  N_magic : ∀ t, CarrierMagic (N.pass t)
  N_rowUnit : ∀ t, CarrierRowUnit (N.pass t)
  /-- The own code passes `D` by the literal exchange; the other code passes `D` and `N` literally at its point. -/
  D_lit : ∀ a b, passageBlock (D.pass (e s)) a b = if a = b then 1 else 0
  D_opp : ∀ y, passageBlock (D.pass (e (!s))) y (pt (!s)) = if y = pt (!s) then 1 else 0
  N_opp : ∀ y, passageBlock (N.pass (e (!s))) y (pt (!s)) = if y = pt (!s) then 1 else 0
  /-- The S-host: the self-passage `r` of `D`, the passage `sm` of `D` through `A`, the twist `u` of the product. -/
  r : Matrix (S × S) (S × S) ℂ
  sm : Matrix (Fin q × S) (S × Fin q) ℂ
  u : Matrix (S × Fin q) (Fin q × S) ℂ
  r_hom : Carrier.Hom (D.tensor D) (D.tensor D) r
  s_hom : Carrier.Hom (D.tensor A) (A.tensor D) sm
  u_hom : Carrier.Hom (A.tensor D) (D.tensor A) u
  laws : SHostMatrixLaws (coordinateCopy (C := S))ᴴ (coordinateCopy (C := Fin q))ᴴ (onesCol S) (onesCol (Fin q))
    r sm u
  hostMul_hom : Carrier.Hom ((D.tensor A).tensor (D.tensor A)) (D.tensor A)
    (Structure.openedMul (coordinateCopy (C := S))ᴴ u (coordinateCopy (C := Fin q))ᴴ)
  host_sdf : SpecialDaggerFrobeniusMatrix
    (Structure.openedMul (coordinateCopy (C := S))ᴴ u (coordinateCopy (C := Fin q))ᴴ) (onesCol (S × Fin q)) 1
  host_rowUnit : ∀ t, CarrierRowUnit ((D.tensor A).pass t)
  host_point : ∀ y, passageBlock ((D.tensor A).pass (e s)) y (pt s) = if y = pt s then 1 else 0
  /-- The chart `G : D ⊗ A → W ⊗ Wᵛ`. -/
  g : Matrix (Fin q × Fin q) (S × Fin q) ℂ
  chart_hom : Carrier.Hom (D.tensor A) (W.tensor Wv) g
  chart_iso : gᴴ * g = 1
  chart_mul : g * Structure.openedMul (coordinateCopy (C := S))ᴴ u (coordinateCopy (C := Fin q))ᴴ =
    (chartUnitScale (Fin q) S)⁻¹ • (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Carrier.leftUnitorMat (Fin q)) *
      (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ) ⊗ₖ
        (1 : Matrix (Fin q) (Fin q) ℂ))) *
        (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Carrier.assocMat (Fin q) (Fin q) (Fin q)) *
          (Carrier.assocMat (Fin q) (Fin q) (Fin q × Fin q))ᴴ)) * (g ⊗ₖ g))
  chart_unit : g * onesCol (S × Fin q) =
    chartUnitScale (Fin q) S • (coordinateCopy (C := Fin q) * (Carrier.onesRow (Fin q))ᴴ)
  scale_ne : chartUnitScale (Fin q) S ≠ 0
  scale_normSq : star (chartUnitScale (Fin q) S) * chartUnitScale (Fin q) S = (S.card : ℂ)
  cap_hom : Carrier.Hom (Wv.tensor W) (Carrier.unitC _) (Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ)
  cup_hom : Carrier.Hom (Carrier.unitC _) (W.tensor Wv) (coordinateCopy (C := Fin q) * (Carrier.onesRow (Fin q))ᴴ)
  /-- The counts of the blocks of the own code at its point. -/
  trace_W : ∀ b, (passageBlock (W.pass (e s)) b (pt s)).trace = (S.card : ℂ)
  trace_E : ∀ b, (passageBlock ((W.tensor Wv).pass (e s)) b (pt s)).trace = (Fintype.card (S × Fin q) : ℂ)
  diag_W : ∀ b y, passageBlock (W.pass (e s)) b (pt s) y y =
    ((Fintype.card (Fin (Fintype.card (Fin q) / S.card)) : ℕ) : ℂ)⁻¹
  diag_N : ∀ b y, star (passageBlock (N.pass (e s)) (pt s) b y y) =
    ((Fintype.card (Fin (Fintype.card (Fin q) / S.card)) : ℕ) : ℂ)⁻¹
  /-- The actions of `N` on `W`. -/
  rightAct_hom : Carrier.Hom (W.tensor N) W (coordinateCopy (C := Fin q))ᴴ
  leftAct_hom : Carrier.Hom (N.tensor W) W (coordinateCopy (C := Fin q))ᴴ
  /-- The seed of the wire and its host vector, kept by the S-host. -/
  w : Matrix (Fin q) Unit ℂ
  w_literal : Carrier.Literal W w
  w_norm : (wᴴ * w) () () = 1
  t : Matrix (S × Fin q) Unit ℂ
  t_hom : Carrier.Hom (Carrier.unitC _) (D.tensor A) t
  chart_t : g * t = (w ⊗ₖ w.map star) * (Carrier.rightUnitorMat Unit)ᴴ
  t_keep : Carrier.assocMat S (Fin q) S * ((1 : Matrix S S ℂ) ⊗ₖ sm) * (Carrier.assocMat S S (Fin q))ᴴ *
      (r ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * Carrier.assocMat S S (Fin q) * ((1 : Matrix S S ℂ) ⊗ₖ t) =
    (t ⊗ₖ (1 : Matrix S S ℂ)) * ((Carrier.leftUnitorMat S)ᴴ * Carrier.rightUnitorMat S)

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts)

/-- **The data of one shore** at the matrices `M` (Lemma 15.16): a side over the outer code family with
the copied points `M.pt`. -/
abbrev Side : Type := ShoreSide (outerCodeFamily _ _ M.hL M.hR) (fun b => b) M.pt q

end OddSupportPair.ShoreMatrices

namespace ShoreSide

attribute [instance] ShoreSide.nonemptyS ShoreSide.classes

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ}

variable (σ : ShoreSide F e pt q) (O : OuterOpening F) {r : ℕ}
  {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (i : Fin (O.n + 2))

/-- **The position** `p` of the copied point of the own code at the slot `i`. -/
abbrev pos : cornerAlg hV := O.cornerPos hV (s := e σ.s) (pt σ.s) i

/-- The position is central. -/
theorem pos_central : ∀ a, σ.pos O hV i * a = a * σ.pos O hV i := O.cornerPos_central hV (σ.flips σ.s) i

/-- The position is idempotent. -/
theorem pos_idem : σ.pos O hV i * σ.pos O hV i = σ.pos O hV i := O.cornerPos_idem hV _ i

/-- The position is self-adjoint. -/
theorem pos_star : star (σ.pos O hV i) = σ.pos O hV i := O.cornerPos_star hV (σ.flips σ.s) i

/-- The position as an endomorphism of the unit bimodule. -/
abbrev posUnit : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV)) :=
  BimCat.centralUnit (σ.pos O hV i) (σ.pos_central O hV i)

variable (pD : CPass O.res V σ.D) (pA : CPass O.res V σ.A) (pW : CPass O.res V σ.W)
  (pWv : CPass O.res V σ.Wv) (pN : CPass O.res V σ.N)

/-- **The position acts equally on both sides of the opened host** `F(D ⊗ A)` (Lemma 15.16). -/
theorem pos_host :
    UnitCommutes (σ.posUnit O hV i)
      (carrierData O.res (σ.D.tensor σ.A) hV hp (passesCarrier_tensor O.res hV hp _ _ pD pA)).letter := by
  rw [BimCat.unitCommutes_iff]
  exact (carrierData O.res (σ.D.tensor σ.A) hV hp (passesCarrier_tensor O.res hV hp _ _ pD pA)).left_eq_right_of_passes
    (O.position (s := e σ.s) (pt σ.s) i)
    (O.position_passesCarrier (σ.D.tensor σ.A) (e σ.s) (pt σ.s) i
      (fun x' => (σ.host_point x').trans (by split_ifs <;> rfl))
      (O.position_central (σ.flips σ.s) i))

/-- **The position acts equally on both sides of `calA = F(D)`** (the own code passes `D` by the literal
exchange). -/
theorem pos_calA :
    UnitCommutes (σ.posUnit O hV i) (carrierData O.res σ.D hV hp pD).letter := by
  rw [BimCat.unitCommutes_iff]
  exact (carrierData O.res σ.D hV hp pD).left_eq_right_of_passes
    (O.position (s := e σ.s) (pt σ.s) i)
    (O.position_passesCarrier σ.D (e σ.s) (pt σ.s) i
      (fun x' => (σ.D_lit x' (pt σ.s)).trans (by split_ifs <;> rfl))
      (O.position_central (σ.flips σ.s) i))

/-- **The cut endomorphism algebra `E_p = M Mᵛ`** of the cut wire `M = pW`, with the scale `a^(1/2) = |S|^(1/2)`
of the chart unit (Lemma 15.16). -/
abbrev shoreEnd : EndAlgebra (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) :=
  BimCat.cutEnd (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.W hV hp pW).letter
    (σ.pos_idem O hV i) (σ.pos_star O hV i) (chartUnitScale (Fin q) σ.S)

/-- The passes of the host words `D`, `A`. -/
abbrev hostPasses : SHostPasses O.res (V := V) σ.D σ.A :=
  shostPasses_of O.res hV hp σ.D σ.A pD pA

/-- **The host map of the chart `G`**: `s = (ι ⊗ jd) Φ F(G)^* : M Mᵛ → F(D ⊗ A)`. -/
abbrev shoreHostMap :
    BimCat.cutObj (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.W hV hp pW).letter
        (σ.pos_idem O hV i) (σ.pos_star O hV i) ⊗
      BimCat.dualObj (BimCat.cutObj (σ.pos O hV i) (σ.pos_central O hV i)
        (carrierData O.res σ.W hV hp pW).letter (σ.pos_idem O hV i) (σ.pos_star O hV i)) ⟶
      (carrierData O.res (σ.D.tensor σ.A) hV hp (passesCarrier_tensor O.res hV hp _ _ pD pA)).letter :=
  hostMap O.res hV hp σ.W σ.Wv σ.cap_hom σ.cup_hom pW pWv (passesCarrier_unitC O.res hV hp)
    (passesCarrier_tensor O.res hV hp _ _ pW pWv) (passesCarrier_tensor O.res hV hp _ _ pWv pW)
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_unitC O.res hV hp) pW)
    (passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_unitC O.res hV hp))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_unitC O.res hV hp) pWv)
    (passesCarrier_tensor O.res hV hp _ _ pWv (passesCarrier_unitC O.res hV hp))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pW pWv) pW)
    (passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_tensor O.res hV hp _ _ pWv pW))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pWv pW) pWv)
    (passesCarrier_tensor O.res hV hp _ _ pWv (passesCarrier_tensor O.res hV hp _ _ pW pWv))
    copy_snake_left copy_snake_right (σ.D.tensor σ.A) σ.chart_hom
    (passesCarrier_tensor O.res hV hp _ _ pD pA) (σ.pos O hV i) (σ.pos_central O hV i)
    (σ.pos_idem O hV i) (σ.pos_star O hV i)

/-- **The corner `p F(W ⊗ Wᵛ) p` lies in the range of the opened chart** (Lemma 15.16). -/
theorem shore_cornerRange (hi : O.sort i = e σ.s) :
    unitLeft (BimCat.centralUnit (σ.pos O hV i) (σ.pos_central O hV i))
        (carrierData O.res (σ.W.tensor σ.Wv) hV hp (passesCarrier_tensor O.res hV hp _ _ pW pWv)).letter ≫
      unitRight (BimCat.centralUnit (σ.pos O hV i) (σ.pos_central O hV i))
        (carrierData O.res (σ.W.tensor σ.Wv) hV hp (passesCarrier_tensor O.res hV hp _ _ pW pWv)).letter ≫
      BimCat.adj (carrierHom O.res hV hp σ.chart_hom (passesCarrier_tensor O.res hV hp _ _ pD pA)
        (passesCarrier_tensor O.res hV hp _ _ pW pWv)) ≫
      carrierHom O.res hV hp σ.chart_hom (passesCarrier_tensor O.res hV hp _ _ pD pA)
        (passesCarrier_tensor O.res hV hp _ _ pW pWv) =
    unitLeft (BimCat.centralUnit (σ.pos O hV i) (σ.pos_central O hV i))
        (carrierData O.res (σ.W.tensor σ.Wv) hV hp (passesCarrier_tensor O.res hV hp _ _ pW pWv)).letter ≫
      unitRight (BimCat.centralUnit (σ.pos O hV i) (σ.pos_central O hV i))
        (carrierData O.res (σ.W.tensor σ.Wv) hV hp (passesCarrier_tensor O.res hV hp _ _ pW pWv)).letter :=
  O.hostChart_cornerRange_of (σ.flips σ.s) σ.host_point σ.trace_E σ.chart_hom σ.chart_iso hV hp
    (passesCarrier_tensor O.res hV hp _ _ pD pA) (passesCarrier_tensor O.res hV hp _ _ pW pWv) i hi
    (σ.pos_central O hV i) (σ.pos_idem O hV i) (σ.pos_star O hV i)

/-- **The S-host** (Lemma 15.16). -/
def shoreHost (hi : O.sort i = e σ.s) : ShoreHost (σ.shoreEnd O hV hp i pW) :=
  have pU : CPass O.res V (Carrier.unitC F) :=
    passesCarrier_unitC O.res hV hp
  have pDA : CPass O.res V (σ.D.tensor σ.A) := passesCarrier_tensor O.res hV hp _ _ pD pA
  have pAD : CPass O.res V (σ.A.tensor σ.D) := passesCarrier_tensor O.res hV hp _ _ pA pD
  have pDD : CPass O.res V (σ.D.tensor σ.D) := passesCarrier_tensor O.res hV hp _ _ pD pD
  have pAA : CPass O.res V (σ.A.tensor σ.A) := passesCarrier_tensor O.res hV hp _ _ pA pA
  have pE : CPass O.res V (σ.W.tensor σ.Wv) := passesCarrier_tensor O.res hV hp _ _ pW pWv
  have pVL : CPass O.res V (σ.Wv.tensor σ.W) := passesCarrier_tensor O.res hV hp _ _ pWv pW
  shostHost (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic)
    (Carrier.hom_copy_of_carrierMagic σ.A σ.A_magic) (hom_onesCol σ.D σ.D_rowUnit)
    (hom_onesCol σ.A σ.A_rowUnit) σ.r_hom σ.s_hom σ.u_hom σ.laws
    (σ.hostPasses O hV hp pD pA) coordinateCopy_specialDaggerFrobenius σ.host_sdf σ.hostMul_hom
    (hom_onesCol (σ.D.tensor σ.A) σ.host_rowUnit) (σ.shoreEnd O hV hp i pW)
    (letterMul_eq_hostProd (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic)
      (Carrier.hom_copy_of_carrierMagic σ.A σ.A_magic) σ.u_hom
      (σ.hostPasses O hV hp pD pA) σ.host_sdf σ.hostMul_hom (hom_onesCol (σ.D.tensor σ.A) σ.host_rowUnit)
      (passesCarrier_tensor O.res hV hp _ _ pDD pAA)
      (passesCarrier_tensor O.res hV hp _ _ pD (passesCarrier_tensor O.res hV hp _ _ pD pAA))
      (passesCarrier_tensor O.res hV hp _ _ pD (passesCarrier_tensor O.res hV hp _ _ pA pDA))
      (passesCarrier_tensor O.res hV hp _ _ pDA pDA)
      (passesCarrier_tensor O.res hV hp _ _ pD (passesCarrier_tensor O.res hV hp _ _ pDA pA))
      (passesCarrier_tensor O.res hV hp _ _ pD (passesCarrier_tensor O.res hV hp _ _ pAD pA))
      (openedMul_copy_eq_chain _))
    (letterUnit_eq_hostUnit (hom_onesCol σ.D σ.D_rowUnit) (hom_onesCol σ.A σ.A_rowUnit)
      (σ.hostPasses O hV hp pD pA) σ.host_sdf σ.hostMul_hom (hom_onesCol (σ.D.tensor σ.A) σ.host_rowUnit)
      onesCol_prod_eq_chain)
    (σ.posUnit O hV i) (σ.pos_host O hV hp i pD pA) (σ.pos_calA O hV hp i pD)
    (σ.shoreHostMap O hV hp i pD pA pW pWv)
    (hostMap_iso O.res hV hp σ.W σ.Wv σ.cap_hom σ.cup_hom pW pWv pU pE pVL
      (passesCarrier_tensor O.res hV hp _ _ pU pW) (passesCarrier_tensor O.res hV hp _ _ pW pU)
      (passesCarrier_tensor O.res hV hp _ _ pU pWv) (passesCarrier_tensor O.res hV hp _ _ pWv pU)
      (passesCarrier_tensor O.res hV hp _ _ pE pW) (passesCarrier_tensor O.res hV hp _ _ pW pVL)
      (passesCarrier_tensor O.res hV hp _ _ pVL pWv) (passesCarrier_tensor O.res hV hp _ _ pWv pE)
      copy_snake_left copy_snake_right (σ.D.tensor σ.A) σ.chart_hom pDA (σ.pos O hV i)
      (σ.pos_central O hV i) (σ.pos_idem O hV i) (σ.pos_star O hV i)
      (σ.shore_cornerRange O hV hp i pD pA pW pWv hi))
    (hostMap_range O.res hV hp σ.W σ.Wv σ.cap_hom σ.cup_hom pW pWv pU pE pVL
      (passesCarrier_tensor O.res hV hp _ _ pU pW) (passesCarrier_tensor O.res hV hp _ _ pW pU)
      (passesCarrier_tensor O.res hV hp _ _ pU pWv) (passesCarrier_tensor O.res hV hp _ _ pWv pU)
      (passesCarrier_tensor O.res hV hp _ _ pE pW) (passesCarrier_tensor O.res hV hp _ _ pW pVL)
      (passesCarrier_tensor O.res hV hp _ _ pVL pWv) (passesCarrier_tensor O.res hV hp _ _ pWv pE)
      copy_snake_left copy_snake_right (σ.D.tensor σ.A) σ.chart_hom pDA (σ.pos O hV i)
      (σ.pos_central O hV i) (σ.pos_idem O hV i) (σ.pos_star O hV i) σ.chart_iso
      (σ.pos_host O hV hp i pD pA))
    (hostMap_mul O.res hV hp σ.W σ.Wv σ.cap_hom σ.cup_hom pW pWv pU pE pVL
      (passesCarrier_tensor O.res hV hp _ _ pU pW) (passesCarrier_tensor O.res hV hp _ _ pW pU)
      (passesCarrier_tensor O.res hV hp _ _ pU pWv) (passesCarrier_tensor O.res hV hp _ _ pWv pU)
      (passesCarrier_tensor O.res hV hp _ _ pE pW) (passesCarrier_tensor O.res hV hp _ _ pW pVL)
      (passesCarrier_tensor O.res hV hp _ _ pVL pWv) (passesCarrier_tensor O.res hV hp _ _ pWv pE)
      copy_snake_left copy_snake_right onesRow_copyAdj_gram copy_onesRowAdj_gram (σ.pos O hV i)
      (σ.pos_central O hV i) (σ.pos_idem O hV i) (σ.pos_star O hV i)
      (passesCarrier_tensor O.res hV hp _ _ pE pE)
      (passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_tensor O.res hV hp _ _ pWv pE))
      (passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_tensor O.res hV hp _ _ pVL pWv))
      (passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_tensor O.res hV hp _ _ pU pWv))
      (σ.D.tensor σ.A) σ.chart_hom pDA (passesCarrier_tensor O.res hV hp _ _ pDA pDA)
      σ.host_sdf σ.hostMul_hom (hom_onesCol (σ.D.tensor σ.A) σ.host_rowUnit) σ.chart_iso
      (σ.shore_cornerRange O hV hp i pD pA pW pWv hi) _ σ.chart_mul)
    (hostMap_unit O.res hV hp σ.W σ.Wv σ.cap_hom σ.cup_hom pW pWv pU pE pVL
      (passesCarrier_tensor O.res hV hp _ _ pU pW) (passesCarrier_tensor O.res hV hp _ _ pW pU)
      (passesCarrier_tensor O.res hV hp _ _ pU pWv) (passesCarrier_tensor O.res hV hp _ _ pWv pU)
      (passesCarrier_tensor O.res hV hp _ _ pE pW) (passesCarrier_tensor O.res hV hp _ _ pW pVL)
      (passesCarrier_tensor O.res hV hp _ _ pVL pWv) (passesCarrier_tensor O.res hV hp _ _ pWv pE)
      copy_snake_left copy_snake_right onesRow_copyAdj_gram copy_onesRowAdj_gram (σ.D.tensor σ.A)
      σ.chart_hom pDA (σ.pos O hV i) (σ.pos_central O hV i) (σ.pos_idem O hV i) (σ.pos_star O hV i)
      σ.host_sdf σ.hostMul_hom (hom_onesCol (σ.D.tensor σ.A) σ.host_rowUnit) _ σ.chart_unit)
    (BimCat.cutObj (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.D hV hp pD).letter
      (σ.pos_idem O hV i) (σ.pos_star O hV i))
    (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.D hV hp pD).letter
      (σ.pos_idem O hV i) (σ.pos_star O hV i))
    (BimCat.cutι_iso (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.D hV hp pD).letter
      (σ.pos_idem O hV i) (σ.pos_star O hV i))
    (BimCat.cutι_range (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.D hV hp pD).letter
      (σ.pos_idem O hV i) (σ.pos_star O hV i))

/-- The projection of the S-host of the shore is the position unit. -/
theorem shoreHost_p (hi : O.sort i = e σ.s) :
    (σ.shoreHost O hV hp i pD pA pW pWv hi).p = σ.posUnit O hV i := rfl

/-- The structure map of the S-host of the shore is the S-host map of the shore. -/
theorem shoreHost_s (hi : O.sort i = e σ.s) :
    (σ.shoreHost O hV hp i pD pA pW pWv hi).s = σ.shoreHostMap O hV hp i pD pA pW pWv := rfl

/-- **The rank fraction of the position on the wire** (Lemma 15.16): `Tr_W(l(p) r(k)) = |S| τ(k)`. -/
theorem shore_trace (hi : O.sort i = e σ.s) (k : cornerAlg hV) :
    ((carrierData O.res σ.W hV hp pW).letter.bim.left (σ.pos O hV i) *
      (carrierData O.res σ.W hV hp pW).letter.bim.right (op k)).trace =
      (σ.S.card : ℂ) * (cornerRefFrobenius hV).τ k :=
  O.trace_position σ.W hV hp pW (s := e σ.s) (pt σ.s) i hi σ.trace_W k

/-- **The laws of `E_p = M Mᵛ`** at the position (Lemma 15.16). -/
theorem shoreEnd_laws (hi : O.sort i = e σ.s) : (σ.shoreEnd O hV hp i pW).Laws :=
  BimCat.cutEnd_laws (σ.shore_trace O hV hp i pW hi) σ.scale_normSq σ.scale_ne

/-- The endomorphism algebra of the shore wire satisfies the snake identity. -/
theorem shoreEnd_snake : (σ.shoreEnd O hV hp i pW).Snake :=
  BimCat.cutEnd_snake σ.scale_ne

/-- The endomorphism algebra of the shore wire satisfies the dual snake identity. -/
theorem shoreEnd_snakeDual : (σ.shoreEnd O hV hp i pW).SnakeDual :=
  BimCat.cutEnd_snakeDual σ.scale_ne

/-- The evaluation of the shore wire is normalized. -/
theorem shoreEnd_evNorm (hi : O.sort i = e σ.s) : (σ.shoreEnd O hV hp i pW).EvNorm :=
  BimCat.cutEnd_evNorm (σ.shore_trace O hV hp i pW hi) σ.scale_normSq σ.scale_ne

/-- The wire module `D M` of `E_p` transported by the S-host (Lemma 15.16). -/
abbrev shoreModule (hi : O.sort i = e σ.s) :
    DaggerModule ((σ.shoreEnd O hV hp i pW).toFrobenius (σ.shoreEnd_laws O hV hp i pW hi)) :=
  ((σ.shoreEnd O hV hp i pW).wireModule (σ.shoreEnd_laws O hV hp i pW hi)
    (σ.shoreEnd_snake O hV hp i pW)).transport (σ.shoreHost O hV hp i pD pA pW pWv hi).corner.host
    ((σ.shoreHost O hV hp i pD pA pW pWv hi).corner.host_mul (σ.shoreEnd_laws O hV hp i pW hi))
    ((σ.shoreHost O hV hp i pD pA pW pWv hi).corner.host_unit (σ.shoreEnd_laws O hV hp i pW hi))
    ((σ.shoreHost O hV hp i pD pA pW pWv hi).corner.host_comul (σ.shoreEnd_laws O hV hp i pW hi))

/-- **The descended probe** `P = Mᵛ ⊗_(E_p) (D M)` (Lemma 15.16): the range of the balancing projection. -/
abbrev shoreProbeObj (hi : O.sort i = e σ.s) : BimCat (cornerRefFrobenius hV) :=
  BimCat.rangeObj (EndAlgebra.balancing (σ.shoreModule O hV hp i pD pA pW pWv hi))
    (EndAlgebra.balancing_idem _ (σ.shoreEnd_evNorm O hV hp i pW hi))
    (EndAlgebra.balancing_adjoint _ (σ.shoreEnd_evNorm O hV hp i pW hi))

/-- The splitting `P → Mᵛ ⊗ (D M)` of the balancing projection. -/
abbrev shoreProbeι (hi : O.sort i = e σ.s) :
    σ.shoreProbeObj O hV hp i pD pA pW pWv hi ⟶
      (σ.shoreEnd O hV hp i pW).Md ⊗ ((σ.shoreHost O hV hp i pD pA pW pWv hi).corner.DF.obj ⊗
        (σ.shoreEnd O hV hp i pW).M) :=
  BimCat.rangeι (EndAlgebra.balancing (σ.shoreModule O hV hp i pD pA pW pWv hi))
    (EndAlgebra.balancing_idem _ (σ.shoreEnd_evNorm O hV hp i pW hi))
    (EndAlgebra.balancing_adjoint _ (σ.shoreEnd_evNorm O hV hp i pW hi))

/-- **The descended probe at the S-host** (Lemma 15.16). -/
abbrev shoreProbe (hi : O.sort i = e σ.s) :
    (σ.shoreEnd O hV hp i pW).FrobeniusProbe (σ.shoreEnd_laws O hV hp i pW hi)
      (σ.shoreEnd_snake O hV hp i pW) :=
  (σ.shoreHost O hV hp i pD pA pW pWv hi).probe (σ.shoreEnd_laws O hV hp i pW hi)
    (σ.shoreEnd_snake O hV hp i pW) (σ.shoreProbeObj O hV hp i pD pA pW pWv hi)
    (σ.shoreProbeι O hV hp i pD pA pW pWv hi)
    (BimCat.rangeι_iso _ (EndAlgebra.balancing_idem _ (σ.shoreEnd_evNorm O hV hp i pW hi))
      (EndAlgebra.balancing_adjoint _ (σ.shoreEnd_evNorm O hV hp i pW hi)))
    (BimCat.rangeι_range _ (EndAlgebra.balancing_idem _ (σ.shoreEnd_evNorm O hV hp i pW hi))
      (EndAlgebra.balancing_adjoint _ (σ.shoreEnd_evNorm O hV hp i pW hi)))

/-! ### The fixed seed line (Lemma 15.16) -/

/-- **The bra `w̄` of the seed is natural for the outer codes.** -/
theorem seedBra_hom : Carrier.Hom (Carrier.unitC _) σ.Wv (σ.w.map star) := by
  have h := (σ.cup_hom.comp ((OuterOpening.hom_unitC_of_literal σ.W σ.w_literal).adjoint.kron
    (Carrier.Hom.id σ.Wv))).comp (Carrier.hom_unitor σ.Wv)
  rwa [leftUnitor_bra_cup] at h

/-- **The opened seed host vector**: `U F(t)` in `F(D ⊗ A)`. -/
abbrev seedHostState : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶
    (carrierData O.res (σ.D.tensor σ.A) hV hp (passesCarrier_tensor O.res hV hp _ _ pD pA)).letter :=
  (unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
    carrierHom O.res hV hp σ.t_hom (passesCarrier_unitC O.res hV hp)
      (passesCarrier_tensor O.res hV hp _ _ pD pA)

/-- **The opened S-host passes the opened seed host vector literally** (from the other side). -/
theorem shostPassage_seedHost :
    (ρ_ (carrierData O.res σ.D hV hp pD).letter).inv ≫
      ((carrierData O.res σ.D hV hp pD).letter ◁ σ.seedHostState O hV hp pD pA) ≫
      (shostPassage σ.r_hom σ.s_hom σ.laws (σ.hostPasses O hV hp pD pA)).map =
    (λ_ (carrierData O.res σ.D hV hp pD).letter).inv ≫
      (σ.seedHostState O hV hp pD pA ▷ (carrierData O.res σ.D hV hp pD).letter) := by
  have pU := passesCarrier_unitC O.res hV hp
  have pDU := passesCarrier_tensor O.res hV hp _ _ pD pU
  have pUD := passesCarrier_tensor O.res hV hp _ _ pU pD
  have hct : Carrier.Hom (σ.D.tensor (Carrier.unitC _)) ((Carrier.unitC _).tensor σ.D)
      ((Carrier.leftUnitorMat σ.S)ᴴ * Carrier.rightUnitorMat σ.S) :=
    (Carrier.hom_rightUnitor σ.D).comp (Carrier.hom_unitor σ.D).adjoint
  have hkeep := shostPassage_keep (hV := hV) (hp := hp) (hr := σ.r_hom) (hs := σ.s_hom)
    (L := σ.laws)
    (π := σ.hostPasses O hV hp pD pA) (Carrier.unitC _) pU pDU pUD σ.t_hom hct σ.t_keep
  have hthru := tensorOpened_throughUnit (R := O.res) (hV := hV) (hp := hp) pU (Carrier.Hom.id _) hct
    pD pU pDU pUD pUD pDU (by
      rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_assoc, rightUnitorMat_mul_adj, Matrix.mul_one])
  rw [carrierHom_id, Category.comp_id] at hthru
  rw [MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [hkeep, reassoc_of% hthru, ← MonoidalCategory.comp_whiskerRight]

/-- **The passage of the S-host passes the opened seed host vector literally.** -/
theorem shoreHost_passes_seedHost (hi : O.sort i = e σ.s) :
    PassesState (σ.shoreHost O hV hp i pD pA pW pWv hi).c (σ.seedHostState O hV hp pD pA) :=
  Passage.passesState_reverse _ (σ.shostPassage_seedHost O hV hp pD pA)

/-- The cut seed `v = σ ι^*` of the cut wire `M = pW`. -/
abbrev cutSeed : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ (σ.shoreEnd O hV hp i pW).M :=
  O.wireSeed σ.W hV hp pW σ.w_literal ≫
    BimCat.adj (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.W hV hp pW).letter
      (σ.pos_idem O hV i) (σ.pos_star O hV i))

/-- **The host image of the seed state** (Lemma 15.16): the host map sends `|v⟩⟨v|` to `a^(1/2)` times the
opened seed host vector cut by `p` on both sides. -/
theorem seedState_host (hi : O.sort i = e σ.s) :
    (σ.shoreEnd O hV hp i pW).seedState (σ.cutSeed O hV hp i pW) ≫
        (σ.shoreHost O hV hp i pD pA pW pWv hi).s =
      chartUnitScale (Fin q) σ.S • (σ.seedHostState O hV hp pD pA ≫
        unitLeft (σ.posUnit O hV i)
          (carrierData O.res (σ.D.tensor σ.A) hV hp (passesCarrier_tensor O.res hV hp _ _ pD pA)).letter ≫
        unitRight (σ.posUnit O hV i)
          (carrierData O.res (σ.D.tensor σ.A) hV hp (passesCarrier_tensor O.res hV hp _ _ pD pA)).letter) := by
  have pU := passesCarrier_unitC O.res hV hp
  have hw := OuterOpening.hom_unitC_of_literal σ.W σ.w_literal
  have hseed : O.wireSeed σ.W hV hp pW σ.w_literal =
      (unitCarrierIso O.res hV hp pU).hom ≫ carrierHom O.res hV hp hw pU pW :=
    seed_eq_unitState O.res hV hp σ.W pW pU hw _
  have h := hostMap_seedCurry (R := O.res) (hV := hV) (hp := hp) (P := σ.W) (Q := σ.Wv)
    (hcap := σ.cap_hom) (hcup := σ.cup_hom) (pP := pW) (pQ := pWv) (pU := pU)
    (pPQ := passesCarrier_tensor O.res hV hp _ _ pW pWv) (pQP := passesCarrier_tensor O.res hV hp _ _ pWv pW)
    (pUP := passesCarrier_tensor O.res hV hp _ _ pU pW) (pPU := passesCarrier_tensor O.res hV hp _ _ pW pU)
    (pUQ := passesCarrier_tensor O.res hV hp _ _ pU pWv) (pQU := passesCarrier_tensor O.res hV hp _ _ pWv pU)
    (pPQ_P := passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pW pWv) pW)
    (pP_QP := passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_tensor O.res hV hp _ _ pWv pW))
    (pQP_Q := passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pWv pW) pWv)
    (pQ_PQ := passesCarrier_tensor O.res hV hp _ _ pWv (passesCarrier_tensor O.res hV hp _ _ pW pWv))
    (snakeL := copy_snake_left) (snakeR := copy_snake_right) (hcapG := onesRow_copyAdj_gram)
    (hcupG := copy_onesRowAdj_gram) (H := σ.D.tensor σ.A) (hG := σ.chart_hom)
    (pH := passesCarrier_tensor O.res hV hp _ _ pD pA) (z := σ.pos O hV i) (hz := σ.pos_central O hV i)
    (hidem := σ.pos_idem O hV i) (hstar := σ.pos_star O hV i) σ.chart_iso
    (chartUnitScale (Fin q) σ.S) hw σ.seedBra_hom (leftUnitor_bra_cup σ.w)
    (Carrier.unitC _) pU (passesCarrier_tensor O.res hV hp _ _ pU pU)
    (passesCarrier_tensor O.res hV hp _ _ pU pWv) hw σ.t_hom σ.chart_t
    (unitCarrierIso O.res hV hp pU).hom
  change EndAlgebra.seedCurry (σ.shoreEnd O hV hp i pW) (σ.cutSeed O hV hp i pW)
    (σ.cutSeed O hV hp i pW) ≫ σ.shoreHostMap O hV hp i pD pA pW pWv = _
  unfold cutSeed
  rw [hseed]
  simp only [Category.assoc] at h ⊢
  exact h

/-- **The S-host fixes the seed line** (Lemma 15.16): the field `fixed` of the shore packages. -/
theorem shore_fixed (hi : O.sort i = e σ.s) :
    EndAlgebra.FixesState (σ.shoreProbe O hV hp i pD pA pW pWv hi).c
      ((σ.shoreEnd O hV hp i pW).seedState (σ.cutSeed O hV hp i pW)) := by
  apply ShoreHost.probe_fixesState
  have h := (σ.shoreHost_passes_seedHost O hV hp i pD pA pW pWv hi).cut _
    (σ.pos_calA O hV hp i pD) (chartUnitScale (Fin q) σ.S)
  convert h using 2
  exact σ.seedState_host O hV hp i pD pA pW pWv hi

/-! ### The actions of `N` on the wire, the traces and the packages (Lemma 15.16) -/

/-- **The statement that the S-host fixes the curries of the positions of the own code** (Lemma 15.16): for every
slot `k` some state of `E_p` acting on the cut wire as the right multiplication by the position at `k` is fixed by the
S-host. -/
def OppFixed (hi : O.sort i = e σ.s) : Prop :=
  ∀ k : Fin (O.n + 2), ∃ t, EndAlgebra.FixesState (σ.shoreProbe O hV hp i pD pA pW pWv hi).c t ∧
    (σ.shoreEnd O hV hp i pW).stateAct t = unitRight (σ.posUnit O hV k) (σ.shoreEnd O hV hp i pW).M

/-- **The opened neutral algebra** `N = F(N)` (Lemma 15.16). -/
abbrev shoreN : FrobeniusAlgebra (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) :=
  Decision.Spaces.Pair.BalObj.toBimFrobenius (openedFrobeniusAlgebra
    (fun _ : Unit => carrierLetterData O.res σ.N hV hp σ.N_magic σ.N_rowUnit pN) ())

/-- **The right action of `N` on the wire**: the opened pointwise product `W ⊗ N → W`. -/
abbrev shoreRW : (carrierData O.res σ.W hV hp pW).letter ⊗ (σ.shoreN O hV hp pN).obj ⟶
    (carrierData O.res σ.W hV hp pW).letter :=
  O.wireRightAct hV hp σ.rightAct_hom pW pN (passesCarrier_tensor O.res hV hp _ _ pW pN)

/-- **The left action of `N` on the wire**: the opened pointwise product `N ⊗ W → W`. -/
abbrev shoreLamW : (σ.shoreN O hV hp pN).obj ⊗ (carrierData O.res σ.W hV hp pW).letter ⟶
    (carrierData O.res σ.W hV hp pW).letter :=
  O.wireLeftAct hV hp σ.leftAct_hom pW pN (passesCarrier_tensor O.res hV hp _ _ pN pW)

/-- The right action of the shore algebra on the wire is associative. -/
theorem shoreRW_assoc :
    ((carrierData O.res σ.W hV hp pW).letter ◁ (σ.shoreN O hV hp pN).mul) ≫ σ.shoreRW O hV hp pW pN =
      (α_ _ _ _).inv ≫ (σ.shoreRW O hV hp pW pN ▷ (σ.shoreN O hV hp pN).obj) ≫ σ.shoreRW O hV hp pW pN :=
  O.wireRightAct_assoc hV hp σ.N_magic σ.N_rowUnit pW pN σ.rightAct_hom
    (passesCarrier_tensor O.res hV hp _ _ pW pN)

/-- The right action of the shore algebra on the wire is unital. -/
theorem shoreRW_unit :
    (ρ_ (carrierData O.res σ.W hV hp pW).letter).inv ≫
        ((carrierData O.res σ.W hV hp pW).letter ◁ (σ.shoreN O hV hp pN).unit) ≫
        σ.shoreRW O hV hp pW pN = 𝟙 _ :=
  O.wireRightAct_unit hV hp σ.N_magic σ.N_rowUnit pW pN σ.rightAct_hom
    (passesCarrier_tensor O.res hV hp _ _ pW pN)

/-- The right action of the shore algebra on the wire satisfies the dagger condition. -/
theorem shoreRW_dagger :
    ActDagger (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) (N := σ.shoreN O hV hp pN)
      (carrierData O.res σ.W hV hp pW).letter (σ.shoreRW O hV hp pW pN) :=
  O.wireRightAct_dagger hV hp σ.N_magic σ.N_rowUnit pW pN σ.rightAct_hom
    (passesCarrier_tensor O.res hV hp _ _ pW pN)

/-- The left action of the shore algebra on the wire is associative. -/
theorem shoreLamW_assoc :
    ((σ.shoreN O hV hp pN).mul ▷ (carrierData O.res σ.W hV hp pW).letter) ≫ σ.shoreLamW O hV hp pW pN =
      (α_ _ _ _).hom ≫ ((σ.shoreN O hV hp pN).obj ◁ σ.shoreLamW O hV hp pW pN) ≫ σ.shoreLamW O hV hp pW pN :=
  O.wireLeftAct_assoc hV hp σ.N_magic σ.N_rowUnit pW pN σ.leftAct_hom
    (passesCarrier_tensor O.res hV hp _ _ pN pW)

/-- The left action of the shore algebra on the wire is unital. -/
theorem shoreLamW_unit :
    (λ_ (carrierData O.res σ.W hV hp pW).letter).inv ≫
        ((σ.shoreN O hV hp pN).unit ▷ (carrierData O.res σ.W hV hp pW).letter) ≫
        σ.shoreLamW O hV hp pW pN = 𝟙 _ :=
  O.wireLeftAct_unit hV hp σ.N_magic σ.N_rowUnit pW pN σ.leftAct_hom
    (passesCarrier_tensor O.res hV hp _ _ pN pW)

/-- The left action of the shore algebra on the wire satisfies the dagger condition. -/
theorem shoreLamW_dagger :
    MoritaWire.LeftDagger (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))
      (σ.shoreN O hV hp pN) (W := (carrierData O.res σ.W hV hp pW).letter) (σ.shoreLamW O hV hp pW pN) :=
  O.wireLeftAct_dagger hV hp σ.N_magic σ.N_rowUnit pW pN σ.leftAct_hom
    (passesCarrier_tensor O.res hV hp _ _ pN pW)

/-- **The seed of the wire** `v : K → W` (Lemma 15.16). -/
abbrev shoreSeed : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ (carrierData O.res σ.W hV hp pW).letter :=
  O.wireSeed σ.W hV hp pW σ.w_literal

/-- The seed of the shore wire is an isometry. -/
theorem shoreSeed_iso : σ.shoreSeed O hV hp pW ≫ BimCat.adj (σ.shoreSeed O hV hp pW) = 𝟙 _ :=
  O.wireSeed_iso σ.W hV hp pW σ.w_literal σ.w_norm

/-- **The seed is central for the two actions of `N`** (Lemma 15.16). -/
theorem shoreSeed_central :
    (ρ_ (σ.shoreN O hV hp pN).obj).inv ≫ ((σ.shoreN O hV hp pN).obj ◁ σ.shoreSeed O hV hp pW) ≫
        σ.shoreLamW O hV hp pW pN =
      (λ_ (σ.shoreN O hV hp pN).obj).inv ≫ (σ.shoreSeed O hV hp pW ▷ (σ.shoreN O hV hp pN).obj) ≫
        σ.shoreRW O hV hp pW pN :=
  O.wireSeed_central' hV hp pW pN σ.rightAct_hom σ.leftAct_hom
    (passesCarrier_tensor O.res hV hp _ _ pW pN) (passesCarrier_tensor O.res hV hp _ _ pN pW) σ.w_literal

/-- The number `h` of outer classes of `S`. -/
abbrev classCount : ℂ := (Fintype.card (Fin (Fintype.card (Fin q) / σ.S.card)) : ℂ)

/-- The scale `c_R = a^(1/2) h^(1/2)` of the right trace. -/
abbrev shoreCR : ℂ :=
  chartUnitScale (Fin q) σ.S * ((Real.sqrt (Fintype.card (Fin (Fintype.card (Fin q) / σ.S.card))) : ℝ) : ℂ)

/-- **The right trace of the cut right action** (Lemma 15.16): `c̄_R c_R t = N.unit^*`. -/
theorem shore_htrN (hi : O.sort i = e σ.s) :
    (star σ.shoreCR * σ.shoreCR) • EndAlgebra.rightTrace (σ.shoreEnd O hV hp i pW)
        (BimCat.cutWireAct (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.W hV hp pW).letter
          (σ.pos_idem O hV i) (σ.pos_star O hV i) (σ.shoreRW O hV hp pW pN)) =
      BimCat.adj (σ.shoreN O hV hp pN).unit := by
  have h := O.rightTrace_wire_eq_counit_of σ.W σ.N σ.rightAct_hom σ.N_magic σ.N_rowUnit hV hp pW pN
    (passesCarrier_tensor O.res hV hp _ _ pW pN) (pt σ.s) i hi (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    σ.diag_W (σ.pos_central O hV i) (σ.pos_idem O hV i) (σ.pos_star O hV i) σ.scale_ne
  have e : star σ.shoreCR * σ.shoreCR =
      star (chartUnitScale (Fin q) σ.S) * chartUnitScale (Fin q) σ.S *
        ((Fintype.card (Fin (Fintype.card (Fin q) / σ.S.card)) : ℕ) : ℂ) := by
    rw [star_mul', ← OddSupportPair.ShoreMatrices.star_sqrt_mul_self]
    ring
  rw [e]
  exact h

/-- **The position is full in `N`** (Lemma 15.16): `h • m^* (r(p) ⊗ 1) m = 1`. -/
theorem shore_full (hi : O.sort i = e σ.s) :
    σ.classCount • (BimCat.adj (σ.shoreN O hV hp pN).mul ≫
        (unitRight (σ.posUnit O hV i) (σ.shoreN O hV hp pN).obj ▷ (σ.shoreN O hV hp pN).obj) ≫
        (σ.shoreN O hV hp pN).mul) = 𝟙 (σ.shoreN O hV hp pN).obj :=
  O.full_position_of_at σ.N σ.N_magic σ.N_rowUnit hV hp pN (pt σ.s) (σ.flips σ.s)
    (fun _ : Unit => carrierLetterData O.res σ.N hV hp σ.N_magic σ.N_rowUnit pN) () rfl i hi
    (σ.pos_central O hV i) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) σ.diag_N

/-- The square root `h^(1/2)` of the fullness constant. -/
abbrev shoreCW : ℂ := ((Real.sqrt (Fintype.card (Fin (Fintype.card (Fin q) / σ.S.card))) : ℝ) : ℂ)

/-- The squared modulus of the wire scalar of the shore is the class count. -/
theorem shoreCW_normSq : star σ.shoreCW * σ.shoreCW = σ.classCount :=
  OddSupportPair.ShoreMatrices.star_sqrt_mul_self _

/-- **`N` commutes with every bimodule in dimension** (Lemma 15.16). -/
theorem shore_free (X : BimCat (cornerRefFrobenius hV)) :
    BimCat.bimDimData.dim (X ⊗ (σ.shoreN O hV hp pN).obj) =
      BimCat.bimDimData.dim ((σ.shoreN O hV hp pN).obj ⊗ X) :=
  (carrierData O.res σ.N hV hp pN).bimDim_tensor_comm X

/-- The cut right action of `N` on `M = pW`. -/
abbrev shoreCutAct : (σ.shoreEnd O hV hp i pW).M ⊗ (σ.shoreN O hV hp pN).obj ⟶ (σ.shoreEnd O hV hp i pW).M :=
  BimCat.cutWireAct (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.W hV hp pW).letter
    (σ.pos_idem O hV i) (σ.pos_star O hV i) (σ.shoreRW O hV hp pW pN)

/-- **The statement that the S-host commutes with `π = piOf (phiOf c_R)`**, `c_R` times the orthogonal projection
of `E_p` onto `A = M ⊗_N Mᵛ` (Lemma 15.16): the field `hcpi` of the shore packages. -/
def HcPi (hi : O.sort i = e σ.s) : Prop :=
  (EndAlgebra.piOf (σ.shoreEnd O hV hp i pW) (σ.shoreCutAct O hV hp i pW pN)
      (EndAlgebra.phiOf (σ.shoreEnd O hV hp i pW) (σ.shoreCutAct O hV hp i pW pN) σ.shoreCR) ▷
      (σ.shoreProbe O hV hp i pD pA pW pWv hi).DF.obj) ≫ (σ.shoreProbe O hV hp i pD pA pW pWv hi).c.map =
    (σ.shoreProbe O hV hp i pD pA pW pWv hi).c.map ≫
      ((σ.shoreProbe O hV hp i pD pA pW pWv hi).DF.obj ◁
        EndAlgebra.piOf (σ.shoreEnd O hV hp i pW) (σ.shoreCutAct O hV hp i pW pN)
          (EndAlgebra.phiOf (σ.shoreEnd O hV hp i pW) (σ.shoreCutAct O hV hp i pW pN) σ.shoreCR))

/-- **The packages of a shore** (Lemma 15.16): the cut endomorphism algebra at the position with
its rank fraction `a = |S|`, the S-host, the descended probe, the fixed seed line, the two actions of `N` on the wire
with their laws and the central seed, the right trace, the fullness of the position in `N` and the dimension count,
given the commutation of the S-host with the projection onto `A` (`HcPi`). -/
def shorePackages (hi : O.sort i = e σ.s) (hcpi : σ.HcPi O hV hp i pD pA pW pWv pN hi) {ho hq : ℕ}
    (own : Fin ho → (𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))))
    (opp : Fin hq → (𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV)))) :
    BimCat.ShorePackages (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.W hV hp pW).letter
      (σ.pos_idem O hV i) (σ.pos_star O hV i) (chartUnitScale (Fin q) σ.S)
      (σ.shoreSeed O hV hp pW) BimCat.bimDimData own opp where
  hc := σ.scale_ne
  a := (σ.S.card : ℂ)
  htr := σ.shore_trace O hV hp i pW hi
  hca := σ.scale_normSq
  hseed := σ.shoreSeed_iso O hV hp pW
  H := σ.shoreHost O hV hp i pD pA pW pWv hi
  hpH := rfl
  P := σ.shoreProbeObj O hV hp i pD pA pW pWv hi
  ι := σ.shoreProbeι O hV hp i pD pA pW pWv hi
  iso := BimCat.rangeι_iso _ _ _
  range := BimCat.rangeι_range _ _ _
  fixed := σ.shore_fixed O hV hp i pD pA pW pWv hi
  N := σ.shoreN O hV hp pN
  rW := σ.shoreRW O hV hp pW pN
  lamW := σ.shoreLamW O hV hp pW pN
  ra := σ.shoreRW_assoc O hV hp pW pN
  ru := σ.shoreRW_unit O hV hp pW pN
  rd := σ.shoreRW_dagger O hV hp pW pN
  la := σ.shoreLamW_assoc O hV hp pW pN
  lu := σ.shoreLamW_unit O hV hp pW pN
  ld := σ.shoreLamW_dagger O hV hp pW pN
  hcent := σ.shoreSeed_central O hV hp pW pN
  cR := σ.shoreCR
  htrN := σ.shore_htrN O hV hp i pW pN hi
  hcpi := hcpi
  free := σ.shore_free O hV hp pN _
  h' := σ.classCount
  full := σ.shore_full O hV hp i pN hi
  cW := σ.shoreCW
  hcW := σ.shoreCW_normSq

end ShoreSide

end SymPlGH.Evaluation.Odd
