module

public import SymPlGH.Paper.Section15BundlesPartCFamily
public import SymPlGH.Paper.Section13StepsFamilyTree
public import SymPlGH.Paper.PrintedForms.CompositeCompletion
public import SymPlGH.Evaluation.Odd.Codes.FrobSlotFrame
public import SymPlGH.Evaluation.Odd.Codes.WordCentral
public import SymPlGH.Evaluation.Odd.Codes.FrobWordCarrierCable
public import SymPlGH.Evaluation.Odd.Codes.FrobMergedLines
public import SymPlGH.Evaluation.Frames.ResolvedFrame
public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws
public import SymPlGH.Paper.Section13TreeProductActions
public import SymPlGH.Evaluation.Odd.Codes.FrobWordCarrier
public import SymPlGH.Evaluation.Odd.Codes.FrobMergeLaws

@[expose] public section

/-!
# Lemma 15.67 ((5c) The bundles, and one numbering) as printed

The bundles of the label wires of the grades, of the centre, of `J` and of `J′` (`partCFamily`) are ordinary wires with
realisable products and units, which pass one another, the coarse label wires and every leg; with `𝒞_L` and `𝒞_R` they
form one family of codes (`jointFamily`), and one numbering of the whole family is adjoined to every string of legs,
with Lemma 13.19 and Lemmas 13.17, 13.18 and 13.19.

The numbering of the family is a resolution `R` of the regular frame of coordinates `C` of the family: the algebra `𝒩`
of numberings is `(C.compMul R.ι, C.compUnit R.ι)` (`frobRegAlg`), the passage of the list wire through a carrier `V`
restricted to the numberings is `R.carrierPass V` (`frobRefPass`), the renumberings act by `R.α` and `π_g = m (1 ⊗ α_g)`
(the resolved frame `R.toResolvedFrame`); the list algebra is the slotwise product of the frame word (`frobListAlg`),
with the passages `C.framePass V` (`frobListPass`), and `p = ι ιᴴ` is the projection onto the numberings.

* `resolved_renumberings`: Lemma 13.27 (a)–(c) for every resolved frame;
* `passCompress_successiveCarrier`, `frobRefPass_tensor`: the list wire passes a tensor carrier one factor after the
  other;
* `frobNumbering_statement`, `frob_numbering`: Lemma 13.19 for the family;
* `frobTree_statement`, `frob_tree`: Lemma 13.17 for the family;
* `frobRenumberings_statement`, `frob_renumberings`: Lemma 13.27 for the family;
* `frobRestriction_statement`, `frob_restriction`: Lemma 13.19 for the family;
* `pointImage`, `coordProd`, `coordUnit`, `point_numbering`: Lemma 13.19(b) in the label basis, in coordinates;
* `sum_star_m_smul_z`: Lemma 13.19(b) without a basis, through the slot readers;
* `passCompress_natural`, `frob_carrierMap`: Lemma 13.19(d) for the family;
* `frobLabels_statement`, `frob_labels`: Lemma 13.19(b), (d) for the family;
* `frobTensorN_statement`, `frob_tensorN`: Lemma 13.17(e) for the family;
* `partC_code_P`: the codes of the joint family are ordinary wires.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.OneRestriction
  SymPlGH.Paper.Renumberings SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Frames (ResolvedFrame framePi)
open SymPlGH.Evaluation.Odd.Chains (basisCol)
open SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily (mat mat_isDiagram)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### Lemma 13.18 (a)–(c) for a resolved frame -/

section Resolved

variable {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ] {k : ℕ} (Fr : ResolvedFrame Γ k)

/-- The projection `Q_g = π_g^* π_g` onto the component of `g`. -/
def frameQ (g : Γ) : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ :=
  (framePi Fr.mul Fr.α g)ᴴ * framePi Fr.mul Fr.α g

theorem frameQ_mul (g h : Γ) : frameQ Fr g * frameQ Fr h = if g = h then frameQ Fr g else 0 := by
  unfold frameQ
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (framePi Fr.mul Fr.α g), Fr.pi_orth g h]
  split_ifs with e
  · subst e; rw [Matrix.one_mul]
  · rw [Matrix.zero_mul, Matrix.mul_zero]

theorem frameQ_adjoint (g : Γ) : (frameQ Fr g)ᴴ = frameQ Fr g := by
  simp only [frameQ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem resolved_frob (i j a b : Fin k) :
    ∑ t, Fr.mul i (a, t) * star (Fr.mul b (t, j)) = ∑ t, star (Fr.mul t (i, j)) * Fr.mul t (a, b) := by
  simpa only [Matrix.conjTranspose_apply] using Fr.frobenius i j a b

/-- **Lemma 13.27 (a)–(c) for a resolved frame**: (a) `π_g π_h^* = [g = h]` and `∑ π_g^* π_g = 1`, so the
`Q_g` are pairwise orthogonal projections with sum `1`; (b) `π_g` commutes with the left action and
`π_g (η ⊗ η' η'') = π_g (η ⊗ η') α_g(η'')`; (c) at a branching `(π_g ⊗ π_h) δ` vanishes on the component of `k'`
unless `k' = g h`. -/
theorem resolved_renumberings :
    (∀ g h, framePi Fr.mul Fr.α g * (framePi Fr.mul Fr.α h)ᴴ = if g = h then 1 else 0) ∧
    ∑ g, (framePi Fr.mul Fr.α g)ᴴ * framePi Fr.mul Fr.α g = 1 ∧
    (∀ g h, frameQ Fr g * frameQ Fr h = if g = h then frameQ Fr g else 0) ∧ (∀ g, (frameQ Fr g)ᴴ = frameQ Fr g) ∧
    (∀ g (i a b c : Fin k), ∑ t, framePi Fr.mul Fr.α g i (t, c) * Fr.mul t (a, b) =
      ∑ t, Fr.mul i (a, t) * framePi Fr.mul Fr.α g t (b, c)) ∧
    (∀ g (i a b c : Fin k), ∑ t, framePi Fr.mul Fr.α g i (a, t) * Fr.mul t (b, c) =
      ∑ t, ∑ s, Fr.mul i (t, s) * framePi Fr.mul Fr.α g t (a, b) * Fr.α g s c) ∧
    (∀ g h k', k' ≠ g * h → branch Fr.mul Fr.unit Fr.α g h * (framePi Fr.mul Fr.α k')ᴴ = 0) :=
  ⟨Fr.pi_orth, Fr.pi_complete, frameQ_mul Fr, frameQ_adjoint Fr,
    fun g i a b c => pi_leftAction Fr.mul_assoc g i a b c,
    fun g i a b c => pi_rightProduct Fr.mul_assoc Fr.α_mul_hom g i a b c,
    fun g h k' hk => branch_component Fr.mul_assoc Fr.unit_mul (resolved_frob Fr) Fr.α_one Fr.α_mul
      Fr.α_unitary Fr.α_mul_hom Fr.α_unit Fr.pi_orth g h k' hk⟩

end Resolved

/-! ### Compressed passages through a successive passage -/

section Compress

variable {X Y U : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U] {k : ℕ}

/-- **The compression of a successive passage is the successive passage of the compressions**, when the compression
is by an isometry `ι` whose range projection the second passage carries. -/
theorem passCompress_successiveCarrier (ι : Matrix U (Fin k) ℂ) (iso : ιᴴ * ι = 1)
    (A : Matrix (X × U) (U × X) ℂ) (B : Matrix (Y × U) (U × Y) ℂ) (hB : MatrixPassNatural B B (ι * ιᴴ)) :
    Evaluation.Odd.Codes.passCompress ι (successiveCarrierPassage A B) =
      successiveCarrierPassage (Evaluation.Odd.Codes.passCompress ι A) (Evaluation.Odd.Codes.passCompress ι B) := by
  apply passage_ext_blocks
  intro l' l
  ext ⟨y₁, y₂⟩ ⟨z₁, z₂⟩
  rw [passageBlock_successiveCarrierPassage, passageBlock_passCompress]
  simp only [passageBlock_successiveCarrierPassage, passageBlock_passCompress, Matrix.sum_apply,
    Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul, Fintype.sum_prod_type]
  set bp : U → U → ℂ := fun H C => passageBlock A H C y₁ z₁
  set bq : U → U → ℂ := fun A' H => passageBlock B A' H y₂ z₂
  have hc : ∀ A' H, ∑ H', (ι * ιᴴ) H' H * bq A' H' = ∑ A'', (ι * ιᴴ) A' A'' * bq A'' H := by
    intro A' H
    have e := congrFun (congrFun ((matrixPassNatural_iff_block B B (ι * ιᴴ)).mp hB A' H) y₂) z₂
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using e
  have hp : ∀ H' H, (ι * ιᴴ) H' H = ∑ h, ι H' h * star (ι H h) := by
    intro H' H
    simp only [Matrix.mul_apply, conjTranspose_apply]
  have hstar : ∀ (A' : U) (l' : Fin k), ∑ A'', star (ι A'' l') * (ι * ιᴴ) A'' A' = star (ι A' l') := by
    intro A' l'
    have e : ιᴴ * (ι * ιᴴ) = ιᴴ := by rw [← Matrix.mul_assoc, iso, Matrix.one_mul]
    have h := congrFun (congrFun e l') A'
    rw [Matrix.mul_apply] at h
    simpa only [conjTranspose_apply] using h
  change ∑ A', ∑ C, star (ι A' l') * ι C l * ∑ H, bp H C * bq A' H =
    ∑ h, (∑ H, ∑ C, star (ι H h) * ι C l * bp H C) * (∑ A', ∑ H', star (ι A' l') * ι H' h * bq A' H')
  symm
  calc ∑ h, (∑ H, ∑ C, star (ι H h) * ι C l * bp H C) * (∑ A', ∑ H', star (ι A' l') * ι H' h * bq A' H')
      = ∑ H, ∑ C, ∑ A', ι C l * star (ι A' l') * bp H C * ∑ H', (ι * ιᴴ) H' H * bq A' H' := by
        simp only [hp]
        simp only [Finset.sum_mul]
        simp only [Finset.mul_sum]
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun H _ => ?_)
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun C _ => ?_)
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun A' _ => ?_)
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun H' _ => ?_)
        refine Finset.sum_congr rfl fun h _ => ?_
        ring
    _ = ∑ H, ∑ C, ∑ A', ι C l * star (ι A' l') * bp H C * ∑ A'', (ι * ιᴴ) A' A'' * bq A'' H := by
        simp only [hc]
    _ = ∑ H, ∑ C, ∑ A'', ι C l * bp H C * bq A'' H * ∑ A', star (ι A' l') * (ι * ιᴴ) A' A'' := by
        refine Finset.sum_congr rfl fun H _ => Finset.sum_congr rfl fun C _ => ?_
        simp only [Finset.mul_sum]
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun A'' _ =>
          Finset.sum_congr rfl fun A' _ => ?_)
        ring
    _ = ∑ A', ∑ C, star (ι A' l') * ι C l * ∑ H, bp H C * bq A' H := by
        simp only [hstar]
        simp only [Finset.mul_sum]
        rw [SymPlGH.Evaluation.Odd.Fine.sum_three_rev]
        refine Finset.sum_congr rfl fun A' _ => Finset.sum_congr rfl fun C _ =>
          Finset.sum_congr rfl fun H _ => ?_
        ring

end Compress

/-! ### The algebra of numberings of a family of codes, and the passages of its list wire -/

section Frob

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k)

/-- **The algebra `𝒩` of numberings of the family** as a regular algebra. -/
def frobRegAlg : RegAlgebra (Fin k) ℂ where
  mul := C.compMul R.ι
  unit i := C.compUnit R.ι i ()
  unit_mul := R.compUnit_mul

/-- **The passage of the list wire through a carrier, restricted to the numberings** (`P_{𝒩Y}`). -/
def frobRefPass {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y) : RefPassage (Fin k) Y ℂ where
  c := R.carrierPass V
  cinv := (R.carrierPass V)ᴴ
  c_cinv := (R.carrierPass_unitary V).2
  cinv_c := (R.carrierPass_unitary V).1

theorem frobRegAlg_assoc : (frobRegAlg R).Assoc := R.compMul_assoc

theorem frobRegAlg_mul_unit (i a : Fin k) :
    ∑ b, (frobRegAlg R).unit b * (frobRegAlg R).mul i (a, b) = if i = a then 1 else 0 :=
  R.mul_compUnit i a

theorem frobRefPass_productLaw {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y) :
    SymPlGH.Paper.PassageProductLaw (frobRegAlg R) (frobRefPass R V) :=
  fun y' v x y x' => R.carrierPass_mul V y' v x y x'

theorem frobRefPass_unit {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y) :
    (frobRefPass R V).PassUnit (frobRegAlg R) :=
  fun y' v y => R.carrierPass_unit V y' v y

/-- **The list wire passes a tensor carrier one factor after the other.** -/
theorem carrierPass_tensor {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (V : F.Carrier Y) (W : F.Carrier Z) :
    R.carrierPass (V.tensor W) = successiveCarrierPassage (R.carrierPass V) (R.carrierPass W) := by
  change Evaluation.Odd.Codes.passCompress R.ι ((V.tensor W).cable C.frameWord) = _
  rw [FrobCodeFamily.Carrier.cable_tensor]
  exact passCompress_successiveCarrier R.ι R.iso _ _ (R.framePass_range W)

theorem frobRefPass_tensor {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (V : F.Carrier Y) (W : F.Carrier Z) :
    frobRefPass R (V.tensor W) = (frobRefPass R V).cable (frobRefPass R W) := by
  apply SymPlGH.Paper.StepsFamilyTree.refPassage_ext
  ext ⟨⟨y, z⟩, v⟩ ⟨u, ⟨y₀, z₀⟩⟩
  rw [RefPassage.cable_c_apply]
  change R.carrierPass (V.tensor W) ((y, z), v) (u, (y₀, z₀)) = _
  rw [carrierPass_tensor R V W]
  have h := congrFun (congrFun (passageBlock_successiveCarrierPassage (R.carrierPass V)
    (R.carrierPass W) v u) (y, z)) (y₀, z₀)
  simp only [passageBlock, Matrix.sum_apply, Matrix.kroneckerMap_apply] at h
  exact h

/-! #### Lemma 13.19 -/

/-- **Lemma 13.19 for a family of codes**, at every carrier `V`: (a) the passage `P_{𝒩V}` of the list wire
restricted to the numberings is unitary, carries `1_𝒩` across, satisfies the product law with the product of `𝒩`, and
commutes with the renumberings; the passage of the list wire itself commutes with the projection `p = ι ιᴴ` onto the
numberings, with the product of the list wire and with its unit; (b) the images `γ_x(e_h)` of the code at the slots
(`R.z`) carry the unit to `1`, the product to the product, and pass the carrier with the code (`R.image`); (c) the maps
`β_x` are a unitary onto the copies of `𝒩`: `∑_h γ_x(e_h) γ_{x'}(e_h)^* = [x = x']` and
`∑_x γ_x(e_h)^* γ_x(e_{h'}) = P_{h h'}`, and for two wires side by side the crossing of the codes turns into the
exchange of the images, `β_{xy}(1 ⊗ P) = β_{yx}`. -/
def frobNumbering_statement : Prop :=
  (∀ {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y),
    ((R.carrierPass V)ᴴ * R.carrierPass V = 1 ∧ R.carrierPass V * (R.carrierPass V)ᴴ = 1) ∧
    (frobRefPass R V).PassUnit (frobRegAlg R) ∧
    SymPlGH.Paper.PassageProductLaw (frobRegAlg R) (frobRefPass R V) ∧
    (∀ g : C.SlotPerm, MatrixPassNatural (R.carrierPass V) (R.carrierPass V) (R.α g)) ∧
    MatrixPassNatural (C.framePass V) (C.framePass V) (R.ι * R.ιᴴ) ∧
    (∀ (y' : Y) (v x : F.word C.frameWord) (y : Y) (y'' : F.word C.frameWord),
      ∑ t, V.cable C.frameWord (y', v) (t, y) * F.wordM C.frameWord t (x, y'') =
        ∑ y₁, ∑ s, ∑ t, V.cable C.frameWord (y₁, s) (y'', y) * V.cable C.frameWord (y', t) (x, y₁) *
          F.wordM C.frameWord v (t, s)) ∧
    MatrixPassNatural (unitCarrierPassage (H := Y)) (V.cable C.frameWord) (mat (F.wordUnit C.frameWord)) ∧
    (∀ (c : F.LineP) (j : C.PlaceQ) (y : Y), R.carrierPass V * columnTensor (R.image c j) (basisCol y) =
      ∑ y', ∑ c', V.linePassage y' c' c y • columnTensor (basisCol y') (R.image c' j))) ∧
  (∀ (s : σ) (x : C.X s), ∑ h, (F.code s).η h () • R.z s h x = 1) ∧
  (∀ (s : σ) (h h' : (F.code s).H) (x : C.X s),
    ∑ g, (F.code s).m g (h, h') • R.z s g x = R.z s h' x * R.z s h x) ∧
  (∀ (s : σ) (x x' : C.X s), ∑ h, R.z s h x * (R.z s h x')ᴴ = if x = x' then 1 else 0) ∧
  (∀ (s : σ) (h h' : (F.code s).H), ∑ x, (R.z s h x)ᴴ * R.z s h' x = (F.code s).P h h' • (1 : Matrix (Fin k) (Fin k) ℂ)) ∧
  (∀ (s t : σ) (h : (F.code s).H) (h' : (F.code t).H) (x : C.X s) (y : C.X t),
    ∑ g : (F.code t).H × (F.code s).H, F.T s t g (h, h') • (R.z s g.2 x * R.z t g.1 y) = R.z t h' y * R.z s h x)

theorem frob_numbering : frobNumbering_statement R :=
  ⟨fun V => ⟨R.carrierPass_unitary V, frobRefPass_unit R V, frobRefPass_productLaw R V,
      fun g => R.carrierPass_natural_α V g, R.framePass_range V, F.cable_passMul V C.frameWord,
      V.cable_natural (mat_isDiagram (F.wordUnit C.frameWord)), fun c j y => R.carrierPass_image V c j y⟩,
    R.sum_unit_smul_z, R.sum_mul_smul_z, R.sum_z_mul_conjTranspose, R.sum_conjTranspose_z_mul,
    R.sum_cross_smul_z⟩

/-! #### Lemma 13.17 -/

/-- **Lemma 13.25 for a family of codes.** Completions over the algebra `𝒩` of numberings of the family, with the
passages of the list wire through carriers of the family: (a) `f̂` commutes with both actions, is the only such map
with `f̂(1 ⊗ 1 ⊗ y) = 1 ⊗ f(y)`, and is `η ⊗ η' ⊗ y ↦ η η' ⊗ f(y)` when `f` commutes with the passages; (b) `(q f)^` is
the composition node of `q̂` and `f̂`, entry by entry; (c) the completion of `f ⊗ f'` is the tensor node of `f̂` and
`f̂'`, the list wire passing the tensor carrier one factor after the other; (d) a number `z`, read as a map of the
empty string, has `ẑ(η ⊗ η') = z η η'`; and the reference tree of every expression is the completion of its value. -/
def frobTree_statement : Prop :=
  (∀ {Y V Y'' X X' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
    [Fintype Y''] [DecidableEq Y''] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    (P : F.Carrier Y) (Q : F.Carrier V) (Q'' : F.Carrier Y'') (PX : F.Carrier X)
    (PX' : F.Carrier X') (f : Matrix V Y ℂ) (q : Matrix Y'' V ℂ) (f' : Matrix X' X ℂ),
    -- (a)
    ((∀ x : Fin k → ℂ, completion (frobRegAlg R) (frobRefPass R P) (frobRefPass R Q) f * edgeLeftAct (frobRegAlg R) x =
        (leftMulR (frobRegAlg R) x ⊗ₖ (1 : Matrix V V ℂ)) *
          completion (frobRegAlg R) (frobRefPass R P) (frobRefPass R Q) f) ∧
      (∀ z : Fin k → ℂ, completion (frobRegAlg R) (frobRefPass R P) (frobRefPass R Q) f *
          SymPlGH.Paper.edgeRightAct (frobRegAlg R) (frobRefPass R P) z =
        SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R Q) z *
          completion (frobRegAlg R) (frobRefPass R P) (frobRefPass R Q) f) ∧
      completion (frobRegAlg R) (frobRefPass R P) (frobRefPass R Q) f * SymPlGH.Paper.edgeUnits (frobRegAlg R) =
        SymPlGH.Paper.unitCols (frobRegAlg R) * f ∧
      (∀ T : Matrix (Fin k × V) ((Fin k × Fin k) × Y) ℂ,
        (∀ x : Fin k → ℂ, T * edgeLeftAct (frobRegAlg R) x = (leftMulR (frobRegAlg R) x ⊗ₖ (1 : Matrix V V ℂ)) * T) →
        (∀ z : Fin k → ℂ, T * SymPlGH.Paper.edgeRightAct (frobRegAlg R) (frobRefPass R P) z =
          SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R Q) z * T) →
        T * SymPlGH.Paper.edgeUnits (frobRegAlg R) = SymPlGH.Paper.unitCols (frobRegAlg R) * f →
        T = completion (frobRegAlg R) (frobRefPass R P) (frobRefPass R Q) f) ∧
      ((frobRefPass R Q).c * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) =
          (f ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * (frobRefPass R P).c →
        completion (frobRegAlg R) (frobRefPass R P) (frobRefPass R Q) f =
          Matrix.of fun p r => (frobRegAlg R).mul p.1 r.1 * f p.2 r.2)) ∧
    -- (b)
    (completion (frobRegAlg R) (frobRefPass R P) (frobRefPass R Q'') (q * f) =
        compNode (frobRegAlg R) (completion (frobRegAlg R) (frobRefPass R Q) (frobRefPass R Q'') q)
          (completion (frobRegAlg R) (frobRefPass R P) (frobRefPass R Q) f) ∧
      ∀ (i : Fin k) (y'' : Y'') (a b : Fin k) (y : Y),
        completion (frobRegAlg R) (frobRefPass R P) (frobRefPass R Q'') (q * f) (i, y'') ((a, b), y) =
          ∑ t, ∑ v : V, completion (frobRegAlg R) (frobRefPass R Q) (frobRefPass R Q'') q (i, y'') ((a, t), v) *
            ∑ u, (frobRegAlg R).unit u *
              completion (frobRegAlg R) (frobRefPass R P) (frobRefPass R Q) f (t, v) ((u, b), y)) ∧
    -- (c)
    completion (frobRegAlg R) (frobRefPass R (P.tensor PX)) (frobRefPass R (Q.tensor PX')) (f ⊗ₖ f') =
      tensorNode (frobRegAlg R) (frobRefPass R P)
        (completion (frobRegAlg R) (frobRefPass R P) (frobRefPass R Q) f)
        (completion (frobRegAlg R) (frobRefPass R PX) (frobRefPass R PX') f') ∧
    -- (d)
    (∀ (z : Matrix Unit Unit ℂ) (i a b : Fin k),
      completion (frobRegAlg R) (RefPassage.trivial (Fin k) ℂ) (RefPassage.trivial (Fin k) ℂ) z (i, ()) ((a, b), ()) =
        z () () * (frobRegAlg R).mul i (a, b))) ∧
  -- the reference tree of an expression is the completion of its value
  (∀ {m : ℕ} {S : CouponSignature m} (dim : Fin m → ℕ) (P : ∀ a, F.Carrier (Fin (dim a)))
    (mat : ∀ j, Matrix (WordIdx dim (S.output j)) (WordIdx dim (S.input j)) ℂ)
    {u v : List (Fin m)} (e : Expr S u v),
    Expr.refValue (frobRegAlg R) dim (fun a => frobRefPass R (P a)) mat e =
      completion (frobRegAlg R) (wordPassage (fun a => frobRefPass R (P a)) u)
        (wordPassage (fun a => frobRefPass R (P a)) v) (Expr.value dim mat e))

theorem frob_tree : frobTree_statement R := by
  refine ⟨fun P Q Q'' PX PX' f q f' => ?_, fun {_ _} dim P mat {_ _} e => Expr.refValue_eq_completion (frobRegAlg R) dim _ mat e⟩
  refine ⟨SymPlGH.Paper.completion_actions (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R)
      (frobRefPass R P) (frobRefPass R Q) (frobRefPass_productLaw R P) (frobRefPass_productLaw R Q)
      (frobRefPass_unit R P) (frobRefPass_unit R Q) f,
    SymPlGH.Paper.completion_comp_printed (frobRegAlg R) (frobRefPass R P) (frobRefPass R Q) (frobRefPass R Q'') q f,
    ?_, completion_trivial (frobRegAlg R)⟩
  rw [frobRefPass_tensor, frobRefPass_tensor]
  exact completion_tensor (frobRegAlg R) (frobRefPass R P) (frobRefPass R Q) (frobRefPass R PX) (frobRefPass R PX') f f'

/-! #### Lemma 13.18 -/

/-- **Lemma 13.27 (a)–(c) for a family of codes**, in the algebra of numberings `𝒩` with the renumberings
`α_g` and `π_g = m (1 ⊗ α_g)`: (a) `π_g π_h^* = [g = h]`, `∑ π_g^* π_g = 1`, so the `Q_g` are pairwise orthogonal
projections with sum `1`; (b) `π_g` commutes with the left action, `π_g(η ⊗ η' η'') = π_g(η ⊗ η') α_g(η'')`, and the
renumberings pass every carrier of the family, and `α_g` moves the slot embedding of a point to that of its image;
(c) at a branching `(π_g ⊗ π_h) δ` vanishes on the component of `k'`
unless `k' = g h`. -/
def frobRenumberings_statement : Prop :=
  (∀ g h : C.SlotPerm, framePi (C.compMul R.ι) R.α g * (framePi (C.compMul R.ι) R.α h)ᴴ = if g = h then 1 else 0) ∧
  ∑ g : C.SlotPerm, (framePi (C.compMul R.ι) R.α g)ᴴ * framePi (C.compMul R.ι) R.α g = 1 ∧
  (∀ g h : C.SlotPerm, frameQ R.toResolvedFrame g * frameQ R.toResolvedFrame h =
    if g = h then frameQ R.toResolvedFrame g else 0) ∧
  (∀ g : C.SlotPerm, (frameQ R.toResolvedFrame g)ᴴ = frameQ R.toResolvedFrame g) ∧
  (∀ (g : C.SlotPerm) (i a b c : Fin k), ∑ t, framePi (C.compMul R.ι) R.α g i (t, c) * C.compMul R.ι t (a, b) =
    ∑ t, C.compMul R.ι i (a, t) * framePi (C.compMul R.ι) R.α g t (b, c)) ∧
  (∀ (g : C.SlotPerm) (i a b c : Fin k), ∑ t, framePi (C.compMul R.ι) R.α g i (a, t) * C.compMul R.ι t (b, c) =
    ∑ t, ∑ s, C.compMul R.ι i (t, s) * framePi (C.compMul R.ι) R.α g t (a, b) * R.α g s c) ∧
  (∀ {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y) (g : C.SlotPerm),
    R.carrierPass V * (R.α g ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ R.α g) * R.carrierPass V) ∧
  (∀ (g : C.SlotPerm) (s : σ) (x : C.X s), R.α g * (R.ιᴴ * C.gmat s x) = R.ιᴴ * C.gmat s (g s x)) ∧
  (∀ g h k' : C.SlotPerm, k' ≠ g * h →
    branch (C.compMul R.ι) (fun i => C.compUnit R.ι i ()) R.α g h * (framePi (C.compMul R.ι) R.α k')ᴴ = 0)

theorem frob_renumberings : frobRenumberings_statement R := by
  obtain ⟨a1, a2, a3, a4, b1, b2, c1⟩ := resolved_renumberings R.toResolvedFrame
  exact ⟨a1, a2, a3, a4, b1, b2, fun V g => R.carrierPass_natural_α V g, R.α_mul_conjTranspose_ι_mul_gmat, c1⟩

/-! #### Lemma 13.19 -/

variable (hP : ∀ s, (F.code s).P = 1)

include hP in
/-- **The algebra of lists of the family**: the slotwise product of the frame word and its unit, a unital algebra
since the codes are ordinary wires (`P = 1`). -/
def frobListAlg : RegAlgebra C.frameCode.H ℂ where
  mul := C.fullMul
  unit i := C.fullUnit i ()
  unit_mul := by
    intro i b
    have h := congrFun (congrFun (F.wordM_laws C.frameWord (F.wordProj_eq_one hP C.frameWord)).leftUnit i) b
    simp only [Matrix.mul_apply, insertLeftUnit, kronecker_apply, Matrix.one_apply, submatrix_apply, id_eq,
      Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    refine (Finset.sum_congr rfl fun x _ => ?_).trans h
    exact mul_comm _ _

/-- **The passage of the list wire through a carrier**: the cable of the codes of the frame word. -/
def frobListPass {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y) :
    RefPassage C.frameCode.H Y ℂ where
  c := C.framePass V
  cinv := (C.framePass V)ᴴ
  c_cinv := (V.cable_unitary C.frameWord).2
  cinv_c := (V.cable_unitary C.frameWord).1

/-- **Lemma 13.28 for a family of ordinary wires.** With `p = ι ιᴴ` the projection of the lists onto the
numberings: `p` commutes with the product of the list wire on either factor and is carried unchanged across every
carrier of the family; hence `f̂^list (p ⊗ 1 ⊗ 1) = (p ⊗ 1) f̂^list = f̂^list (1 ⊗ p ⊗ 1)`, and the restriction of
`(p ⊗ 1) f̂^list` to `𝒩 ⊗ 𝒩 ⊗ Y` is `f̂`, the completion over the algebra of numberings of the family. -/
def frobRestriction_statement : Prop :=
  C.fullMul * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix C.frameCode.H C.frameCode.H ℂ)) =
      R.ι * R.ιᴴ * C.fullMul ∧
  C.fullMul * ((1 : Matrix C.frameCode.H C.frameCode.H ℂ) ⊗ₖ (R.ι * R.ιᴴ)) =
      R.ι * R.ιᴴ * C.fullMul ∧
  (∀ {Z : Type} [Fintype Z] [DecidableEq Z] (V : F.Carrier Z),
    C.framePass V * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) =
      ((1 : Matrix Z Z ℂ) ⊗ₖ (R.ι * R.ιᴴ)) * C.framePass V) ∧
  ∀ {Y V : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
    (P : F.Carrier Y) (Q : F.Carrier V) (f : Matrix V Y ℂ),
    completion (frobListAlg hP) (frobListPass P) (frobListPass Q) f *
        (((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix C.frameCode.H C.frameCode.H ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix V V ℂ)) * completion (frobListAlg hP) (frobListPass P) (frobListPass Q) f ∧
    ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix V V ℂ)) * completion (frobListAlg hP) (frobListPass P) (frobListPass Q) f =
      completion (frobListAlg hP) (frobListPass P) (frobListPass Q) f *
        (((1 : Matrix C.frameCode.H C.frameCode.H ℂ) ⊗ₖ (R.ι * R.ιᴴ)) ⊗ₖ (1 : Matrix Y Y ℂ)) ∧
    (R.ιᴴ ⊗ₖ (1 : Matrix V V ℂ)) *
        (((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix V V ℂ)) * completion (frobListAlg hP) (frobListPass P) (frobListPass Q) f) *
        ((R.ι ⊗ₖ R.ι) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      completion (frobRegAlg R) (frobRefPass R P) (frobRefPass R Q) f

theorem frob_restriction : frobRestriction_statement R hP := by
  have mulL : (frobListAlg hP).mul * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix C.frameCode.H C.frameCode.H ℂ)) =
      R.ι * R.ιᴴ * (frobListAlg hP).mul := R.fullMul_mul_range_kronecker_one
  have mulR : (frobListAlg hP).mul * ((1 : Matrix C.frameCode.H C.frameCode.H ℂ) ⊗ₖ (R.ι * R.ιᴴ)) =
      R.ι * R.ιᴴ * (frobListAlg hP).mul := R.fullMul_mul_one_kronecker_range
  have carry : ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (V : F.Carrier Z),
      (frobListPass (C := C) V).c * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) =
        ((1 : Matrix Z Z ℂ) ⊗ₖ (R.ι * R.ιᴴ)) * (frobListPass (C := C) V).c := fun V => R.framePass_range V
  refine ⟨mulL, mulR, fun V => carry V, fun P Q f => ?_⟩
  have proj := completion_projection (frobListAlg hP) (frobListPass P) (frobListPass Q) f mulL mulR
    (carry P) (carry Q)
  refine ⟨proj.1, proj.2, ?_⟩
  rw [restrict_completion (frobListAlg hP) (frobListPass P) (frobListPass Q) f mulL (carry P) (carry Q) rfl R.iso]
  have hA : restrictAlgebra (frobListAlg hP) mulL (rfl : R.ι * R.ιᴴ = R.ι * R.ιᴴ) R.iso = frobRegAlg R := by
    unfold restrictAlgebra frobRegAlg
    congr 1
    · exact (R.compMul_eq_fullMul).symm
    · funext i
      rw [R.compUnit_eq_fullUnit]
      simp only [restrictUnit, frobListAlg, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hPass : ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (V : F.Carrier Z),
      restrictPassage (frobListPass V) (carry V) (rfl : R.ι * R.ιᴴ = R.ι * R.ιᴴ) R.iso = frobRefPass R V := by
    intro Z _ _ V
    apply SymPlGH.Paper.StepsFamilyTree.refPassage_ext
    rfl
  rw [hA, hPass, hPass]

end Frob

/-! ### Lemma 13.19(b) in the label basis, 13.15(d) and 13.17(e) -/

section Labels

open CategoryTheory
open SymPlGH.Record.Direct (copyProduct unitColumn)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} (C : F.Coords)

/-- **The label numbered `x` at the label `a`, in coordinates** (Lemma 13.19, `γ_x(e_a)`): the column of the label `a`
of the coordinates of the slot embedding `γ_x` of the place `x`, a vector of the list wire in coordinates, whose basis
vectors `e_u` are indexed by the lists `u`. -/
def pointImage (s : σ) (x a : C.X s) : wordOf C.X C.frameWord → ℂ :=
  fun u => C.read [s] C.frameWord (C.frameEmb s x) u ((wordOne C.X s).symm a)

/-- **The product of the algebra of numberings, in coordinates**: the regular product of the frame, read in the
coordinates. -/
def coordProd (v w : wordOf C.X C.frameWord → ℂ) : wordOf C.X C.frameWord → ℂ :=
  C.read (C.frameWord ++ C.frameWord) C.frameWord (F.wordMul C.frameWord ≫ F.injProj C.frameWord) *ᵥ
    fun p => v (wordAppend C.X C.frameWord C.frameWord p).1 * w (wordAppend C.X C.frameWord C.frameWord p).2

/-- **The unit `1_𝒩` of the algebra of numberings, in coordinates**: the regular unit of the frame, read in the
coordinates. -/
def coordUnit : wordOf C.X C.frameWord → ℂ :=
  fun u => C.read [] C.frameWord (F.wordUnit C.frameWord ≫ F.injProj C.frameWord) u (show wordOf C.X [] from ())

/-- In coordinates `γ_x(e_a)` is the sum of the `e_u` over the numberings `u` that give the label `a` the number `x`. -/
theorem pointImage_apply (s : σ) (x a : C.X s) (u : wordOf C.X C.frameWord) :
    pointImage C s x a u = if Regular C.X C.frameWord u ∧
      C.slotVal (C.framePos ⟨s, x⟩) (C.frameWord_get ⟨s, x⟩) u = a then 1 else 0 := by
  unfold pointImage
  rw [FrobCodeFamily.Coords.frameEmb, C.read_slotEmb]
  simp only [submatrix_apply, id_eq, Equiv.apply_symm_apply, diagonal_mul, graphMat, of_apply]
  by_cases hR : Regular C.X C.frameWord u
  · by_cases ha : C.slotVal (C.framePos ⟨s, x⟩) (C.frameWord_get ⟨s, x⟩) u = a
    · simp [hR, ha]
    · have ha' : ¬ a = C.slotVal (C.framePos ⟨s, x⟩) (C.frameWord_get ⟨s, x⟩) u := fun e => ha e.symm
      simp [hR, ha, ha']
  · simp [hR]

/-- In coordinates the product of `𝒩` is the product of the coefficients at the numberings. -/
theorem coordProd_apply (v w : wordOf C.X C.frameWord → ℂ) (u : wordOf C.X C.frameWord) :
    coordProd C v w u = if Regular C.X C.frameWord u then v u * w u else 0 := by
  unfold coordProd
  rw [C.read_regMul]
  simp only [mulVec, dotProduct, submatrix_apply, id_eq]
  rw [← (wordAppend C.X C.frameWord C.frameWord).symm.sum_comp]
  simp only [Equiv.apply_symm_apply, diagonal_mul, Fintype.sum_prod_type, copyProduct]
  by_cases hR : Regular C.X C.frameWord u
  · simp only [hR, ite_true, one_mul]
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single u]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · intro b _ hb
      exact Finset.sum_eq_zero fun c _ => by simp [hb]
    · simp
  · simp [hR]

/-- In coordinates `1_𝒩` is the sum of the `e_u` over the numberings. -/
theorem coordUnit_apply (u : wordOf C.X C.frameWord) :
    coordUnit C u = if Regular C.X C.frameWord u then 1 else 0 := by
  unfold coordUnit
  rw [C.read_regUnit]
  simp [diagonal_mul, unitColumn]

/-- **Lemma 13.19(b) in the label basis**: in coordinates, `γ_x(e_a) γ_{x'}(e_a) = [x = x'] γ_x(e_a)`, so that the
images of `γ_x` and `γ_{x'}` are orthogonal for `x ≠ x'`, and `∑_x γ_x(e_a) = 1_𝒩` for every label `a`: a numbering
takes the value `a` at exactly one number. -/
theorem point_numbering (s : σ) (a : C.X s) :
    (∀ x x' : C.X s, coordProd C (pointImage C s x a) (pointImage C s x' a) =
      if x = x' then pointImage C s x a else 0) ∧
    ∑ x : C.X s, pointImage C s x a = coordUnit C := by
  refine ⟨fun x x' => ?_, ?_⟩
  · funext u
    by_cases hx : x = x'
    · subst hx
      simp only [ite_true]
      rw [coordProd_apply]
      simp only [pointImage_apply]
      by_cases hR : Regular C.X C.frameWord u
      · simp only [hR, ite_true, true_and]
        split_ifs <;> simp
      · simp [hR]
    · simp only [hx, ite_false, Pi.zero_apply]
      rw [coordProd_apply]
      simp only [pointImage_apply]
      by_cases hR : Regular C.X C.frameWord u
      · have hne : ¬ (C.slotVal (C.framePos ⟨s, x⟩) (C.frameWord_get ⟨s, x⟩) u = a ∧
            C.slotVal (C.framePos ⟨s, x'⟩) (C.frameWord_get ⟨s, x'⟩) u = a) := by
          rintro ⟨e1, e2⟩
          have e := (C.slotVal_eq_iff _ _ _ _ u).1 (e1.trans e2.symm)
          exact hx (eq_of_heq (Sigma.mk.inj (C.framePos.injective (hR e))).2)
        simp only [hR, ite_true, true_and]
        by_cases h1 : C.slotVal (C.framePos ⟨s, x⟩) (C.frameWord_get ⟨s, x⟩) u = a
        · have h2 : ¬ C.slotVal (C.framePos ⟨s, x'⟩) (C.frameWord_get ⟨s, x'⟩) u = a := fun h2 => hne ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
      · simp [hR]
  · funext u
    rw [Finset.sum_apply, coordUnit_apply]
    simp only [pointImage_apply]
    by_cases hR : Regular C.X C.frameWord u
    · simp only [hR, true_and, ite_true]
      exact C.sum_slotVal_frame s u hR a
    · simp [hR]

variable {C} {k : ℕ} (R : C.FrameResolution k)

/-- **Lemma 13.15(b), the first statement without a basis**: `γ_x(·) γ_{x'}(·)` applied to the copying tensor
`m^*` of the code is `[x = x'] γ_x`, read through the slot readers `z_h(x)` (the right multiplications by `γ_x(e_h)`). -/
theorem sum_star_m_smul_z (s : σ) (h : (F.code s).H) (x x' : C.X s) :
    ∑ p : (F.code s).H × (F.code s).H, star ((F.code s).m h p) • (R.z s p.2 x' * R.z s p.1 x) =
      if x = x' then R.z s h x else 0 := by
  have e1 : ∀ g g' : (F.code s).H, star ((F.code s).m h (g, g')) • (R.z s g' x' * R.z s g x) =
      ∑ i, ((F.code s).cup i g' * (F.code s).m g (h, i)) • (R.z s g' x' * R.z s g x) := by
    intro g g'
    rw [(F.code s).star_m_apply, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]
  have e2 : ∀ g' i, ∑ g, ((F.code s).cup i g' * (F.code s).m g (h, i)) • (R.z s g' x' * R.z s g x) =
      (F.code s).cup i g' • (R.z s g' x' * (R.z s i x * R.z s h x)) := by
    intro g' i
    rw [← R.sum_mul_smul_z s h i x, Matrix.mul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun g _ => by rw [mul_smul_comm, smul_smul]
  have e3 : ∀ g', ∑ i, (F.code s).cup i g' • (R.z s g' x' * (R.z s i x * R.z s h x)) =
      R.z s g' x' * (R.z s g' x)ᴴ * R.z s h x := by
    intro g'
    rw [R.conjTranspose_z, Matrix.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc]
  calc ∑ p : (F.code s).H × (F.code s).H, star ((F.code s).m h p) • (R.z s p.2 x' * R.z s p.1 x)
      = ∑ g', ∑ i, ∑ g, ((F.code s).cup i g' * (F.code s).m g (h, i)) • (R.z s g' x' * R.z s g x) := by
        rw [Fintype.sum_prod_type]
        simp only [e1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g' _ => Finset.sum_comm
    _ = (∑ g', R.z s g' x' * (R.z s g' x)ᴴ) * R.z s h x := by
        simp only [e2, e3, Finset.sum_mul]
    _ = if x = x' then R.z s h x else 0 := by
        rw [R.sum_z_mul_conjTranspose s x' x]
        by_cases hx : x = x'
        · subst hx; simp
        · simp [hx, Ne.symm hx]

/-- A map natural for a passage is natural for its compression by an isometry. -/
theorem passCompress_natural {U K Y Y' : Type} [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]
    [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (ι : Matrix U K ℂ)
    (A : Matrix (Y × U) (U × Y) ℂ) (B : Matrix (Y' × U) (U × Y') ℂ) (f : Matrix Y' Y ℂ)
    (h : B * ((1 : Matrix U U ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix U U ℂ)) * A) :
    Evaluation.Odd.Codes.passCompress ι B * ((1 : Matrix K K ℂ) ⊗ₖ f) =
      (f ⊗ₖ (1 : Matrix K K ℂ)) * Evaluation.Odd.Codes.passCompress ι A := by
  unfold Evaluation.Odd.Codes.passCompress
  calc ((1 : Matrix Y' Y' ℂ) ⊗ₖ ιᴴ) * B * (ι ⊗ₖ (1 : Matrix Y' Y' ℂ)) * ((1 : Matrix K K ℂ) ⊗ₖ f)
      = ((1 : Matrix Y' Y' ℂ) ⊗ₖ ιᴴ) * (B * ((1 : Matrix U U ℂ) ⊗ₖ f)) * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    _ = ((1 : Matrix Y' Y' ℂ) ⊗ₖ ιᴴ) * ((f ⊗ₖ (1 : Matrix U U ℂ)) * A) * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by rw [h]
    _ = _ := by
        simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- **Lemma 13.19(d) for a family of codes**: a map `f` of carriers that commutes with the passages of the codes
(`Carrier.Hom`) commutes with the passages of the list wire restricted to the numberings, and `1 ⊗ f` commutes with
both actions of `𝒩`. -/
theorem frob_carrierMap {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    (V : F.Carrier Y) (W : F.Carrier Y') (f : Matrix Y' Y ℂ) (hf : FrobCodeFamily.Carrier.Hom V W f) :
    R.carrierPass W * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * R.carrierPass V ∧
    (∀ x : Fin k → ℂ, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) * (leftMulR (frobRegAlg R) x ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (leftMulR (frobRegAlg R) x ⊗ₖ (1 : Matrix Y' Y' ℂ)) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f)) ∧
    (∀ z : Fin k → ℂ, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) * numberedRightAct (frobRegAlg R) (frobRefPass R V) z =
      numberedRightAct (frobRegAlg R) (frobRefPass R W) z * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f)) := by
  have hc : R.carrierPass W * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) =
      (f ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * R.carrierPass V := by
    exact passCompress_natural R.ι (V.cable C.frameWord) (W.cable C.frameWord) f
      (FrobCodeFamily.Carrier.Hom.cable hf C.frameWord)
  refine ⟨hc, fun x => ?_, fun z => ?_⟩
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_one, Matrix.one_mul]
  · have hinv : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) * (R.carrierPass V)ᴴ =
        (R.carrierPass W)ᴴ * (f ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) := by
      calc ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) * (R.carrierPass V)ᴴ
          = (R.carrierPass W)ᴴ * (R.carrierPass W * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f)) *
              (R.carrierPass V)ᴴ := by
            rw [← Matrix.mul_assoc (R.carrierPass W)ᴴ, (R.carrierPass_unitary W).1, Matrix.one_mul]
        _ = (R.carrierPass W)ᴴ * (f ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) := by
            rw [hc, Matrix.mul_assoc, Matrix.mul_assoc, (R.carrierPass_unitary V).2, Matrix.mul_one]
    have hR : ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (U : F.Carrier Z),
        numberedRightAct (frobRegAlg R) (frobRefPass R U) z =
          SymPlGH.Evaluation.Odd.Record.passRightAct (frobRegAlg R) (frobRefPass R U) z :=
      fun U => (passRightAct_eq_numbered (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) (frobRefPass R U)
        (passLeft_of_passMul (frobRegAlg R) (frobRefPass R U) (frobRefPass_productLaw R U)) (frobRefPass_unit R U) z).symm
    rw [hR V, hR W]
    change ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) * ((R.carrierPass V)ᴴ *
        ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR (frobRegAlg R) z) * R.carrierPass V) =
      (R.carrierPass W)ᴴ * ((1 : Matrix Y' Y' ℂ) ⊗ₖ rightMulR (frobRegAlg R) z) * R.carrierPass W *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f)
    have hmid : (f ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR (frobRegAlg R) z) =
        ((1 : Matrix Y' Y' ℂ) ⊗ₖ rightMulR (frobRegAlg R) z) * (f ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_one, Matrix.one_mul]
    calc ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) * ((R.carrierPass V)ᴴ *
          ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR (frobRegAlg R) z) * R.carrierPass V)
        = ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) * (R.carrierPass V)ᴴ *
            ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR (frobRegAlg R) z) * R.carrierPass V := by
          simp only [Matrix.mul_assoc]
      _ = (R.carrierPass W)ᴴ * (f ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *
            ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR (frobRegAlg R) z) * R.carrierPass V := by rw [hinv]
      _ = (R.carrierPass W)ᴴ * (((1 : Matrix Y' Y' ℂ) ⊗ₖ rightMulR (frobRegAlg R) z) *
            (R.carrierPass W * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f))) := by
          rw [hc, ← Matrix.mul_assoc ((1 : Matrix Y' Y' ℂ) ⊗ₖ rightMulR (frobRegAlg R) z), ← hmid]
          simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]

/-- **Lemma 13.17(e) for a family of codes**: the product `⊗_𝒩` respects the two actions,
`(w ⊗_𝒩 v) · η = w ⊗_𝒩 (v · η)` and `(η w) ⊗_𝒩 v = η (w ⊗_𝒩 v)`, for `w ∈ 𝒩 ⊗ V`, `v ∈ 𝒩 ⊗ W` with carriers `V`,
`W` of the family and `η ∈ 𝒩`, the right action on `𝒩 ⊗ V ⊗ W` formed with the passage through the tensor carrier. -/
def frobTensorN_statement : Prop :=
  ∀ {Y X : Type} [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X] (V : F.Carrier Y) (W : F.Carrier X)
    (w : Fin k × Y → ℂ) (v : Fin k × X → ℂ) (η : Fin k → ℂ),
    numberedRightAct (frobRegAlg R) (frobRefPass R (V.tensor W)) η *ᵥ tensorOverN (frobRegAlg R) (frobRefPass R V) w v =
        tensorOverN (frobRegAlg R) (frobRefPass R V) w (numberedRightAct (frobRegAlg R) (frobRefPass R W) η *ᵥ v) ∧
      tensorOverN (frobRegAlg R) (frobRefPass R V) ((leftMulR (frobRegAlg R) η ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ w) v =
        (leftMulR (frobRegAlg R) η ⊗ₖ (1 : Matrix (Y × X) (Y × X) ℂ)) *ᵥ
          tensorOverN (frobRegAlg R) (frobRefPass R V) w v

theorem frob_tensorN : frobTensorN_statement R := by
  intro Y X _ _ _ _ V W w v η
  have h := tensorN_actions (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) (frobRefPass R V)
    (frobRefPass R W) (passLeft_of_passMul (frobRegAlg R) (frobRefPass R V) (frobRefPass_productLaw R V))
    (passLeft_of_passMul (frobRegAlg R) (frobRefPass R W) (frobRefPass_productLaw R W))
    (frobRefPass_unit R V) (frobRefPass_unit R W) w v η
  rw [frobRefPass_tensor]
  exact ⟨h.2.1, h.2.2⟩

/-- **Lemma 13.15(b) and (d) for a family of codes, as printed.** (b) in the label basis, in coordinates:
`γ_x(e_a) γ_{x'}(e_a) = [x = x'] γ_x(e_a)` and `∑_x γ_x(e_a) = 1_𝒩` for every label `a` (`pointImage`); without a
basis, through the slot readers: `γ_x(·) γ_{x'}(·)` on the copying tensor `m^*` is `[x = x'] γ_x`, and
`∑_x γ_x = 1_𝒩 · u^*`; (d) a map of carriers commuting with the passages of the codes commutes with the passages of
the list wire, and `1 ⊗ f` commutes with both actions of `𝒩`. -/
def frobLabels_statement : Prop :=
  (∀ (s : σ) (a : C.X s),
    (∀ x x' : C.X s, coordProd C (pointImage C s x a) (pointImage C s x' a) =
      if x = x' then pointImage C s x a else 0) ∧
    ∑ x : C.X s, pointImage C s x a = coordUnit C) ∧
  (∀ (s : σ) (h : (F.code s).H) (x x' : C.X s),
    ∑ p : (F.code s).H × (F.code s).H, star ((F.code s).m h p) • (R.z s p.2 x' * R.z s p.1 x) =
      if x = x' then R.z s h x else 0) ∧
  (∀ (s : σ) (h : (F.code s).H), ∑ x, R.z s h x = star ((F.code s).η h ()) • (1 : Matrix (Fin k) (Fin k) ℂ)) ∧
  ∀ {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    (V : F.Carrier Y) (W : F.Carrier Y') (f : Matrix Y' Y ℂ), FrobCodeFamily.Carrier.Hom V W f →
    R.carrierPass W * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * R.carrierPass V ∧
    (∀ x : Fin k → ℂ, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) * (leftMulR (frobRegAlg R) x ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (leftMulR (frobRegAlg R) x ⊗ₖ (1 : Matrix Y' Y' ℂ)) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f)) ∧
    (∀ z : Fin k → ℂ, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) * numberedRightAct (frobRegAlg R) (frobRefPass R V) z =
      numberedRightAct (frobRegAlg R) (frobRefPass R W) z * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f))

theorem frob_labels : frobLabels_statement R :=
  ⟨fun s a => point_numbering C s a, fun s h x x' => sum_star_m_smul_z R s h x x', fun s h => R.sum_z s h,
    fun V W f hf => frob_carrierMap R V W f hf⟩

end Labels

/-! ### Lemma 15.67 at the bundles of the grades, the centre, `J` and `J′` -/

section Printed

open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted SymPlGH.Evaluation.Frames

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

/-- The codes of the joint family are ordinary wires: the coarse label wires are COPY codes and the bundles are codes on
their whole spaces. -/
theorem partC_code_P (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr) :
    ∀ s, ((jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).code s).P = 1
  | .inl _ => rfl
  | .inr _ => rfl

end Printed

end SymPlGH.Paper.Section15Steps
