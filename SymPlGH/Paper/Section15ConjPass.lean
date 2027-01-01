module

public import SymPlGH.Paper.Section15ConjRigidity
public import SymPlGH.Evaluation.Odd.Record.CodeAtomConj
public import SymPlGH.Problem.Placed.PlacedDoubleFineCycle
public import SymPlGH.Evaluation.Odd.Fine.FineFrameBank
public import SymPlGH.Evaluation.Odd.Fine.FineCodeProduct
public import SymPlGH.Evaluation.Odd.Fine.FineBankMembers
public import SymPlGH.Evaluation.Odd.Fine.FineStrandMembers
public import SymPlGH.Evaluation.Odd.Fine.VacuumPointPass
public import SymPlGH.Evaluation.Odd.Fine.LiftCodeCable

/-!
# Conjugation fixes the passage of the label wire of `𝒜` through a fine wire

For the algebra `𝒜` of the label wire of the fine classes of a side (Lemma 15.26), conjugation permutes
the minimal projections, `P̄_x = P_{σ x}`, by an involution `σ` fixing the label `0`. The passage `γ` of
the label wire of `𝒜` through a fine wire is fixed by conjugation with this relabelling:
`conj γ((f, σ y), (σ x, u)) = γ((f, y), (x, u))`. The conjugated and relabelled passage is again a
realisable passage between label wires (the fine wires and the label wire have real charts up to the
relabelling, and realisable maps are closed under conjugation), through which `e_0` passes unchanged;
by the uniqueness of Corollary 13.8(b) (Lemma 13.12, `eq_of_passagesC`) it is the passage itself.

* `FineCodeData.atomConj_atomConj`, `FineCodeData.atomConj_root`: `σ` is an involution fixing `0`;
* `FineCodeData.B_map_conj`: the conjugate of the atom chart is the atom chart relabelled by `σ`;
* `FineCodeData.pass_map_conj_relabel`, `FineCodeData.pass_conj_apply`: **the passage is fixed**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine.FineCodeData

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.TwoSorted.LabelWireRigidityCurrents SymPlGH.TwoSorted.LabelWireRigidity
open scoped Kronecker

local notation "χ" => starRingEnd ℂ

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T} (d : FineCodeData X CR CL)

/-- The conjugation of the atoms is an involution. -/
theorem atomConj_atomConj (i : Bool) (x : Fin (d.s i)) : d.atomConj i (d.atomConj i x) = x :=
  d.atomConjFun_involutive i x

/-- **Conjugation fixes the label `0`**: the atom `P₀` is the only one not killing the real vector `1`. -/
theorem atomConj_root (b : Bool) : d.atomConj b (d.root b) = d.root b := by
  by_contra hne
  have hl := d.line b (d.atomConj b (d.root b))
  rw [ite_eq_right hne, ← d.codeAtom_map_star b (d.root b)] at hl
  have h0 := d.line b (d.root b)
  rw [ite_eq_left rfl] at h0
  obtain ⟨x₀⟩ := d.nonempty b
  have e1 := congrFun hl x₀
  have e0 := congrFun h0 x₀
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.one_apply, mul_one, Pi.zero_apply] at e1 e0
  have : star (∑ j, (d.D b).codeAtom (d.root b) x₀ j) = ∑ j, star ((d.D b).codeAtom (d.root b) x₀ j) :=
    star_sum _ _
  rw [e0, star_one, e1] at this
  exact one_ne_zero this

theorem atomConj_eq_root_iff (b : Bool) (g : Fin (d.s b)) : d.atomConj b g = d.root b ↔ g = d.root b := by
  constructor
  · intro h
    have := congrArg (d.atomConj b) h
    rwa [atomConj_atomConj, atomConj_root] at this
  · rintro rfl
    exact d.atomConj_root b

/-- The entries of an atom under conjugation. -/
theorem codeAtom_conj_apply (i : Bool) (x : Fin (d.s i)) (a b : FineProbeLabel S T i) :
    star ((d.D i).codeAtom x a b) = (d.D i).codeAtom (d.atomConj i x) a b :=
  congrFun (congrFun (d.codeAtom_map_star i x) a) b

/-- **The conjugate of the atom chart is the atom chart relabelled by `σ`.** -/
theorem B_map_conj (c : Bool) : (d.B c).map χ = (d.B c).submatrix id (d.atomConj c) := by
  ext ⟨a, b⟩ x
  have hα : star ((d.D c).atomColumnLength (d.root c))⁻¹ = ((d.D c).atomColumnLength (d.root c))⁻¹ := by
    rw [star_inv₀, SplitExpectationModel.atomColumnLength, Complex.star_def, Complex.conj_ofReal]
  change star ((d.D c).uniformAtomChart (d.root c) (a, b) x) =
    (d.D c).uniformAtomChart (d.root c) (a, b) (d.atomConj c x)
  rw [SplitExpectationModel.uniformAtomChart, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    star_mul', hα]
  congr 1
  exact d.codeAtom_conj_apply c x a b

/-- A sum of conjugated matrices is the conjugate of the sum. -/
theorem sum_map_conj {ι m n : Type} [Fintype ι] (f : ι → Matrix m n ℂ) :
    ∑ i, (f i).map χ = (∑ i, f i).map χ := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.map_apply, map_sum]

theorem chart_map_conj (i : Bool) : (d.F.chart i).map χ = d.F.chart i := by
  ext x j
  exact d.real i x j

theorem map_conj_orderedProductChart {n m : ℕ} {A B : Type} {l r : ℕ}
    (J : Matrix (Fin n → Fin l ⊕ Fin r) A ℂ) (K : Matrix (Fin m → Fin l ⊕ Fin r) B ℂ) :
    (orderedProductChart J K).map χ = orderedProductChart (J.map χ) (K.map χ) := by
  ext a ⟨x, y⟩
  simp only [orderedProductChart, Matrix.map_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, id,
    map_mul]

/-- The conjugate of the chart of the label wire of the code is that chart relabelled by `σ`. -/
theorem codeChart_map_conj (c : Bool) :
    (orderedProductChart (d.F.chart c) (d.F.chart c) * d.B c).map χ =
      (orderedProductChart (d.F.chart c) (d.F.chart c) * d.B c).submatrix id (d.atomConj c) := by
  rw [Matrix.map_mul, map_conj_orderedProductChart, chart_map_conj, B_map_conj]
  ext p x
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]

/-- A matrix with block projections stays one after conjugation and a relabelling of the passing wire. -/
theorem blocks_conj_relabel {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {P : Matrix (B × A) (A × B) ℂ} (hP : CheckerboardBlockProjections P) (σ : Equiv.Perm A) :
    CheckerboardBlockProjections ((P.map χ).submatrix (Equiv.prodCongr (Equiv.refl B) σ)
      (Equiv.prodCongr σ (Equiv.refl B))) := by
  have blk : ∀ a x, passageBlock ((P.map χ).submatrix (Equiv.prodCongr (Equiv.refl B) σ)
      (Equiv.prodCongr σ (Equiv.refl B))) a x = (passageBlock P (σ a) (σ x)).map χ := fun _ _ => rfl
  have one : (1 : Matrix B B ℂ).map χ = 1 := Matrix.map_one χ (map_zero χ) (map_one χ)
  constructor
  · intro a x
    rw [blk]
    change ((passageBlock P (σ a) (σ x)).map χ)ᴴ = _
    rw [← Matrix.conjTranspose_map χ (fun _ => rfl), (hP.hermitian _ _).eq]
  · intro a x z
    simp only [blk]
    rw [← Matrix.map_mul, hP.rowProduct]
    by_cases h : x = z
    · subst h; simp
    · rw [ite_eq_right (fun e => h (σ.injective e)), ite_eq_right h, Matrix.map_zero χ (map_zero χ)]
  · intro x a c
    simp only [blk]
    rw [← Matrix.map_mul, hP.columnProduct]
    by_cases h : a = c
    · subst h; simp
    · rw [ite_eq_right (fun e => h (σ.injective e)), ite_eq_right h, Matrix.map_zero χ (map_zero χ)]
  · intro a
    simp only [blk]
    rw [sum_map_conj, Equiv.sum_comp σ (fun x => passageBlock P (σ a) x), hP.rowSum, one]
  · intro x
    simp only [blk]
    rw [sum_map_conj, Equiv.sum_comp σ (fun a => passageBlock P a (σ x)), hP.columnSum, one]

/-- The column of a passage at `e_root ⊗ e_d`, when the block at the root is literal. -/
theorem mulVec_single_root {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : Matrix (B × A) (A × B) ℂ) (root : A)
    (hP : ∀ g, passageBlock P g root = if g = root then 1 else 0) (e : B) :
    P *ᵥ Pi.single (root, e) 1 = Pi.single (e, root) 1 := by
  funext ⟨u, g⟩
  have h := congrFun₂ (hP g) u e
  simp only [passageBlock] at h
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [h]
  by_cases hg : g = root
  · subst hg
    by_cases hu : u = e
    · subst hu
      simp
    · simp [hu, Matrix.one_apply_ne hu]
  · simp [hg]

/-- The conjugated and relabelled passage of the code of `c` through the strand `p`. -/
abbrev passConjRelabel (c p : Bool) : Matrix (FineProbeLabel S T p × Fin (d.s c)) (Fin (d.s c) × FineProbeLabel S T p) ℂ :=
  ((d.pass c p).map χ).submatrix (Equiv.prodCongr (Equiv.refl _) (d.atomConj c))
    (Equiv.prodCongr (d.atomConj c) (Equiv.refl _))

set_option maxHeartbeats 1000000 in
/-- **Conjugation fixes the passage of the label wire of `𝒜` through a fine wire**, with the labels
relabelled by `σ` (Corollary 13.8(b)). -/
theorem pass_map_conj_relabel (c p : Bool) : d.passConjRelabel c p = d.pass c p := by
  have := d.nonempty p
  have : Nonempty (Fin (d.s c)) := ⟨d.root c⟩
  have z0 := LabelWireRigidity.zeroAppend (R := X.palette) (a := 2) (b := 1)
  have z0' := LabelWireRigidity.zeroAppend (R := X.palette) (a := 1) (b := 2)
  have xMem : d.pass c p ∈ PlacedAtC X.palette X.presentation.field.complexEmbedding
      (Fin.append (neutralChannelWord (d.F.shore c)) (fun _ : Fin 1 => d.F.shore p))
      (Fin.append (fun _ : Fin 1 => d.F.shore p) (neutralChannelWord (d.F.shore c)))
      (Fin.append 0 0) (Fin.append 0 0)
      (orderedProductChart (orderedProductChart (d.F.chart c) (d.F.chart c) * d.B c) (d.F.chart p))
      (orderedProductChart (d.F.chart p) (orderedProductChart (d.F.chart c) (d.F.chart c) * d.B c)) := by
    rw [z0, z0']
    exact placedAtC_of (d.pass_mem c p)
  have conjMem := X.palette.currentCodeMapBank_conjugate X.mirror X.conj X.keep X.edge X.left X.right
    (d.pass_mem c p)
  simp only [neg_zero] at conjMem
  rw [map_conj_orderedProductChart, map_conj_orderedProductChart, codeChart_map_conj,
    chart_map_conj] at conjMem
  have yMem : d.passConjRelabel c p ∈ PlacedAtC X.palette X.presentation.field.complexEmbedding
      (Fin.append (neutralChannelWord (d.F.shore c)) (fun _ : Fin 1 => d.F.shore p))
      (Fin.append (fun _ : Fin 1 => d.F.shore p) (neutralChannelWord (d.F.shore c)))
      (Fin.append 0 0) (Fin.append 0 0)
      (orderedProductChart (orderedProductChart (d.F.chart c) (d.F.chart c) * d.B c) (d.F.chart p))
      (orderedProductChart (d.F.chart p) (orderedProductChart (d.F.chart c) (d.F.chart c) * d.B c)) := by
    rw [z0, z0']
    refine placedAtC_recast (placedAtC_of conjMem) rfl rfl rfl rfl rfl rfl
      (Equiv.prodCongr (d.atomConj c) (Equiv.refl _)) (Equiv.prodCongr (Equiv.refl _) (d.atomConj c)) ?_ ?_
    · ext pins ⟨x, f⟩
      simp [orderedProductChart, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, atomConj_atomConj]
    · ext pins ⟨f, x⟩
      simp [orderedProductChart, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, atomConj_atomConj]
  have copyA : coordinateCopy (C := Fin (d.s c)) ∈ PlacedAtC X.palette X.presentation.field.complexEmbedding
      (neutralChannelWord (d.F.shore c))
      (Fin.append (neutralChannelWord (d.F.shore c)) (neutralChannelWord (d.F.shore c))) 0 0
      (orderedProductChart (d.F.chart c) (d.F.chart c) * d.B c)
      (orderedProductChart (orderedProductChart (d.F.chart c) (d.F.chart c) * d.B c)
        (orderedProductChart (d.F.chart c) (d.F.chart c) * d.B c)) := by
    have h : (coordinateCopy (C := Fin (d.s c)))ᴴ ∈ PlacedAtC X.palette X.presentation.field.complexEmbedding
        (Fin.append (neutralChannelWord (d.F.shore c)) (neutralChannelWord (d.F.shore c)))
        (neutralChannelWord (d.F.shore c)) 0 0
        (orderedProductChart (orderedProductChart (d.F.chart c) (d.F.chart c) * d.B c)
          (orderedProductChart (d.F.chart c) (d.F.chart c) * d.B c))
        (orderedProductChart (d.F.chart c) (d.F.chart c) * d.B c) :=
      ⟨_, inv_ne_zero ((d.D c).atomColumnLength_ne_zero (d.root c)), d.copyAdj_code_mem c⟩
    have k := placedAtC_adjoint X.mirror X.conj X.keep X.edge X.left X.right h
    rwa [Matrix.conjTranspose_conjTranspose] at k
  have onesA : onesColumn (Fin (d.s c)) ∈ PlacedAtC X.palette X.presentation.field.complexEmbedding
      (Fin.elim0 : Fin 0 → Bool) (neutralChannelWord (d.F.shore c)) 0 0 emptyPacketChart
      (orderedProductChart (d.F.chart c) (d.F.chart c) * d.B c) := by
    have h := placedAtC_adjoint (R := X.palette) (embed := X.presentation.field.complexEmbedding)
      X.mirror X.conj X.keep X.edge X.left X.right (d.onesRow_port_mem c)
    have e1 : (SymPlGH.Evaluation.Frames.CodeFamily.Carrier.onesRow (Fin (d.s c)))ᴴ = onesColumn (Fin (d.s c)) := by
      ext a u
      simp [SymPlGH.Evaluation.Frames.CodeFamily.Carrier.onesRow, onesColumn]
    have e2 : (Fin.elim0 : Fin 0 → X.palette.PortCurrent) = 0 := funext fun i => i.elim0
    rw [e1, e2] at h
    exact h
  have copyB : coordinateCopy (C := FineProbeLabel S T p) ∈ PlacedAtC X.palette
      X.presentation.field.complexEmbedding (fun _ : Fin 1 => d.F.shore p)
      (Fin.append (fun _ : Fin 1 => d.F.shore p) (fun _ : Fin 1 => d.F.shore p)) 0 (Fin.append 0 0)
      (d.F.chart p) (orderedProductChart (d.F.chart p) (d.F.chart p)) :=
    placedAtC_of (d.F.copy p)
  have onesB : onesColumn (FineProbeLabel S T p) ∈ PlacedAtC X.palette X.presentation.field.complexEmbedding
      (Fin.elim0 : Fin 0 → Bool) (fun _ : Fin 1 => d.F.shore p) 0 0 emptyPacketChart (d.F.chart p) :=
    placedAtC_of (d.onesCol_port_mem p)
  have xBlocks := d.pass_magic c p
  have yBlocks : CheckerboardBlockProjections (d.passConjRelabel c p) := blocks_conj_relabel xBlocks (d.atomConj c)
  have xOnes : ∀ k i, passageBlock (d.pass c p) k i *ᵥ (1 : FineProbeLabel S T p → ℂ) =
      if k = i then 1 else 0 := fun k i => d.pass_block_one c p k i
  have yOnes : ∀ k i, passageBlock (d.passConjRelabel c p) k i *ᵥ (1 : FineProbeLabel S T p → ℂ) =
      if k = i then 1 else 0 := by
    intro k i
    funext y
    have h := congrFun (d.pass_block_one c p (d.atomConj c k) (d.atomConj c i)) y
    have h' := congrArg star h
    simp only [Matrix.mulVec, dotProduct, passageBlock, mul_one, star_sum] at h' ⊢
    change (∑ x, star (d.pass c p (y, d.atomConj c k) (d.atomConj c i, x)) * (1 : ℂ)) = _
    simp only [mul_one]
    rw [h']
    by_cases e : k = i
    · subst e; simp
    · rw [ite_eq_right (fun t => e ((d.atomConj c).injective t)), ite_eq_right e]; simp
  have xRoot : ∀ g, passageBlock (d.pass c p) g (d.root c) = if g = d.root c then 1 else 0 :=
    d.strand_pass_root c p
  have yRoot : ∀ g, passageBlock (d.passConjRelabel c p) g (d.root c) = if g = d.root c then 1 else 0 := by
    intro g
    change (passageBlock (d.pass c p) (d.atomConj c g) (d.atomConj c (d.root c))).map χ = _
    have hr : d.atomConj c (d.root c) = d.root c := d.atomConj_root c
    rw [hr, xRoot]
    by_cases hg : g = d.root c
    · subst hg
      simp only [hr, ite_true]
      exact Matrix.map_one χ (map_zero χ) (map_one χ)
    · have hg' : d.atomConj c g ≠ d.root c := fun e => hg ((d.atomConj_eq_root_iff c g).1 e)
      rw [ite_eq_right hg', ite_eq_right hg]
      exact Matrix.map_zero χ (map_zero χ)
  exact (eq_of_passagesC (d.pass c p) (d.passConjRelabel c p) xBlocks xOnes xMem yBlocks yOnes yMem
    (d.codeChart_iso c) (d.F.isometry p) copyA onesA copyB onesB X.mirror X.conj X.keep X.edge X.left
    X.right (X.finite _) (fun _ => d.root c)
    (fun e => (mulVec_single_root _ _ xRoot e).trans (mulVec_single_root _ _ yRoot e).symm)).symm

/-- **The entries of the passage under conjugation**: `conj γ((f, σ y), (σ x, u)) = γ((f, y), (x, u))`. -/
theorem pass_conj_apply (c p : Bool) (f u : FineProbeLabel S T p) (y x : Fin (d.s c)) :
    star (d.pass c p (f, d.atomConj c y) (d.atomConj c x, u)) = d.pass c p (f, y) (x, u) :=
  congrFun (congrFun (d.pass_map_conj_relabel c p) (f, y)) (x, u)

end SymPlGH.Evaluation.Odd.Fine.FineCodeData
