module

public import SymPlGH.Hardness.Ordinary.Scalar
public import SymPlGH.Hardness.Ordinary.Deformation
public import SymPlGH.Hardness.Ordinary.OrderOne
public import SymPlGH.Util.SharedFacts

@[expose] public section

attribute [local simp] Function.swap

/-!
# The scalar theorem, binary part, at a presentation

Lemma 31.4: if `Pl-GH(M)` is nonhard, every
zero-free actual binary of an ordinary sheet has torsion ratios.

Four results enter as explicit propositions, each in
the form consumed here:

* `ScalarInsertion` (Section 18, joint insertion): the deformation
  `C = M ∘ (B Bᵀ)` by a positive zero-preserving specialization `B` of a
  zero-free actual binary is nonhard.
* `P96Binary` (Lemma 19.3, with Section 18 and the cap of Lemma 6.5): such a
  `B`, constant on classes, has constant column sums.
* `P97` Theorem 19.7: a nonhard matrix in class form has invertible quotient.
* `GridTheorem` (Theorems 22.8 and 23.3): a nonhard matrix in class form with invertible
  quotient has `GridData` whose labels are exactly its classes.

Everything else is proved: the deformation (`exists_positive_specialization`),
twin covariance of `B`, nonconstancy of `B Bᵀ`, the class form of the
deformed matrix (its classes are those of `M`, Lemma 31.4), row
orthogonality of `M` on one representative per label, and the
contradiction of Lemma 10.8 (`scalar_contradiction`).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Structure.Tools
open scoped ComplexConjugate BigOperators

/-- The complex matrix of a presentation. -/
def cmat {q : ℕ} (P : Presentation q) : Matrix (Fin q) (Fin q) ℂ :=
  fun x y => P.field.complexEmbedding (P.interaction.table x y)

/-- The premise shape of Theorems 22.8 and 23.3 and of Theorem 19.7: physical classes
of one size, torsion phases, a symmetric zero-free quotient with
pairwise nonproportional rows whose entry phases are roots of unity up
to one scalar. -/
structure ClassForm {X : Type} [Fintype X] (B : Matrix X X ℂ) where
  r : ℕ
  cls : X → Fin r
  size : ℕ
  size_pos : 0 < size
  card : ∀ i, Fintype.card {x // cls x = i} = size
  xi : X → ℂ
  xi_torsion : ∀ x, IsTorsion (xi x)
  K : Matrix (Fin r) (Fin r) ℂ
  k_symm : K.transpose = K
  K_ne_zero : ∀ i j, K i j ≠ 0
  phaseScalar : ℂ
  phase_torsion : ∀ i j, IsTorsion (K i j / (‖K i j‖ : ℂ) / phaseScalar)
  distinct : ∀ i j, i ≠ j → ¬ ∃ c : ℂ, ∀ l, K j l = c * K i l
  entry : ∀ x y, B x y = xi x * xi y * K (cls x) (cls y)

/-- **Theorem 19.7**: a nonhard presentation in class form has invertible
quotient. -/
def P97 : Prop :=
  ∀ {q : ℕ} (P : Presentation q) (F : ClassForm (cmat P)), ¬ IsTuringHard P → F.K.det ≠ 0

/-- **The grid theorem** (Theorems 22.8 and 23.3, for the symmetric case): a nonhard
presentation in class form with invertible quotient has simultaneous
labels of its classes with the grid form and the moment law. -/
def GridTheorem : Prop :=
  ∀ {q : ℕ} (P : Presentation q) (F : ClassForm (cmat P)), F.K.det ≠ 0 → ¬ IsTuringHard P →
    ∃ D : GridData (cmat P), ∀ x x',
      (D.core x = D.core x' ∧ D.bits x = D.bits x') ↔ F.cls x = F.cls x'

/-- The Gram `B Bᵀ` of a rational table. -/
def gramQ {q : ℕ} (B : Fin q × Fin q → ℚ) (x y : Fin q) : ℚ := ∑ z, B (x, z) * B (y, z)

/-- The rational Gram matrix is symmetric. -/
theorem gramQ_symm {q : ℕ} (B : Fin q × Fin q → ℚ) (x y : Fin q) : gramQ B x y = gramQ B y x := by
  unfold gramQ
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The presentation of `M ∘ Y` for a symmetric rational `Y`. -/
def deformPresentation {q : ℕ} (P : Presentation q) (Y : Fin q → Fin q → ℚ)
    (hY : ∀ x y, Y x y = Y y x) : Presentation q where
  field := P.field
  interaction :=
    { table := fun x y => P.interaction.table x y * (Y x y : P.field.K)
      symmetric := fun x y => by rw [P.interaction.symmetric, hY] }

/-- **(for Lemma 31.4), joint insertion**. -/
def ScalarInsertion : Prop :=
  ∀ {q : ℕ} (P : Presentation q), ¬ IsTuringHard P →
    ∀ t ∈ ordinaryMarkedTensors (Matrix.of P.interaction.table) 2, (∀ x, t x ≠ 0) →
    ∀ B : Fin q × Fin q → ℚ, (∀ p, 0 < B p) →
    IsZeroPreservingSpecialization (fun p : Fin q × Fin q => t ![p.1, p.2])
      (fun p => (B p : P.field.K)) →
    ¬ IsTuringHard (deformPresentation P (gramQ B) (gramQ_symm B))

/-- **Lemma 19.3** for the deformation of an actual binary, its column
sums read by capping a port (Lemma 6.5). -/
def P96Binary : Prop :=
  ∀ {q : ℕ} (P : Presentation q) (L : OrdLift P), ¬ IsTuringHard P →
    ∀ t ∈ ordinaryMarkedTensors (Matrix.of P.interaction.table) 2, (∀ x, t x ≠ 0) →
    ∀ B : Fin q × Fin q → ℚ, (∀ p, 0 < B p) →
    IsZeroPreservingSpecialization (fun p : Fin q × Fin q => t ![p.1, p.2])
      (fun p => (B p : P.field.K)) →
    (∀ x x' y, L.rowClass x = L.rowClass x' → B (x, y) = B (x', y)) →
    (∀ x y y', L.rowClass y = L.rowClass y' → B (x, y) = B (x, y')) →
    ∀ y y', ∑ x, B (x, y) = ∑ x, B (x, y')

/-! ### Finite order through an injective ring map -/

/-- An element whose image under a ring homomorphism to `ℂ` has finite order has finite order. -/
alias isOfFinOrder_of_map := SymPlGH.Shared.isOfFinOrder_of_map

/-- A ring homomorphism to `ℂ` preserves finite order. -/
theorem isOfFinOrder_map {K : Type} [Field K] (ι : K →+* ℂ) {z : K}
    (h : IsOfFinOrder z) : IsOfFinOrder (ι z) := ι.toMonoidHom.isOfFinOrder h


/-! ### Twin covariance of an actual binary -/

/-- Changing the colours of the two marks inside their classes changes a
binary of a sheet by a root of unity Lemma 6.5. -/
theorem twin_ratio {q : ℕ} (P : Presentation q) (L : OrdLift P) {V E : Type} [Fintype V]
    [Fintype E] (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E) (x x' y y' : Fin q)
    (hx : L.rowClass x = L.rowClass x') (hy : L.rowClass y = L.rowClass y')
    (h0 : boundaryGraphValue G (fun _ => Matrix.of P.interaction.table) (fun _ => 1) ![x', y'] ≠ 0) :
    IsOfFinOrder (boundaryGraphValue G (fun _ => Matrix.of P.interaction.table) (fun _ => 1) ![x, y] /
      boundaryGraphValue G (fun _ => Matrix.of P.interaction.table) (fun _ => 1) ![x', y']) := by
  set ι := P.field.complexEmbedding
  have tw := ordinary_twin (M := Matrix.of P.interaction.table) ι L G ![x, y] ![x', y']
    (fun i => by fin_cases i <;> simp [hx, hy])
  set v := boundaryGraphValue G (fun _ => Matrix.of P.interaction.table) (fun _ => 1) ![x, y]
  set v' := boundaryGraphValue G (fun _ => Matrix.of P.interaction.table) (fun _ => 1) ![x', y']
  set p := ∏ i, L.rowPhase (![x, y] i) ^ G.degree (.inl i)
  set p' := ∏ i, L.rowPhase (![x', y'] i) ^ G.degree (.inl i)
  have tor : ∀ z : Fin 2 → Fin q, IsTorsion (∏ i, L.rowPhase (z i) ^ G.degree (.inl i)) :=
    fun z => isTorsion_prod _ _ fun i _ => IsTorsion.pow (L.rowPhase_torsion _) _
  have hp' : p' ≠ 0 := (tor _).ne_zero
  have hv' : ι v' ≠ 0 := (map_ne_zero ι).mpr h0
  apply isOfFinOrder_of_map ι
  have : ι (v / v') = p / p' := by
    rw [map_div₀]
    field_simp
    linear_combination tw
  rw [this, ← isTorsion_iff]
  exact (tor _).div (tor _)

/-! ### The class form of the deformation (Lemma 31.4) -/

section Deform

variable {q : ℕ} (P : Presentation q) (L : OrdLift P) (Y : Fin q → Fin q → ℚ)
  (hYs : ∀ x y, Y x y = Y y x) (hYp : ∀ x y, 0 < Y x y)
  (hYc : ∀ x x' y y', L.rowClass x = L.rowClass x' → L.rowClass y = L.rowClass y' →
    Y x y = Y x' y')

/-- Every row class contains a physical colour. -/
theorem exists_classRep (i : Fin L.order) : ∃ x, L.rowClass x = i := by
  have : 0 < Fintype.card {x // L.rowClass x = i} := by rw [L.row_card i]; exact L.rowSize_pos
  obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp this
  exact ⟨x, hx⟩

/-- A colour in each class. -/
def classRep (i : Fin L.order) : Fin q := Classical.choose (exists_classRep P L i)

/-- The representative of a row class lies in that class. -/
theorem classRep_spec (i : Fin L.order) : L.rowClass (classRep P L i) = i :=
  Classical.choose_spec (exists_classRep P L i)

/-- The deformation on classes. -/
def classY (i j : Fin L.order) : ℚ := Y (classRep P L i) (classRep P L j)

include hYc in
/-- A class-constant binary is its class binary at the row classes. -/
theorem y_eq_classY (x y : Fin q) : Y x y = classY P L Y (L.rowClass x) (L.rowClass y) :=
  hYc _ _ _ _ (classRep_spec P L _).symm (classRep_spec P L _).symm

/-- The physical edge entry is the scale times the row phases times the core entry of the classes. -/
theorem lift_entry (x y : Fin q) :
    cmat P x y = L.scale * L.rowPhase x * L.rowPhase y * L.core (L.rowClass x) (L.rowClass y) :=
  OrdinaryLift.entry' (M := Matrix.of P.interaction.table) L x y

/-- The core of the lift is symmetric. -/
theorem core_symm' (a b : Fin L.order) : L.core b a = L.core a b := by
  have := congrFun (congrFun L.core_symmetric a) b
  simpa [Matrix.transpose_apply] using this

include hYs hYp hYc in
/-- **(for Lemma 31.4)**: the deformation `C = M ∘ Y` is in class form, with the
classes of `M`. Distinct classes stay nonproportional by orthogonality of
the Hadamard rows. -/
def deformClassForm : ClassForm (cmat (deformPresentation P Y hYs)) where
  r := L.order
  cls := L.rowClass
  size := L.rowSize
  size_pos := L.rowSize_pos
  card := L.row_card
  xi := L.rowPhase
  xi_torsion := L.rowPhase_torsion
  K := fun i j => L.scale * L.core i j * ((classY P L Y i j : ℚ) : ℂ)
  k_symm := by
    ext i j
    show L.scale * L.core j i * ((classY P L Y j i : ℚ) : ℂ) =
      L.scale * L.core i j * ((classY P L Y i j : ℚ) : ℂ)
    simp only [classY]
    rw [core_symm' P L, hYs]
  K_ne_zero i j := mul_ne_zero (mul_ne_zero L.scale_ne_zero (IsTorsion.ne_zero (L.core_torsion i j)))
    (by exact_mod_cast (hYp _ _).ne')
  phaseScalar := L.scale / (‖L.scale‖ : ℂ)
  phase_torsion i j := by
    have hs : (‖L.scale‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr L.scale_ne_zero
    have hY0 : (0 : ℝ) < (classY P L Y i j : ℝ) := by exact_mod_cast hYp _ _
    have hn : ‖L.scale * L.core i j * ((classY P L Y i j : ℚ) : ℂ)‖ =
        ‖L.scale‖ * (classY P L Y i j : ℝ) := by
      rw [norm_mul, norm_mul, (show IsTorsion (L.core i j) from L.core_torsion i j).norm_eq_one,
        mul_one]
      congr 1
      rw [show ((classY P L Y i j : ℚ) : ℂ) = ((classY P L Y i j : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY0]
    rw [hn]
    have e : L.scale * L.core i j * ((classY P L Y i j : ℚ) : ℂ) /
        ((‖L.scale‖ * (classY P L Y i j : ℝ) : ℝ) : ℂ) / (L.scale / (‖L.scale‖ : ℂ)) =
        L.core i j := by
      have hY0' : ((classY P L Y i j : ℚ) : ℂ) ≠ 0 := by exact_mod_cast (hYp _ _).ne'
      have hs0 := L.scale_ne_zero
      push_cast
      field_simp
    rw [e]
    exact L.core_torsion i j
  distinct i j hij := by
    rintro ⟨c, hc⟩
    have horth := L.toPeriodicLift.core_orthogonal j i
    simp only [Ne.symm hij, ↓reduceIte] at horth
    have hterm : ∀ l, L.core j l * star (L.core i l) =
        c * (((classY P L Y i l : ℚ) : ℂ) / ((classY P L Y j l : ℚ) : ℂ)) := by
      intro l
      have h := hc l
      have hYj : ((classY P L Y j l : ℚ) : ℂ) ≠ 0 := by exact_mod_cast (hYp _ _).ne'
      have hu : star (L.core i l) * L.core i l = 1 :=
        IsTorsion.conj_mul_self (L.core_torsion i l)
      have hs := L.scale_ne_zero
      have hcj : L.core j l = c * L.core i l * ((classY P L Y i l : ℚ) : ℂ) /
          ((classY P L Y j l : ℚ) : ℂ) := by
        rw [eq_div_iff hYj]
        apply mul_left_cancel₀ hs
        linear_combination h
      rw [hcj]
      linear_combination (c * ((classY P L Y i l : ℚ) : ℂ) / ((classY P L Y j l : ℚ) : ℂ)) * hu
    simp only [hterm, ← Finset.mul_sum] at horth
    have hpos : (0 : ℚ) < ∑ l, classY P L Y i l / classY P L Y j l :=
      Finset.sum_pos (fun l _ => div_pos (hYp _ _) (hYp _ _)) ⟨i, Finset.mem_univ _⟩
    have hsum : (∑ l, ((classY P L Y i l : ℚ) : ℂ) / ((classY P L Y j l : ℚ) : ℂ)) ≠ 0 := by
      have : ((∑ l, classY P L Y i l / classY P L Y j l : ℚ) : ℂ) ≠ 0 := by
        exact_mod_cast hpos.ne'
      simpa using this
    have hc0 : c = 0 := (mul_eq_zero.mp horth).resolve_right hsum
    have := hc i
    rw [hc0, zero_mul] at this
    exact mul_ne_zero (mul_ne_zero L.scale_ne_zero (IsTorsion.ne_zero (L.core_torsion j i)))
      (by exact_mod_cast (hYp _ _).ne') this
  entry x y := by
    change P.field.complexEmbedding (P.interaction.table x y * (Y x y : P.field.K)) = _
    rw [map_mul, map_ratCast]
    rw [show P.field.complexEmbedding (P.interaction.table x y) = cmat P x y from rfl,
      lift_entry P L, y_eq_classY P L Y hYc]
    ring

end Deform


/-! ### Row orthogonality on one representative per label -/

/-- Rows of distinct classes of a sheet are orthogonal on one
representative per label, when the labels are exactly the classes. -/
theorem lift_orth {q : ℕ} (P : Presentation q) (L : OrdLift P) {C : Matrix (Fin q) (Fin q) ℂ}
    (D : GridData C)
    (hlab : ∀ x x', (D.core x = D.core x' ∧ D.bits x = D.bits x') ↔ L.rowClass x = L.rowClass x')
    (x x' : Fin q) (_hc : D.core x = D.core x') (hb : D.bits x ≠ D.bits x') :
    ∑ k, cmat P x (D.rep k) * conj (cmat P x' (D.rep k)) = 0 := by
  have hcl : L.rowClass x ≠ L.rowClass x' := fun h => hb ((hlab x x').mpr h).2
  let σ : Fin D.m × (Fin D.e → ZMod 2) → Fin L.order := fun k => L.rowClass (D.rep k)
  have hσ : Function.Bijective σ := by
    constructor
    · intro k k' h
      have := (hlab (D.rep k) (D.rep k')).mpr h
      rw [D.rep_core, D.rep_core, D.rep_bits, D.rep_bits] at this
      exact Prod.ext this.1 this.2
    · intro j
      obtain ⟨y, hy⟩ := exists_classRep P L j
      refine ⟨(D.core y, D.bits y), ?_⟩
      rw [← hy]
      exact (hlab _ _).mp ⟨D.rep_core _, D.rep_bits _⟩
  have hterm : ∀ k, cmat P x (D.rep k) * conj (cmat P x' (D.rep k)) =
      (L.scale * conj L.scale * L.rowPhase x * conj (L.rowPhase x')) *
        (L.core (L.rowClass x) (σ k) * star (L.core (L.rowClass x') (σ k))) := by
    intro k
    rw [lift_entry P L, lift_entry P L]
    have hu : conj (L.rowPhase (D.rep k)) * L.rowPhase (D.rep k) = 1 :=
      IsTorsion.conj_mul_self (L.rowPhase_torsion _)
    simp only [map_mul]
    change _ = _ * (L.core (L.rowClass x) (L.rowClass (D.rep k)) *
      conj (L.core (L.rowClass x') (L.rowClass (D.rep k))))
    linear_combination (L.scale * conj L.scale * L.rowPhase x * conj (L.rowPhase x') *
      (L.core (L.rowClass x) (L.rowClass (D.rep k)) *
        conj (L.core (L.rowClass x') (L.rowClass (D.rep k))))) * hu
  simp only [hterm, ← Finset.mul_sum]
  rw [Function.Bijective.sum_comp hσ (fun j => L.core (L.rowClass x) j *
      star (L.core (L.rowClass x') j)), L.toPeriodicLift.core_orthogonal]
  simp [hcl]

/-! ### The theorem -/

/-- **(Lemma 31.4)**: if `Pl-GH(M)` is nonhard, every zero-free actual
binary of an ordinary sheet has torsion ratios. -/
theorem scalar_binary_torsion (ins : ScalarInsertion) (p96 : P96Binary) (p97 : P97)
    (grid : GridTheorem) {q : ℕ} (P : Presentation q) (L : OrdLift P) (nh : ¬ IsTuringHard P)
    (t : (Fin 2 → Fin q) → P.field.K)
    (ht : t ∈ ordinaryMarkedTensors (Matrix.of P.interaction.table) 2) (zf : ∀ x, t x ≠ 0) :
    HasTorsionRatios t := by
  intro a b ha hb
  by_contra hab
  have ht' := ht
  obtain ⟨V, E, _, _, G, -, A, hA, hAt⟩ := ht'
  have hA' : A = fun _ => Matrix.of P.interaction.table := funext fun e => hA e
  subst hA'
  set ι := P.field.complexEmbedding
  let v : Fin q → Fin q → P.field.K := fun x y =>
    boundaryGraphValue G (fun _ => Matrix.of P.interaction.table) (fun _ => 1) ![x, y]
  have hvt : ∀ z : Fin 2 → Fin q, t z = v (z 0) (z 1) := by
    intro z
    rw [hAt]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hv0 : ∀ x y, v x y ≠ 0 := fun x y => by simpa [hvt] using zf ![x, y]
  have hgt : (fun p : Fin q × Fin q => t ![p.1, p.2]) = fun p => v p.1 p.2 := by
    funext p
    rw [hvt]
    rfl
  have := SymPlGH.FiniteType.ExactFieldPresentation.numberField P.field
  obtain ⟨B, Bpos, Bne, Btor, Bspec⟩ := exists_positive_specialization (fun p => v p.1 p.2)
    (fun p => hv0 _ _) (a 0, a 1) (b 0, b 1) (by rw [← hvt, ← hvt]; exact hab)
  have Bspec' : IsZeroPreservingSpecialization (fun p : Fin q × Fin q => t ![p.1, p.2])
      (fun p => (B p : P.field.K)) := by rw [hgt]; exact Bspec
  have Bcl : ∀ x x' y y', L.rowClass x = L.rowClass x' → L.rowClass y = L.rowClass y' →
      B (x, y) = B (x', y') := fun x x' y y' hx hy =>
    Btor (x, y) (x', y') (twin_ratio P L G x x' y y' hx hy (hv0 _ _))
  have hcol := p96 P L nh t ht zf B Bpos Bspec' (fun x x' y h => Bcl x x' y y h rfl)
    (fun x y y' h => Bcl x x y y' rfl h)
  have hq : 0 < q := ordinary_sheet_pos P L
  have hYs := gramQ_symm B
  have hYp : ∀ x y, 0 < gramQ B x y := fun x y =>
    Finset.sum_pos (fun z _ => mul_pos (Bpos _) (Bpos _)) ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  have hYc : ∀ x x' y y', L.rowClass x = L.rowClass x' → L.rowClass y = L.rowClass y' →
      gramQ B x y = gramQ B x' y' := fun x x' y y' hx hy =>
    Finset.sum_congr rfl fun z _ => by rw [Bcl x x' z z hx rfl, Bcl y y' z z hy rfl]
  have nh' := ins P nh t ht zf B Bpos Bspec'
  let F := deformClassForm P L (gramQ B) hYs hYp hYc
  obtain ⟨D, hlab⟩ := grid _ F (p97 _ F nh') nh'
  have hρ : 0 < ‖L.scale‖ := norm_pos_iff.mpr L.scale_ne_zero
  have hM : ∀ x y, ‖cmat P x y‖ = ‖L.scale‖ := by
    intro x y
    rw [lift_entry P L, norm_mul, norm_mul, norm_mul, IsTorsion.norm_eq_one (L.rowPhase_torsion x),
      IsTorsion.norm_eq_one (L.rowPhase_torsion y),
      (show IsTorsion (L.core _ _) from L.core_torsion _ _).norm_eq_one]
    ring
  have hC : ∀ x y, cmat (deformPresentation P (gramQ B) hYs) x y =
      cmat P x y * (((gramQ B x y : ℚ) : ℝ) : ℂ) := by
    intro x y
    change ι (P.interaction.table x y * (gramQ B x y : P.field.K)) = _
    rw [map_mul, map_ratCast]
    push_cast
    rfl
  have hval : ∀ x y, boundaryGraphValue G (fun _ => cmat P) (fun _ => 1) ![x, y] = ι (v x y) :=
    fun x y => boundaryGraphValue_map G (Matrix.of P.interaction.table) ι ![x, y]
  apply scalar_contradiction D hρ hM (Y := fun x y => ((gramQ B x y : ℚ) : ℝ)) hC
    (fun x y => by exact_mod_cast hYp x y) (lift_orth P L D hlab) G
    (fun x y => by rw [hval]; exact (map_ne_zero ι).mpr (hv0 x y))
    (fun x y => (B (x, y) : ℝ))
  · intro x y x' y' h
    rw [hval, hval, ← map_div₀] at h
    exact_mod_cast Btor (x, y) (x', y') (isOfFinOrder_of_map ι h)
  · intro x y
    simp [gramQ]
  · obtain ⟨x, y, x', y', hne⟩ := gram_nonconstant (fun x z => (B (x, z) : ℝ))
      (fun y y' => by exact_mod_cast hcol y y')
      ⟨a 0, a 1, b 0, b 1, fun h => Bne (by exact_mod_cast h)⟩
    exact ⟨x, y, x', y', by simpa [gramQ] using hne⟩

end SymPlGH.Hardness.Ordinary
