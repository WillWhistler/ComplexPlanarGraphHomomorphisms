module

public import SymPlGH.Evaluation.Ordinary.ProbeKetBra
public import SymPlGH.Evaluation.Ordinary.CodeChargeExchange
public import SymPlGH.Evaluation.Ordinary.CodeRotate
public import SymPlGH.Evaluation.Ordinary.ProjPassesCalc
public import SymPlGH.Evaluation.Ordinary.ProbeCommuteAll

/-!
# The exchange of a state past a word is passed by the aggregate probe

See Lemma 17.9. The aggregate
probe `P_zero` version of `codePasses_exchange`: let `t` be a state of a word `Y` that the pair moves
by an isometric transport `T` of the aggregate probe `D'`. The blocks of the passage of the pair
over a word `V` keep `D'` (`passBlock_mem_probe`). If `T` commutes with them on `D'` (the commutation of the transport
with the passage for `V`), then for every map `Q` of `V` passed by `P_zero` the exchange `y ⊗ x ↦ ⟨t, y⟩ Q x ⊗ t` of
`t` past `V` is passed by `P_zero` (`pinchPasses_exchange`). Commutation with the blocks of the strand gives
it for the pair (`passBlock_pair_comm_probe`), and `P_zero` passes the half-turn rotation of every map
of the pair it passes (`pinchPasses_pairRotate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ} {D : TriangleData n} {C : CodeAtoms (Fin n)}

/-- **A map passed by the aggregate probe is passed on every element of the probe.** -/
theorem pinchPasses_probe {X Y : Word Unit} {g : Matrix (cI D (codePK C) Y) (cI D (codePK C) X) ℂ}
    (hg : ProjPasses D (codePK C) (pinchChannel C) g) {Z : Matrix (Fin n) (Fin n) ℂ}
    (hZ : Z ∈ probeComm C) (y : cI D (codePK C) Y) (x' : Fin n × Fin n) (x₀ : cI D (codePK C) X) :
    ∑ k : Fin n × Fin n, ∑ y₀ : cI D (codePK C) Y, cpair D (codePK C) Y (y, x') (k, y₀) * Z k.1 k.2 * g y₀ x₀ =
      ∑ x₁ : cI D (codePK C) X, g y x₁ * ∑ k : Fin n × Fin n, cpair D (codePK C) X (x₁, x') (k, x₀) * Z k.1 k.2 := by
  have hz : ∀ k : Fin n × Fin n, Z k.1 k.2 = ∑ q, pinchChannel C k q * Z q.1 q.2 :=
    fun k => (pinch_fix_entries hZ k).symm
  calc ∑ k : Fin n × Fin n, ∑ y₀ : cI D (codePK C) Y, cpair D (codePK C) Y (y, x') (k, y₀) * Z k.1 k.2 * g y₀ x₀
      = ∑ k : Fin n × Fin n, ∑ y₀ : cI D (codePK C) Y, ∑ q : Fin n × Fin n,
          Z q.1 q.2 * (cpair D (codePK C) Y (y, x') (k, y₀) * pinchChannel C k q * g y₀ x₀) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y₀ _ => ?_
        rw [hz k, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ => by ring
    _ = ∑ k : Fin n × Fin n, ∑ q : Fin n × Fin n, ∑ y₀ : cI D (codePK C) Y,
          Z q.1 q.2 * (cpair D (codePK C) Y (y, x') (k, y₀) * pinchChannel C k q * g y₀ x₀) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ q : Fin n × Fin n, ∑ k : Fin n × Fin n, ∑ y₀ : cI D (codePK C) Y,
          Z q.1 q.2 * (cpair D (codePK C) Y (y, x') (k, y₀) * pinchChannel C k q * g y₀ x₀) := Finset.sum_comm
    _ = ∑ q : Fin n × Fin n, Z q.1 q.2 * ∑ x₁ : cI D (codePK C) X, g y x₁ *
          ∑ k : Fin n × Fin n, cpair D (codePK C) X (x₁, x') (k, x₀) * pinchChannel C k q := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← hg y x' q x₀, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
    _ = ∑ q : Fin n × Fin n, ∑ x₁ : cI D (codePK C) X, ∑ k : Fin n × Fin n,
          Z q.1 q.2 * (g y x₁ * (cpair D (codePK C) X (x₁, x') (k, x₀) * pinchChannel C k q)) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x₁ _ => by rw [Finset.mul_sum, Finset.mul_sum]
    _ = ∑ x₁ : cI D (codePK C) X, ∑ k : Fin n × Fin n, ∑ q : Fin n × Fin n,
          Z q.1 q.2 * (g y x₁ * (cpair D (codePK C) X (x₁, x') (k, x₀) * pinchChannel C k q)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hz k, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by ring

/-- **The blocks of the passage of the pair over a word keep the aggregate probe.** -/
theorem passBlock_mem_probe {V : Word Unit}
    (natE : NaturalLeft (codeAlphabet D (codePK C)) (codeCross D (codePK C)) (X := pair) (X' := pair)
      (pinchChannel C) V) (v v₀ : cI D (codePK C) V) {Z : Matrix (Fin n) (Fin n) ℂ}
    (hZ : Z ∈ probeComm C) : passBlock V v v₀ Z ∈ probeComm C := by
  refine mem_probeComm_of_pinch fun m => ?_
  calc ∑ k : Fin n × Fin n, pinchChannel C m k * passBlock V v v₀ Z k.1 k.2
      = ∑ k' : Fin n × Fin n, (∑ k, pinchChannel C m k * cpair D (codePK C) V (v, k) (k', v₀)) *
          Z k'.1 k'.2 := by
        simp only [passBlock, Matrix.of_apply, Prod.mk.eta, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k' : Fin n × Fin n, (∑ x, cpair D (codePK C) V (v, m) (x, v₀) * pinchChannel C x k') *
          Z k'.1 k'.2 :=
        Finset.sum_congr rfl fun k' _ => congrArg (· * Z k'.1 k'.2) (natE v m k' v₀).symm
    _ = ∑ x, cpair D (codePK C) V (v, m) (x, v₀) * ∑ k', pinchChannel C x k' * Z k'.1 k'.2 := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k' _ => by ring
    _ = passBlock V v v₀ Z m.1 m.2 := by
        simp only [pinch_fix_entries hZ, passBlock, Matrix.of_apply, Prod.mk.eta]

/-- **Commutation with the blocks of the strand gives commutation with the blocks of the pair** on
the aggregate probe. -/
theorem passBlock_pair_comm_probe {T : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ}
    (natE : NaturalLeft (codeAlphabet D (codePK C)) (codeCross D (codePK C)) (X := pair) (X' := pair)
      (pinchChannel C) strand)
    (hH : ∀ Z ∈ probeComm C, ∀ v v₀ : cI D (codePK C) strand,
      T (passBlock strand v v₀ Z) = passBlock strand v v₀ (T Z))
    {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : Z ∈ probeComm C) (v v₀ : cI D (codePK C) pair) :
    T (passBlock pair v v₀ Z) = passBlock pair v v₀ (T Z) := by
  obtain ⟨v₁, v₂⟩ := v
  obtain ⟨w₁, w₂⟩ := v₀
  have e := passBlock_tensor (C := C) strand strand v₁ w₁ v₂ w₂
  rw [e, e, hH _ (passBlock_mem_probe natE _ _ hZ), hH _ hZ]

/-- **The exchange of a state past a word is passed by the aggregate probe** (Lemma 17.9):
`y ⊗ x ↦ ⟨t, y⟩ Q x ⊗ t`, for a map `Q` of the word passed by the aggregate probe, when the
transport of `t` commutes with the blocks of the passage over the word on the probe. -/
theorem pinchPasses_exchange {V Y : Word Unit}
    (natV : NaturalLeft (codeAlphabet D (codePK C)) (codeCross D (codePK C)) (X := pair) (X' := pair)
      (pinchChannel C) V)
    (natY : NaturalLeft (codeAlphabet D (codePK C)) (codeCross D (codePK C)) (X := pair) (X' := pair)
      (pinchChannel C) Y)
    {t : cI D (codePK C) Y → ℂ} {T : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ}
    (ht : ProbeMoves (D := D) (PK := codePK C) C Y t T) (hT : ProbeIso C T)
    (hH : ∀ Z ∈ probeComm C, ∀ v v₀ : cI D (codePK C) V, T (passBlock V v v₀ Z) = passBlock V v v₀ (T Z))
    {Q : Matrix (cI D (codePK C) V) (cI D (codePK C) V) ℂ}
    (hQ : ProjPasses D (codePK C) (pinchChannel C) Q) :
    ProjPasses D (codePK C) (pinchChannel C) (X := .tensor Y (.tensor V .empty)) (Y := .tensor V (.tensor Y .empty))
      (Matrix.of fun z x => t z.2.1 * star (t x.1) * Q z.1 x.2.1) := by
  rintro ⟨p, a, u⟩ x' q ⟨a₀, p₀, u₀⟩
  set Z : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => pinchChannel C (i, j) q with hZdef
  have hZ : Z ∈ probeComm C := pinchColumn_mem C q
  have hZk : ∀ k : Fin n × Fin n, pinchChannel C k q = Z k.1 k.2 := fun k => rfl
  set cV := cpair D (codePK C) V
  set cY := cpair D (codePK C) Y
  have step1 : ∀ x'' : Fin n × Fin n, ∑ k : Fin n × Fin n, ∑ p' : cI D (codePK C) V,
      cV (p, x'') (k, p') * Z k.1 k.2 * Q p' p₀ = ∑ p₁, Q p p₁ * passBlock V p₁ p₀ Z x''.1 x''.2 :=
    fun x'' => pinchPasses_probe hQ hZ p x'' p₀
  have step2 : ∀ p₁ : cI D (codePK C) V, ∑ x'' : Fin n × Fin n, ∑ a' : cI D (codePK C) Y,
      cY (a, x') (x'', a') * passBlock V p₁ p₀ Z x''.1 x''.2 * t a' =
      t a * T (passBlock V p₁ p₀ Z) x'.1 x'.2 :=
    fun p₁ => ht _ (passBlock_mem_probe natV p₁ p₀ hZ) a x'
  have step3 : ∀ x'' : Fin n × Fin n, ∑ a₁ : cI D (codePK C) Y, star (t a₁) *
      ∑ k : Fin n × Fin n, cY (a₁, x'') (k, a₀) * Z k.1 k.2 = star (t a₀) * T Z x''.1 x''.2 :=
    fun x'' => probe_costate natY ht hT hZ a₀ x''
  have lhs : ∑ k : Fin n × Fin n, ∑ y₀ : cI D (codePK C) (.tensor V (.tensor Y .empty)),
      cpair D (codePK C) (.tensor V (.tensor Y .empty)) ((p, (a, u)), x') (k, y₀) * pinchChannel C k q *
        (Matrix.of fun (z : cI D (codePK C) (.tensor V (.tensor Y .empty)))
          (x : cI D (codePK C) (.tensor Y (.tensor V .empty))) => t z.2.1 * star (t x.1) * Q z.1 x.2.1)
          y₀ (a₀, (p₀, u₀)) =
      star (t a₀) * ∑ p₁, Q p p₁ * (t a * T (passBlock V p₁ p₀ Z) x'.1 x'.2) := by
    calc _ = ∑ k : Fin n × Fin n, ∑ p' : cI D (codePK C) V, ∑ a' : cI D (codePK C) Y, ∑ x'' : Fin n × Fin n,
          star (t a₀) * ((cV (p, x'') (k, p') * Z k.1 k.2 * Q p' p₀) * (cY (a, x') (x'', a') * t a')) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun p' _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Fintype.sum_unique, cpair_right_nested, hZk, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x'' _ => by simp only [Matrix.of_apply]; ring
      _ = ∑ k : Fin n × Fin n, ∑ x'' : Fin n × Fin n, ∑ p' : cI D (codePK C) V, ∑ a' : cI D (codePK C) Y,
          star (t a₀) * ((cV (p, x'') (k, p') * Z k.1 k.2 * Q p' p₀) * (cY (a, x') (x'', a') * t a')) := by
          exact Finset.sum_congr rfl fun k _ =>
            (Finset.sum_congr rfl fun p' _ => Finset.sum_comm).trans Finset.sum_comm
      _ = ∑ x'' : Fin n × Fin n, ∑ k : Fin n × Fin n, ∑ p' : cI D (codePK C) V, ∑ a' : cI D (codePK C) Y,
          star (t a₀) * ((cV (p, x'') (k, p') * Z k.1 k.2 * Q p' p₀) * (cY (a, x') (x'', a') * t a')) :=
          Finset.sum_comm
      _ = star (t a₀) * ∑ x'' : Fin n × Fin n, (∑ k : Fin n × Fin n, ∑ p' : cI D (codePK C) V,
            cV (p, x'') (k, p') * Z k.1 k.2 * Q p' p₀) * ∑ a' : cI D (codePK C) Y, cY (a, x') (x'', a') * t a' := by
          conv_rhs => simp only [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x'' _ =>
            (Finset.sum_congr rfl fun k _ => Finset.sum_comm).trans Finset.sum_comm
      _ = star (t a₀) * ∑ p₁, Q p p₁ * ∑ x'' : Fin n × Fin n, ∑ a' : cI D (codePK C) Y,
            cY (a, x') (x'', a') * passBlock V p₁ p₀ Z x''.1 x''.2 * t a' := by
          congr 1
          simp only [step1, Finset.sum_mul, Finset.mul_sum]
          exact (sum_three_rev _).trans (Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm.trans
            (Finset.sum_congr rfl fun x'' _ => Finset.sum_congr rfl fun a' _ => by ring))
      _ = _ := by simp only [step2]
  have rhs : ∑ x₁ : cI D (codePK C) (.tensor Y (.tensor V .empty)),
      (Matrix.of fun (z : cI D (codePK C) (.tensor V (.tensor Y .empty)))
          (x : cI D (codePK C) (.tensor Y (.tensor V .empty))) => t z.2.1 * star (t x.1) * Q z.1 x.2.1)
          (p, (a, u)) x₁ *
        ∑ k : Fin n × Fin n, cpair D (codePK C) (.tensor Y (.tensor V .empty)) (x₁, x') (k, (a₀, (p₀, u₀))) *
          pinchChannel C k q =
      star (t a₀) * ∑ p₁, Q p p₁ * (t a * passBlock V p₁ p₀ (T Z) x'.1 x'.2) := by
    calc _ = ∑ a₁ : cI D (codePK C) Y, ∑ p₁ : cI D (codePK C) V, ∑ k : Fin n × Fin n, ∑ x'' : Fin n × Fin n,
          t a * Q p p₁ * cV (p₁, x') (x'', p₀) * (star (t a₁) * (cY (a₁, x'') (k, a₀) * Z k.1 k.2)) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          rw [Fintype.sum_unique, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [cpair_right_nested, hZk, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x'' _ => by simp only [Matrix.of_apply]; ring
      _ = ∑ p₁ : cI D (codePK C) V, ∑ x'' : Fin n × Fin n, ∑ a₁ : cI D (codePK C) Y, ∑ k : Fin n × Fin n,
          t a * Q p p₁ * cV (p₁, x') (x'', p₀) * (star (t a₁) * (cY (a₁, x'') (k, a₀) * Z k.1 k.2)) := by
          refine Finset.sum_comm.trans (Finset.sum_congr rfl fun p₁ _ => ?_)
          refine (Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm).trans Finset.sum_comm
      _ = ∑ p₁ : cI D (codePK C) V, ∑ x'' : Fin n × Fin n, t a * Q p p₁ * cV (p₁, x') (x'', p₀) *
          ∑ a₁ : cI D (codePK C) Y, star (t a₁) * ∑ k : Fin n × Fin n, cY (a₁, x'') (k, a₀) * Z k.1 k.2 := by
          refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun x'' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
      _ = ∑ p₁ : cI D (codePK C) V, ∑ x'' : Fin n × Fin n, t a * Q p p₁ * cV (p₁, x') (x'', p₀) *
          (star (t a₀) * T Z x''.1 x''.2) := by simp only [step3]
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          simp only [passBlock, Matrix.of_apply, Prod.mk.eta]
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x'' _ => by ring
  rw [lhs, rhs]
  simp only [hH Z hZ]

/-- **The aggregate probe passes the half-turn rotation of every map of the pair it passes.** -/
theorem pinchPasses_pairRotate
    (natR : ∀ {Y Z : Word Unit} {g : Mat (codeAlphabet D (codePK C)).dim Y Z},
      g ∈ (codeAlphabet D (codePK C)).homSpan Y Z →
        NaturalRight (codeAlphabet D (codePK C)) (codeCross D (codePK C)) pair g)
    (idem : pinchChannel C * pinchChannel C = pinchChannel C)
    (natE : NaturalLeft (codeAlphabet D (codePK C)) (codeCross D (codePK C)) (X := pair) (X' := pair)
      (pinchChannel C) pair)
    {M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    (hM : ProjPasses D (codePK C) (pinchChannel C) (X := pair) (Y := pair) M) :
    ProjPasses D (codePK C) (pinchChannel C) (X := pair) (Y := pair) (pairRotate M) := by
  let F := codeAlphabet D (codePK C)
  have h1 : ProjPasses D (codePK C) (pinchChannel C) (X := pair) (Y := .tensor pair .empty)
      (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit))ᴴ :=
    projPasses_of_natural _ (natR (F.read_mem (.adjoint (.unitR pair))))
  have h2 : ProjPasses D (codePK C) (pinchChannel C) (X := .tensor pair .empty) (Y := .tensor pair (.tensor pair pair))
      ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (capTilde (n := n))ᴴ) :=
    projPasses_of_natural _ (natR (F.tensor_mem (F.one_mem pair)
      (F.adjoint_mem (structural_mem D (codePK C) (capTilde_mem D)))))
  have h3 : ProjPasses D (codePK C) (pinchChannel C) (X := .tensor pair (.tensor pair pair))
      (Y := .tensor (.tensor pair pair) pair)
      (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n × Fin n)))ᴴ :=
    projPasses_of_natural _ (natR (F.read_mem (.adjoint (.assoc pair pair pair))))
  have h4 := (hM.tensor_left pair idem natE).tensor_right pair
  have h5 : ProjPasses D (codePK C) (pinchChannel C) (X := .tensor (.tensor pair pair) pair) (Y := .tensor .empty pair)
      (capTilde (n := n) ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) :=
    projPasses_of_natural _ (natR (F.tensor_mem (structural_mem D (codePK C) (capTilde_mem D))
      (F.one_mem pair)))
  have h6 : ProjPasses D (codePK C) (pinchChannel C) (X := .tensor .empty pair) (Y := pair)
      (ofEquiv (Equiv.uniqueProd (Fin n × Fin n) Unit)) :=
    projPasses_of_natural _ (natR (F.read_mem (.unitL pair)))
  have total := ((((h1.comp h2).comp h3).comp h4).comp h5).comp h6
  convert total using 1
  exact pairRotate_unbend M

/-- The pass blocks of a word act on entry vectors as the channel. -/
theorem passBlock_entries (V : Word Unit) (v v₀ : cI D (codePK C) V) (Z : Matrix (Fin n) (Fin n) ℂ) :
    ChannelProjection.entries (passBlock V v v₀ Z) =
      probeWordBlock D (codePK C) V v v₀ *ᵥ ChannelProjection.entries Z := by
  funext m
  rfl

/-- **The commutation of the transport with the passage on the strand, from its matrix form**: a transport matrix
commuting with every block of the passage of the pair over a strand on the aggregate probe commutes with the blocks
there. -/
theorem strandComm_of_matrix {Y : Type} [Fintype Y] [DecidableEq Y] {c : Y × Fin n → Fin n × Y → ℂ}
    {t : Y → ℂ}
    (h : ∀ y x, transportMatrix c t * (probeBlock D (codePK C) y x * pinchChannel C) =
      probeBlock D (codePK C) y x * (transportMatrix c t * pinchChannel C))
    {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : Z ∈ probeComm C) (v v₀ : cI D (codePK C) strand) :
    probeTransport c t (passBlock strand v v₀ Z) = passBlock strand v v₀ (probeTransport c t Z) := by
  apply probe_entries_injective
  rw [← transportMatrix_mulVec, passBlock_entries, passBlock_entries, ← transportMatrix_mulVec,
    ← pinch_mulVec_of_mem hZ]
  simp only [Matrix.mulVec_mulVec]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact congrArg (· *ᵥ ChannelProjection.entries Z) (by
    rw [Matrix.mul_assoc, Matrix.mul_assoc]; exact h v v₀)

end SymPlGH.Evaluation.Ordinary
