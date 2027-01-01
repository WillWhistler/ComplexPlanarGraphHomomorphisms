module

public import SymPlGH.Paper.Section15StepsFine
public import SymPlGH.Paper.Section15StepsHostChannel
public import SymPlGH.Paper.Section13StepsNumbering
public import SymPlGH.Evaluation.Odd.Fine.Reader
public import SymPlGH.Evaluation.Odd.Fine.SelfMonodromy
public import SymPlGH.Evaluation.Odd.Fine.CodeDiagonal
public import SymPlGH.Evaluation.Odd.Fine.FineReaderCovariance
public import SymPlGH.Evaluation.Odd.Fine.SelfMonodromyGrades

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.28: the coefficients of an anchored unitary; the label wires of the grades

* `readerDecomposition`: a reader `ρ` of a carrier `P` by a code `s` is a decomposition of the wire
  by the label wire of `s` in the sense of Section 13.7: `θ(e_x ⊗ v) = ρ_x v`.
* `numberedParts`: **Lemma 15.28(iv)**, the two actions: with the numbering of `s` adjoined, the
  parts `Π_γ` of the wire on which its label has the number `γ` are orthogonal projections with the
  sum `1` that commute with the two actions of the algebra of numberings.
* `closure_eq`: (15.closure), `tr (T l(k)) = τ (k cl(T))`, for a map `T` that commutes with both
  actions.
* `fine_selfPassage_square`: **Lemma 15.28(iii)**, first part: the coefficients of the square of the
  self-passage of the fine classes lie in `𝒜`, on either factor.
* `fine_gradeLabels`: **Lemma 15.28(iii)**, the label wires of `𝒜_L` and `𝒜_R`: they form a family
  of label wires whose self-passages are symmetries fixing the copying tensor, the fine wires are
  wires that they pass, and the minimal projections `P_γ` are a reader of each fine wire.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Paper.StepsNumbering
  SymPlGH.Evaluation.Odd.Structure MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Classical Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **A reader is a decomposition of the wire by the label wire** (Section 13.7):
`θ(e_x ⊗ v) = ρ_x v`, which commutes with the passages of the label wire. -/
def readerDecomposition {P : F.Carrier Y} (ρ : F.Reader P s) : Decomposition F s P where
  θ := Matrix.of fun y (p : F.X s × Y) => ρ.proj p.1 y p.2
  passes a b := by
    rw [passageBlock_successiveCarrierPassage]
    ext y ⟨x, y'⟩
    have h := congrFun (congrFun (ρ.natural s a b x) y) y'
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Fintype.sum_prod_type, Matrix.kroneckerMap_apply] at h ⊢
    rw [h]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  herm a := ρ.herm a
  idem a := by
    have h := ρ.orth a a
    rw [ite_eq_left rfl] at h
    exact h
  sum := ρ.sum

local notation "H" => (Fin (n + 2) → F.X s)

/-- **The numbered part `Π_γ`** of a wire with a reader, the numbering of the code adjoined: the
part on which the label of the wire has the number `γ`. -/
def numberedPart {P : F.Carrier Y} (ρ : F.Reader P s) (γ : Fin (n + 2)) :
    Matrix (H × Y) (H × Y) ℂ :=
  Theta F s n (readerDecomposition F s ρ) γ

/-- **Lemma 15.28(iv)**, the parts and the actions: with the numbering adjoined, the numbered parts
`Π_γ` of a wire with a reader are orthogonal projections on `𝒩 ⊗ Y` with the sum `1` (the identity
`p ⊗ 1` of `𝒩 ⊗ Y`) that commute with the two actions of `𝒩`. -/
theorem numberedParts (full : Fintype.card (F.X s) = n + 2) (P : F.Carrier Y) (ρ : F.Reader P s) :
    (∀ γ, CommutesBoth F s n (P.pass s) (P.pass s) (numberedPart F s n ρ γ)) ∧
      (∀ γ, (numberedPart F s n ρ γ)ᴴ = numberedPart F s n ρ γ) ∧
      (∀ γ γ', numberedPart F s n ρ γ * numberedPart F s n ρ γ' =
        if γ = γ' then numberedPart F s n ρ γ else 0) ∧
      ∑ γ, numberedPart F s n ρ γ = F.regularProjection s n ⊗ₖ (1 : Matrix Y Y ℂ) :=
  theta_numberedParts F s n full P (readerDecomposition F s ρ)

/-- **(15.closure)**: for a map `T` of `𝒩 ⊗ Y` that commutes with both actions, on a wire whose cup
the passage of `𝒩` carries across, the closure `cl(T)` is the multiplication by a central element
of `𝒩`, and `tr (T l(k)) = τ (k cl(T))` for every central `k`, `τ` the trace of `𝒩`. -/
theorem closure_eq (P : F.Carrier Y) (hcup : CupPasses F s n P) (T : Matrix (H × Y) (H × Y) ℂ)
    (hT : CommutesBoth F s n (P.pass s) (P.pass s) T) :
    IsCentral F s n (closedValue F s n T *ᵥ F.regularUnit s n) ∧
      closedValue F s n T = leftMulM (F.regularMul s n) (closedValue F s n T *ᵥ F.regularUnit s n) *
        F.regularProjection s n ∧
      ∀ k, IsCentral F s n k →
        (T * leftAct F s n k).trace =
          (leftMulM (F.regularMul s n) (prod F s n k (closedValue F s n T *ᵥ F.regularUnit s n)) *
            F.regularProjection s n).trace :=
  closure F s n P hcup T hT

/-- **The numbered parts of a family of projections** `Q_x` of a wire (indexed by the labels of the
code `s`): `Σ_x γ_γ(e_x) ⊗ Q_x` on `𝒩 ⊗ Y`, the part on which the label carried by `Q` has the number
`γ`. For a reader it is `numberedPart`. -/
def numberedOf (Qf : F.X s → Matrix Y Y ℂ) (γ : Fin (n + 2)) : Matrix (H × Y) (H × Y) ℂ :=
  ∑ x, NumberedWires.rightImage F s n x γ ⊗ₖ Qf x

theorem numberedOf_reader {P : F.Carrier Y} (ρ : F.Reader P s) (γ : Fin (n + 2)) :
    numberedOf F s n ρ.proj γ = numberedPart F s n ρ γ := rfl

/-- A map that carries one family of projections to another carries their numbered parts. -/
theorem numberedOf_intertwine {Y' : Type} [Fintype Y'] [DecidableEq Y'] (E : Matrix Y' Y ℂ)
    (Qa : F.X s → Matrix Y Y ℂ) (Qb : F.X s → Matrix Y' Y' ℂ) (h : ∀ x, E * Qa x = Qb x * E)
    (γ : Fin (n + 2)) :
    ((1 : Matrix H H ℂ) ⊗ₖ E) * numberedOf F s n Qa γ = numberedOf F s n Qb γ * ((1 : Matrix H H ℂ) ⊗ₖ E) := by
  simp only [numberedOf, Matrix.mul_sum, Matrix.sum_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, h]

end Generic

section Fine

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL)

/-- **Lemma 15.28(i)** (the coefficients of an anchored unitary): let `U` be a wire (any word `wU`
with an isometric chart `K` and a realisable identity) and `W` a realisable unitary on `D ⊗ U`, `D`
the fine wire of the side `i`, that fixes `x ⊗ ξ` for one nonzero vector `ξ` of `U` and all `x`,
and carries `𝟙 ⊗ c` to `𝟙 ⊗ υ c` for a map `υ` of `U` and all `c`. Then the coefficients of `W` on
`D`, the matrices `x ↦ W (x, k) (·, l)`, lie in `𝒜`. -/
theorem fine_anchoredUnitary (i : Bool) {k : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (wU : Fin k → Bool) (K : Matrix (Fin k → (Fin q ⊕ Fin q)) Z ℂ) (isoK : Kᴴ * K = 1)
    (wireK : (1 : Matrix Z Z ℂ) ∈ X.palette.currentCodeMapBank wU wU 0 0 K K)
    {W : Matrix (fineWire d i × Z) (fineWire d i × Z) ℂ}
    (actual : W ∈ X.palette.currentCodeMapBank (Fin.append (fun _ : Fin 1 => d.F.shore i) wU)
      (Fin.append (fun _ : Fin 1 => d.F.shore i) wU) 0 0 (orderedProductChart (d.F.chart i) K)
      (orderedProductChart (d.F.chart i) K))
    (source : Wᴴ * W = 1) (target : W * Wᴴ = 1)
    (ξ : Z → ℂ) (live : ξ ≠ 0) (fix : ∀ x : fineWire d i → ℂ, W *ᵥ (fun p => x p.1 * ξ p.2) = fun p => x p.1 * ξ p.2)
    (υ : Matrix Z Z ℂ) (carry : ∀ c : Z → ℂ, W *ᵥ (fun p => c p.2) = fun p => (υ *ᵥ c) p.2) :
    ∀ a b : Z, (Matrix.of fun x y => W (x, a) (y, b)) ∈ fineAlgebra d i := by
  have : Nonempty (fineWire d i) := d.nonempty i
  have front := unitaryHostChannel_mem (d.F.shore i) wU (d.F.chart i) K X.mirror X.conj X.keep X.edge X.left
    X.right (d.real i) (d.F.isometry i) isoK (d.F.wire i) wireK actual
  have anchored := anchored_of_hostUnitary (d.F.chart i) X.mirror X.conj X.keep X.edge X.left X.right
    (d.F.isometry i) front source target υ carry ξ live fix (X.finite _)
  intro a b
  exact SupportedAnchoredExpectation.kraus_mem_commonCode (d.D i) (fun B hB => (d.common i B hB).2)
    (unitaryHostKraus W) Fintype.card_pos anchored (a, b)

/-- **Lemma 15.27(ii)** (a projection): let `U` be a wire, `V : D ⊗ U → U ⊗ D` a realisable unitary
with `V (𝟙 ⊗ c) = c ⊗ 𝟙` for all `c`, and `q ≠ 0` a realisable projection on `U`. Then the projection
`Q = V (1 ⊗ q) V^*` lies in `End(U) ⊗ 𝒜`: its coefficients `x ↦ Q (s, x) (t, ·)` on `D` lie in `𝒜`. -/
theorem fine_transportedProjection (i : Bool) {k : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (wU : Fin k → Bool) (K : Matrix (Fin k → (Fin q ⊕ Fin q)) Z ℂ) (isoK : Kᴴ * K = 1)
    (wireK : (1 : Matrix Z Z ℂ) ∈ X.palette.currentCodeMapBank wU wU 0 0 K K)
    {V : Matrix (Z × fineWire d i) (fineWire d i × Z) ℂ}
    (actual : V ∈ X.palette.currentCodeMapBank (Fin.append (fun _ : Fin 1 => d.F.shore i) wU)
      (Fin.append wU (fun _ : Fin 1 => d.F.shore i)) 0 0 (orderedProductChart (d.F.chart i) K)
      (orderedProductChart K (d.F.chart i)))
    (source : Vᴴ * V = 1) (target : V * Vᴴ = 1)
    (carry : ∀ c : Z → ℂ, V *ᵥ (fun p => c p.2) = fun p => c p.1)
    {qU : Matrix Z Z ℂ} (hq : qU ∈ X.palette.currentCodeMapBank wU wU 0 0 K K) (qherm : qUᴴ = qU)
    (qidem : qU * qU = qU) (qne : qU ≠ 0) :
    ∀ s t : Z, (Matrix.of fun x y => (V * ((1 : Matrix (fineWire d i) (fineWire d i) ℂ) ⊗ₖ qU) * Vᴴ) (s, x) (t, y))
      ∈ fineAlgebra d i := by
  have : Nonempty (fineWire d i) := d.nonempty i
  set J := d.F.chart i
  set Q := V * ((1 : Matrix (fineWire d i) (fineWire d i) ℂ) ⊗ₖ qU) * Vᴴ with hQdef
  have isoJK := orderedProductChart_isometry J K (d.F.isometry i) isoK
  have h1q := X.palette.currentCodeMapBank_parallel (d.F.wire i) hq
  rw [append_zero_zero] at h1q
  have h1 := X.palette.currentCodeMapBank_series (by convert isoJK) h1q actual
  have adjV := X.palette.currentCodeMapBank_adjoint X.mirror X.edge X.left X.right X.conj X.keep actual
  have hQ := X.palette.currentCodeMapBank_series (by convert isoJK) adjV h1
  have one_q_herm : ((1 : Matrix (fineWire d i) (fineWire d i) ℂ) ⊗ₖ qU)ᴴ = 1 ⊗ₖ qU := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, qherm]
  have herm : Qᴴ = Q := by
    rw [hQdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      one_q_herm, Matrix.mul_assoc]
  have idem : Q * Q = Q := by
    rw [hQdef]
    calc V * (1 ⊗ₖ qU) * Vᴴ * (V * (1 ⊗ₖ qU) * Vᴴ) = V * ((1 ⊗ₖ qU) * (Vᴴ * V) * (1 ⊗ₖ qU)) * Vᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [source, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, qidem]
  have back : ∀ c : Z → ℂ, Vᴴ *ᵥ (fun p => c p.1) = fun p => c p.2 := by
    intro c
    calc Vᴴ *ᵥ (fun p => c p.1) = Vᴴ *ᵥ (V *ᵥ fun p => c p.2) := by rw [carry]
      _ = _ := by rw [Matrix.mulVec_mulVec, source, Matrix.one_mulVec]
  have oneq : ∀ c : Z → ℂ, ((1 : Matrix (fineWire d i) (fineWire d i) ℂ) ⊗ₖ qU) *ᵥ (fun p => c p.2) =
      fun p => (qU *ᵥ c) p.2 := by
    intro c
    funext ⟨x, z⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    simp
  have carryQ : ∀ c : Z → ℂ, Q *ᵥ (fun p => c p.1) = fun p => (qU *ᵥ c) p.1 := by
    intro c
    rw [hQdef, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, back, oneq, carry]
  have tr : Q.trace = (Fintype.card (fineWire d i) : ℂ) * qU.trace := by
    rw [hQdef, Matrix.trace_mul_cycle, source, Matrix.one_mul, Matrix.trace_kronecker,
      Matrix.trace_one]
  have anchored := anchored_of_transportedProjection wU J K X.mirror X.conj X.keep X.edge X.left X.right
    (d.real i) (d.F.isometry i) isoK (d.F.wire i) wireK hQ herm idem qU qherm qidem qne carryQ tr
    (X.finite _) (X.finite _)
  intro s t
  have mpos : 0 < qU.rank := by
    rcases Nat.eq_zero_or_pos qU.rank with h | h
    · exfalso
      have t0 : (qUᴴ * qU).trace = 0 := by
        rw [qherm, qidem, trace_eq_rank_of_proj qidem, h]; simp
      rw [Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at t0
      exact qne t0
    · exact h
  exact SupportedAnchoredExpectation.kraus_mem_commonCode (d.D i) (fun B hB => (d.common i B hB).2)
    (blockKraus Q) mpos anchored (s, t)

/-- **Lemma 15.28(iii)**, the square of the self-passage: the square `σ²` of the self-passage of
the fine classes of a side has its coefficients in `𝒜` on either factor,
`σ² = ∑_{γ, γ'} c(γ, γ') P_γ ⊗ P_γ'`; and it is the identity on `P₀ ⊗ 1` and on `1 ⊗ P₀`. -/
theorem fine_selfPassage_square (i : Bool) :
    (∃ c : Fin (fineCount d i) → Fin (fineCount d i) → ℂ,
      finePass d i i * finePass d i i = ∑ γ, ∑ γ', c γ γ' • (fineLabel d i γ ⊗ₖ fineLabel d i γ')) ∧
    finePass d i i * finePass d i i *
        (fineLabel d i (fineZero d i) ⊗ₖ (1 : Matrix (fineWire d i) (fineWire d i) ℂ)) =
      fineLabel d i (fineZero d i) ⊗ₖ (1 : Matrix (fineWire d i) (fineWire d i) ℂ) ∧
    finePass d i i * finePass d i i *
        ((1 : Matrix (fineWire d i) (fineWire d i) ℂ) ⊗ₖ fineLabel d i (fineZero d i)) =
      (1 : Matrix (fineWire d i) (fineWire d i) ℂ) ⊗ₖ fineLabel d i (fineZero d i) :=
  ⟨d.exch_self_atomExpansion i, (d.exch_self_vacuum i).1, (d.exch_self_vacuum i).2⟩

/-- **Lemma 15.28(iii)**, the label wires of the grades: the label wires of `𝒜_L` and `𝒜_R`, with
the labels `γ` of the minimal projections `P_γ`, form a family of label wires (unitary passages
with magic arrays, units flipping, opposite passages inverse, the Yang–Baxter relation of every
triple) whose self-passages are symmetries fixing the copying tensor; each fine wire is a wire that
they pass, and the `P_γ` are a reader of the fine wire of their side. -/
theorem fine_gradeLabels :
    (∀ b, d.codeFamily.X b = Fin (fineCount d b)) ∧
    (∀ b, (d.codeFamily.cross b b)ᴴ = d.codeFamily.cross b b ∧
      d.codeFamily.cross b b * d.codeFamily.cross b b = 1) ∧
    (∀ b, d.codeFamily.cross b b * copyMatrix (d.codeFamily.X b) = copyMatrix (d.codeFamily.X b)) ∧
    (∀ b γ, (d.strandReader b).proj γ = fineLabel d b γ) := by
  exact ⟨fun _ => rfl, d.cross_self, d.codeFamily.fixesCopy, fun _ _ => rfl⟩

/-- The label of the strand `p` carried across the strand `p'` and read on `p`: on `F_{p'} ⊗ F_p`,
`Q_x = Σ_y (γ_{y x})^* ⊗ P_y`, `γ` the passage of the label wire of `𝒜_p` through `F_{p'}`: the
projection onto the part of the second letter on which its label is `x`. -/
def secondLabel (p' p : Bool) (x : Fin (fineCount d p)) :
    Matrix (fineWire d p' × fineWire d p) (fineWire d p' × fineWire d p) ℂ :=
  ∑ y, (passageBlock (d.pass p p') y x)ᴴ ⊗ₖ fineLabel d p y

/-- **The passages of the fine classes keep the label of the passed letter**: the passage of `F_{p'}`
through `F_p` carries the label of `p` read on the second letter to the label read on the first. -/
theorem finePass_passed (p' p : Bool) (x : Fin (fineCount d p)) :
    finePass d p' p * secondLabel d p' p x =
      (fineLabel d p x ⊗ₖ (1 : Matrix (fineWire d p') (fineWire d p') ℂ)) * finePass d p' p :=
  exch_passedReader (d.exch p' p) (d.pass p p') (fun x => (d.D p).codeAtom x) (d.pass_magic p p')
    (d.exch_readerBlocks p' p) x

/-- **The passages of the fine classes keep the label of the passing letter**: the passage of `F_p`
through `F_{p'}` carries the label of `p` read on the first letter to the label read on the second. -/
theorem conj_of_unitary {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (τ : Matrix A B ℂ) (Qx : Matrix B B ℂ) (Px : Matrix A A ℂ) (h1 : τᴴ * τ = 1) (h2 : τ * τᴴ = 1)
    (e : τ * Qx = Px * τ) : τᴴ * Px = Qx * τᴴ := by
  calc τᴴ * Px = τᴴ * Px * (τ * τᴴ) := by rw [h2, Matrix.mul_one]
    _ = τᴴ * (Px * τ) * τᴴ := by simp only [Matrix.mul_assoc]
    _ = τᴴ * (τ * Qx) * τᴴ := by rw [e]
    _ = Qx * τᴴ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem finePass_passing_self (b : Bool) (x : Fin (fineCount d b)) :
    finePass d b b * (fineLabel d b x ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) =
      secondLabel d b b x * finePass d b b := by
  set Px := fineLabel d b x ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)
  set σ := finePass d b b
  have i1 : σᴴ * σ = 1 := (d.F.exchange b b).iso
  have i2 : σ * σᴴ = 1 := (d.F.exchange b b).coiso
  have hi := conj_of_unitary σ _ Px i1 i2 (finePass_passed d b b x)
  have mono : Px * (σ * σ) = σ * σ * Px := d.exch_self_reader_comm b x
  calc σ * Px = σᴴ * (σ * σ) * Px := by rw [← Matrix.mul_assoc, i1, Matrix.one_mul]
    _ = σᴴ * Px * (σ * σ) := by rw [Matrix.mul_assoc, ← mono, Matrix.mul_assoc]
    _ = secondLabel d b b x * σᴴ * (σ * σ) := by rw [hi]
    _ = secondLabel d b b x * σ := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc σᴴ, i1, Matrix.one_mul]

/-- **The passages of the fine classes keep the label of the passing letter**: the passage of `F_p`
through `F_{p'}` carries the label of `p` read on the first letter to the label read on the second. -/
theorem finePass_passing (p p' : Bool) (x : Fin (fineCount d p)) :
    finePass d p p' * (fineLabel d p x ⊗ₖ (1 : Matrix (fineWire d p') (fineWire d p') ℂ)) =
      secondLabel d p' p x * finePass d p p' := by
  cases p <;> cases p'
  · exact finePass_passing_self d false x
  · have e : finePass d false true = (finePass d true false)ᴴ := by
      change (d.F.exchange false true).exchange = ((d.F.exchange true false).exchange)ᴴ
      rw [d.back, Matrix.conjTranspose_conjTranspose]
    rw [e]
    exact conj_of_unitary _ _ _ (d.F.exchange true false).iso (d.F.exchange true false).coiso
      (finePass_passed d true false x)
  · have e : finePass d true false = (finePass d false true)ᴴ := d.back
    rw [e]
    exact conj_of_unitary _ _ _ (d.F.exchange false true).iso (d.F.exchange false true).coiso
      (finePass_passed d false true x)
  · exact finePass_passing_self d true x

/-- **Lemma 15.28(iv)**, the passages: with the numbering of the label wire of `𝒜_p` adjoined (any
`n` with `s_p = n + 2` labels), every passage of the fine classes commutes with the numbered parts
`Π_γ` of the letter `p` on either of its two factors: the passage of `F_{p'}` through `F_p` carries
`Π_γ` of the second letter to `Π_γ` of the first, and the passage of `F_p` through `F_{p'}` carries
`Π_γ` of the first letter to `Π_γ` of the second. -/
theorem fine_numberedParts_pass (p p' : Bool) (n : ℕ) (γ : Fin (n + 2)) :
    ((1 : Matrix (Fin (n + 2) → d.codeFamily.X p) (Fin (n + 2) → d.codeFamily.X p) ℂ) ⊗ₖ finePass d p' p) *
        numberedOf d.codeFamily p n (secondLabel d p' p) γ =
      numberedOf d.codeFamily p n (fun x => fineLabel d p x ⊗ₖ (1 : Matrix (fineWire d p') (fineWire d p') ℂ)) γ *
        ((1 : Matrix (Fin (n + 2) → d.codeFamily.X p) (Fin (n + 2) → d.codeFamily.X p) ℂ) ⊗ₖ finePass d p' p) ∧
    ((1 : Matrix (Fin (n + 2) → d.codeFamily.X p) (Fin (n + 2) → d.codeFamily.X p) ℂ) ⊗ₖ finePass d p p') *
        numberedOf d.codeFamily p n (fun x => fineLabel d p x ⊗ₖ (1 : Matrix (fineWire d p') (fineWire d p') ℂ)) γ =
      numberedOf d.codeFamily p n (secondLabel d p' p) γ *
        ((1 : Matrix (Fin (n + 2) → d.codeFamily.X p) (Fin (n + 2) → d.codeFamily.X p) ℂ) ⊗ₖ finePass d p p') :=
  ⟨numberedOf_intertwine d.codeFamily p n _ _ _ (finePass_passed d p' p) γ,
    numberedOf_intertwine d.codeFamily p n _ _ _ (finePass_passing d p p') γ⟩

end Fine

end SymPlGH.Paper.Section15Steps
