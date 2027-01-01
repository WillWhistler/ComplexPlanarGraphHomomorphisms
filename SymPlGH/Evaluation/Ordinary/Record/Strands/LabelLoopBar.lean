module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelLoopReadings
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreRoute
public import SymPlGH.Algebra.SuperStar.MatrixSuperalgebra

@[expose] public section

attribute [local simp] Function.swap

/-!
# The loop of a map of code legs around a word

See Lemma 17.26.

Let `ω : 1 → Ā ⊗ A` be a represented map and let the code word `κ^m` pass the word `A` literally at the opened points
(`PassageK`). For a represented map `N : κ^m → 1` of code legs, the **loop** of `N` around `A` (`loopMat`)
inserts the state of `N` between the two legs of `ω`, passes its legs across `A` and closes with `ω*`. At every
outer label `x` its reading at the opened points is the average of the readings of `N` at the inner labels `b`,
weighted by the squared norms of the components of `ω` at `(x, b)` (`rval_loopMat`):

  `rval(x, N̄, w) = Σ_b ‖ω_(x,b)‖² · rval(b, N, w)`.

So the loop average holds at `x₀` as soon as these weights average the readings over all labels
(`loopAverage_of_weights`), in particular when the readings depend on a label only through a map `y` and the weighted
sum of every function of `y` is a fixed multiple of its average (`loopAverage_of_labels`).

The fibre of a code word lies on the diagonal of the labels (`kWord_isEmpty`), and at a label its opened points form an
orthonormal basis (`ptW_kWord_complete`), so every state of code legs decomposes at the points (`legDecomp_codeState`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Ordinary
  SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker BigOperators

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {D : ℕ}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable (C : CodeFibre Φ D)

/-! ## The code words in the fibre -/

include C in
/-- The fibre of `κ^m` at a label has `D ^ m` coordinates. -/
theorem card_kWord (x : J₀) : ∀ m : ℕ, Fintype.card (Φ.Idx (kWord (ι := ι) m) x x) = D ^ m
  | 0 => by
    show Fintype.card (Φ.Idx (.empty : Word (Option ι)) x x) = D ^ 0
    rw [Φ.unit_dim]
    simp
  | m + 1 => by
    show Fintype.card (Φ.Idx (.tensor codeLetter (kWord (ι := ι) m)) x x) = D ^ (m + 1)
    rw [SymPlGH.Algebra.SuperStar.card_eq_of_unitary (Φ.J codeLetter (kWord m) x x) (Φ.j_unitary _ _ x x).1
      (Φ.j_unitary _ _ x x).2, Fintype.card_sigma,
      Finset.sum_eq_single x]
    · rw [Fintype.card_prod, C.pv_card x, card_kWord x m, pow_succ']
    · intro b _ hb
      have := C.neutral x b (Ne.symm hb)
      rw [Fintype.card_prod, Fintype.card_eq_zero, zero_mul]
    · simp

include C in
/-- **The opened points of `κ^m` form an orthonormal basis of its fibre at a label.** -/
theorem ptW_kWord_complete (x : J₀) (m : ℕ) (v : Φ.Idx (kWord (ι := ι) m) x x → ℂ) :
    v = ∑ j, (∑ k, star (ptW C (kWord m) x j k) * v k) • ptW C (kWord m) x j := by
  classical
  let U : Matrix (Φ.Idx (kWord (ι := ι) m) x x) (PIdx D (kWord (ι := ι) m)) ℂ :=
    Matrix.of fun k j => ptW C (kWord m) x j k
  have h1 : Uᴴ * U = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← ptW_kWord_orthonormal x m i j]
    rfl
  have hcard : Fintype.card (PIdx D (kWord (ι := ι) m)) = Fintype.card (Φ.Idx (kWord (ι := ι) m) x x) := by
    rw [card_kWord C x m, Fintype.card_congr (kIdx ι D m), Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have h2 : U * Uᴴ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Fintype.card_eq.mp hcard).some).1 h1
  have hv : v = (U * Uᴴ) *ᵥ v := by rw [h2, Matrix.one_mulVec]
  conv_lhs => rw [hv]
  funext k
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [U, Matrix.of_apply, Matrix.conjTranspose_apply]
  ring

/-! ## The state of a map of code legs -/

/-- The left unitor is real. -/
theorem rreal_unitL (X : Word (Option ι)) :
    RReal (ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit) : Mat F.dim (.tensor .empty X) X) :=
  RReal.of_diagram (.unitL X)

/-- The inverse left unitor is real. -/
theorem rreal_unitL_symm (X : Word (Option ι)) :
    RReal (ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit).symm : Mat F.dim X (.tensor .empty X)) :=
  (RReal.of_diagram (F := F) (.adjoint (.unitL X))).congr (ofEquiv_adj _)

/-- **The state of a map of code legs**: its adjoint followed by the inverse left unitor. -/
def codeState {m : ℕ} (N : Mat F.dim (kWord (ι := ι) m) .empty) :
    Mat F.dim .empty (.tensor .empty (kWord (ι := ι) m)) :=
  ofEquiv (Equiv.uniqueProd (Index F.dim (kWord (ι := ι) m)) Unit).symm * Nᴴ

/-- The code states of real maps are real. -/
theorem rreal_codeState {m : ℕ} {N : Mat F.dim (kWord (ι := ι) m) .empty} (hN : RReal N) : RReal (codeState N) :=
  hN.adj.comp (rreal_unitL_symm (kWord (ι := ι) m))

/-- **A state of code legs decomposes at the opened points** with its readings. -/
theorem legDecomp_codeState {m : ℕ} {N : Mat F.dim (kWord (ι := ι) m) .empty} (hN : RReal N) :
    LegDecomp C (codeState N) (rreal_codeState hN).mem
      (fun j _ c => rval C c N hN.mem j • (1 : Matrix (Φ.Idx (.empty : Word (Option ι)) _ c) _ ℂ)) := by
  intro a c ξ
  by_cases hac : a = c
  · subst hac
    rw [unitVec_eq a ξ]
    simp only [Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.one_mulVec, relTensorVec_smul_left']
    rw [← Finset.smul_sum]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    have hmap : Φ.map ⟨codeState N, (rreal_codeState hN).mem⟩ a a *ᵥ Pi.single (Φ.unitPt a) 1 =
        Φ.J .empty (kWord m) a a *ᵥ relTensorVec (I₁ := fun b => Φ.Idx (.empty : Word (Option ι)) a b)
          (I₂ := fun b => Φ.Idx (kWord (ι := ι) m) b a) a (Pi.single (Φ.unitPt a) 1)
          (Φ.map ⟨Nᴴ, hN.adj.mem⟩ a a *ᵥ Pi.single (Φ.unitPt a) 1) := by
      rw [← unitL_symm_mulVec]
      exact map_mul_mulVec hN.adj.mem (mem_unitL_symm _) (rreal_codeState hN).mem a a _
    rw [hmap, ptW_kWord_complete C a m (Φ.map ⟨Nᴴ, hN.adj.mem⟩ a a *ᵥ Pi.single (Φ.unitPt a) 1),
      relTensorVec_sum_right', Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [relTensorVec_smul_right', Matrix.mulVec_smul, rval_eq_pair (C := C) (x := a) N hN.mem j]
  · have := empty_isEmpty (Φ := Φ) hac
    have hξ : ξ = 0 := funext fun u => (IsEmpty.false u).elim
    subst hξ
    simp only [Matrix.mulVec_zero, relTensorVec_empty_left hac, Finset.sum_const_zero]

/-! ## The loop around a word -/

section Loop

variable {A Ab : Word (Option ι)} {m : ℕ}

variable (Φ) in
/-- **The cup vector at an outer label**: the fibre of `ω` at the unit point, in the coordinates of the relative
tensor product over the inner labels. -/
def cupVecL (ω : Mat F.dim .empty (.tensor Ab A)) (hω : ω ∈ F.homSpan _ _) (x : J₀) :
    (Σ b : J₀, Φ.Idx Ab x b × Φ.Idx A b x) → ℂ :=
  (Φ.J Ab A x x)ᴴ *ᵥ (Φ.map ⟨ω, hω⟩ x x *ᵥ Pi.single (Φ.unitPt x) 1)

variable (Φ) in
/-- **The weight of an inner label**: the squared norm of the component of the cup at the outer label `x` and the
inner label `b`. -/
def loopWeight (ω : Mat F.dim .empty (.tensor Ab A)) (hω : ω ∈ F.homSpan _ _) (x b : J₀) : ℂ :=
  ∑ p : Φ.Idx Ab x b × Φ.Idx A b x, star (cupVecL Φ ω hω x ⟨b, p⟩) * cupVecL Φ ω hω x ⟨b, p⟩

/-- The leg map of the loop: the state inserted before `A`. -/
def loopLeg (S : Mat F.dim .empty (.tensor .empty (kWord (ι := ι) m))) : Mat F.dim A (.tensor (kWord (ι := ι) m) A) :=
  ((ofEquiv (Equiv.uniqueProd (Index F.dim (kWord (ι := ι) m)) Unit) * S) ⊗ₖ (1 : Mat F.dim A A)) *
    ofEquiv (Equiv.uniqueProd (Index F.dim A) Unit).symm

/-- **The loop of a state around the word `A`**: the cup `ω`, the state inserted between its legs,
the passage of the code legs across `A`, and the cap `ω*`. -/
def loopMat (ω : Mat F.dim .empty (.tensor Ab A))
    (Mk : Mat F.dim (.tensor (kWord (ι := ι) m) A) (.tensor A (kWord (ι := ι) m)))
    (S : Mat F.dim .empty (.tensor .empty (kWord (ι := ι) m))) : Mat F.dim .empty (.tensor .empty (kWord (ι := ι) m)) :=
  (ωᴴ ⊗ₖ (1 : Mat F.dim (kWord (ι := ι) m) (kWord (ι := ι) m))) *
    (ofEquiv (Equiv.prodAssoc (Index F.dim Ab) (Index F.dim A) (Index F.dim (kWord (ι := ι) m))).symm *
      (((1 : Mat F.dim Ab Ab) ⊗ₖ Mk) * (((1 : Mat F.dim Ab Ab) ⊗ₖ loopLeg (A := A) S) * ω)))

/-- The loop leg of a real map is real. -/
theorem rreal_loopLeg {S : Mat F.dim .empty (.tensor .empty (kWord (ι := ι) m))} (hS : RReal S) :
    RReal (loopLeg (A := A) S) :=
  (rreal_unitL_symm A).comp ((hS.comp (rreal_unitL (kWord (ι := ι) m))).kron (RReal.one A))

/-- The loop matrix of real maps is real. -/
theorem rreal_loopMat {ω : Mat F.dim .empty (.tensor Ab A)} (hω : RReal ω)
    {Mk : Mat F.dim (.tensor (kWord (ι := ι) m) A) (.tensor A (kWord (ι := ι) m))} (hMk : RReal Mk)
    {S : Mat F.dim .empty (.tensor .empty (kWord (ι := ι) m))} (hS : RReal S) : RReal (loopMat ω Mk S) :=
  ((((hω.comp ((RReal.one Ab).kron (rreal_loopLeg (A := A) hS))).comp ((RReal.one Ab).kron hMk)).comp
    (rreal_assoc_symm Ab A (kWord (ι := ι) m))).comp (hω.adj.kron (RReal.one (kWord (ι := ι) m))))

/-- The leg map at an inner label: the readings of the state at the points of the code legs before the vector of
`A`. -/
theorem loopLeg_mulVec {S : Mat F.dim .empty (.tensor .empty (kWord (ι := ι) m))} (hS : RReal S)
    (r : PIdx D (kWord (ι := ι) m) → J₀ → ℂ)
    (hdec : LegDecomp C S hS.mem (fun j _ c => r j c • (1 : Matrix (Φ.Idx (.empty : Word (Option ι)) _ c) _ ℂ)))
    (b x : J₀) (k : Φ.Idx A b x) :
    Φ.map ⟨loopLeg S, (rreal_loopLeg (A := A) hS).mem⟩ b x *ᵥ Pi.single k 1 =
      ∑ j, r j b • (Φ.J (kWord m) A b x *ᵥ relTensorVec (I₁ := fun c => Φ.Idx (kWord (ι := ι) m) b c)
        (I₂ := fun c => Φ.Idx A c x) b (ptW C (kWord m) b j) (Pi.single k 1)) := by
  have hS1 : Φ.map ⟨ofEquiv (Equiv.uniqueProd (Index F.dim (kWord (ι := ι) m)) Unit) * S,
      (hS.comp (rreal_unitL (kWord (ι := ι) m))).mem⟩ b b *ᵥ Pi.single (Φ.unitPt b) 1 =
      ∑ j, r j b • ptW C (kWord m) b j := by
    rw [map_mul_mulVec hS.mem (mem_unitL' _) _ b b, hdec b b, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, relTensorVec_smul_left', Matrix.mulVec_smul, Matrix.mulVec_smul]
    congr 1
    exact Φ.J_unitL (kWord m) b b (ptW C (kWord m) b j)
  have h1 := map_mul_mulVec (Φ := Φ) (mem_unitL_symm A)
    ((hS.comp (rreal_unitL (kWord (ι := ι) m))).kron (RReal.one A)).mem (rreal_loopLeg (A := A) hS).mem b x
    (Pi.single k 1)
  refine h1.trans ?_
  rw [unitL_symm_mulVec, kron_one_mulVec ⟨_, (hS.comp (rreal_unitL (kWord (ι := ι) m))).mem⟩ b b x,
    hS1, relTensorVec_sum_left', Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [relTensorVec_smul_left', Matrix.mulVec_smul]

/-- The cap on a joined vector of basis vectors: the conjugate of the component of the cup. -/
theorem cap_mulVec {ω : Mat F.dim .empty (.tensor Ab A)} (hω : RReal ω) (x b : J₀) (i : Φ.Idx Ab x b)
    (k : Φ.Idx A b x) :
    Φ.map ⟨ωᴴ, hω.adj.mem⟩ x x *ᵥ (Φ.J Ab A x x *ᵥ relTensorVec (I₁ := fun c => Φ.Idx Ab x c)
      (I₂ := fun c => Φ.Idx A c x) b (Pi.single i 1) (Pi.single k 1)) =
      star (cupVecL Φ ω hω.mem x ⟨b, (i, k)⟩) • Pi.single (Φ.unitPt x) 1 := by
  rw [unitVec_eq x (Φ.map ⟨ωᴴ, hω.adj.mem⟩ x x *ᵥ _)]
  congr 1
  have hJv : Φ.J Ab A x x *ᵥ cupVecL Φ ω hω.mem x = Φ.map ⟨ω, hω.mem⟩ x x *ᵥ Pi.single (Φ.unitPt x) 1 := by
    rw [cupVecL, Matrix.mulVec_mulVec, (Φ.j_unitary Ab A x x).2, Matrix.one_mulVec]
  have hadj := Φ.map_adjoint ⟨ω, hω.mem⟩ x x
  have e : (Φ.map ⟨ωᴴ, hω.adj.mem⟩ x x *ᵥ (Φ.J Ab A x x *ᵥ relTensorVec (I₁ := fun c => Φ.Idx Ab x c)
      (I₂ := fun c => Φ.Idx A c x) b (Pi.single i 1) (Pi.single k 1))) (Φ.unitPt x) =
      ∑ p, star ((Φ.J Ab A x x *ᵥ cupVecL Φ ω hω.mem x) p) * (Φ.J Ab A x x *ᵥ relTensorVec
        (I₁ := fun c => Φ.Idx Ab x c) (I₂ := fun c => Φ.Idx A c x) b (Pi.single i 1) (Pi.single k 1)) p := by
    rw [hJv]
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun p _ => ?_
    have := congrFun (congrFun hadj (Φ.unitPt x)) p
    simp only [Matrix.conjTranspose_apply] at this
    exact congrArg (· * _) this
  rw [e, J_inner, relTensorVec_single Φ b i k]
  simp [Pi.single_apply]

include C in
/-- **The loop of a decomposed state decomposes** with the readings averaged over the inner labels by the weights of
the cup. -/
theorem legDecomp_loopMat {ω : Mat F.dim .empty (.tensor Ab A)} (hω : RReal ω)
    {Mk : Mat F.dim (.tensor (kWord (ι := ι) m) A) (.tensor A (kWord (ι := ι) m))} (hMk : RReal Mk)
    (hpass : PassageK C m Mk hMk.mem) {S : Mat F.dim .empty (.tensor .empty (kWord (ι := ι) m))} (hS : RReal S)
    (r : PIdx D (kWord (ι := ι) m) → J₀ → ℂ)
    (hdec : LegDecomp C S hS.mem (fun j _ c => r j c • (1 : Matrix (Φ.Idx (.empty : Word (Option ι)) _ c) _ ℂ))) :
    LegDecomp C (loopMat ω Mk S) (rreal_loopMat hω hMk hS).mem
      (fun j _ c => (∑ b, loopWeight Φ ω hω.mem c b * r j b) •
        (1 : Matrix (Φ.Idx (.empty : Word (Option ι)) _ c) _ ℂ)) := by
  intro a c ξ
  by_cases hac : a = c
  · subst hac
    rw [unitVec_eq a ξ]
    simp only [Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.one_mulVec, relTensorVec_smul_left']
    rw [← Finset.smul_sum]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    have hmul := map_mul5_mulVec (Φ := Φ) hω.mem ((RReal.one Ab).kron (rreal_loopLeg (A := A) hS)).mem
      ((RReal.one Ab).kron hMk).mem (mem_assoc_symm Ab A (kWord (ι := ι) m))
      (hω.adj.kron (RReal.one (kWord (ι := ι) m))).mem (rreal_loopMat hω hMk hS).mem a a (Pi.single (Φ.unitPt a) 1)
    refine hmul.trans ?_
    rw [J_combination Ab A a a (Φ.map ⟨ω, hω.mem⟩ a a *ᵥ Pi.single (Φ.unitPt a) 1)]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
    have hterm : ∀ r' : (Σ b : J₀, Φ.Idx Ab a b × Φ.Idx A b a),
        Φ.map ⟨_, (hω.adj.kron (RReal.one (kWord (ι := ι) m))).mem⟩ a a *ᵥ
          (Φ.map ⟨_, mem_assoc_symm Ab A (kWord (ι := ι) m)⟩ a a *ᵥ
            (Φ.map ⟨_, ((RReal.one Ab).kron hMk).mem⟩ a a *ᵥ
              (Φ.map ⟨_, ((RReal.one Ab).kron (rreal_loopLeg (A := A) hS)).mem⟩ a a *ᵥ
                (Φ.J Ab A a a *ᵥ relTensorVec (I₁ := fun c => Φ.Idx Ab a c) (I₂ := fun c => Φ.Idx A c a) r'.1
                  (Pi.single r'.2.1 1) (Pi.single r'.2.2 1))))) =
        ∑ j, (r j r'.1 * star (cupVecL Φ ω hω.mem a r')) •
          (Φ.J .empty (kWord m) a a *ᵥ relTensorVec (I₁ := fun c => Φ.Idx (.empty : Word (Option ι)) a c)
            (I₂ := fun c => Φ.Idx (kWord (ι := ι) m) c a) a (Pi.single (Φ.unitPt a) 1) (ptW C (kWord m) a j)) := by
      rintro ⟨b, i, k⟩
      rw [one_kron_mulVec ⟨loopLeg S, (rreal_loopLeg (A := A) hS).mem⟩ a b a, loopLeg_mulVec C hS r hdec b a k,
        relTensorVec_sum_right', Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [relTensorVec_smul_right', Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
        one_kron_mulVec ⟨Mk, hMk.mem⟩ a b a, hpass b a j (Pi.single k 1),
        assoc_symm_mulVec Ab A (kWord m) a b a a, kron_one_mulVec ⟨ωᴴ, hω.adj.mem⟩ a a a, cap_mulVec hω a b i k,
        relTensorVec_smul_left', Matrix.mulVec_smul, smul_smul]
    simp only [hterm, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_smul]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    rw [Fintype.sum_sigma]
    simp only [loopWeight, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun p _ => ?_
    show cupVecL Φ ω hω.mem a ⟨b, p⟩ * (r j b * star (cupVecL Φ ω hω.mem a ⟨b, p⟩)) = _
    ring
  · have := empty_isEmpty (Φ := Φ) hac
    have hξ : ξ = 0 := funext fun u => (IsEmpty.false u).elim
    subst hξ
    simp only [Matrix.mulVec_zero, relTensorVec_empty_left hac, Finset.sum_const_zero]

/-- The loop value is homogeneous in the map. -/
theorem rval_smul (x : J₀) {X : Word (Option ι)} {M : Mat F.dim X .empty} (hM : M ∈ F.homSpan X .empty) (s : ℂ)
    (w : PIdx D X) : rval C x (s • M) (Submodule.smul_mem _ s hM) w = star s * rval C x M hM w := by
  unfold rval
  rw [show (⟨s • M, Submodule.smul_mem _ s hM⟩ : F.homSpan X .empty) = s • ⟨M, hM⟩ from rfl, Φ.map_smul,
    Matrix.smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, star_mul']

/-- **The reading of the loop is the weighted average of the readings over the inner labels.** -/
theorem rval_loopMat {ω : Mat F.dim .empty (.tensor Ab A)} (hω : RReal ω)
    {Mk : Mat F.dim (.tensor (kWord (ι := ι) m) A) (.tensor A (kWord (ι := ι) m))} (hMk : RReal Mk)
    (hpass : PassageK C m Mk hMk.mem) {N : Mat F.dim (kWord (ι := ι) m) .empty} (hN : RReal N) (x : J₀)
    (w : PIdx D (kWord (ι := ι) m)) :
    rval C x ((ofEquiv (Equiv.uniqueProd (Index F.dim (kWord (ι := ι) m)) Unit) * loopMat ω Mk (codeState N))ᴴ)
        (F.adjoint_mem (F.comp_mem (rreal_loopMat hω hMk (rreal_codeState hN)).mem (mem_unitL' _))) w =
      ∑ b, loopWeight Φ ω hω.mem x b * rval C b N hN.mem w := by
  rw [closed_rval Φ (C := C) (rreal_loopMat hω hMk (rreal_codeState hN))
    (legDecomp_loopMat C hω hMk hpass (rreal_codeState hN) (fun j c => rval C c N hN.mem j) (legDecomp_codeState C hN))
    x w]
  simp

/-- **The loop average from the weights of a cup** (Lemma 17.19): if a literal passage of the code legs across `A`
exists for every number of legs and the weights of the cup at `x₀` average the readings of every map of code legs
over all labels up to a fixed nonzero factor `q`, then the loop, divided by `q`, realizes the average. -/
theorem loopAverage_of_weights (x₀ : J₀) {ω : Mat F.dim .empty (.tensor Ab A)} (hω : RReal ω)
    (Mk : ∀ m, Mat F.dim (.tensor (kWord (ι := ι) m) A) (.tensor A (kWord (ι := ι) m))) (hMk : ∀ m, RReal (Mk m))
    (hpass : ∀ m, PassageK C m (Mk m) (hMk m).mem) (q : ℂ) (hq : q ≠ 0)
    (hw : ∀ (m : ℕ) (N : Mat F.dim (kWord (ι := ι) m) .empty) (hN : RReal N) (w : PIdx D (kWord (ι := ι) m)),
      ∑ b, loopWeight Φ ω hω.mem x₀ b * rval C b N hN.mem w =
        q * ((Fintype.card J₀ : ℂ)⁻¹ * ∑ x, rval C x N hN.mem w)) :
    LoopAverage C x₀ := by
  intro m N hN
  have hbar := ((rreal_loopMat hω (hMk m) (rreal_codeState hN)).comp
    (rreal_unitL (kWord (ι := ι) m))).adj
  refine ⟨(star q)⁻¹ • (ofEquiv (Equiv.uniqueProd (Index F.dim (kWord (ι := ι) m)) Unit) *
    loopMat ω (Mk m) (codeState N))ᴴ, hbar.smul _, fun w => ?_⟩
  rw [rval_smul C x₀ hbar.mem, rval_loopMat C hω (hMk m) (hpass m) hN x₀ w, hw m N hN w, star_inv₀, star_star,
    ← mul_assoc, inv_mul_cancel₀ hq, one_mul]

/-- **The loop average from labels** (Lemma 17.19): if the readings of every map of code legs depend on a label only
through `y`, and the weighted sum of every function of `y` is `q` times its average over the labels, the loop average
holds at `x₀`. -/
theorem loopAverage_of_labels (x₀ : J₀) {ω : Mat F.dim .empty (.tensor Ab A)} (hω : RReal ω)
    (Mk : ∀ m, Mat F.dim (.tensor (kWord (ι := ι) m) A) (.tensor A (kWord (ι := ι) m))) (hMk : ∀ m, RReal (Mk m))
    (hpass : ∀ m, PassageK C m (Mk m) (hMk m).mem) {Y : Type} (y : J₀ → Y) (q : ℂ) (hq : q ≠ 0)
    (hdep : ∀ (m : ℕ) (N : Mat F.dim (kWord (ι := ι) m) .empty) (hN : RReal N) (w : PIdx D (kWord (ι := ι) m)),
      ∃ f : Y → ℂ, ∀ b, rval C b N hN.mem w = f (y b))
    (hwt : ∀ f : Y → ℂ, ∑ b, loopWeight Φ ω hω.mem x₀ b * f (y b) =
      q * ((Fintype.card J₀ : ℂ)⁻¹ * ∑ x, f (y x))) :
    LoopAverage C x₀ :=
  loopAverage_of_weights C x₀ hω Mk hMk hpass q hq fun m N hN w => by
    obtain ⟨f, hf⟩ := hdep m N hN w
    simp only [hf]
    exact hwt f

end Loop

end SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
