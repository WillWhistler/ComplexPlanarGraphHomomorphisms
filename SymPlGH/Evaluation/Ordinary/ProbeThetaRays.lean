module

public import SymPlGH.Evaluation.Ordinary.ProbeTheta
public import SymPlGH.Evaluation.Ordinary.ProbeCommuteAll

/-!
# The theta diagram of the two-control test

See Section 17. The operator `B = Σ_(x,y) M_y(x) T M_y(x) T* M_y(x)`
of the two-control test is the read of a plane diagram (`thetaDiagram`, `read_thetaDiagram`): three
COPY strands joined at both ends by the triple COPY state and its adjoint form a theta graph, `T*`
and `T` sit on the pair in its two inner faces, and the pair crosses the three edges of the theta
graph. Its letters are COPY, the unit, the four-cycle and the operator `T` on the pair, so with `T`
placed the diagram is placed (`exists_placed_read_code`) and the powers of `B` lie on finitely many
rays (`theta_rays`). For the transport of a placed unit state of one strand of an ordinary sheet the
transport matrix is placed (the mirror image of the placed channel of its passage), so the
two-control test closes (`letter_hB`, `letter_transport_commutes_closed`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ} (D : TriangleData n) (T : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)

local notation "V" => (Word.letter () : Word Unit)
local notation "A" => (Word.tensor (Word.letter ()) (Word.letter ()) : Word Unit)

/-- The operator `T` on the pair, as the extra letter of the code alphabet. -/
def cOpT : Diagram (codeAlphabet D T).Gen A A := .gen (Sum.inr CodeGen.code)

/-- The pair crosses the strand on its left, after `Q` acts on it. -/
def cCrossLast (Q : Diagram (codeAlphabet D T).Gen A A) :
    Diagram (codeAlphabet D T).Gen (.tensor A V) (.tensor V A) :=
  .comp (.tensor Q (.id V)) (cPairCross D T)

/-- Entrywise formula for `P * (Q ⊗ₖ 1)`. -/
theorem probe_mul_kron_one_apply (P : Matrix (Fin n × (Fin n × Fin n)) ((Fin n × Fin n) × Fin n) ℂ)
    (Q : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (y : Fin n) (a' a : Fin n × Fin n) (x : Fin n) :
    (P * (Q ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) (y, a') (a, x) = ∑ b, P (y, a') (b, x) * Q b a := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single x]
  · rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
  · intro x₀ _ hx₀
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hx₀, mul_zero, mul_zero]
  · simp

/-- Entrywise reading of the diagram crossing the last wire. -/
theorem read_cCrossLast (Q : Diagram (codeAlphabet D T).Gen A A) (y : Fin n) (a' a : Fin n × Fin n)
    (x : Fin n) :
    (codeAlphabet D T).read' (cCrossLast D T Q) (y, a') (a, x) =
      ∑ b : Fin n × Fin n, pairCross D T (y, a') (b, x) * (codeAlphabet D T).read' Q b a := by
  simp only [cCrossLast, Alphabet.read']
  rw [read_cPairCross]
  exact probe_mul_kron_one_apply (pairCross D T) ((codeAlphabet D T).read' Q) y a' a x

/-- **The theta diagram**: the pair crosses the three edges of a theta graph of COPY strands, with
`T*` and `T` on the pair in the two inner faces. -/
def thetaDiagram : Diagram (codeAlphabet D T).Gen A A :=
  .comp (.comp (.comp (.comp (.comp (.comp (.comp (.comp
    (.adjoint (.unitR A))
    (.tensor (.id A) (cTriple D T)))
    (cCrossFirst D T (.tensor V V) (.id A)))
    (.tensor (.id V) (cCrossFirst D T V (.adjoint (cOpT D T)))))
    (.tensor (.id V) (.tensor (.id V) (cCrossLast D T (cOpT D T)))))
    (.tensor (.id V) (.adjoint (.assoc V V A))))
    (.adjoint (.assoc V (.tensor V V) A)))
    (.tensor (.adjoint (cTriple D T)) (.id A)))
    (.unitL A)

section Stages

variable {D T}

/-- The triple COPY state read as a matrix on explicit coordinates. -/
abbrev probeTripleM : Matrix (Fin n × (Fin n × Fin n)) Unit ℂ := (codeAlphabet D T).read' (cTriple D T)

/-- Summing over triples restricted to the diagonal. -/
theorem probe_sum_triple_diag (f : Fin n × (Fin n × Fin n) → ℂ) :
    ∑ z : Fin n × (Fin n × Fin n), (if z.2.1 = z.1 ∧ z.2.2 = z.1 then (1 : ℂ) else 0) * f z =
      ∑ y, f (y, (y, y)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single y]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun c _ => ?_
    simp [hb]
  · simp

variable {R3 : Matrix (Fin n × (Fin n × Fin n)) Unit ℂ}
  (hR3 : ∀ x₁ x₂ x₃ u, R3 (x₁, (x₂, x₃)) u = if x₂ = x₁ ∧ x₃ = x₁ then 1 else 0)

include hR3 in
/-- First stage of the evaluation of the theta diagram. -/
theorem theta_stage1 (f : Fin n × Fin n) (x₁ x₂ x₃ : Fin n) (a : Fin n × Fin n) :
    (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ R3) *
      (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit))ᴴ) (f, (x₁, (x₂, x₃))) a =
      if f = a ∧ x₂ = x₁ ∧ x₃ = x₁ then 1 else 0 := by
  rw [ofEquiv_adj, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp only [Fintype.sum_unique, Matrix.kroneckerMap_apply, hR3, ofEquiv_apply,
      Equiv.prodUnique_symm_apply]
    by_cases hf : f = a
    · subst hf; simp
    · simp [Matrix.one_apply_ne hf, hf]
  · intro b _ hb
    simp [ofEquiv_apply, hb]
  · simp

/-- The second stage of the theta evaluation has entry `probeBlock D T y₁ x₂ d a` when `x₃ = x₂`,
    and `0` otherwise. -/
theorem theta_stage2 {G : Matrix ((Fin n × Fin n) × (Fin n × (Fin n × Fin n))) (Fin n × Fin n) ℂ}
    (hG : ∀ f x₁ x₂ x₃ a, G (f, (x₁, (x₂, x₃))) a = if f = a ∧ x₂ = x₁ ∧ x₃ = x₁ then 1 else 0)
    {C : Matrix (Fin n × ((Fin n × Fin n) × (Fin n × Fin n)))
      ((Fin n × Fin n) × (Fin n × (Fin n × Fin n))) ℂ}
    (hC : ∀ y a' r' a x r, C (y, (a', r')) (a, (x, r)) =
      (∑ b, pairCross D T (y, a') (b, x) * (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) b a) *
        if r' = r then 1 else 0)
    (y₁ : Fin n) (d : Fin n × Fin n) (x₂ x₃ : Fin n) (a : Fin n × Fin n) :
    (C * G) (y₁, (d, (x₂, x₃))) a = if x₃ = x₂ then probeBlock D T y₁ x₂ d a else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · rw [Fintype.sum_prod_type]
    simp only [hC, hG, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, true_and]
    rw [Finset.sum_eq_single x₂]
    · rw [Finset.sum_eq_single (x₂, x₃)]
      · by_cases h : x₃ = x₂
        · subst h; simp [probeBlock]
        · simp [h]
      · intro r _ hr
        simp [Ne.symm hr]
      · simp
    · intro x₁ _ hx₁
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hr : (x₂, x₃) = r
      · subst hr; simp [Ne.symm hx₁]
      · simp [hr]
    · simp
  · intro f _ hf
    refine Finset.sum_eq_zero fun w _ => ?_
    rcases w with ⟨x₁, r₁, r₂⟩
    rw [hG]
    simp [hf]
  · simp

/-- The third stage of the theta evaluation has entry `(probeBlock y₂ x₃ * Tᴴ * probeBlock y₁ x₃) b
    a`. -/
theorem theta_stage3 {G : Matrix (Fin n × ((Fin n × Fin n) × (Fin n × Fin n))) (Fin n × Fin n) ℂ}
    (hG : ∀ y₁ d x₂ x₃ a, G (y₁, (d, (x₂, x₃))) a =
      if x₃ = x₂ then probeBlock D T y₁ x₂ d a else 0)
    {C : Matrix (Fin n × ((Fin n × Fin n) × Fin n)) ((Fin n × Fin n) × (Fin n × Fin n)) ℂ}
    (hC : ∀ y a' r' a x r, C (y, (a', r')) (a, (x, r)) =
      (∑ b, pairCross D T (y, a') (b, x) * Tᴴ b a) * if r' = r then 1 else 0)
    (y₁ y₂ : Fin n) (b : Fin n × Fin n) (x₃ : Fin n) (a : Fin n × Fin n) :
    (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ C) * G) (y₁, (y₂, (b, x₃))) a =
      (probeBlock D T y₂ x₃ * Tᴴ * probeBlock D T y₁ x₃) b a := by
  rw [one_kron_mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x₃]
  · rw [Finset.sum_eq_single x₃]
    · rw [hC, hG]
      simp [probeBlock, Matrix.mul_apply]
    · intro r _ hr
      rw [hC]; simp [Ne.symm hr]
    · simp
  · intro x₂ _ hx₂
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [hC, hG]
    by_cases hr : x₃ = r
    · simp [hr]
      intro h; exact absurd (hr.trans h).symm hx₂
    · simp [hr]
  · simp

/-- Fourth stage of the evaluation of the theta diagram. -/
theorem theta_stage4 {G : Matrix (Fin n × (Fin n × ((Fin n × Fin n) × Fin n))) (Fin n × Fin n) ℂ}
    (hG : ∀ y₁ y₂ b x a, G (y₁, (y₂, (b, x))) a =
      (probeBlock D T y₂ x * Tᴴ * probeBlock D T y₁ x) b a)
    {C : Matrix (Fin n × (Fin n × Fin n)) ((Fin n × Fin n) × Fin n) ℂ}
    (hC : ∀ y a' a x, C (y, a') (a, x) = ∑ b, pairCross D T (y, a') (b, x) * T b a)
    (y₁ y₂ y₃ : Fin n) (a' a : Fin n × Fin n) :
    (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ C)) * G)
        (y₁, (y₂, (y₃, a'))) a =
      ∑ x, (probeBlock D T y₃ x * T * (probeBlock D T y₂ x * Tᴴ * probeBlock D T y₁ x)) a' a := by
  rw [one_kron_mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y₂]
  · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hC, hG]
    congr 1
  · intro y _ hy
    refine Finset.sum_eq_zero fun w _ => ?_
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hy)]
  · simp

/-- Entrywise formula for `(1 ⊗ₖ ofEquiv e) * B`. -/
theorem probe_one_kron_ofEquiv_mul_apply {α β γ ι : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq γ] (e : β ≃ γ) (G : Matrix (α × β) ι ℂ) (x : α) (y : γ) (q : ι) :
    (((1 : Matrix α α ℂ) ⊗ₖ ofEquiv e) * G) (x, y) q = G (x, e.symm y) q := by
  rw [one_kron_mul_apply, Finset.sum_eq_single (e.symm y)]
  · simp [ofEquiv_apply]
  · intro b _ hb
    have : y ≠ e b := fun h => hb (by rw [h, Equiv.symm_apply_apply])
    simp [ofEquiv_apply, this]
  · simp

include hR3 in
/-- Fifth stage of the evaluation of the theta diagram. -/
theorem theta_stage5 {G : Matrix (Fin n × (Fin n × (Fin n × (Fin n × Fin n)))) (Fin n × Fin n) ℂ}
    (a' a : Fin n × Fin n) :
    (ofEquiv (Equiv.uniqueProd (Fin n × Fin n) Unit) * ((R3ᴴ ⊗ₖ (1 : Matrix (Fin n × Fin n)
      (Fin n × Fin n) ℂ)) * ((ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n × Fin n)))ᴴ *
      (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n)
        (Fin n × Fin n)))ᴴ) * G)))) a' a =
      ∑ y, G (y, (y, (y, a'))) a := by
  rw [ofEquiv_mul_apply, Equiv.uniqueProd_symm_apply, kron_one_mul_apply']
  simp only [Matrix.conjTranspose_apply]
  have e : ∀ z : Fin n × (Fin n × Fin n), star (R3 z default) =
      if z.2.1 = z.1 ∧ z.2.2 = z.1 then (1 : ℂ) else 0 := by
    rintro ⟨x₁, x₂, x₃⟩
    rw [hR3]
    split_ifs <;> simp
  simp only [e]
  rw [probe_sum_triple_diag]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ofEquiv_adj, ofEquiv_mul_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, ofEquiv_adj,
    probe_one_kron_ofEquiv_mul_apply, Equiv.symm_symm, Equiv.prodAssoc_apply]

end Stages


/-- The theta diagram evaluates to the two-control sum. -/
theorem theta_sum_assoc {D T} (a' a : Fin n × Fin n) :
    ∑ y, ∑ x, (probeBlock D T y x * T * (probeBlock D T y x * Tᴴ * probeBlock D T y x)) a' a =
      (∑ y, ∑ x, probeBlock D T y x * T * probeBlock D T y x * Tᴴ * probeBlock D T y x) a' a := by
  simp only [Matrix.sum_apply, Matrix.mul_assoc]

/-- **The read of the theta diagram is the closed two-control operator** `Σ_(x,y) M_y(x) T M_y(x) T* M_y(x)`. -/
theorem read_thetaDiagram :
    ((codeAlphabet D T).read' (thetaDiagram D T) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) =
      ∑ y, ∑ x, probeBlock D T y x * T * probeBlock D T y x * Tᴴ * probeBlock D T y x := by
  ext a' a
  have hR3 : ∀ x₁ x₂ x₃ u, probeTripleM (D := D) (T := T) (x₁, (x₂, x₃)) u =
      if x₂ = x₁ ∧ x₃ = x₁ then 1 else 0 := fun x₁ x₂ x₃ u => read_cTriple D T x₁ x₂ x₃ u
  have h2 := theta_stage2 (D := D) (T := T) (theta_stage1 hR3)
    (C := (codeAlphabet D T).read' (cCrossFirst D T (.tensor V V) (.id A)))
    (fun y a' r' a x r => read_cCrossFirst D T (.tensor V V) (.id A) y a' r' a x r)
  have h3 := theta_stage3 (D := D) (T := T) h2
    (C := (codeAlphabet D T).read' (cCrossFirst D T V (.adjoint (cOpT D T))))
    (fun y a' r' a x r => read_cCrossFirst D T V (.adjoint (cOpT D T)) y a' r' a x r)
  have h4 := theta_stage4 (D := D) (T := T) h3
    (C := (codeAlphabet D T).read' (cCrossLast D T (cOpT D T)))
    (fun y a' a x => read_cCrossLast D T (cOpT D T) y a' a x)
  simp only [thetaDiagram, Alphabet.read']
  refine (theta_stage5 hR3 a' a).trans ?_
  refine (Finset.sum_congr rfl fun y _ => h4 y y y a' a).trans ?_
  exact theta_sum_assoc a' a

section Rays

open PlanarHom SymPlGH SymPlGH.FiniteType

variable {Lib : OrderedTensorLibrary (Fin n) ℂ}

/-- **The closed two-control operator has finite type** when `T` is placed in a library holding the
structural gadgets with finitely many rays at four ports. -/
theorem theta_rays (hn : 0 < n)
    (hstar : ∀ m f, f ∈ Lib.values m → (fun y => star (f y)) ∈ Lib.values m)
    (hunit : (fun _ : Fin 1 → Fin n => (1 : ℂ)) ∈ Lib.values 1)
    (hwire : (fun y : Fin 2 → Fin n => if y 1 = y 0 then (1 : ℂ) else 0) ∈ Lib.values 2)
    (hcopy : (fun y : Fin 3 → Fin n => if y 1 = y 0 ∧ y 2 = y 0 then (1 : ℂ) else 0) ∈
      Lib.values 3)
    (hfour : (fun y : Fin 4 → Fin n => D.H (y 2) (y 3) * D.H (y 1) (y 0) *
      star (D.H (y 2) (y 1)) * star (D.H (y 3) (y 0))) ∈ Lib.values 4)
    (hT : Nonempty (PlacedRectangular Lib (RingHom.id ℂ) (rectOf n (X := pair) (Y := pair) T)))
    (finite : (projectiveRay ℂ '' Lib.values 4).Finite) :
    (Set.range fun k : ℕ => projectiveRay ℂ
      ((∑ y, ∑ x, probeBlock D T y x * T * probeBlock D T y x * Tᴴ * probeBlock D T y x) ^ (k + 1))).Finite := by
  obtain ⟨P⟩ := exists_placed_read_code D T hn hstar hunit hwire hcopy hfour hT (thetaDiagram D T)
  refine PlacedRectangular.finite_pairPowerRays _ (P.congr ?_) finite
  ext y x
  exact congrFun (congrFun (read_thetaDiagram D T) _) _

end Rays

section Lift

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly ChannelProjection

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- The transport matrix of a placed state of one strand is placed: the mirror image of the placed
channel of its passage. -/
theorem letterTransport_placed (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    {t : Fin L.order → ℂ}
    (hT : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := .letter ())
        (Matrix.of fun x _ => t x : Matrix (Fin L.order) Unit ℂ))))
    (PK : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) :
    Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := pair) (Y := pair)
        (transportMatrix (wordCable (triangleDataOfLift L hdiag) PK (.letter ())) t))) := by
  obtain ⟨P⟩ := letterChannel_placed L hdiag scale hT PK
  exact ⟨(reversePlace2 P).congr (by ext y x; rfl)⟩

/-- **The closed two-control operator of a placed unit state of one strand satisfies `B² = q B`.** -/
theorem letter_hB (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M)
    {t : Fin L.order → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (hT : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := .letter ())
        (Matrix.of fun x _ => t x : Matrix (Fin L.order) Unit ℂ)))) :
    (letterTwoControl L hdiag scale frt ht hT).B * (letterTwoControl L hdiag scale frt ht hT).B =
      (Fintype.card (Fin L.order) : ℂ) • (letterTwoControl L hdiag scale frt ht hT).B := by
  refine letter_hB_of_rays L hdiag scale frt ht hT ?_
  exact theta_rays (triangleDataOfLift L hdiag)
    (transportMatrix (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (.letter ())) t)
    L.order_pos (fun _ _ hf => classLibrary_star L scale hf) (unit_mem L) (wire_mem L) (copy_mem L)
    (four_mem L) (letterTransport_placed L hdiag scale hT (codePK (liftAtoms L frt)))
    (pullLibrary_finite (M.map ι) L.row_card L.rowSize_pos ((ordinaryFRT_map_iff M ι).mpr frt) 4)

/-- **The commutation of the transport with the passage for a placed unit state of one strand**: its transport
commutes with every block of the passage of the probe over a strand. -/
theorem letter_transport_commutes_closed (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {t : Fin L.order → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (hT : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := .letter ())
        (Matrix.of fun x _ => t x : Matrix (Fin L.order) Unit ℂ))))
    (y x : Fin L.order) :
    (letterTwoControl L hdiag scale frt ht hT).T *
        ((letterTwoControl L hdiag scale frt ht hT).M y x * (letterTwoControl L hdiag scale frt ht hT).P) =
      (letterTwoControl L hdiag scale frt ht hT).M y x *
        ((letterTwoControl L hdiag scale frt ht hT).T * (letterTwoControl L hdiag scale frt ht hT).P) :=
  letter_transport_commutes L hdiag scale frt ht hT (letter_hB L hdiag scale frt ht hT) y x

/-- **The transport of a placed unit state of one strand commutes with the transport of every state
that the probe passes** (Lemma 17.8), disjoint supports included. -/
theorem letter_transport_commute_closed (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {t : Fin L.order → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (hT : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := .letter ())
        (Matrix.of fun x _ => t x : Matrix (Fin L.order) Unit ℂ))))
    {Z : Word Unit} {g : cI (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) Z → ℂ}
    {Tg : Matrix (Fin L.order) (Fin L.order) ℂ → Matrix (Fin L.order) (Fin L.order) ℂ}
    (hg : ProbeMoves (D := triangleDataOfLift L hdiag) (PK := codePK (liftAtoms L frt))
      (liftAtoms L frt) Z g Tg) (hne : ∃ y, g y ≠ 0)
    {X : Matrix (Fin L.order) (Fin L.order) ℂ} (hX : X ∈ probeComm (liftAtoms L frt)) :
    probeTransport (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (.letter ())) t
        (Tg X) =
      Tg (probeTransport (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))
        (.letter ())) t X) :=
  letter_transport_commute_all L hdiag scale frt ht hT (letter_hB L hdiag scale frt ht hT) hg hne hX

end Lift

end SymPlGH.Evaluation.Ordinary
