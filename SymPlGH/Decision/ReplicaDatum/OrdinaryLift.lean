module

public import SymPlGH.Decision.ReplicaDatum.OrdinaryMixed
public import SymPlGH.FiniteType.SheetAlgebra

/-!
# The mixed replica of a periodic lift

Section 43: the synchronized replica is used. It is again this parity palette for
the tensor power lift. Indeed proportionality of nonzero tensor rows is factorwise proportionality,
so classes are tuple classes of common size `t^d`. The core, its diagonal roots and the vertex phases
can be chosen as the grouped powers of the originals. With Section 41, the mixed replica with `d` digits at the
exponents `λ` of a lift of `D` lifts `D' X Y = ∏_t D(X_t, Y_t)^{λ_t}` (on roots of unity digit `t` reads the twist
`σ_{λ_t}`; each factor of `H_λ` has entries in `μ_h` and satisfies the image of `HH^*=qI`), whose colours
`Fin (q ^ d)` are the `d`-tuples of colours numbered by `msDigits` (position `0` most significant):

* `replica_hadamard`: the digit product of complex Hadamard matrices of order `n` is complex Hadamard of order `n ^ d`
  (`digitProduct_mem_unitary`);
* `PeriodicLift.replica`: classes the tuple classes (`replica_rowClass`, numbered by `msDigits` as well), class sizes
  the `d`-th powers, scale `∏_t scale^{λ_t}` (`replica_scale`), phases `∏_t phase^{λ_t}` (`replica_rowPhase`), core
  `∏_t core^{λ_t}` (`replica_core`), complex Hadamard of order `order ^ d` when the core has entries in `μ_N` and the
  exponents are coprime to `N` (each powered factor by `hadamard_entrywise_pow`);
* `OrdinaryLift.replica`: the same for an ordinary lift; core diagonal one and scale one pass to the replica
  (`replica_core_diag`, `replica_scale_eq_one`); `core_pow_two_mul`: at scale one and core diagonal one, entries in
  `μ_l` give core entries in `μ_{2l}`;
* `OrdinaryLift.ReplicaDigits`: the digits of a mixed replica of a lift of a matrix read through a field embedding
  (`d > 0` digits, exponents coprime to `N`, matrix and core entries in `μ_N`); `OrdinaryLift.replicaMat`: the replica
  lift, a lift of the mixed replica matrix `replicaMatrix d λ M`, whose finite raw type is `ReplicaDigits.frt`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Assembly

open SymPlGH.Decision.ReplicaDatum SymPlGH.FiniteType
open scoped BigOperators Matrix

/-- A finite product of complex numbers of finite order has finite order (the elements of finite order of a
commutative monoid are closed under products, `IsOfFinOrder.mul`). -/
theorem prod_finiteOrder {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (h : ∀ i ∈ s, ∃ n, 0 < n ∧ f i ^ n = 1) : ∃ n, 0 < n ∧ (∏ i ∈ s, f i) ^ n = 1 :=
  isOfFinOrder_iff_pow_eq_one.mp <| Finset.prod_induction _ IsOfFinOrder (fun _ _ ha hb => ha.mul hb)
    IsOfFinOrder.one fun i hi => isOfFinOrder_iff_pow_eq_one.mpr (h i hi)

/-- The colours of a `d`-tuple class: a colour lies in the tuple class `a` exactly when each of its
digits lies in the corresponding class. -/
theorem card_tupleClass {n m d : ℕ} (cls : Fin m → Fin n) (size : ℕ)
    (hsize : ∀ a, Fintype.card {x // cls x = a} = size) (a : Fin (n ^ d)) :
    Fintype.card {X : Fin (m ^ d) // (msDigits n d).symm (fun t => cls (msDigits m d X t)) = a} =
      size ^ d := by
  classical
  rw [Fintype.card_congr ((msDigits m d).subtypeEquiv
      (p := fun X => (msDigits n d).symm (fun t => cls (msDigits m d X t)) = a)
      (q := fun f => ∀ t, cls (f t) = msDigits n d a t)
      (fun X => by rw [Equiv.symm_apply_eq, funext_iff])),
    Fintype.card_congr (Equiv.subtypePiEquivPi (β := fun _ : Fin d => Fin m)
      (p := fun t x => cls x = msDigits n d a t)), Fintype.card_pi]
  simp [hsize]

/-- **The digit product of complex Hadamard matrices** of order `n` is complex Hadamard of order `n ^ d`: the
matrices `n^{-1/2} H_t` are unitary, and so is their digit product (`digitProduct_mem_unitary`). -/
theorem replica_hadamard {n d : ℕ} (H : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (hH : ∀ t, H t * (H t).conjTranspose = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) :
    (Matrix.of fun a b : Fin (n ^ d) => ∏ t, H t (msDigits n d a t) (msDigits n d b t)) *
        (Matrix.of fun a b : Fin (n ^ d) => ∏ t, H t (msDigits n d a t) (msDigits n d b t)).conjTranspose =
      ((n ^ d : ℕ) : ℂ) • (1 : Matrix (Fin (n ^ d)) (Fin (n ^ d)) ℂ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine Matrix.ext fun a b => ?_
      fin_cases a
      fin_cases b
      simp [Matrix.mul_apply]
    · have : IsEmpty (Fin (0 ^ d)) := by rw [zero_pow hd.ne']; infer_instance
      exact Subsingleton.elim _ _
  set P := Matrix.of fun a b : Fin (n ^ d) => ∏ t, H t (msDigits n d a t) (msDigits n d b t) with hP
  set s : ℂ := (Real.sqrt n : ℂ)⁻¹ with hs_def
  have hs : s * star s = (n : ℂ)⁻¹ := by
    rw [hs_def, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
  have hU := digitProduct_mem_unitary (msDigits n d) fun t => (hadamard_iff_mem_unitary (H t)).1 (hH t)
  have e : (Matrix.of fun X Y : Fin (n ^ d) => ∏ t, (show Matrix (Fin n) (Fin n) ℂ from
      fun x y => s * H t x y) (msDigits n d X t) (msDigits n d Y t)) = s ^ d • P := by
    refine Matrix.ext fun X Y => ?_
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, hP]
  rw [e] at hU
  have h1 : (s ^ d • P) * star (s ^ d • P) = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h2 : ((n : ℂ)⁻¹ ^ d) • (P * P.conjTranspose) = 1 := by
    rw [← h1, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_pow, ← mul_pow, hs,
      Matrix.star_eq_conjTranspose]
  calc P * P.conjTranspose = ((n : ℂ) ^ d) • (((n : ℂ)⁻¹ ^ d) • (P * P.conjTranspose)) := by
        rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hn0, one_pow, one_smul]
    _ = ((n ^ d : ℕ) : ℂ) • (1 : Matrix (Fin (n ^ d)) (Fin (n ^ d)) ℂ) := by rw [h2, Nat.cast_pow]

/-- A power of a complex number of finite order has finite order. -/
theorem pow_finiteOrder {z : ℂ} (h : ∃ n, 0 < n ∧ z ^ n = 1) (a : ℕ) : ∃ n, 0 < n ∧ (z ^ a) ^ n = 1 :=
  isOfFinOrder_iff_pow_eq_one.mp ((isOfFinOrder_iff_pow_eq_one.mpr h).pow)

namespace PeriodicLift

variable {l r : ℕ} {D : Fin l → Fin r → ℂ}

/-- **The mixed replica of a periodic lift** (Sections 41 and 43): a lift of the digit product of the powers
`D' X Y = ∏_t D(X_t, Y_t)^{λ_t}`, with the tuple classes, the digit products of the powers of the core and the
phases, and scale `∏_t scale^{λ_t}`; the core is complex Hadamard when its entries are in `μ_N` and the exponents
are coprime to `N`. -/
def replica (Lf : PeriodicLift D) (d : ℕ) (lam : Fin d → ℕ) {N : ℕ} (hN : 0 < N) (hlam : ∀ t, (lam t).Coprime N)
    (hcore : ∀ a b, Lf.core a b ^ N = 1) {D' : Fin (l ^ d) → Fin (r ^ d) → ℂ}
    (hD : ∀ X Y, D' X Y = ∏ t, D (msDigits l d X t) (msDigits r d Y t) ^ lam t) : PeriodicLift D' where
  order := Lf.order ^ d
  order_pos := pow_pos Lf.order_pos d
  rowClass X := (msDigits Lf.order d).symm fun t => Lf.rowClass (msDigits l d X t)
  colClass Y := (msDigits Lf.order d).symm fun t => Lf.colClass (msDigits r d Y t)
  rowSize := Lf.rowSize ^ d
  colSize := Lf.colSize ^ d
  rowSize_pos := pow_pos Lf.rowSize_pos d
  colSize_pos := pow_pos Lf.colSize_pos d
  row_card := card_tupleClass Lf.rowClass Lf.rowSize Lf.row_card
  col_card := card_tupleClass Lf.colClass Lf.colSize Lf.col_card
  scale := ∏ t, Lf.scale ^ lam t
  scale_ne_zero := Finset.prod_ne_zero_iff.2 fun t _ => pow_ne_zero _ Lf.scale_ne_zero
  rowPhase X := ∏ t, Lf.rowPhase (msDigits l d X t) ^ lam t
  colPhase Y := ∏ t, Lf.colPhase (msDigits r d Y t) ^ lam t
  core := Matrix.of fun a b => ∏ t, Lf.core (msDigits Lf.order d a t) (msDigits Lf.order d b t) ^ lam t
  rowPhase_torsion X := prod_finiteOrder _ _ fun t _ => pow_finiteOrder (Lf.rowPhase_torsion _) _
  colPhase_torsion Y := prod_finiteOrder _ _ fun t _ => pow_finiteOrder (Lf.colPhase_torsion _) _
  core_torsion a b := by
    simp only [Matrix.of_apply]
    exact prod_finiteOrder _ _ fun t _ => pow_finiteOrder (Lf.core_torsion _ _) _
  hadamard := replica_hadamard (fun t => Lf.core.map (· ^ lam t))
    fun t => SymPlGH.Decision.ReplicaDatum.hadamard_entrywise_pow hN (hlam t) hcore Lf.hadamard
  entry X Y := by
    rw [hD]
    simp only [Matrix.of_apply, Equiv.apply_symm_apply, Lf.entry, mul_pow, Finset.prod_mul_distrib]

variable (Lf : PeriodicLift D) (d : ℕ) (lam : Fin d → ℕ) {N : ℕ} (hN : 0 < N) (hlam : ∀ t, (lam t).Coprime N)
  (hcore : ∀ a b, Lf.core a b ^ N = 1) {D' : Fin (l ^ d) → Fin (r ^ d) → ℂ}
  (hD : ∀ X Y, D' X Y = ∏ t, D (msDigits l d X t) (msDigits r d Y t) ^ lam t)

/-- The order of the replica is the `d`-th power of the order. -/
theorem replica_order : (Lf.replica d lam hN hlam hcore hD).order = Lf.order ^ d := rfl

/-- **The classes of the replica are the tuple classes**: the digits of the class of a replica
colour are the classes of its digits. -/
theorem replica_rowClass (X : Fin (l ^ d)) :
    msDigits Lf.order d ((Lf.replica d lam hN hlam hcore hD).rowClass X) = fun t => Lf.rowClass (msDigits l d X t) :=
  Equiv.apply_symm_apply _ _

/-- The phases of the replica are the products of the powers of the phases over the positions. -/
theorem replica_rowPhase (X : Fin (l ^ d)) :
    (Lf.replica d lam hN hlam hcore hD).rowPhase X = ∏ t, Lf.rowPhase (msDigits l d X t) ^ lam t := rfl

/-- The core of the replica is the digit product of the powers of the core. -/
theorem replica_core (a b : Fin (Lf.order ^ d)) :
    (Lf.replica d lam hN hlam hcore hD).core a b =
      ∏ t, Lf.core (msDigits Lf.order d a t) (msDigits Lf.order d b t) ^ lam t :=
  rfl

/-- The scale of the replica is the product of the powers of the scale. -/
theorem replica_scale : (Lf.replica d lam hN hlam hcore hD).scale = ∏ t, Lf.scale ^ lam t := rfl

end PeriodicLift

namespace OrdinaryLift

variable {q : ℕ} {D : Fin q → Fin q → ℂ}

/-- **The mixed replica of an ordinary lift** (Section 43): the replica of the periodic lift, whose two shores
carry the same tuple classes and phases and whose core is symmetric. -/
def replica (Lf : OrdinaryLift D) (d : ℕ) (lam : Fin d → ℕ) {N : ℕ} (hN : 0 < N) (hlam : ∀ t, (lam t).Coprime N)
    (hcore : ∀ a b, Lf.core a b ^ N = 1) {D' : Fin (q ^ d) → Fin (q ^ d) → ℂ}
    (hD : ∀ X Y, D' X Y = ∏ t, D (msDigits q d X t) (msDigits q d Y t) ^ lam t) : OrdinaryLift D' where
  toPeriodicLift := Lf.toPeriodicLift.replica d lam hN hlam hcore hD
  class_eq := by
    funext X
    change (msDigits Lf.order d).symm (fun t => Lf.rowClass (msDigits q d X t)) =
      (msDigits Lf.order d).symm (fun t => Lf.colClass (msDigits q d X t))
    rw [Lf.class_eq]
  phase_eq := by
    funext X
    change ∏ t, Lf.rowPhase (msDigits q d X t) ^ lam t = ∏ t, Lf.colPhase (msDigits q d X t) ^ lam t
    rw [Lf.phase_eq]
  core_symmetric := by
    ext a b
    change ∏ t, Lf.core (msDigits Lf.order d b t) (msDigits Lf.order d a t) ^ lam t =
      ∏ t, Lf.core (msDigits Lf.order d a t) (msDigits Lf.order d b t) ^ lam t
    refine Finset.prod_congr rfl fun t _ => ?_
    exact congrArg (· ^ lam t) (congrFun (congrFun Lf.core_symmetric _) _)

variable (Lf : OrdinaryLift D) (d : ℕ) (lam : Fin d → ℕ) {N : ℕ} (hN : 0 < N) (hlam : ∀ t, (lam t).Coprime N)
  (hcore : ∀ a b, Lf.core a b ^ N = 1) {D' : Fin (q ^ d) → Fin (q ^ d) → ℂ}
  (hD : ∀ X Y, D' X Y = ∏ t, D (msDigits q d X t) (msDigits q d Y t) ^ lam t)

/-- The order of the replica lift is the `d`-th power of the order. -/
theorem replica_order : (Lf.replica d lam hN hlam hcore hD).order = Lf.order ^ d := rfl

/-- **The digits of a class of the replica**: the classes of the replica are the `d`-tuples of
classes, numbered by `msDigits` (position `0` most significant). -/
def replicaDigits : Fin (Lf.replica d lam hN hlam hcore hD).order ≃ (Fin d → Fin Lf.order) := msDigits Lf.order d

/-- **Tuple classes**: the digits of the class of a replica colour are the classes of its digits. -/
theorem replica_rowClass (x : Fin (q ^ d)) :
    Lf.replicaDigits d lam hN hlam hcore hD ((Lf.replica d lam hN hlam hcore hD).rowClass x) =
      fun t => Lf.rowClass (msDigits q d x t) :=
  Equiv.apply_symm_apply _ _

/-- **The phases of the replica** are the products of the powers of the phases of the digits. -/
theorem replica_rowPhase (x : Fin (q ^ d)) :
    (Lf.replica d lam hN hlam hcore hD).rowPhase x = ∏ t, Lf.rowPhase (msDigits q d x t) ^ lam t := rfl

/-- **The core of the replica** is the digit product of the powers of the core. -/
theorem replica_core (a b : Fin (Lf.replica d lam hN hlam hcore hD).order) :
    (Lf.replica d lam hN hlam hcore hD).core a b =
      ∏ t, Lf.core (Lf.replicaDigits d lam hN hlam hcore hD a t) (Lf.replicaDigits d lam hN hlam hcore hD b t) ^
        lam t :=
  rfl

/-- The scale of the replica is the product of the powers of the scale. -/
theorem replica_scale : (Lf.replica d lam hN hlam hcore hD).scale = ∏ t, Lf.scale ^ lam t := rfl

/-- **Core diagonal one passes to the replica.** -/
theorem replica_core_diag (hdiag : ∀ a, Lf.core a a = 1) (a : Fin (Lf.replica d lam hN hlam hcore hD).order) :
    (Lf.replica d lam hN hlam hcore hD).core a a = 1 := by
  change ∏ t, Lf.core (msDigits Lf.order d a t) (msDigits Lf.order d a t) ^ lam t = 1
  exact Finset.prod_eq_one fun t _ => by rw [hdiag, one_pow]

/-- **Scale one passes to the replica.** -/
theorem replica_scale_eq_one (h : Lf.scale = 1) : (Lf.replica d lam hN hlam hcore hD).scale = 1 := by
  change ∏ t, Lf.scale ^ lam t = 1
  exact Finset.prod_eq_one fun t _ => by rw [h, one_pow]

/-- **The core of a normal lift with entries in `μ_l` has entries in `μ_{2l}`** (for Theorem 43.9):
at scale one and core
diagonal one the diagonal entries are the squares of the phases, so the phases are `2l`-th roots of unity, and so
is every core entry, the quotient of an entry by two phases. -/
theorem core_pow_two_mul (hdiag : ∀ a, Lf.core a a = 1) (h : Lf.scale = 1) {l : ℕ} (hroot : ∀ x y, D x y ^ l = 1)
    (a b : Fin Lf.order) : Lf.core a b ^ (2 * l) = 1 := by
  have hrow : ∀ a : Fin Lf.order, ∃ x, Lf.rowClass x = a := fun a => by
    by_contra hne
    push Not at hne
    have h0 := Lf.row_card a
    rw [Fintype.card_eq_zero_iff.mpr ⟨fun x => hne x.1 x.2⟩] at h0
    exact Lf.rowSize_pos.ne h0
  have hcl : Lf.colClass = Lf.rowClass := Lf.class_eq.symm
  have hph : Lf.colPhase = Lf.rowPhase := Lf.phase_eq.symm
  have hp : ∀ x, Lf.rowPhase x ^ (2 * l) = 1 := fun x => by
    have e := Lf.entry x x
    rw [h, hcl, hph, hdiag, one_mul, mul_one] at e
    rw [pow_mul, sq, ← e, hroot]
  obtain ⟨x, rfl⟩ := hrow a
  obtain ⟨y, rfl⟩ := hrow b
  have e := Lf.entry x y
  rw [h, hcl, hph, one_mul] at e
  have e2 := congrArg (· ^ (2 * l)) e
  simp only [mul_pow, hp x, hp y, one_mul] at e2
  rw [← e2, pow_mul', hroot, one_pow]

section Matrix

variable {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}

/-- **The digits of a mixed replica of a lift of a matrix** (for Theorem 43.9): `d > 0` digits whose exponents are
coprime to `N`, the entries of the matrix (read through the embedding) and of the core of the lift in `μ_N`. -/
structure ReplicaDigits (Lf : OrdinaryLift fun x y => ι (M x y)) where
  /-- The number of digits. -/
  d : ℕ
  /-- The exponents of the digits. -/
  lam : Fin d → ℕ
  /-- The order of the roots of unity. -/
  N : ℕ
  N_pos : 0 < N
  d_pos : 0 < d
  coprime : ∀ t, (lam t).Coprime N
  root : ∀ x y, ι (M x y) ^ N = 1
  core_root : ∀ a b, Lf.core a b ^ N = 1

/-- **The mixed replica lift of a matrix** read through a field embedding: a lift of the mixed replica matrix
`replicaMatrix d λ M`. -/
def replicaMat (Lf : OrdinaryLift fun x y => ι (M x y)) (R : Lf.ReplicaDigits) :
    OrdinaryLift fun x y => ι (replicaMatrix R.d R.lam M x y) :=
  Lf.replica R.d R.lam R.N_pos R.coprime R.core_root fun X Y => map_replicaMatrix ι R.d R.lam M X Y

/-- **Finite raw type of the mixed replica matrix** at the digits of a replica. -/
theorem ReplicaDigits.frt {Lf : OrdinaryLift fun x y => ι (M x y)} (R : Lf.ReplicaDigits) (h : OrdinaryFRT M) :
    OrdinaryFRT (replicaMatrix R.d R.lam M) :=
  SymPlGH.Decision.ReplicaDatum.ordinaryFRT_replicaMatrix ι R.N_pos R.d_pos R.coprime R.root h

variable (Lf : OrdinaryLift fun x y => ι (M x y)) (R : Lf.ReplicaDigits)

/-- The digits of a class of the replica lift of a matrix. -/
def replicaMatDigits : Fin (Lf.replicaMat R).order ≃ (Fin R.d → Fin Lf.order) := msDigits Lf.order R.d

/-- **Tuple classes** of the replica lift of a matrix. -/
theorem replicaMat_rowClass (x : Fin (q ^ R.d)) :
    Lf.replicaMatDigits R ((Lf.replicaMat R).rowClass x) = fun t => Lf.rowClass (msDigits q R.d x t) :=
  Equiv.apply_symm_apply _ _

/-- **The phases** of the replica lift of a matrix are the products of the powers of the phases of the digits. -/
theorem replicaMat_rowPhase (x : Fin (q ^ R.d)) :
    (Lf.replicaMat R).rowPhase x = ∏ t, Lf.rowPhase (msDigits q R.d x t) ^ R.lam t := rfl

/-- **The core** of the replica lift of a matrix is the digit product of the powers of the core. -/
theorem replicaMat_core (a b : Fin (Lf.replicaMat R).order) :
    (Lf.replicaMat R).core a b = ∏ t, Lf.core (Lf.replicaMatDigits R a t) (Lf.replicaMatDigits R b t) ^ R.lam t :=
  rfl

/-- **Core diagonal one** passes to the replica lift of a matrix. -/
theorem replicaMat_core_diag (hdiag : ∀ a, Lf.core a a = 1) (a : Fin (Lf.replicaMat R).order) :
    (Lf.replicaMat R).core a a = 1 :=
  Lf.replica_core_diag R.d R.lam R.N_pos R.coprime R.core_root _ hdiag a

/-- **Scale one** passes to the replica lift of a matrix. -/
theorem replicaMat_scale (h : Lf.scale = 1) : (Lf.replicaMat R).scale = 1 :=
  Lf.replica_scale_eq_one R.d R.lam R.N_pos R.coprime R.core_root _ h

end Matrix

end OrdinaryLift

end SymPlGH.Assembly
