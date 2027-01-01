module

public import SymPlGH.Paper.Section13CoordinatesSymmetry

@[expose] public section

attribute [local simp] Function.swap

/-!
# Generators move past a wire (Theorem 13.16, step (SP2))

The generators of the diagrams of a label set are the copying tensor, its adjoint, the vector `1`,
its adjoint, the exchange, and the basis vectors of the labels of a set `S` with their adjoints
(`Gen S j k`, with `j` inputs and `k` outputs). For a map `s` with `IsSymmetry S s` (SP2) each
generator moves past a wire: with `bm k l` the bijection that moves a block of `k` places past `l`
places, `s_{bm k 1} (g ⊗ 1) = (1 ⊗ g) s_{bm j 1}` (`gen_wire`). By induction it moves past any
number of wires (`move0`), and then through `s_ϖ` for every bijection `ϖ` that carries the places of
the generator to adjacent places in the same order (`gen_natural`): the bijection on the other side
does not depend on `s`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Coordinates

open Matrix Equiv
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The generators of the diagrams of a label set, with the basis vectors of the labels in `S`:
`j` inputs and `k` outputs. -/
inductive Gen (S : Set I) : ℕ → ℕ → Type
  | cp : Gen S 1 2
  | cpAdj : Gen S 2 1
  | ones : Gen S 0 1
  | onesAdj : Gen S 1 0
  | swap : Gen S 2 2
  | basis (a : I) (ha : a ∈ S) : Gen S 0 1
  | basisAdj (a : I) (ha : a ∈ S) : Gen S 1 0

/-- The value of a generator, with `s` for the exchange. -/
def genVal {S : Set I} (s : Mat I 2 2) : {j k : ℕ} → Gen S j k → Mat I k j
  | _, _, .cp => (cpM I)
  | _, _, .cpAdj => (cpM I)ᴴ
  | _, _, .ones => (onesM I)
  | _, _, .onesAdj => (onesM I)ᴴ
  | _, _, .swap => s
  | _, _, .basis a _ => (basisM I) a
  | _, _, .basisAdj a _ => ((basisM I) a)ᴴ

/-- The adjoint generator. -/
def Gen.adj {S : Set I} : {j k : ℕ} → Gen S j k → Gen S k j
  | _, _, .cp => .cpAdj
  | _, _, .cpAdj => .cp
  | _, _, .ones => .onesAdj
  | _, _, .onesAdj => .ones
  | _, _, .swap => .swap
  | _, _, .basis a ha => .basisAdj a ha
  | _, _, .basisAdj a ha => .basis a ha

theorem genVal_adj {S : Set I} {s : Mat I 2 2} (hs : sᴴ = s) {j k : ℕ} (g : Gen S j k) :
    genVal s g.adj = (genVal s g)ᴴ := by
  cases g <;> simp [genVal, Gen.adj, hs]

section Moves

/-- The bijection of `k + l` places that moves the first `k` places past the last `l`. -/
def bm (k l : ℕ) : Fin (k + l) ≃ Fin (l + k) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)

theorem bm_val (k l : ℕ) (x : Fin (k + l)) :
    (bm k l x).val = if x.val < k then l + x.val else x.val - k := by
  refine Fin.addCases (fun x => ?_) (fun x => ?_) x
  · simp [bm]
  · simp [bm]

theorem sumR_val {n n' : ℕ} (e : Fin n ≃ Fin n') (m : ℕ) (x : Fin (n + m)) :
    (sumR e m x).val = if h : x.val < n then (e ⟨x.val, h⟩).val else x.val - n + n' := by
  refine Fin.addCases (fun x => ?_) (fun x => ?_) x
  · simp
  · simp; omega

theorem sumL_val (m : ℕ) {n n' : ℕ} (e : Fin n ≃ Fin n') (x : Fin (m + n)) :
    (sumL m e x).val = if h : x.val < m then x.val else m + (e ⟨x.val - m, by omega⟩).val := by
  refine Fin.addCases (fun x => ?_) (fun x => ?_) x
  · simp
  · simp

variable {S : Set I} {s : Mat I 2 2}

theorem castOp_eq_symR (hs : IsSymmetry S s) {k k' j j' : ℕ} (hk : k = k') (hj : j = j')
    (M : Mat I k j) : castOp hk hj M = symR hs (finCongr hk) * M * symR hs (finCongr hj.symm) := by
  subst hk hj
  simp [finCongr_refl, symR_refl]

theorem bm_zero (m : ℕ) : bm m 0 = finCongr (by omega) :=
  Equiv.ext fun x => Fin.ext (by rw [bm_val, finCongr_apply, Fin.val_cast]; split_ifs <;> omega)

theorem bm_succ (m b : ℕ) :
    bm m (b + 1) = ((sumR (bm m b) 1).trans (sumL b (bm m 1))).trans (finCongr (by omega)) := by
  ext x
  simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, sumL_val, sumR_val, bm_val]
  split_ifs <;> simp_all <;> omega

theorem bm_one_one : bm 1 1 = Equiv.swap (⟨0, by omega⟩ : Fin 2) ⟨1, by omega⟩ := by decide

theorem bm_two_one : bm 2 1 =
    (Equiv.swap (⟨1, by omega⟩ : Fin 3) ⟨2, by omega⟩).trans
      (Equiv.swap (⟨0, by omega⟩ : Fin 3) ⟨1, by omega⟩) := by decide

theorem bm_zero_one : bm 0 1 = Equiv.refl (Fin 1) := by decide

theorem lay_zero_one (M : Mat I 2 2) : lay 0 1 M = juxt M (1 : Mat I 1 1) := by
  simp only [lay]
  rw [juxt_zero_left]
  rfl

theorem lay_one_zero (M : Mat I 2 2) : lay 1 0 M = juxt (1 : Mat I 1 1) M := by
  simp only [lay]
  rw [juxt_zero_right]

theorem lay_zero_zero (M : Mat I 2 2) : lay 0 0 M = M := by
  simp only [lay]
  rw [juxt_zero_right, juxt_zero_left]
  rfl

theorem symR_bm_one_one (hs : IsSymmetry S s) : symR hs (bm 1 1) = s := by
  rw [bm_one_one, symR_swap hs 0 0 rfl, lay_zero_zero]; rfl

theorem symR_bm_zero_one (hs : IsSymmetry S s) : symR hs (bm 0 1) = 1 := by
  rw [bm_zero_one, symR_refl]

theorem symR_bm_two_one (hs : IsSymmetry S s) :
    symR hs (bm 2 1) = juxt s (1 : Mat I 1 1) * juxt (1 : Mat I 1 1) s := by
  rw [bm_two_one, symR_trans, symR_swap hs 0 1 rfl, symR_swap hs 1 0 rfl, lay_zero_one,
    lay_one_zero]
  rfl

/-- The vector `1` is carried past a wire in the other order. -/
theorem IsSymmetry.ones' (hs : IsSymmetry S s) :
    s * juxt (1 : Mat I 1 1) ((onesM I) : Mat I 1 0) = juxt ((onesM I) : Mat I 1 0) (1 : Mat I 1 1) := by
  rw [← hs.ones, ← Matrix.mul_assoc, hs.square, Matrix.one_mul]

theorem IsSymmetry.basis' (hs : IsSymmetry S s) (a : I) (ha : a ∈ S) :
    s * juxt (1 : Mat I 1 1) ((basisM I) a) = juxt ((basisM I) a) (1 : Mat I 1 1) := by
  rw [← hs.basis a ha, ← Matrix.mul_assoc, hs.square, Matrix.one_mul]

theorem IsSymmetry.copy' (hs : IsSymmetry S s) :
    juxt s (1 : Mat I 1 1) * juxt (1 : Mat I 1 1) s * juxt ((cpM I) : Mat I 2 1) (1 : Mat I 1 1) =
      juxt (1 : Mat I 1 1) ((cpM I) : Mat I 2 1) * s := by
  have h := congrArg Matrix.conjTranspose hs.copyAdj
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    juxt_conjTranspose, juxt_conjTranspose, juxt_conjTranspose, juxt_conjTranspose,
    Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, hs.selfAdjoint] at h
  have u : juxt s (1 : Mat I 1 1) * juxt (1 : Mat I 1 1) s * (juxt (1 : Mat I 1 1) s *
      juxt s (1 : Mat I 1 1)) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (juxt 1 s), juxt_mul, hs.square, Matrix.mul_one,
      juxt_one, Matrix.one_mul, juxt_mul, hs.square, Matrix.mul_one, juxt_one]
  have e : juxt s (1 : Mat I 1 1) * juxt (1 : Mat I 1 1) s * juxt ((cpM I) : Mat I 2 1) (1 : Mat I 1 1) =
      juxt s (1 : Mat I 1 1) * juxt (1 : Mat I 1 1) s *
        (juxt ((cpM I) : Mat I 2 1) (1 : Mat I 1 1) * s) * s := by
    rw [Matrix.mul_assoc _ (juxt (cpM I) 1 * s) s, Matrix.mul_assoc (juxt (cpM I) 1), hs.square,
      Matrix.mul_one]
  rw [e, h, show juxt s (1 : Mat I 1 1) * juxt (1 : Mat I 1 1) s * (juxt (1 : Mat I 1 1) s *
      (juxt s (1 : Mat I 1 1) * juxt (1 : Mat I 1 1) ((cpM I) : Mat I 2 1))) =
      juxt s (1 : Mat I 1 1) * juxt (1 : Mat I 1 1) s * (juxt (1 : Mat I 1 1) s *
      juxt s (1 : Mat I 1 1)) * juxt (1 : Mat I 1 1) ((cpM I) : Mat I 2 1) by
        simp only [Matrix.mul_assoc], u, Matrix.one_mul]

/-- Every generator moves past a wire (SP2). -/
theorem gen_wire (hs : IsSymmetry S s) {j k : ℕ} (g : Gen S j k) :
    symR hs (bm k 1) * juxt (genVal s g) (1 : Mat I 1 1) =
      juxt (1 : Mat I 1 1) (genVal s g) * symR hs (bm j 1) := by
  cases g with
  | cp =>
    rw [symR_bm_two_one, symR_bm_one_one]
    exact hs.copy'
  | cpAdj =>
    rw [symR_bm_two_one, symR_bm_one_one]
    simp only [genVal]
    rw [hs.copyAdj, Matrix.mul_assoc]
  | ones =>
    rw [symR_bm_one_one, symR_bm_zero_one, Matrix.mul_one]
    exact hs.ones
  | onesAdj =>
    rw [symR_bm_one_one, symR_bm_zero_one, Matrix.one_mul]
    have h := congrArg Matrix.conjTranspose hs.ones'
    rw [Matrix.conjTranspose_mul, juxt_conjTranspose, juxt_conjTranspose, Matrix.conjTranspose_one,
      hs.selfAdjoint] at h
    exact h.symm
  | swap =>
    rw [symR_bm_two_one]
    simp only [genVal]
    rw [hs.braid, Matrix.mul_assoc]
  | basis a ha =>
    rw [symR_bm_one_one, symR_bm_zero_one, Matrix.mul_one]
    exact hs.basis a ha
  | basisAdj a ha =>
    rw [symR_bm_one_one, symR_bm_zero_one, Matrix.one_mul]
    have h := congrArg Matrix.conjTranspose (hs.basis' a ha)
    rw [Matrix.conjTranspose_mul, juxt_conjTranspose, juxt_conjTranspose, Matrix.conjTranspose_one,
      hs.selfAdjoint] at h
    exact h.symm

end Moves

section Natural

variable {S : Set I} {s : Mat I 2 2}

theorem castOp_one_mul {k k' j : ℕ} (h : k = k') (M : Mat I k j) :
    castOp h rfl (1 : Mat I k k) * M = castOp h rfl M := by
  subst h; simp

theorem mul_castOp_one {a k k' : ℕ} (h : k = k') (M : Mat I a k') :
    M * castOp h rfl (1 : Mat I k k) = castOp rfl h.symm M := by
  subst h; simp

theorem juxt_mul_one_right {a b c k : ℕ} (X : Mat I a b) (Y : Mat I b c) :
    juxt (X * Y) (1 : Mat I k k) = juxt X (1 : Mat I k k) * juxt Y (1 : Mat I k k) := by
  rw [juxt_mul, Matrix.one_mul]

theorem juxt_one_mul_left {a b c k : ℕ} (X : Mat I a b) (Y : Mat I b c) :
    juxt (1 : Mat I k k) (X * Y) = juxt (1 : Mat I k k) X * juxt (1 : Mat I k k) Y := by
  rw [juxt_mul, Matrix.one_mul]

theorem finCongr_trans' {a b c : ℕ} (h : a = b) (h' : b = c) :
    (finCongr h).trans (finCongr h') = finCongr (h.trans h') := by
  ext; simp

theorem symR_finCongr_self (hs : IsSymmetry S s) {a : ℕ} (h : a = a) : symR hs (finCongr h) = 1 := by
  rw [finCongr_refl, symR_refl]

/-- A generator moves past `b` wires (SP2). -/
theorem move0 (hs : IsSymmetry S s) {m m' : ℕ} (g : Mat I m' m)
    (W : symR hs (bm m' 1) * juxt g (1 : Mat I 1 1) = juxt (1 : Mat I 1 1) g * symR hs (bm m 1)) :
    ∀ b : ℕ, symR hs (bm m' b) * juxt g (1 : Mat I b b) = juxt (1 : Mat I b b) g * symR hs (bm m b)
  | 0 => by
    rw [juxt_zero_right, juxt_zero_left, bm_zero, bm_zero, symR_finCongr, symR_finCongr,
      castOp_one_mul, mul_castOp_one]
    rfl
  | b + 1 => by
    have ih := move0 hs g W b
    have e1 : juxt g (1 : Mat I (b + 1) (b + 1)) =
        juxt (juxt g (1 : Mat I b b)) (1 : Mat I 1 1) := by
      rw [juxt_assoc', juxt_one]; rfl
    have e2 : juxt (juxt (1 : Mat I b b) g) (1 : Mat I 1 1) =
        juxt (1 : Mat I b b) (juxt g (1 : Mat I 1 1)) := by
      rw [juxt_assoc']; rfl
    have e3 : juxt (1 : Mat I (b + 1) (b + 1)) g =
        castOp (by omega) (by omega) (juxt (1 : Mat I b b) (juxt (1 : Mat I 1 1) g)) := by
      rw [← juxt_one (k := b) (k' := 1), juxt_assoc']
    rw [bm_succ m' b, bm_succ m b, symR_trans, symR_trans, symR_trans, symR_trans, symR_sumR,
      symR_sumR, symR_sumL, symR_sumL, e1, e3, castOp_eq_symR hs]
    simp only [Matrix.mul_assoc]
    rw [juxt_mul (symR hs (bm m' b)), ih, Matrix.one_mul, juxt_mul_one_right, e2,
      ← Matrix.mul_assoc (juxt 1 (symR hs (bm m' 1))), juxt_mul, Matrix.one_mul, W,
      juxt_one_mul_left, ← Matrix.mul_assoc (symR hs (finCongr _)) (symR hs (finCongr _)),
      ← symR_trans, finCongr_trans', symR_finCongr_self, Matrix.one_mul]
    simp only [Matrix.mul_assoc]

/-- The bijection that moves the block of `m` places after `a` places to the end. -/
def mu (m a b : ℕ) : Fin (a + m + b) ≃ Fin (a + b + m) :=
  (finCongr (Nat.add_assoc a m b)).trans ((sumL a (bm m b)).trans (finCongr (by omega)))

theorem mu_val (m a b : ℕ) (x : Fin (a + m + b)) :
    (mu m a b x).val =
      if x.val < a then x.val else if x.val < a + m then b + x.val else x.val - m := by
  simp only [mu, Equiv.trans_apply, finCongr_apply, Fin.val_cast, sumL_val, bm_val]
  split_ifs <;> simp_all <;> omega

/-- A generator at the places `a, …, a + m - 1` moves to the end. -/
theorem move (hs : IsSymmetry S s) {m m' : ℕ} (g : Mat I m' m)
    (W : symR hs (bm m' 1) * juxt g (1 : Mat I 1 1) = juxt (1 : Mat I 1 1) g * symR hs (bm m 1))
    (a b : ℕ) :
    symR hs (mu m' a b) * lay a b g = juxt (1 : Mat I (a + b) (a + b)) g * symR hs (mu m a b) := by
  have e1 : lay a b g = castOp (by omega) (by omega)
      (juxt (1 : Mat I a a) (juxt g (1 : Mat I b b))) := by
    simp only [lay]; rw [juxt_assoc']
  have e2 : juxt (1 : Mat I a a) (juxt (1 : Mat I b b) g) =
      castOp (by omega) (by omega) (juxt (1 : Mat I (a + b) (a + b)) g) := by
    rw [juxt_assoc'', juxt_one]
  have e3 : symR hs (sumL a (bm m' b)) * juxt (1 : Mat I a a) (juxt g (1 : Mat I b b)) =
      juxt (1 : Mat I a a) (juxt (1 : Mat I b b) g) * symR hs (sumL a (bm m b)) := by
    rw [symR_sumL, symR_sumL, juxt_mul, move0 hs g W b, Matrix.one_mul, juxt_one_mul_left]
  simp only [mu]
  rw [symR_trans, symR_trans, symR_trans, symR_trans, e1, castOp_eq_symR hs]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (symR hs (finCongr _)) (symR hs (finCongr _)), ← symR_trans, finCongr_trans',
    symR_finCongr_self, Matrix.one_mul,
    ← Matrix.mul_assoc (symR hs (sumL a (bm m' b))) (juxt (1 : Mat I a a) (juxt g (1 : Mat I b b))),
    e3, e2, castOp_eq_symR hs]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (symR hs (finCongr _)) (symR hs (finCongr _)), ← symR_trans, finCongr_trans',
    symR_finCongr_self, Matrix.one_mul]

/-- The places of a block of `m` places after `a` places. -/
def blk (a m b : ℕ) (i : Fin m) : Fin (a + m + b) := Fin.castAdd b (Fin.natAdd a i)

theorem mu_blk (m a b : ℕ) (i : Fin m) : mu m a b (blk a m b i) = Fin.natAdd (a + b) i := by
  ext; rw [mu_val]; simp [blk]; omega

theorem extract_lt {N N' m : ℕ} (χ : Fin (N + m) ≃ Fin (N' + m))
    (h : ∀ i : Fin m, χ (Fin.natAdd N i) = Fin.natAdd N' i) (x : Fin N) :
    (χ (Fin.castAdd m x)).val < N' := by
  by_contra hc
  have e : χ (Fin.castAdd m x) = Fin.natAdd N' ⟨(χ (Fin.castAdd m x)).val - N', by omega⟩ := by
    ext; simp; omega
  rw [← h] at e
  have := congrArg Fin.val (χ.injective e)
  simp at this; omega

theorem extract_symm_hyp {N N' m : ℕ} (χ : Fin (N + m) ≃ Fin (N' + m))
    (h : ∀ i : Fin m, χ (Fin.natAdd N i) = Fin.natAdd N' i) (i : Fin m) :
    χ.symm (Fin.natAdd N' i) = Fin.natAdd N i := by
  rw [Equiv.symm_apply_eq, h]

/-- The map of the first `N` places induced by a bijection that fixes the last `m`. -/
def extractFun {N N' m : ℕ} (χ : Fin (N + m) ≃ Fin (N' + m))
    (h : ∀ i : Fin m, χ (Fin.natAdd N i) = Fin.natAdd N' i) (x : Fin N) : Fin N' :=
  ⟨(χ (Fin.castAdd m x)).val, extract_lt χ h x⟩

theorem castAdd_extractFun {N N' m : ℕ} (χ : Fin (N + m) ≃ Fin (N' + m))
    (h : ∀ i : Fin m, χ (Fin.natAdd N i) = Fin.natAdd N' i) (x : Fin N) :
    Fin.castAdd m (extractFun χ h x) = χ (Fin.castAdd m x) := Fin.ext rfl

/-- The bijection of the first `N` places induced by a bijection that fixes the last `m`. -/
def extract {N N' m : ℕ} (χ : Fin (N + m) ≃ Fin (N' + m))
    (h : ∀ i : Fin m, χ (Fin.natAdd N i) = Fin.natAdd N' i) : Fin N ≃ Fin N' where
  toFun := extractFun χ h
  invFun := extractFun χ.symm (extract_symm_hyp χ h)
  left_inv x := Fin.castAdd_injective N m (by
    rw [castAdd_extractFun, castAdd_extractFun, Equiv.symm_apply_apply])
  right_inv y := Fin.castAdd_injective N' m (by
    rw [castAdd_extractFun, castAdd_extractFun, Equiv.apply_symm_apply])

theorem sumR_extract {N N' m : ℕ} (χ : Fin (N + m) ≃ Fin (N' + m))
    (h : ∀ i : Fin m, χ (Fin.natAdd N i) = Fin.natAdd N' i) : sumR (extract χ h) m = χ := by
  ext x
  refine Fin.addCases (fun x => ?_) (fun x => ?_) x
  · rw [sumR_apply_castAdd]
    exact congrArg Fin.val (castAdd_extractFun χ h x)
  · rw [sumR_apply_natAdd, h]

/-- The bijection on the other side of a generator: for `κ` carrying the block of `m` places after
`a` places to the block after `a'` places, in order, the bijection of the strings with `m'` places
in the block instead. -/
def natural {a b a' b' m : ℕ} (m' : ℕ) (κ : Fin (a + m + b) ≃ Fin (a' + m + b'))
    (hκ : ∀ i, κ (blk a m b i) = blk a' m b' i) : Fin (a + m' + b) ≃ Fin (a' + m' + b') :=
  (mu m' a b).trans ((sumR (extract ((mu m a b).symm.trans (κ.trans (mu m a' b'))) (fun i => by
    simp only [Equiv.trans_apply]
    rw [← mu_blk m a b i, Equiv.symm_apply_apply, hκ, mu_blk])) m').trans (mu m' a' b').symm)

/-- **A generator passes through `s_κ`** (SP2): if `κ` carries the places of the generator to
adjacent places in the same order, `g s_κ = s_{κ'} g` with `κ' = natural m' κ hκ`. -/
theorem gen_natural (hs : IsSymmetry S s) {m m' : ℕ} (g : Gen S m m') {a b a' b' : ℕ}
    (κ : Fin (a + m + b) ≃ Fin (a' + m + b')) (hκ : ∀ i, κ (blk a m b i) = blk a' m b' i) :
    lay a' b' (genVal s g) * symR hs κ = symR hs (natural m' κ hκ) * lay a b (genVal s g) := by
  set χ := (mu m a b).symm.trans (κ.trans (mu m a' b')) with hχ
  have hfix : ∀ i : Fin m, χ (Fin.natAdd (a + b) i) = Fin.natAdd (a' + b') i := fun i => by
    simp only [hχ, Equiv.trans_apply]
    rw [← mu_blk m a b i, Equiv.symm_apply_apply, hκ, mu_blk]
  have W := gen_wire hs g
  have mv := move hs (genVal s g) W a' b'
  have mv' := move hs (genVal s g) W a b
  have hlay : lay a' b' (genVal s g) = symR hs (mu m' a' b').symm *
      (juxt (1 : Mat I (a' + b') (a' + b')) (genVal s g) * symR hs (mu m a' b')) := by
    rw [← mv, ← Matrix.mul_assoc, symR_symm_mul, Matrix.one_mul]
  have hk : κ.trans (mu m a' b') = (mu m a b).trans χ := by
    ext x; simp [hχ]
  have hψ : symR hs χ = juxt (symR hs (extract χ hfix)) (1 : Mat I m m) := by
    rw [← symR_sumR, sumR_extract]
  rw [hlay, Matrix.mul_assoc, Matrix.mul_assoc, ← symR_trans, hk, symR_trans, hψ,
    ← Matrix.mul_assoc (juxt 1 (genVal s g)), juxt_mul, Matrix.one_mul, Matrix.mul_one,
    show juxt (symR hs (extract χ hfix)) (genVal s g) =
      juxt (symR hs (extract χ hfix)) (1 : Mat I m' m') * juxt (1 : Mat I (a + b) (a + b)) (genVal s g)
      by rw [juxt_mul, Matrix.one_mul, Matrix.mul_one],
    ← symR_sumR, Matrix.mul_assoc (symR hs (sumR _ m')), ← mv', natural]
  simp only [symR_trans, Matrix.mul_assoc]
  rfl

end Natural

end SymPlGH.Paper.Coordinates
