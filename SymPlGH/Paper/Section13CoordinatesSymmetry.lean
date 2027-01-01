module

public import SymPlGH.Paper.Section13CoordinatesOps
public import SymPlGH.Paper.Section13CoordinatesCoxeter

/-!
# The maps `s_ϖ` of a self-passage (Theorem 13.16, step (SP1))

In the coordinates of the basis `(e_a)` the copying tensor, the vector `1` and the basis vectors of a
label wire are the matrices `cpM`, `onesM`, `basisM a`, and the exchange of two factors is `exchM`.
`IsSymmetry S s` collects the properties of a map `s` of two places that the proof of
Theorem 13.16 uses and that the exchange and a self-passage fixing the copying tensor share:
`s² = 1`, `s^* = s`, the Yang–Baxter relation, `s (1 ⊗ v) = v ⊗ 1`, the passage law of `cp^*`,
`s cp = cp`, and transparency of the basis vectors of the labels in `S`.

By the Coxeter presentation of the symmetric group the products of the maps `s` at adjacent
places depend only on the permutation they effect (SP1): `symR s hs e` is that map for a bijection
`e : Fin n ≃ Fin n'` of the places, with `symR (e.trans e') = symR e' * symR e`, the transposition
of the places `p, p + 1` going to `lay p q s`, and `symR` compatible with juxtaposition.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Coordinates

open Matrix Equiv
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

section Generators

/-- The copying tensor `e_a ↦ e_a ⊗ e_a`. -/
def cpM (I : Type) [DecidableEq I] : Mat I 2 1 := Matrix.of fun y x => if y 0 = x 0 ∧ y 1 = x 0 then 1 else 0

/-- The vector `1 = ∑_a e_a`. -/
def onesM (I : Type) : Mat I 1 0 := Matrix.of fun _ _ => 1

/-- The basis vector `e_a`. -/
def basisM (I : Type) [DecidableEq I] (a : I) : Mat I 1 0 := Matrix.of fun y _ => if y 0 = a then 1 else 0

/-- The exchange `e_a ⊗ e_b ↦ e_b ⊗ e_a` of two factors. -/
def exchM (I : Type) [DecidableEq I] : Mat I 2 2 := Matrix.of fun y x => if y 0 = x 1 ∧ y 1 = x 0 then 1 else 0

end Generators

/-- The properties of a map `s` of two places shared by the exchange and by a self-passage that
fixes the copying tensor, for which the basis vectors of the labels in `S` are transparent. -/
structure IsSymmetry (S : Set I) (s : Mat I 2 2) : Prop where
  square : s * s = 1
  selfAdjoint : sᴴ = s
  braid : juxt s (1 : Mat I 1 1) * juxt (1 : Mat I 1 1) s * juxt s (1 : Mat I 1 1) =
    juxt (1 : Mat I 1 1) s * juxt s (1 : Mat I 1 1) * juxt (1 : Mat I 1 1) s
  ones : s * juxt ((onesM I) : Mat I 1 0) (1 : Mat I 1 1) = juxt (1 : Mat I 1 1) ((onesM I) : Mat I 1 0)
  copyAdj : s * juxt ((cpM I)ᴴ : Mat I 1 2) (1 : Mat I 1 1) =
    juxt (1 : Mat I 1 1) ((cpM I)ᴴ : Mat I 1 2) * juxt s (1 : Mat I 1 1) * juxt (1 : Mat I 1 1) s
  copy : s * (cpM I) = (cpM I)
  basis : ∀ a ∈ S, s * juxt ((basisM I) a) (1 : Mat I 1 1) = juxt (1 : Mat I 1 1) ((basisM I) a)

section Cast

variable {k k' k'' j j' j'' : ℕ}

/-- Relabelling along equations between numbers of places. -/
def castOp (hk : k = k') (hj : j = j') (M : Mat I k j) : Mat I k' j' :=
  Op.map (finCongr hk) (finCongr hj) M

@[simp] theorem castOp_rfl (M : Mat I k j) : castOp rfl rfl M = M := rfl

theorem castOp_castOp (hk : k = k') (hj : j = j') (hk' : k' = k'') (hj' : j' = j'')
    (M : Mat I k j) : castOp hk' hj' (castOp hk hj M) = castOp (hk.trans hk') (hj.trans hj') M := by
  subst hk hj hk' hj'; rfl

theorem castOp_mul {l l' : ℕ} (hk : k = k') (hj : j = j') (hl : l = l') (M : Mat I k j)
    (N : Mat I j l) : castOp hk hl (M * N) = castOp hk hj M * castOp hj hl N := by
  subst hk hj hl; rfl

theorem castOp_one (hk : k = k') : castOp hk hk (1 : Mat I k k) = 1 := by
  subst hk; rfl

theorem castOp_conjTranspose (hk : k = k') (hj : j = j') (M : Mat I k j) :
    (castOp hk hj M)ᴴ = castOp hj hk Mᴴ := by
  subst hk hj; rfl

theorem castOp_add (hk : k = k') (hj : j = j') (M N : Mat I k j) :
    castOp hk hj (M + N) = castOp hk hj M + castOp hk hj N := by
  subst hk hj; rfl

theorem castOp_smul (hk : k = k') (hj : j = j') (c : ℂ) (M : Mat I k j) :
    castOp hk hj (c • M) = c • castOp hk hj M := by
  subst hk hj; rfl

theorem castOp_injective (hk : k = k') (hj : j = j') :
    Function.Injective (castOp (I := I) hk hj) := by
  subst hk hj; exact fun _ _ h => h

theorem juxt_castOp_left {l l' : ℕ} (hk : k = k') (hj : j = j') (A : Mat I k j) (B : Mat I l l') :
    juxt (castOp hk hj A) B = castOp (by omega) (by omega) (juxt A B) := by
  subst hk hj; rfl

theorem juxt_castOp_right {l l' : ℕ} (hk : k = k') (hj : j = j') (A : Mat I l l') (B : Mat I k j) :
    juxt A (castOp hk hj B) = castOp (by omega) (by omega) (juxt A B) := by
  subst hk hj; rfl

theorem juxt_assoc' {a b c d e f : ℕ} (A : Mat I a b) (B : Mat I c d) (C : Mat I e f) :
    juxt (juxt A B) C = castOp (by omega) (by omega) (juxt A (juxt B C)) := by
  rw [← juxt_assoc, castOp, Op.map_map]
  conv_lhs => rw [← Op.map_refl (juxt (juxt A B) C)]
  congr 1 <;> ext <;> simp

theorem juxt_assoc'' {a b c d e f : ℕ} (A : Mat I a b) (B : Mat I c d) (C : Mat I e f) :
    juxt A (juxt B C) = castOp (by omega) (by omega) (juxt (juxt A B) C) := by
  rw [juxt_assoc', castOp_castOp]; rfl

/-- Reassociation: `1_p ⊗ M ⊗ 1_{r+q} = 1_p ⊗ (M ⊗ 1_r) ⊗ 1_q`. -/
theorem lay_absorb_right {m m' : ℕ} (p r q : ℕ) (M : Mat I m' m) :
    lay p (r + q) M = castOp (by omega) (by omega) (lay p q (juxt M (1 : Mat I r r))) := by
  simp only [lay]
  rw [juxt_assoc'' (1 : Mat I p p) M (1 : Mat I r r), juxt_castOp_left, castOp_castOp,
    juxt_assoc' (juxt (1 : Mat I p p) M) (1 : Mat I r r) (1 : Mat I q q), castOp_castOp, juxt_one]
  rfl

/-- Reassociation: `1_{p+r} ⊗ M ⊗ 1_q = 1_p ⊗ (1_r ⊗ M) ⊗ 1_q`. -/
theorem lay_absorb_left {m m' : ℕ} (p r q : ℕ) (M : Mat I m' m) :
    lay (p + r) q M = castOp (by omega) (by omega) (lay p q (juxt (1 : Mat I r r) M)) := by
  simp only [lay]
  rw [juxt_assoc'' (1 : Mat I p p) (1 : Mat I r r) M, juxt_one, juxt_castOp_left, castOp_castOp]
  rfl

end Cast

theorem castOp_self {k j : ℕ} (hk : k = k) (hj : j = j) (M : Mat I k j) : castOp hk hj M = M := rfl

theorem castOp_mul_square {k n : ℕ} (h h' : k = n) (A B : Mat I k k) :
    castOp h h A * castOp h' h' B = castOp h h (A * B) := by
  subst h; rfl

theorem lay_juxt_one_right {m m' : ℕ} (p q r : ℕ) (M : Mat I m' m) :
    juxt (lay p q M) (1 : Mat I r r) = castOp (by omega) (by omega) (lay p (q + r) M) := by
  simp only [lay]
  rw [juxt_assoc' (juxt (1 : Mat I p p) M) (1 : Mat I q q) (1 : Mat I r r), juxt_one]

theorem lay_juxt_one_left {m m' : ℕ} (r p q : ℕ) (M : Mat I m' m) :
    juxt (1 : Mat I r r) (lay p q M) = castOp (by omega) (by omega) (lay (r + p) q M) := by
  simp only [lay]
  rw [juxt_assoc'' (1 : Mat I r r) (juxt (1 : Mat I p p) M) (1 : Mat I q q),
    juxt_assoc'' (1 : Mat I r r) (1 : Mat I p p) M, juxt_castOp_left, castOp_castOp, juxt_one]

section Rep

variable {S : Set I} {s : Mat I 2 2}

/-- The map `s` at the places `i, i + 1` of a string of `N + 1` places. -/
def adjT (s : Mat I 2 2) (N : ℕ) (i : Fin N) : Mat I (N + 1) (N + 1) :=
  castOp (by have := i.isLt; omega) (by have := i.isLt; omega) (lay i.val (N - 1 - i.val) s)

theorem adjT_eq (s : Mat I 2 2) {N : ℕ} (i : Fin N) (p q : ℕ) (hp : i.val = p)
    (h : p + 2 + q = N + 1) : adjT s N i = castOp h h (lay p q s) := by
  obtain ⟨i, hi⟩ := i
  simp only at hp
  subst hp
  obtain rfl : q = N - 1 - i := by omega
  rfl

theorem adjT_square (hs : IsSymmetry S s) (N : ℕ) (i : Fin N) : adjT s N i * adjT s N i = 1 := by
  simp only [adjT]
  rw [castOp_mul_square, lay_mul, hs.square, lay_one, castOp_one]

theorem adjT_braid (hs : IsSymmetry S s) (N : ℕ) (i j : Fin N) (hij : j.val = i.val + 1) :
    adjT s N i * adjT s N j * adjT s N i = adjT s N j * adjT s N i * adjT s N j := by
  have hj := j.isLt
  rw [adjT_eq s i i.val (1 + (N - 2 - i.val)) rfl (by omega),
    adjT_eq s j (i.val + 1) (N - 2 - i.val) hij (by omega), lay_absorb_right, lay_absorb_left,
    castOp_castOp, castOp_castOp, castOp_mul_square, castOp_mul_square, castOp_mul_square,
    castOp_mul_square, lay_mul, lay_mul, lay_mul, lay_mul, hs.braid]

theorem adjT_far (hs : IsSymmetry S s) (N : ℕ) (i j : Fin N) (hij : i.val + 1 < j.val) :
    adjT s N i * adjT s N j = adjT s N j * adjT s N i := by
  have hj := j.isLt
  obtain ⟨d, hd⟩ : ∃ d, j.val = i.val + 2 + d := ⟨j.val - i.val - 2, by omega⟩
  rw [adjT_eq s i i.val (d + (2 + (N - 1 - j.val))) rfl (by omega),
    adjT_eq s j (i.val + (2 + d)) (N - 1 - j.val) (by omega) (by omega),
    lay_absorb_right, lay_absorb_right, lay_absorb_left, ← juxt_one (k := 2) (k' := d),
    castOp_castOp, castOp_castOp, castOp_castOp, castOp_mul_square, castOp_mul_square, lay_mul,
    lay_mul, juxt_mul, juxt_mul, juxt_mul, juxt_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]

/-- The monoid map `ϖ ↦ s_ϖ` on the permutations of `n` places (SP1), from the Coxeter
presentation of the symmetric group. -/
def rho (hs : IsSymmetry S s) : (n : ℕ) → Perm (Fin n) →* Mat I n n
  | 0 => 1
  | N + 1 => Classical.choose (exists_permHom_of_coxeter N (adjT s N) (adjT_square hs N)
      (adjT_braid hs N) (adjT_far hs N))

theorem rho_swap (hs : IsSymmetry S s) (N : ℕ) (i : Fin N) :
    rho hs (N + 1) (swap i.castSucc i.succ) = adjT s N i :=
  Classical.choose_spec (exists_permHom_of_coxeter N (adjT s N) (adjT_square hs N)
      (adjT_braid hs N) (adjT_far hs N)) i

/-- The map `s_ϖ` of a bijection `ϖ` of places, from `n` places to `n'` places (`n = n'`). -/
def symR (hs : IsSymmetry S s) {n n' : ℕ} (e : Fin n ≃ Fin n') : Mat I n' n :=
  castOp (Fin.equiv_iff_eq.mp ⟨e⟩) rfl
    (rho hs n (e.trans (finCongr (Fin.equiv_iff_eq.mp ⟨e⟩).symm)))

theorem symR_trans (hs : IsSymmetry S s) {n n' n'' : ℕ} (e : Fin n ≃ Fin n')
    (e' : Fin n' ≃ Fin n'') : symR hs (e.trans e') = symR hs e' * symR hs e := by
  obtain rfl := Fin.equiv_iff_eq.mp ⟨e⟩
  obtain rfl := Fin.equiv_iff_eq.mp ⟨e'⟩
  simp only [symR, finCongr_refl, Equiv.trans_refl, castOp_self]
  exact map_mul (rho hs n) e' e

theorem symR_refl (hs : IsSymmetry S s) (n : ℕ) : symR hs (Equiv.refl (Fin n)) = 1 := by
  simp only [symR, finCongr_refl, Equiv.trans_refl, castOp_self]
  exact map_one (rho hs n)

theorem symR_symm_mul (hs : IsSymmetry S s) {n n' : ℕ} (e : Fin n ≃ Fin n') :
    symR hs e.symm * symR hs e = 1 := by
  rw [← symR_trans, Equiv.self_trans_symm, symR_refl]

theorem symR_mul_symm (hs : IsSymmetry S s) {n n' : ℕ} (e : Fin n ≃ Fin n') :
    symR hs e * symR hs e.symm = 1 := by
  rw [← symR_trans, Equiv.symm_trans_self, symR_refl]

theorem symR_finCongr (hs : IsSymmetry S s) {n n' : ℕ} (h : n = n') :
    symR hs (finCongr h) = castOp h rfl 1 := by
  subst h
  rw [finCongr_refl, symR_refl]; rfl

/-- The transposition of the places `p, p + 1` goes to `s` at those places. -/
theorem symR_swap (hs : IsSymmetry S s) {n : ℕ} (p q : ℕ) (hn : p + 2 + q = n) :
    symR hs (swap (⟨p, by omega⟩ : Fin n) ⟨p + 1, by omega⟩) = castOp hn hn (lay p q s) := by
  obtain _ | N := n
  · omega
  simp only [symR, finCongr_refl, Equiv.trans_refl, castOp_self, rho]
  have key : (swap (⟨p, by omega⟩ : Fin (N + 1)) ⟨p + 1, by omega⟩) =
      swap (⟨p, by omega⟩ : Fin N).castSucc (⟨p, by omega⟩ : Fin N).succ := rfl
  rw [key]
  exact (rho_swap hs N ⟨p, by omega⟩).trans (adjT_eq s _ p q rfl hn)

/-- Extension of a bijection of places by the identity on `m` places on the right. -/
def sumR {n n' : ℕ} (e : Fin n ≃ Fin n') (m : ℕ) : Fin (n + m) ≃ Fin (n' + m) :=
  finSumFinEquiv.symm.trans ((e.sumCongr (Equiv.refl (Fin m))).trans finSumFinEquiv)

/-- Extension of a bijection of places by the identity on `m` places on the left. -/
def sumL (m : ℕ) {n n' : ℕ} (e : Fin n ≃ Fin n') : Fin (m + n) ≃ Fin (m + n') :=
  finSumFinEquiv.symm.trans (((Equiv.refl (Fin m)).sumCongr e).trans finSumFinEquiv)

@[simp] theorem sumR_apply_castAdd {n n' : ℕ} (e : Fin n ≃ Fin n') (m : ℕ) (x : Fin n) :
    sumR e m (Fin.castAdd m x) = Fin.castAdd m (e x) := by
  simp [sumR]

@[simp] theorem sumR_apply_natAdd {n n' : ℕ} (e : Fin n ≃ Fin n') (m : ℕ) (x : Fin m) :
    sumR e m (Fin.natAdd n x) = Fin.natAdd n' x := by
  simp [sumR]

@[simp] theorem sumL_apply_castAdd (m : ℕ) {n n' : ℕ} (e : Fin n ≃ Fin n') (x : Fin m) :
    sumL m e (Fin.castAdd n x) = Fin.castAdd n' x := by
  simp [sumL]

@[simp] theorem sumL_apply_natAdd (m : ℕ) {n n' : ℕ} (e : Fin n ≃ Fin n') (x : Fin n) :
    sumL m e (Fin.natAdd m x) = Fin.natAdd m (e x) := by
  simp [sumL]

theorem sumR_trans {n n' n'' : ℕ} (e : Fin n ≃ Fin n') (e' : Fin n' ≃ Fin n'') (m : ℕ) :
    sumR (e.trans e') m = (sumR e m).trans (sumR e' m) := by
  ext x
  simp only [sumR, Equiv.trans_apply, Equiv.symm_apply_apply]
  rcases finSumFinEquiv.surjective x with ⟨x | x, rfl⟩ <;> simp

theorem sumL_trans (m : ℕ) {n n' n'' : ℕ} (e : Fin n ≃ Fin n') (e' : Fin n' ≃ Fin n'') :
    sumL m (e.trans e') = (sumL m e).trans (sumL m e') := by
  ext x
  simp only [sumL, Equiv.trans_apply, Equiv.symm_apply_apply]
  rcases finSumFinEquiv.surjective x with ⟨x | x, rfl⟩ <;> simp

theorem perm_induction {n : ℕ} {P : Perm (Fin n) → Prop} (one : P 1)
    (mul : ∀ x y, P x → P y → P (x * y))
    (gen : ∀ (N : ℕ) (hN : n = N + 1) (i : Fin N),
      P (swap (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩)) (e : Perm (Fin n)) : P e := by
  obtain _ | N := n
  · rw [Subsingleton.elim e 1]; exact one
  have he : e ∈ Submonoid.closure (Set.range fun i : Fin N => swap i.castSucc i.succ) := by
    rw [Perm.mclosure_swap_castSucc_succ]; exact Submonoid.mem_top e
  induction he using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact gen N rfl i
  | one => exact one
  | mul x y _ _ hx hy => exact mul x y hx hy

/-- `s_ϖ` is compatible with juxtaposition on the right. -/
theorem symR_sumR (hs : IsSymmetry S s) {n n' : ℕ} (e : Fin n ≃ Fin n') (m : ℕ) :
    symR hs (sumR e m) = juxt (symR hs e) (1 : Mat I m m) := by
  obtain rfl := Fin.equiv_iff_eq.mp ⟨e⟩
  induction e using perm_induction with
  | one =>
    rw [show (1 : Perm (Fin n)) = Equiv.refl _ from rfl,
      show sumR (Equiv.refl (Fin n)) m = Equiv.refl _ by ext x; simp [sumR], symR_refl, symR_refl,
      juxt_one]
  | mul x y hx hy =>
    rw [show x * y = y.trans x from rfl, sumR_trans, symR_trans, symR_trans, hx, hy, juxt_mul,
      Matrix.mul_one]
  | gen N hN i =>
    have hsw : sumR (swap (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩) m =
        swap (⟨i.val, by omega⟩ : Fin (n + m)) ⟨i.val + 1, by omega⟩ := by
      ext x
      refine Fin.addCases (fun x => ?_) (fun x => ?_) x
      · rw [sumR_apply_castAdd, Equiv.swap_apply_def, Equiv.swap_apply_def]
        split_ifs <;> simp_all [Fin.ext_iff] <;> omega
      · rw [sumR_apply_natAdd, Equiv.swap_apply_def]
        split_ifs <;> simp_all [Fin.ext_iff] <;> omega
    rw [hsw, symR_swap hs i.val (N - 1 - i.val + m) (by omega),
      symR_swap hs i.val (N - 1 - i.val) (by omega), juxt_castOp_left, lay_juxt_one_right,
      castOp_castOp]

/-- `s_ϖ` is compatible with juxtaposition on the left. -/
theorem symR_sumL (hs : IsSymmetry S s) (m : ℕ) {n n' : ℕ} (e : Fin n ≃ Fin n') :
    symR hs (sumL m e) = juxt (1 : Mat I m m) (symR hs e) := by
  obtain rfl := Fin.equiv_iff_eq.mp ⟨e⟩
  induction e using perm_induction with
  | one =>
    rw [show (1 : Perm (Fin n)) = Equiv.refl _ from rfl,
      show sumL m (Equiv.refl (Fin n)) = Equiv.refl _ by ext x; simp [sumL], symR_refl, symR_refl,
      juxt_one]
  | mul x y hx hy =>
    rw [show x * y = y.trans x from rfl, sumL_trans, symR_trans, symR_trans, hx, hy, juxt_mul,
      Matrix.mul_one]
  | gen N hN i =>
    have hsw : sumL m (swap (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩) =
        swap (⟨m + i.val, by omega⟩ : Fin (m + n)) ⟨m + i.val + 1, by omega⟩ := by
      ext x
      refine Fin.addCases (fun x => ?_) (fun x => ?_) x
      · rw [sumL_apply_castAdd, Equiv.swap_apply_def]
        split_ifs <;> simp_all [Fin.ext_iff] <;> omega
      · rw [sumL_apply_natAdd, Equiv.swap_apply_def, Equiv.swap_apply_def]
        split_ifs <;> simp_all [Fin.ext_iff] <;> omega
    rw [hsw, symR_swap hs (m + i.val) (N - 1 - i.val) (by omega),
      symR_swap hs i.val (N - 1 - i.val) (by omega), juxt_castOp_right, lay_juxt_one_left,
      castOp_castOp]

end Rep

end SymPlGH.Paper.Coordinates
