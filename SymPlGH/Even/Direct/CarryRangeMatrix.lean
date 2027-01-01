module

public import SymPlGH.Core.MixedProbeCableUnitary
public import SymPlGH.Core.Matrix.MatrixCablePassage

/-!
# The range of the cable of a passage, in coordinates

See Section 14. Let `p : A ⊗ X → X ⊗ A` be a passage with
Hermitian blocks `h_(j i) = passageBlock p j i` and let the cable of its inverse `u = p^*` through the
two rails of `End(A)` be `C`. In the coordinates of the blocks,
`C(e_b ⊗ E_(a' b'')) = Σ_(u,v,j) (Σ_c h_(b'' v)(j, c) h_(a' u)(c, b)) E_(u v) ⊗ e_j` (`cableCoefficient`).
If the cable and its inverse restrict to a unitary between `X ⊗ M` and `N ⊗ X` in two isometric
charts `JM`, `JN`, then in any other orthonormal coordinates `TM`, `TN` of the same two currents the
cable maps `X ⊗ M` into `N ⊗ X` and its adjoint maps `N ⊗ X` into `X ⊗ M`
(`cableRange_forward`, `cableRange_backward`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.Direct

open SymPlGH.CopyPartition
open scoped Matrix Kronecker BigOperators

variable {I X SM SN AM AN : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype SM] [DecidableEq SM] [Fintype SN] [DecidableEq SN]
  [Fintype AM] [DecidableEq AM] [Fintype AN] [DecidableEq AN]

/-- The coefficient of `E_(u v) ⊗ e_j` in the cable of `e_b ⊗ Y` (Section 14), for the passage from the
right with the blocks of `p` transposed in the colours. -/
def cableCoefficient (p : Matrix (X × I) (I × X) ℂ) (b : X) (Y : I → I → ℂ) (u v : I) (j : X) : ℂ :=
  ∑ a' : I, ∑ b'' : I, (∑ c : X, passageBlock p b'' v j c * passageBlock p a' u c b) * Y a' b''

omit [Fintype I] [DecidableEq I] [DecidableEq X] in
/-- The entries of the cable of the inverse of a passage with Hermitian blocks. -/
theorem cable_inverse_apply (p : Matrix (X × I) (I × X) ℂ)
    (herm : ∀ j i, (passageBlock p j i).IsHermitian) (u v a' b'' : I) (j b : X) :
    mixedProbePassage pᴴ (oppositeProbePassage pᴴ) ((u, v), j) (b, (a', b'')) =
      ∑ c : X, passageBlock p b'' v j c * passageBlock p a' u c b := by
  rw [mixedProbePassage_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 : passageBlock pᴴ c b u a' = passageBlock p a' u c b := by
    change star (p (b, a') (u, c)) = p (c, a') (u, b)
    exact congrFun (congrFun (herm a' u).eq c) b
  have h2 : passageBlock (oppositeProbePassage pᴴ) c j b'' v = passageBlock p b'' v j c := by
    change star (p (c, b'') (v, j)) = p (j, b'') (v, c)
    exact congrFun (congrFun (herm b'' v).eq j) c
  rw [h1, h2, mul_comm]

variable (p : Matrix (X × I) (I × X) ℂ) (JM : Matrix (I × I) AM ℂ) (JN : Matrix (I × I) AN ℂ)
  (β : Matrix (AN × X) (X × AM) ℂ) (TM : Matrix (I × I) SM ℂ) (TN : Matrix (I × I) SN ℂ)

local notation "cab" => mixedProbePassage pᴴ (oppositeProbePassage pᴴ)
local notation "Id" => (1 : Matrix X X ℂ)

omit [DecidableEq I] [DecidableEq SM] [DecidableEq SN] [DecidableEq AN] in
private theorem chart_through {A S : Type} [Fintype A] [Fintype S] [DecidableEq S]
    (J : Matrix (I × I) A ℂ) (T : Matrix (I × I) S ℂ) (tIso : Tᴴ * T = 1) (range : T * Tᴴ = J * Jᴴ) :
    T = J * (Jᴴ * T) := by
  calc
    T = T * (Tᴴ * T) := by rw [tIso, Matrix.mul_one]
    _ = (T * Tᴴ) * T := (Matrix.mul_assoc _ _ _).symm
    _ = J * (Jᴴ * T) := by rw [range, Matrix.mul_assoc]

omit [DecidableEq I] [DecidableEq SN] [DecidableEq AM] in
/-- The cable maps `X ⊗ M` into `N ⊗ X`, in the coordinates `TM`, `TN` (matrix form). -/
theorem cableRange_forward_matrix (jnIso : JNᴴ * JN = 1) (tmIso : TMᴴ * TM = 1)
    (tmRange : TM * TMᴴ = JM * JMᴴ) (tnRange : TN * TNᴴ = JN * JNᴴ)
    (slide : cab * (Id ⊗ₖ JM) = (JN ⊗ₖ Id) * β) :
    ((TN * TNᴴ) ⊗ₖ Id) * (cab * (Id ⊗ₖ TM)) = cab * (Id ⊗ₖ TM) := by
  have tm := chart_through JM TM tmIso tmRange
  have split : cab * (Id ⊗ₖ TM) = (JN ⊗ₖ Id) * (β * (Id ⊗ₖ (JMᴴ * TM))) := by
    conv_lhs => rw [tm]
    rw [show (Id ⊗ₖ (JM * (JMᴴ * TM))) = (Id ⊗ₖ JM) * (Id ⊗ₖ (JMᴴ * TM)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one], ← Matrix.mul_assoc, slide, Matrix.mul_assoc]
  have fix : ((TN * TNᴴ) ⊗ₖ Id) * (JN ⊗ₖ Id) = JN ⊗ₖ Id := by
    rw [← Matrix.mul_kronecker_mul, tnRange, Matrix.mul_assoc, jnIso, Matrix.mul_one, Matrix.mul_one]
  rw [split, ← Matrix.mul_assoc, fix]

omit [DecidableEq I] [DecidableEq SM] [DecidableEq AN] in
/-- The adjoint of the cable maps `N ⊗ X` into `X ⊗ M`, in the coordinates `TM`, `TN` (matrix form). -/
theorem cableRange_backward_matrix (jmIso : JMᴴ * JM = 1) (tnIso : TNᴴ * TN = 1)
    (tmRange : TM * TMᴴ = JM * JMᴴ) (tnRange : TN * TNᴴ = JN * JNᴴ)
    (inverse : cabᴴ * (JN ⊗ₖ Id) = (Id ⊗ₖ JM) * βᴴ) :
    (Id ⊗ₖ (TM * TMᴴ)) * (cabᴴ * (TN ⊗ₖ Id)) = cabᴴ * (TN ⊗ₖ Id) := by
  have tn := chart_through JN TN tnIso tnRange
  have split : cabᴴ * (TN ⊗ₖ Id) = (Id ⊗ₖ JM) * (βᴴ * ((JNᴴ * TN) ⊗ₖ Id)) := by
    conv_lhs => rw [tn]
    rw [show ((JN * (JNᴴ * TN)) ⊗ₖ Id) = (JN ⊗ₖ Id) * ((JNᴴ * TN) ⊗ₖ Id) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one], ← Matrix.mul_assoc, inverse, Matrix.mul_assoc]
  have fix : (Id ⊗ₖ (TM * TMᴴ)) * (Id ⊗ₖ JM) = Id ⊗ₖ JM := by
    rw [← Matrix.mul_kronecker_mul, tmRange, Matrix.mul_assoc, jmIso, Matrix.mul_one, Matrix.mul_one]
  rw [split, ← Matrix.mul_assoc, fix]

omit [DecidableEq I] [Fintype SM] [DecidableEq SM] in
/-- The entries of the cable applied to the coordinates of a current. -/
theorem cable_chart_apply (herm : ∀ j i, (passageBlock p j i).IsHermitian) (b : X) (a : SM) (u v : I) (j : X) :
    (cab * (Id ⊗ₖ TM)) ((u, v), j) (b, a) = cableCoefficient p b (fun a' b'' => TM (a', b'') a) u v j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
  · rw [Fintype.sum_prod_type]
    unfold cableCoefficient
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b'' _ => ?_
    rw [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul, cable_inverse_apply p herm]
  · intro x _ hx
    exact Finset.sum_eq_zero fun y _ => by rw [Matrix.kronecker_apply, Matrix.one_apply_ne hx, zero_mul, mul_zero]
  · simp

omit [DecidableEq I] [DecidableEq SM] in
private theorem kron_left_apply {W : Type} [Fintype W] (Q : Matrix (I × I) (I × I) ℂ) (Y : Matrix ((I × I) × X) W ℂ)
    (w : I × I) (j : X) (z : W) :
    ((Q ⊗ₖ Id) * Y) (w, j) z = ∑ w' : I × I, Q w w' * Y (w', j) z := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [Finset.sum_eq_single j]
  · rw [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one]
  · intro j' _ hj
    rw [Matrix.kronecker_apply, Matrix.one_apply_ne (Ne.symm hj), mul_zero, zero_mul]
  · simp

omit [DecidableEq I] [DecidableEq SN] [DecidableEq AM] in
/-- **The cable maps `X ⊗ M` into `N ⊗ X`** (Section 14), in the coordinates `TM`, `TN`: projecting the
cable of `e_b ⊗ M_a` onto the coordinates of `N` and expanding again returns it. -/
theorem cableRange_forward (herm : ∀ j i, (passageBlock p j i).IsHermitian)
    (jnIso : JNᴴ * JN = 1) (tmIso : TMᴴ * TM = 1)
    (tmRange : TM * TMᴴ = JM * JMᴴ) (tnRange : TN * TNᴴ = JN * JNᴴ)
    (slide : cab * (Id ⊗ₖ JM) = (JN ⊗ₖ Id) * β) (b : X) (a : SM) (u v : I) (j : X) :
    ∑ n : SN, TN (u, v) n * ∑ u' : I, ∑ v' : I, star (TN (u', v') n) *
        cableCoefficient p b (fun a' b'' => TM (a', b'') a) u' v' j =
      cableCoefficient p b (fun a' b'' => TM (a', b'') a) u v j := by
  have e := congrFun (congrFun (cableRange_forward_matrix p JM JN β TM TN jnIso tmIso tmRange tnRange slide)
    ((u, v), j)) (b, a)
  rw [cable_chart_apply p TM herm, kron_left_apply] at e
  rw [← e, Fintype.sum_prod_type]
  simp only [cable_chart_apply p TM herm, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u' _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v' _ => Finset.sum_congr rfl fun n _ => by ring

omit [DecidableEq I] in
private theorem sum_swap_pairs {A B C E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype E]
    (f : A → B → C → E → ℂ) :
    ∑ x, ∑ y, ∑ z, ∑ w, f x y z w = ∑ z, ∑ w, ∑ x, ∑ y, f x y z w := by
  calc
    _ = ∑ x, ∑ z, ∑ y, ∑ w, f x y z w := Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x, ∑ z, ∑ w, ∑ y, f x y z w :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => Finset.sum_comm
    _ = ∑ z, ∑ x, ∑ w, ∑ y, f x y z w := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun z _ => Finset.sum_comm

omit [DecidableEq I] [DecidableEq SM] [DecidableEq AN] in
/-- **The adjoint of the cable maps `N ⊗ X` into `X ⊗ M`** (Lemma 14.13, the inverse transport), in the
coordinates `TM`, `TN`: the `N`-coordinates of the cable of `e_b₀ ⊗ E_(k j)` only see the projection
of `E_(k j)` onto `M`. -/
theorem cableRange_backward (herm : ∀ j i, (passageBlock p j i).IsHermitian)
    (jmIso : JMᴴ * JM = 1) (tnIso : TNᴴ * TN = 1)
    (tmRange : TM * TMᴴ = JM * JMᴴ) (tnRange : TN * TNᴴ = JN * JNᴴ)
    (inverse : cabᴴ * (JN ⊗ₖ Id) = (Id ⊗ₖ JM) * βᴴ) (n' : SN) (b'' b₀ : X) (k j : I) :
    ∑ a₀ : SM, (∑ u : I, ∑ v : I, star (TN (u, v) n') *
        cableCoefficient p b₀ (fun x y => TM (x, y) a₀) u v b'') * star (TM (k, j) a₀) =
      ∑ u : I, ∑ v : I, star (TN (u, v) n') * ∑ c : X, passageBlock p j v b'' c * passageBlock p k u c b₀ := by
  have e := congrFun (congrFun (cableRange_backward_matrix p JM JN β TM TN jmIso tnIso tmRange tnRange inverse)
    (b₀, (k, j))) (n', b'')
  -- the entries of `cabᴴ * (TN ⊗ Id)`
  have entry (b₁ : X) (k₁ j₁ : I) : (cabᴴ * (TN ⊗ₖ Id)) (b₁, (k₁, j₁)) (n', b'') =
      ∑ u : I, ∑ v : I, star (cab ((u, v), b'') (b₁, (k₁, j₁))) * TN (u, v) n' := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single b'']
    · rw [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one, Matrix.conjTranspose_apply]
    · intro x _ hx
      rw [Matrix.kronecker_apply, Matrix.one_apply_ne hx, mul_zero, mul_zero]
    · simp
  have left : ((Id ⊗ₖ (TM * TMᴴ)) * (cabᴴ * (TN ⊗ₖ Id))) (b₀, (k, j)) (n', b'') =
      ∑ w : I × I, (TM * TMᴴ) (k, j) w * (cabᴴ * (TN ⊗ₖ Id)) (b₀, w) (n', b'') := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b₀]
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul]
    · intro x _ hx
      exact Finset.sum_eq_zero fun w _ => by rw [Matrix.kronecker_apply, Matrix.one_apply_ne (Ne.symm hx), zero_mul,
        zero_mul]
    · simp
  rw [left, entry] at e
  have e' := congrArg star e
  rw [star_sum] at e'
  simp only [entry, star_mul, star_sum, star_star] at e'
  simp only [cable_inverse_apply p herm] at e'
  rw [← e']
  simp only [Fintype.sum_prod_type, cableCoefficient, Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum,
    star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun a _ => sum_swap_pairs _).trans ?_
  refine Finset.sum_comm.trans ?_
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun c _ => by ring

end SymPlGH.Record.Direct
