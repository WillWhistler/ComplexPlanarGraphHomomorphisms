module

public import SymPlGH.Paper.SymmetryCertificate

/-!
# The classes of `H₂` and the group of order 48

The classes of the power of `H₂` are the tuples `a ∈ 𝔽₂⁴` (`Cls`), with the dot product `a · b`
(`dot4`). The group `orthogonalGroup` consists of the permutations of `𝔽₂⁴` that preserve `a · b`.
Its members are additive (`OrthogonalGroup.map_add`), fix the tuple `1111` (`OrthogonalGroup.map_top`),
the only tuple `c` with `c · a = a · a` for all `a`, and preserve the parity of the weight `|a| = a · a`.
The group has order `48` (`card_orthogonalGroup`): a member is determined by the images of the four
unit tuples, which form an orthonormal basis, and every orthonormal basis arises (`basisEquiv`).
The transvection `a ↦ a + (a · 1111) 1111` belongs to it (`transvection_mem`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.HadamardTwoCertificate

open SymPlGH.Paper Finset

/-- **The classes**: the tuples of `𝔽₂⁴`. -/
abbrev Cls := Fin 4 → ZMod 2

/-- The tuple `1111`. -/
def top : Cls := fun _ => 1

/-- The parity of the weight `|a|`, the number of ones in `a`. -/
def weight (a : Cls) : ZMod 2 := ∑ i, a i

/-- The unit tuple with a one at `i`. -/
def unitVec (i : Fin 4) : Cls := fun j => if i = j then 1 else 0

/-- The sixteen classes, as a list. -/
def allCls : List Cls := (List.finRange 16).map fun n i => if Nat.testBit n i then 1 else 0

theorem mem_allCls : ∀ a : Cls, a ∈ allCls := by decide +kernel

theorem dot4_comm (a b : Cls) : dot4 a b = dot4 b a := by
  simp only [dot4, mul_comm]

theorem dot4_add_left (a b c : Cls) : dot4 (a + b) c = dot4 a c + dot4 b c := by
  simp only [dot4, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dot4_self (a : Cls) : dot4 a a = weight a := by
  revert a
  decide +kernel

theorem dot4_top (a : Cls) : dot4 top a = weight a := by
  simp only [dot4, top, weight, one_mul]

theorem dot4_unitVec (a : Cls) (i : Fin 4) : dot4 a (unitVec i) = a i := by
  simp [dot4, unitVec]

/-- The dot product is nondegenerate. -/
theorem eq_of_dot4 {a b : Cls} (h : ∀ c, dot4 a c = dot4 b c) : a = b := by
  funext i
  rw [← dot4_unitVec a i, ← dot4_unitVec b i, h]

/-- The expansion `(a + 1111) · (b + 1111) = a · b + |a| + |b|`. -/
theorem dot4_add_top (a b : Cls) : dot4 (a + top) (b + top) = dot4 a b + weight a + weight b := by
  revert a b
  decide +kernel

/-- `1111` is the only tuple `c` with `c · a = a · a` for all `a`. -/
theorem eq_top_of_dot4 {c : Cls} (h : ∀ a, dot4 c a = dot4 a a) : c = top := by
  revert c
  decide +kernel

/-- **The group of the permutations of `𝔽₂⁴` that preserve `a · b`.** -/
def orthogonalGroup : Subgroup (Equiv.Perm Cls) where
  carrier := {σ | ∀ a b, dot4 (σ a) (σ b) = dot4 a b}
  mul_mem' {σ τ} hσ hτ a b := by
    show dot4 (σ (τ a)) (σ (τ b)) = dot4 a b
    rw [hσ, hτ]
  one_mem' a b := rfl
  inv_mem' {σ} hσ a b := by
    have h := hσ (σ⁻¹ a) (σ⁻¹ b)
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
    exact h.symm

theorem mem_orthogonalGroup {σ : Equiv.Perm Cls} :
    σ ∈ orthogonalGroup ↔ ∀ a b, dot4 (σ a) (σ b) = dot4 a b := Iff.rfl

namespace OrthogonalGroup

variable {σ : Equiv.Perm Cls} (hσ : σ ∈ orthogonalGroup)
include hσ

/-- The members of the group are additive. -/
theorem map_add (a b : Cls) : σ (a + b) = σ a + σ b := by
  refine eq_of_dot4 fun c => ?_
  obtain ⟨c, rfl⟩ := σ.surjective c
  rw [hσ, dot4_add_left, dot4_add_left, hσ, hσ]

theorem map_zero : σ 0 = 0 := by
  have h := map_add hσ 0 0
  rw [add_zero] at h
  have h2 : σ 0 + σ 0 = 0 := by
    funext i
    have : ∀ x : ZMod 2, x + x = 0 := by decide
    exact this _
  rw [← h] at h2
  exact h2

/-- The members of the group fix `1111`. -/
theorem map_top : σ top = top := by
  refine eq_top_of_dot4 fun a => ?_
  obtain ⟨a, rfl⟩ := σ.surjective a
  rw [hσ, hσ, dot4_top, dot4_self]

/-- The members of the group preserve the parity of the weight. -/
theorem weight_map (a : Cls) : weight (σ a) = weight a := by
  rw [← dot4_self, ← dot4_self, hσ]

/-- The members of the group are linear over `𝔽₂`. -/
theorem map_sum_smul (a : Cls) : σ a = ∑ i, a i • σ (unitVec i) := by
  let φ : Cls →+ Cls := ⟨⟨σ, map_zero hσ⟩, map_add hσ⟩
  have hφ : ∀ x, φ.toZModLinearMap 2 x = σ x := fun _ => rfl
  conv_lhs => rw [pi_eq_sum_univ a]
  rw [← hφ, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hφ]
  rfl

end OrthogonalGroup

/-- The transvection `a ↦ a + (a · 1111) 1111` belongs to the group. -/
theorem transvection_mem : transvection4_involutive.toPerm ∈ orthogonalGroup :=
  fun a b => dot4_transvection4 a b

/-! ### The order of the group -/

/-- The linear map with the images `f i` of the unit tuples. -/
def linMap (f : Fin 4 → Cls) (a : Cls) : Cls := ∑ i, a i • f i

/-- The tuples of odd weight. -/
def oddCls : List Cls := allCls.filter fun a => weight a = 1

/-- **The orthonormal bases of `𝔽₂⁴`**, as a list. -/
def orthonormalBases : List (Fin 4 → Cls) :=
  oddCls.flatMap fun a => (oddCls.filter fun b => dot4 a b = 0).flatMap fun b =>
    (oddCls.filter fun c => dot4 a c = 0 ∧ dot4 b c = 0).flatMap fun c =>
      (oddCls.filter fun d => dot4 a d = 0 ∧ dot4 b d = 0 ∧ dot4 c d = 0).map fun d => ![a, b, c, d]

theorem orthonormalBases_length : orthonormalBases.length = 48 := by decide +kernel

theorem orthonormalBases_nodup : orthonormalBases.Nodup := by decide +kernel

theorem orthonormal_of_mem (f : Fin 4 → Cls) (hf : f ∈ orthonormalBases) (i j : Fin 4) :
    dot4 (f i) (f j) = if i = j then 1 else 0 := by
  simp only [orthonormalBases, List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq,
    oddCls] at hf
  obtain ⟨a, ⟨-, ha⟩, b, ⟨⟨-, hb⟩, hab⟩, c, ⟨⟨-, hc⟩, hac, hbc⟩, d, ⟨⟨-, hd⟩, had, hbd, hcd⟩, rfl⟩ := hf
  rw [← dot4_self] at ha hb hc hd
  fin_cases i <;> fin_cases j <;>
    simp [ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd, dot4_comm b a, dot4_comm c a, dot4_comm d a,
      dot4_comm c b, dot4_comm d b, dot4_comm d c]

theorem dot4_sum_left (g : Fin 4 → Cls) (c : Cls) : dot4 (∑ i, g i) c = ∑ i, dot4 (g i) c := by
  simp only [dot4, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem dot4_smul_left (x : ZMod 2) (v c : Cls) : dot4 (x • v) c = x * dot4 v c := by
  simp only [dot4, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem linMap_orthonormalBases (f : Fin 4 → Cls) (hf : f ∈ orthonormalBases) (a b : Cls) :
    dot4 (linMap f a) (linMap f b) = dot4 a b := by
  have ho := orthonormal_of_mem f hf
  simp only [linMap, dot4_sum_left, dot4_smul_left]
  rw [dot4]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [dot4_comm, dot4_sum_left]
  simp only [dot4_smul_left, ho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

theorem dot4_unitVec_unitVec : ∀ i j : Fin 4, dot4 (unitVec i) (unitVec j) = if i = j then 1 else 0 := by
  decide +kernel

theorem mem_orthonormalBases {f : Fin 4 → Cls} (hf : ∀ i j, dot4 (f i) (f j) = if i = j then 1 else 0) :
    f ∈ orthonormalBases := by
  have hodd : ∀ i, f i ∈ oddCls := fun i => by
    simp only [oddCls, List.mem_filter, decide_eq_true_eq]
    exact ⟨mem_allCls _, by rw [← dot4_self, hf]; simp⟩
  have h0 : ∀ i j, i ≠ j → dot4 (f i) (f j) = 0 := fun i j hij => by rw [hf]; simp [hij]
  simp only [orthonormalBases, List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq]
  refine ⟨f 0, hodd 0, f 1, ⟨hodd 1, h0 0 1 (by decide)⟩, f 2, ⟨hodd 2, h0 0 2 (by decide),
    h0 1 2 (by decide)⟩, f 3, ⟨hodd 3, h0 0 3 (by decide), h0 1 3 (by decide), h0 2 3 (by decide)⟩, ?_⟩
  funext i
  fin_cases i <;> rfl

theorem linMap_injective {f : Fin 4 → Cls} (hf : f ∈ orthonormalBases) : Function.Injective (linMap f) :=
  fun a b h => eq_of_dot4 fun c => by
    rw [← linMap_orthonormalBases f hf a c, ← linMap_orthonormalBases f hf b c, h]

theorem linMap_unitVec (f : Fin 4 → Cls) (i : Fin 4) : linMap f (unitVec i) = f i := by
  simp [linMap, unitVec, ite_smul]

/-- The member of the group with the images `f i` of the unit tuples, for an orthonormal basis `f`. -/
def ofBasis (f : Fin 4 → Cls) (hf : f ∈ orthonormalBases) : Equiv.Perm Cls :=
  Equiv.ofBijective (linMap f) (Finite.injective_iff_bijective.1 (linMap_injective hf))

theorem ofBasis_mem (f : Fin 4 → Cls) (hf : f ∈ orthonormalBases) : ofBasis f hf ∈ orthogonalGroup :=
  linMap_orthonormalBases f hf

/-- **The members of the group correspond to the orthonormal bases**, by the images of the unit
tuples. -/
def basisEquiv : orthogonalGroup ≃ {f // f ∈ orthonormalBases} where
  toFun σ := ⟨fun i => σ.1 (unitVec i), mem_orthonormalBases fun i j => by
    rw [σ.2, dot4_unitVec_unitVec]⟩
  invFun f := ⟨ofBasis f.1 f.2, ofBasis_mem f.1 f.2⟩
  left_inv σ := by
    refine Subtype.ext (Equiv.ext fun a => ?_)
    show linMap _ a = σ.1 a
    rw [OrthogonalGroup.map_sum_smul σ.2 a]
    rfl
  right_inv f := Subtype.ext (funext fun i => linMap_unitVec f.1 i)

/-- **The group has order 48.** -/
theorem card_orthogonalGroup : Nat.card orthogonalGroup = 48 := by
  rw [Nat.card_congr (basisEquiv.trans (Equiv.subtypeEquivRight fun f => List.mem_toFinset.symm)),
    Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup orthonormalBases_nodup,
    orthonormalBases_length]

end SymPlGH.Paper.HadamardTwoCertificate
