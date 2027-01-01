module

public import SymPlGH.Paper.HadamardTwoCertificate.Group

/-!
# The 23 orbits of the group of order 48 on pairs of classes

The *type* of a class (`clsType`) is `0` for `0000`, `3` for `1111`, `1` for odd weight and `2` for
weight two: the four orbits of the group on `𝔽₂⁴`. The *label* of a pair `(a, b)` (`pairLabel`) is
the pair of types together with whether `a = b`, whether `a + b = 1111`, and `a · b`. The label is
unchanged by the group (`pairLabel_smul`), and two pairs with the same label lie in one orbit
(`exists_mem_orthogonalGroup_of_pairLabel`, checked through a table of members of the group, one for
each pair). There are 23 labels, so the group has 23 orbits on pairs (`card_orbits`), as counted in
the table of Section 43.4. The tensors at two terminals unchanged by the group (`invariantSpace`) are
the functions of the label, a space of dimension 23 (`finrank_invariantSpace`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.HadamardTwoCertificate

open SymPlGH.Paper Finset

/-- The class with the binary digits of `n`. -/
def clsOfNat (n : ℕ) : Cls := fun i => if Nat.testBit n i then 1 else 0

/-- The number with the binary digits of a class. -/
def clsCode (a : Cls) : ℕ := (a 0).val + 2 * (a 1).val + 4 * (a 2).val + 8 * (a 3).val

/-- **The type of a class**: `0` for `0000`, `3` for `1111`, `1` for odd weight, `2` otherwise. -/
def clsType (a : Cls) : Fin 4 := if a = 0 then 0 else if a = top then 3 else if weight a = 1 then 1 else 2

/-- The labels of pairs of classes. -/
abbrev PairLabel := Fin 4 × Fin 4 × Bool × Bool × ZMod 2

/-- **The label of a pair** `(a, b)` of classes: the two types, whether `a = b`, whether
`a + b = 1111`, and `a · b`. -/
def pairLabel (x : Fin 2 → Cls) : PairLabel :=
  (clsType (x 0), clsType (x 1), decide (x 0 = x 1), decide (x 0 + x 1 = top), dot4 (x 0) (x 1))

/-- One pair for each label. -/
def orbitReps : List (Fin 2 → Cls) :=
  [![![0,0,0,0], ![0,0,0,0]],
 ![![0,0,0,0], ![0,0,0,1]],
 ![![0,0,0,0], ![0,0,1,1]],
 ![![0,0,0,0], ![1,1,1,1]],
 ![![0,0,0,1], ![0,0,0,0]],
 ![![0,0,0,1], ![0,0,0,1]],
 ![![0,0,0,1], ![0,0,1,0]],
 ![![0,0,0,1], ![0,0,1,1]],
 ![![0,0,0,1], ![0,1,1,0]],
 ![![0,0,0,1], ![0,1,1,1]],
 ![![0,0,0,1], ![1,1,1,0]],
 ![![0,0,0,1], ![1,1,1,1]],
 ![![0,0,1,1], ![0,0,0,0]],
 ![![0,0,1,1], ![0,0,0,1]],
 ![![0,0,1,1], ![0,0,1,1]],
 ![![0,0,1,1], ![0,1,0,0]],
 ![![0,0,1,1], ![0,1,0,1]],
 ![![0,0,1,1], ![1,1,0,0]],
 ![![0,0,1,1], ![1,1,1,1]],
 ![![1,1,1,1], ![0,0,0,0]],
 ![![1,1,1,1], ![0,0,0,1]],
 ![![1,1,1,1], ![0,0,1,1]],
 ![![1,1,1,1], ![1,1,1,1]]]

/-- The chosen pair with a label. -/
def repOf (l : PairLabel) : Fin 2 → Cls := ((orbitReps.find? fun r => pairLabel r = l).getD 0)

/-- **The labels of the orbits.** -/
def orbitLabels : Finset PairLabel := (orbitReps.map pairLabel).toFinset

theorem card_orbitLabels : orbitLabels.card = 23 := by decide +kernel

theorem pairLabel_mem (x : Fin 2 → Cls) : pairLabel x ∈ orbitLabels := by
  revert x
  decide +kernel

theorem pairLabel_repOf (x : Fin 2 → Cls) : pairLabel (repOf (pairLabel x)) = pairLabel x := by
  revert x
  decide +kernel

theorem pairLabel_repOf_of_mem {l : PairLabel} (hl : l ∈ orbitLabels) : pairLabel (repOf l) = l := by
  simp only [orbitLabels, List.mem_toFinset, List.mem_map] at hl
  obtain ⟨r, -, rfl⟩ := hl
  exact pairLabel_repOf r

/-- For each pair `x`, the images of the unit tuples under a member of the group that carries the
chosen pair of the label of `x` to `x`. -/
def witnessTable : List ℕ :=
  [4680, 4680, 8520, 4680, 16680, 5160, 9240, 31710, 33060, 6180, 10260, 47070, 18450, 55230, 59325, 4680, 4680, 4680, 8520, 4680, 16680, 5160, 9240, 31710, 33060, 6180, 10260, 47070, 18450, 55230, 59325, 4680, 8520, 4680, 8520, 8520, 16920, 5160, 9240, 31725, 33300, 6180, 10260, 47085, 18465, 55230, 59325, 8520, 4680, 4680, 8520, 4680, 16680, 5160, 9240, 32235, 33060, 6180, 10260, 48615, 18450, 56955, 60795, 4680, 16680, 5160, 9240, 4680, 16680, 16680, 16920, 32235, 33810, 6210, 10305, 47070, 18450, 55275, 59355, 16680, 5160, 5160, 8520, 4680, 16680, 5160, 16920, 31725, 33090, 6210, 10260, 48765, 18450, 56295, 60285, 5160, 9240, 4680, 9240, 8520, 16920, 16680, 9240, 31710, 33345, 6180, 55230, 48510, 47070, 56190, 60375, 9240, 31710, 4680, 8520, 56955, 16680, 48765, 48510, 31710, 33060, 32445, 32190, 47070, 31710, 55230, 59325, 31710, 33060, 6180, 10260, 4740, 18450, 5250, 9345, 31710, 33060, 33060, 33300, 48615, 33810, 56295, 60375, 33060, 6180, 6180, 8580, 4740, 16770, 5250, 9240, 32445, 33060, 6180, 33300, 47085, 33810, 55275, 59325, 6180, 10260, 4740, 10260, 8580, 17025, 5160, 56190, 32190, 33300, 33060, 10260, 47070, 31710, 55230, 59355, 10260, 47070, 4740, 8580, 57015, 16680, 48765, 48510, 31710, 33060, 32445, 32190, 47070, 47070, 56190, 60285, 47070, 18450, 5250, 9345, 4680, 18450, 16770, 48510, 31710, 33810, 33090, 32190, 47070, 18450, 55230, 59325, 18450, 55230, 5250, 8520, 56955, 16770, 48855, 56190, 32190, 33090, 32475, 55230, 48510, 31710, 55230, 60795, 55230, 59325, 4680, 9345, 60795, 17025, 60285, 48615, 32445, 33345, 59325, 32235, 48765, 31725, 56955, 59325, 59325, 4680, 4680, 8520, 4680, 16680, 5160, 9240, 31710, 33060, 6180, 10260, 47070, 18450, 55230, 59325, 4680]

/-- The orthonormal basis of the table at a pair. -/
def witness (x : Fin 2 → Cls) : Fin 4 → Cls := fun j i =>
  if Nat.testBit (witnessTable.getD (clsCode (x 0) + 16 * clsCode (x 1)) 0) (4 * j + i) then 1 else 0

theorem witness_orthonormal : ∀ (x : Fin 2 → Cls) (i j : Fin 4),
    dot4 (witness x i) (witness x j) = if i = j then 1 else 0 := by
  decide +kernel

theorem witness_spec : ∀ x : Fin 2 → Cls, (fun k => linMap (witness x) (repOf (pairLabel x) k)) = x := by
  decide +kernel

/-- The member of the group that carries the chosen pair of the label of `x` to `x`. -/
def witnessPerm (x : Fin 2 → Cls) : Equiv.Perm Cls :=
  ofBasis (witness x) (mem_orthonormalBases (witness_orthonormal x))

theorem witnessPerm_mem (x : Fin 2 → Cls) : witnessPerm x ∈ orthogonalGroup := ofBasis_mem _ _

theorem witnessPerm_apply (x : Fin 2 → Cls) (k : Fin 2) :
    witnessPerm x (repOf (pairLabel x) k) = x k :=
  congrFun (witness_spec x) k

/-- **The label is unchanged by the group.** -/
theorem pairLabel_perm {σ : Equiv.Perm Cls} (hσ : σ ∈ orthogonalGroup) (x : Fin 2 → Cls) :
    pairLabel (fun k => σ (x k)) = pairLabel x := by
  have htype : ∀ a, clsType (σ a) = clsType a := fun a => by
    have h0 : σ a = 0 ↔ a = 0 := ⟨fun h => σ.injective (h.trans (OrthogonalGroup.map_zero hσ).symm),
      fun h => h ▸ OrthogonalGroup.map_zero hσ⟩
    have h3 : σ a = top ↔ a = top := ⟨fun h => σ.injective (h.trans (OrthogonalGroup.map_top hσ).symm),
      fun h => h ▸ OrthogonalGroup.map_top hσ⟩
    simp only [clsType, h0, h3, OrthogonalGroup.weight_map hσ]
  have hsum : σ (x 0) + σ (x 1) = top ↔ x 0 + x 1 = top := by
    rw [← OrthogonalGroup.map_add hσ]
    exact ⟨fun h => σ.injective (h.trans (OrthogonalGroup.map_top hσ).symm),
      fun h => h ▸ OrthogonalGroup.map_top hσ⟩
  simp only [pairLabel, htype, σ.apply_eq_iff_eq, hsum, hσ (x 0) (x 1)]

/-- **Two pairs with the same label lie in one orbit of the group.** -/
theorem exists_mem_orthogonalGroup_of_pairLabel {x y : Fin 2 → Cls} (h : pairLabel x = pairLabel y) :
    ∃ σ ∈ orthogonalGroup, (fun k => σ (x k)) = y := by
  refine ⟨witnessPerm y * (witnessPerm x)⁻¹, orthogonalGroup.mul_mem (witnessPerm_mem y)
    (orthogonalGroup.inv_mem (witnessPerm_mem x)), funext fun k => ?_⟩
  have hx : (witnessPerm x)⁻¹ (x k) = repOf (pairLabel x) k := by
    rw [Equiv.Perm.inv_eq_iff_eq, witnessPerm_apply]
  rw [Equiv.Perm.mul_apply, hx, h, witnessPerm_apply]

theorem pairLabel_eq_iff (x y : Fin 2 → Cls) :
    pairLabel x = pairLabel y ↔ ∃ σ ∈ orthogonalGroup, (fun k => σ (x k)) = y := by
  refine ⟨fun h => exists_mem_orthogonalGroup_of_pairLabel h, ?_⟩
  rintro ⟨σ, hσ, rfl⟩
  exact (pairLabel_perm hσ x).symm

/-! ### The number of orbits -/

/-- **The group of order 48 has 23 orbits on pairs of classes.** -/
theorem card_orbits : Nat.card (MulAction.orbitRel.Quotient orthogonalGroup (Fin 2 → Cls)) = 23 := by
  have hsmul : ∀ (σ : orthogonalGroup) (x : Fin 2 → Cls), σ • x = fun k => σ.1 (x k) := fun _ _ => rfl
  let F : MulAction.orbitRel.Quotient orthogonalGroup (Fin 2 → Cls) → orbitLabels :=
    Quotient.lift (fun x => ⟨pairLabel x, pairLabel_mem x⟩) fun x y hxy => by
      obtain ⟨σ, rfl⟩ := hxy
      exact Subtype.ext (show pairLabel (σ • y) = pairLabel y by rw [hsmul]; exact pairLabel_perm σ.2 y)
  have hF : Function.Bijective F := by
    refine ⟨fun p q hpq => ?_, fun l => ⟨Quotient.mk _ (repOf l.1), Subtype.ext
      (pairLabel_repOf_of_mem l.2)⟩⟩
    induction p using Quotient.inductionOn
    induction q using Quotient.inductionOn
    rename_i x y
    obtain ⟨σ, hσ, hσy⟩ := exists_mem_orthogonalGroup_of_pairLabel (congrArg Subtype.val hpq)
    exact Quotient.sound ⟨⟨σ, hσ⟩⁻¹, by
      rw [← hσy]
      funext k
      show σ⁻¹ (σ (x k)) = x k
      simp⟩
  rw [Nat.card_eq_of_bijective F hF, Nat.card_eq_fintype_card, Fintype.card_coe, card_orbitLabels]

/-! ### The tensors unchanged by the group -/

variable (K : Type) [Field K]

/-- **The tensors at two terminals unchanged by the group**, applied at both legs. -/
def invariantSpace : Submodule K ((Fin 2 → Cls) → K) where
  carrier := {T | ∀ σ ∈ orthogonalGroup, ∀ x, T (fun k => σ (x k)) = T x}
  add_mem' {T U} hT hU σ hσ x := by simp only [Pi.add_apply, hT σ hσ, hU σ hσ]
  zero_mem' _ _ _ := rfl
  smul_mem' c T hT σ hσ x := by simp only [Pi.smul_apply, hT σ hσ]

variable {K}

theorem mem_invariantSpace {T : (Fin 2 → Cls) → K} :
    T ∈ invariantSpace K ↔ ∀ σ ∈ orthogonalGroup, ∀ x, T (fun k => σ (x k)) = T x := Iff.rfl

/-- An invariant tensor is a function of the label. -/
theorem eq_of_mem_invariantSpace {T : (Fin 2 → Cls) → K} (hT : T ∈ invariantSpace K) (x : Fin 2 → Cls) :
    T x = T (repOf (pairLabel x)) := by
  conv_lhs => rw [← witness_spec x]
  exact hT _ (witnessPerm_mem x) _

variable (K) in
/-- The invariant tensors are the functions on the 23 labels. -/
def invariantEquiv : invariantSpace K ≃ₗ[K] (orbitLabels → K) where
  toFun T l := T.1 (repOf l.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g := ⟨fun x => g ⟨pairLabel x, pairLabel_mem x⟩, fun σ hσ x => by
    simp only [pairLabel_perm hσ x]⟩
  left_inv T := Subtype.ext (funext fun x => (eq_of_mem_invariantSpace T.2 x).symm)
  right_inv g := funext fun l => congrArg g (Subtype.ext (pairLabel_repOf_of_mem l.2))

variable (K) in
/-- **The invariant tensors at two terminals form a space of dimension 23.** -/
theorem finrank_invariantSpace : Module.finrank K (invariantSpace K) = 23 := by
  rw [(invariantEquiv K).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
    card_orbitLabels]

end SymPlGH.Paper.HadamardTwoCertificate
