module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreReadings
public import SymPlGH.Evaluation.Ordinary.Record.FibreMatrix
public import SymPlGH.Evaluation.Ordinary.Record.Physical

/-!
# The passage of code legs past words of letters at the opened points

See Section 17.

For a word of letters `w` (the right-nested word of a list, `ofList`) there is a ray-realized passage
of the code past `w` (`cross_code_word`) and of `κ^m` past `w` (`cross_kWord_word`): at the opened
points they are literal, `J (p_a ⊗ η) ↦ J (η ⊗ p_c)` for every vector `η` of the fibre of `w` at
`(a, c)`, the opened point moving from the left label `a` to the right label `c`. The proof is by the
passage past one letter (`CrossKYLiteral`) and the coherence of `J`; a vector of a tensor word is a
combination of joined vectors (`exists_J_combination`).

Also: the opened points of `κ^m` are orthonormal (`ptW_kWord_orthonormal`), and a vector of the fibre
of `κ ⊗ X` at `(a, c)` is the sum over the opened points `i` at `a` of the joined vectors of `pv a i`
with its component along `pv a i` (`codeLeft_expand`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Ordinary
  SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker BigOperators

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {D : ℕ}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-! ## Inverses, inner products and joined vectors -/

/-- **A map with a left inverse**: the inverse sends the image back. -/
theorem map_inv_mulVec {X Y : Word (Option ι)} (f : F.homSpan X Y) (g : F.homSpan Y X)
    (hgf : g.1 * f.1 = 1) (a c : J₀) (v : Φ.Idx X a c → ℂ) :
    Φ.map g a c *ᵥ (Φ.map f a c *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, ← Φ.map_comp f g a c, map_congr' hgf _ (F.one_mem X) a c, Φ.map_one,
    Matrix.one_mulVec]

/-- The inner product is preserved by `J`. -/
theorem J_inner (X Y : Word (Option ι)) (a c : J₀) (u v : (Σ b : J₀, Φ.Idx X a b × Φ.Idx Y b c) → ℂ) :
    ∑ k, star ((Φ.J X Y a c *ᵥ u) k) * (Φ.J X Y a c *ᵥ v) k = ∑ r, star (u r) * v r := by
  have h := (Φ.j_unitary X Y a c).1
  change star (Φ.J X Y a c *ᵥ u) ⬝ᵥ (Φ.J X Y a c *ᵥ v) = star u ⬝ᵥ v
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

/-- The inner product of two joined vectors at the same middle label. -/
theorem relTensorVec_inner {X Y : Word (Option ι)} {a c : J₀} (b : J₀) (p p' : Φ.Idx X a b → ℂ)
    (q q' : Φ.Idx Y b c → ℂ) :
    ∑ r, star (relTensorVec (I₁ := fun m => Φ.Idx X a m) (I₂ := fun m => Φ.Idx Y m c) b p q r) *
        relTensorVec (I₁ := fun m => Φ.Idx X a m) (I₂ := fun m => Φ.Idx Y m c) b p' q' r =
      (∑ k, star (p k) * p' k) * ∑ k, star (q k) * q' k := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single b]
  · rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    simp only [relTensorVec, dite_true, star_mul']
    ring
  · intro b' _ hb
    refine Finset.sum_eq_zero fun r _ => ?_
    simp only [relTensorVec, hb, dite_false, star_zero, zero_mul]
  · simp

variable {C : CodeFibre Φ D}

/-- **The opened points of `κ^m` are orthonormal.** -/
theorem ptW_kWord_orthonormal (x : J₀) : ∀ (m : ℕ) (i j : PIdx D (kWord (ι := ι) m)),
    ∑ k, star (ptW C (kWord m) x i k) * ptW C (kWord m) x j k = if i = j then 1 else 0
  | 0, i, j => by
    have hsub : Subsingleton (Φ.Idx (.empty : Word (Option ι)) x x) := by
      rw [← Fintype.card_le_one_iff_subsingleton, Φ.unit_dim]
      simp
    show ∑ k, star ((Pi.single (Φ.unitPt x) 1 : Φ.Idx .empty x x → ℂ) k) *
      (Pi.single (Φ.unitPt x) 1 : Φ.Idx .empty x x → ℂ) k = if i = j then 1 else 0
    rw [Fintype.sum_eq_single (Φ.unitPt x) (fun y hy => absurd (Subsingleton.elim y _) hy)]
    have hij : i = j := rfl
    simp [hij]
  | m + 1, ⟨i₁, i₂⟩, ⟨j₁, j₂⟩ => by
    show ∑ k, star ((Φ.J codeLetter (kWord m) x x *ᵥ relTensorVec (I₁ := fun b => Φ.Idx codeLetter x b)
      (I₂ := fun b => Φ.Idx (kWord m) b x) x (C.pv x i₁) (ptW C (kWord m) x i₂)) k) *
        (Φ.J codeLetter (kWord m) x x *ᵥ relTensorVec (I₁ := fun b => Φ.Idx codeLetter x b)
          (I₂ := fun b => Φ.Idx (kWord m) b x) x (C.pv x j₁) (ptW C (kWord m) x j₂)) k = _
    rw [J_inner, relTensorVec_inner, C.pv_orthonormal, ptW_kWord_orthonormal x m i₂ j₂]
    by_cases h1 : i₁ = j₁
    · by_cases h2 : i₂ = j₂
      · subst h1 h2; simp only [ite_true, mul_one]; split_ifs with h <;> first | rfl | exact absurd rfl h
      · have hne : ((i₁, i₂) : PIdx D (kWord (ι := ι) (m + 1))) ≠ (j₁, j₂) := fun h => h2 (congrArg Prod.snd h)
        simp only [h2, ite_false, mul_zero]; split_ifs with h <;> first | rfl | exact absurd h hne
    · have hne : ((i₁, i₂) : PIdx D (kWord (ι := ι) (m + 1))) ≠ (j₁, j₂) := fun h => h1 (congrArg Prod.fst h)
      simp only [h1, ite_false, zero_mul]; split_ifs with h <;> first | rfl | exact absurd h hne

/-- The component of a vector of the fibre of `κ ⊗ X` along the opened point `i`. -/
def codeComp {X : Word (Option ι)} (C : CodeFibre Φ D) (a c : J₀) (i : Fin D)
    (v : Φ.Idx (.tensor codeLetter X) a c → ℂ) : Φ.Idx X a c → ℂ :=
  fun k => ∑ k₁, star (C.pv a i k₁) * ((Φ.J codeLetter X a c)ᴴ *ᵥ v) ⟨a, (k₁, k)⟩

/-- **A vector of the fibre of `κ ⊗ X` is the sum of the joined opened points with its components.** -/
theorem codeLeft_expand {X : Word (Option ι)} (a c : J₀) (v : Φ.Idx (.tensor codeLetter X) a c → ℂ) :
    v = ∑ i, Φ.J codeLetter X a c *ᵥ relTensorVec (I₁ := fun m => Φ.Idx codeLetter a m)
      (I₂ := fun m => Φ.Idx X m c) a (C.pv a i) (codeComp C a c i v) := by
  have hv : v = Φ.J codeLetter X a c *ᵥ ((Φ.J codeLetter X a c)ᴴ *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, (Φ.j_unitary _ _ a c).2, Matrix.one_mulVec]
  conv_lhs => rw [hv]
  rw [← Matrix.mulVec_sum]
  congr 1
  funext ⟨b, k₁, k₂⟩
  rw [Finset.sum_apply]
  by_cases hb : b = a
  · subst hb
    simp only [relTensorVec, dite_true, codeComp]
    have hc := congrFun (pv_complete (C := C) b (Pi.single k₁ 1)) k₁
    simp only [Pi.single_eq_same, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hc
    have hc' : ∀ k', (∑ i, C.pv b i k₁ * star (C.pv b i k')) = if k' = k₁ then 1 else 0 := by
      intro k'
      have := congrFun (pv_complete (C := C) b (Pi.single k' 1)) k₁
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at this
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
      rw [show (∑ i, C.pv b i k₁ * star (C.pv b i k')) = ∑ i, star (C.pv b i k') * C.pv b i k₁ from
        Finset.sum_congr rfl fun _ _ => mul_comm _ _, ← this]
      exact if_congr eq_comm rfl rfl
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ k' : Φ.Idx codeLetter b b, ∑ i, C.pv b i k₁ * (star (C.pv b i k') *
        ((Φ.J codeLetter X b c)ᴴ *ᵥ v) ⟨b, (k', k₂)⟩) =
        (if k' = k₁ then 1 else 0) * ((Φ.J codeLetter X b c)ᴴ *ᵥ v) ⟨b, (k', k₂)⟩ := by
      intro k'
      rw [← hc' k', Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · exact ((C.neutral a b fun h => hb h.symm).false k₁).elim


/-! ## Coherence on joined vectors -/

/-- The inverse associator on joined vectors. -/
theorem assoc_symm_mulVec (X Y Z : Word (Option ι)) (a b c d : J₀) (x : Φ.Idx X a b → ℂ)
    (y : Φ.Idx Y b c → ℂ) (z : Φ.Idx Z c d → ℂ) :
    Φ.map ⟨ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)).symm,
        mem_assoc_symm X Y Z⟩ a d *ᵥ
      (Φ.J X (.tensor Y Z) a d *ᵥ relTensorVec (I₁ := fun m => Φ.Idx X a m) (I₂ := fun m => Φ.Idx (.tensor Y Z) m d)
        b x (Φ.J Y Z b d *ᵥ relTensorVec (I₁ := fun m => Φ.Idx Y b m) (I₂ := fun m => Φ.Idx Z m d) c y z)) =
      Φ.J (.tensor X Y) Z a d *ᵥ relTensorVec (I₁ := fun m => Φ.Idx (.tensor X Y) a m) (I₂ := fun m => Φ.Idx Z m d)
        c (Φ.J X Y a c *ᵥ relTensorVec (I₁ := fun m => Φ.Idx X a m) (I₂ := fun m => Φ.Idx Y m c) b x y) z := by
  rw [← Φ.J_assoc X Y Z a b c d x y z]
  exact map_inv_mulVec ⟨_, F.read_mem (.assoc X Y Z)⟩ ⟨_, mem_assoc_symm X Y Z⟩
    (ofEquiv_symm_mul_self' _) a d _

/-- A map tensored with the identity on the right, on joined vectors. -/
theorem kron_one_mulVec {X X' Y : Word (Option ι)} (f : F.homSpan X X') (a b c : J₀) (x : Φ.Idx X a b → ℂ)
    (y : Φ.Idx Y b c → ℂ) :
    Φ.map ⟨f.1 ⊗ₖ (1 : Mat F.dim Y Y), F.tensor_mem f.2 (F.one_mem Y)⟩ a c *ᵥ
      (Φ.J X Y a c *ᵥ relTensorVec (I₁ := fun m => Φ.Idx X a m) (I₂ := fun m => Φ.Idx Y m c) b x y) =
      Φ.J X' Y a c *ᵥ relTensorVec (I₁ := fun m => Φ.Idx X' a m) (I₂ := fun m => Φ.Idx Y m c) b
        (Φ.map f a b *ᵥ x) y := by
  have e := Φ.j_natural f ⟨1, F.one_mem Y⟩ a c b x y
  rw [Φ.map_one, Matrix.one_mulVec] at e
  exact e

/-- The identity tensored with a map on the right, on joined vectors. -/
theorem one_kron_mulVec {X Y Y' : Word (Option ι)} (g : F.homSpan Y Y') (a b c : J₀) (x : Φ.Idx X a b → ℂ)
    (y : Φ.Idx Y b c → ℂ) :
    Φ.map ⟨(1 : Mat F.dim X X) ⊗ₖ g.1, F.tensor_mem (F.one_mem X) g.2⟩ a c *ᵥ
      (Φ.J X Y a c *ᵥ relTensorVec (I₁ := fun m => Φ.Idx X a m) (I₂ := fun m => Φ.Idx Y m c) b x y) =
      Φ.J X Y' a c *ᵥ relTensorVec (I₁ := fun m => Φ.Idx X a m) (I₂ := fun m => Φ.Idx Y' m c) b x
        (Φ.map g b c *ᵥ y) := by
  have e := Φ.j_natural ⟨1, F.one_mem X⟩ g a c b x y
  rw [Φ.map_one, Matrix.one_mulVec] at e
  exact e

/-- **A vector of a tensor word is a combination of joined vectors.** -/
theorem J_combination (X Y : Word (Option ι)) (a c : J₀) (v : Φ.Idx (.tensor X Y) a c → ℂ) :
    v = ∑ r : (Σ b : J₀, Φ.Idx X a b × Φ.Idx Y b c), ((Φ.J X Y a c)ᴴ *ᵥ v) r •
      (Φ.J X Y a c *ᵥ relTensorVec (I₁ := fun m => Φ.Idx X a m) (I₂ := fun m => Φ.Idx Y m c) r.1
        (Pi.single r.2.1 1) (Pi.single r.2.2 1)) := by
  have hv : v = Φ.J X Y a c *ᵥ ((Φ.J X Y a c)ᴴ *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, (Φ.j_unitary _ _ a c).2, Matrix.one_mulVec]
  conv_lhs => rw [hv]
  simp only [← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
  congr 1
  funext r'
  rw [Finset.sum_apply, Finset.sum_eq_single r']
  · obtain ⟨b, y, z⟩ := r'
    rw [relTensorVec_single Φ b y z]
    simp
  · intro r _ hr
    obtain ⟨b, y, z⟩ := r
    rw [relTensorVec_single Φ b y z]
    simp [Ne.symm hr]
  · simp

/-! ## Passages -/

variable (C) in
/-- **A literal passage of the code past a word**: at every pair of labels it sends the joined vector
of an opened point at the left label and any vector of the word to the joined vector of that vector
and the same opened point at the right label. -/
def Passage {W : Word (Option ι)} (M : Mat F.dim (.tensor codeLetter W) (.tensor W codeLetter))
    (hM : M ∈ F.homSpan _ _) : Prop :=
  ∀ (a c : J₀) (i : Fin D) (η : Φ.Idx W a c → ℂ),
    Φ.map ⟨M, hM⟩ a c *ᵥ (Φ.J codeLetter W a c *ᵥ
        relTensorVec (I₁ := fun m => Φ.Idx codeLetter a m) (I₂ := fun m => Φ.Idx W m c) a (C.pv a i) η) =
      Φ.J W codeLetter a c *ᵥ
        relTensorVec (I₁ := fun m => Φ.Idx W a m) (I₂ := fun m => Φ.Idx codeLetter m c) c η (C.pv c i)


/-- The right unitor lies in the span. -/
theorem mem_unitR' (X : Word (Option ι)) :
    (ofEquiv (Equiv.prodUnique (Index F.dim X) Unit) : Mat F.dim (.tensor X .empty) X) ∈ F.homSpan _ _ :=
  F.read_mem (.unitR X)

/-- The left unitor lies in the span. -/
theorem mem_unitL' (X : Word (Option ι)) :
    (ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit) : Mat F.dim (.tensor .empty X) X) ∈ F.homSpan _ _ :=
  F.read_mem (.unitL X)

/-- The associator lies in the span. -/
theorem mem_assoc' (X Y Z : Word (Option ι)) :
    (ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)) :
      Mat F.dim (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z))) ∈ F.homSpan _ _ :=
  F.read_mem (.assoc X Y Z)

/-- The fibre map of a product applied to a vector. -/
theorem map_mul_mulVec {X Y Z : Word (Option ι)} {M : Mat F.dim X Y} {N : Mat F.dim Y Z}
    (hM : M ∈ F.homSpan X Y) (hN : N ∈ F.homSpan Y Z) (h : N * M ∈ F.homSpan X Z) (a c : J₀)
    (v : Φ.Idx X a c → ℂ) :
    Φ.map ⟨N * M, h⟩ a c *ᵥ v = Φ.map ⟨N, hN⟩ a c *ᵥ (Φ.map ⟨M, hM⟩ a c *ᵥ v) := by
  rw [Matrix.mulVec_mulVec]
  exact congrArg (· *ᵥ v) (Φ.map_comp ⟨M, hM⟩ ⟨N, hN⟩ a c)

/-- The unit word has no vectors off the diagonal of the labels. -/
theorem empty_isEmpty {a c : J₀} (h : a ≠ c) : IsEmpty (Φ.Idx (.empty : Word (Option ι)) a c) := by
  rw [← Fintype.card_eq_zero_iff, Φ.unit_dim]
  simp [h]

/-- The relative tensor with an empty-word vector on the right between distinct labels vanishes. -/
theorem relTensorVec_empty_right {X : Word (Option ι)} {a c : J₀} (h : a ≠ c) (x : Φ.Idx X a a → ℂ)
    (η : Φ.Idx (.empty : Word (Option ι)) a c → ℂ) :
    relTensorVec (I₁ := fun m => Φ.Idx X a m) (I₂ := fun m => Φ.Idx (.empty : Word (Option ι)) m c) a x η = 0 := by
  funext ⟨m, k₁, k₂⟩
  simp only [relTensorVec, Pi.zero_apply]
  split_ifs with hm
  · subst hm; exact ((empty_isEmpty h).false k₂).elim
  · rfl

/-- The relative tensor with an empty-word vector between distinct labels vanishes. -/
theorem relTensorVec_empty_left {X : Word (Option ι)} {a c : J₀} (h : a ≠ c)
    (η : Φ.Idx (.empty : Word (Option ι)) a c → ℂ) (x : Φ.Idx X c c → ℂ) :
    relTensorVec (I₁ := fun m => Φ.Idx (.empty : Word (Option ι)) a m) (I₂ := fun m => Φ.Idx X m c) c η x = 0 := by
  funext ⟨m, k₁, k₂⟩
  simp only [relTensorVec, Pi.zero_apply]
  split_ifs with hm
  · subst hm; exact ((empty_isEmpty h).false k₁).elim
  · rfl

/-- The inverse left unitor on a vector. -/
theorem unitL_symm_mulVec (X : Word (Option ι)) (a c : J₀) (v : Φ.Idx X a c → ℂ) :
    Φ.map ⟨ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit).symm, mem_unitL_symm X⟩ a c *ᵥ v =
      Φ.J .empty X a c *ᵥ relTensorVec (I₁ := fun m => Φ.Idx (.empty : Word (Option ι)) a m)
        (I₂ := fun m => Φ.Idx X m c) a (Pi.single (Φ.unitPt a) 1) v := by
  conv_lhs => rw [← Φ.J_unitL X a c v]
  exact map_inv_mulVec ⟨_, F.read_mem (.unitL X)⟩ ⟨_, mem_unitL_symm X⟩ (ofEquiv_symm_mul_self' _) a c _

/-- The inverse right unitor on a vector. -/
theorem unitR_symm_mulVec (X : Word (Option ι)) (a c : J₀) (v : Φ.Idx X a c → ℂ) :
    Φ.map ⟨ofEquiv (Equiv.prodUnique (Index F.dim X) Unit).symm, mem_unitR_symm X⟩ a c *ᵥ v =
      Φ.J X .empty a c *ᵥ relTensorVec (I₁ := fun m => Φ.Idx X a m)
        (I₂ := fun m => Φ.Idx (.empty : Word (Option ι)) m c) c v (Pi.single (Φ.unitPt c) 1) := by
  conv_lhs => rw [← Φ.J_unitR X a c v]
  exact map_inv_mulVec ⟨_, F.read_mem (.unitR X)⟩ ⟨_, mem_unitR_symm X⟩ (ofEquiv_symm_mul_self' _) a c _

/-- The passage of the code past the empty word. -/
def passNil : Mat F.dim (.tensor codeLetter (.empty : Word (Option ι))) (.tensor .empty codeLetter) :=
  ofEquiv (Equiv.uniqueProd (Index F.dim (codeLetter : Word (Option ι))) Unit).symm *
    ofEquiv (Equiv.prodUnique (Index F.dim (codeLetter : Word (Option ι))) Unit)

/-- The passage past the empty word is real. -/
theorem passNil_real : RReal (passNil (F := F)) :=
  (RReal.of_diagram (.unitR codeLetter)).comp
    ((RReal.of_diagram (.adjoint (.unitL codeLetter))).congr (ofEquiv_adj _))

/-- The code legs pass the empty word. -/
theorem passage_nil : Passage C (passNil (F := F)) passNil_real.mem := by
  intro a c i η
  unfold passNil
  rw [map_mul_mulVec (mem_unitR' codeLetter) (mem_unitL_symm codeLetter)]
  by_cases hac : a = c
  · subst hac
    rw [unitVec_eq a η, relTensorVec_smul_right', Matrix.mulVec_smul, Matrix.mulVec_smul, Φ.J_unitR,
      relTensorVec_smul_left', Matrix.mulVec_smul, unitL_symm_mulVec, Matrix.mulVec_smul]
  · rw [relTensorVec_empty_right hac, relTensorVec_empty_left hac, Matrix.mulVec_zero, Matrix.mulVec_zero,
      Matrix.mulVec_zero, Matrix.mulVec_zero]


/-- The fibre map of a fivefold product applied to a vector. -/
theorem map_mul5_mulVec {X₀ X₁ X₂ X₃ X₄ X₅ : Word (Option ι)} {A₁ : Mat F.dim X₀ X₁} {A₂ : Mat F.dim X₁ X₂}
    {A₃ : Mat F.dim X₂ X₃} {A₄ : Mat F.dim X₃ X₄} {A₅ : Mat F.dim X₄ X₅}
    (h₁ : A₁ ∈ F.homSpan _ _) (h₂ : A₂ ∈ F.homSpan _ _) (h₃ : A₃ ∈ F.homSpan _ _) (h₄ : A₄ ∈ F.homSpan _ _)
    (h₅ : A₅ ∈ F.homSpan _ _) (h : A₅ * (A₄ * (A₃ * (A₂ * A₁))) ∈ F.homSpan X₀ X₅) (a c : J₀)
    (v : Φ.Idx X₀ a c → ℂ) :
    Φ.map ⟨A₅ * (A₄ * (A₃ * (A₂ * A₁))), h⟩ a c *ᵥ v =
      Φ.map ⟨A₅, h₅⟩ a c *ᵥ (Φ.map ⟨A₄, h₄⟩ a c *ᵥ (Φ.map ⟨A₃, h₃⟩ a c *ᵥ
        (Φ.map ⟨A₂, h₂⟩ a c *ᵥ (Φ.map ⟨A₁, h₁⟩ a c *ᵥ v)))) := by
  have g₂ := F.comp_mem h₁ h₂
  have g₃ := F.comp_mem g₂ h₃
  have g₄ := F.comp_mem g₃ h₄
  rw [map_mul_mulVec g₄ h₅, map_mul_mulVec g₃ h₄, map_mul_mulVec g₂ h₃, map_mul_mulVec h₁ h₂]

/-- The passage of the code past a letter followed by a word. -/
def passCons (O : CodeOps F) (y : ι) {Wr : Word (Option ι)}
    (Mw : Mat F.dim (.tensor codeLetter Wr) (.tensor Wr codeLetter)) :
    Mat F.dim (.tensor codeLetter (.tensor (.letter (some y)) Wr)) (.tensor (.tensor (.letter (some y)) Wr) codeLetter) :=
  ofEquiv (Equiv.prodAssoc (Index F.dim (.letter (some y))) (Index F.dim Wr) (Index F.dim codeLetter)).symm *
    (((1 : Mat F.dim (.letter (some y)) (.letter (some y))) ⊗ₖ Mw) *
      (ofEquiv (Equiv.prodAssoc (Index F.dim (.letter (some y))) (Index F.dim codeLetter) (Index F.dim Wr)) *
        ((O.crossKY y ⊗ₖ (1 : Mat F.dim Wr Wr)) *
          ofEquiv (Equiv.prodAssoc (Index F.dim codeLetter) (Index F.dim (.letter (some y))) (Index F.dim Wr)).symm)))

/-- The associator is real. -/
theorem rreal_assoc (X Y Z : Word (Option ι)) :
    RReal (ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)) :
      Mat F.dim (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z))) :=
  RReal.of_diagram (.assoc X Y Z)

/-- The inverse associator is real. -/
theorem rreal_assoc_symm (X Y Z : Word (Option ι)) :
    RReal (ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)).symm :
      Mat F.dim (.tensor X (.tensor Y Z)) (.tensor (.tensor X Y) Z)) :=
  (RReal.of_diagram (.adjoint (.assoc X Y Z))).congr
    (ofEquiv_adj (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)))

/-- The passage past `y :: W` is real when that past `W` is. -/
theorem passCons_real {O : CodeOps F} (y : ι) {Wr : Word (Option ι)}
    {Mw : Mat F.dim (.tensor codeLetter Wr) (.tensor Wr codeLetter)} (hw : RReal Mw) :
    RReal (passCons O y Mw) :=
  (((((rreal_assoc_symm codeLetter (.letter (some y)) Wr).comp
    ((O.crossKY_real y).kron (RReal.one Wr))).comp (rreal_assoc _ _ _)).comp
      ((RReal.one _).kron hw)).comp (rreal_assoc_symm _ _ _))

/-- The code legs pass `y :: W` when they pass `W` and the letter `y`. -/
theorem passage_cons {O : CodeOps F} (hO : OpsLiteral C O) (y : ι) {Wr : Word (Option ι)}
    {Mw : Mat F.dim (.tensor codeLetter Wr) (.tensor Wr codeLetter)} (hw : RReal Mw)
    (hpass : Passage C Mw hw.mem) : Passage C (passCons O y Mw) (passCons_real y hw).mem := by
  intro a c i η
  have key : ∀ (b : J₀) (η₁ : Φ.Idx (.letter (some y)) a b → ℂ) (η₂ : Φ.Idx Wr b c → ℂ),
      Φ.map ⟨passCons O y Mw, (passCons_real y hw).mem⟩ a c *ᵥ
        (Φ.J codeLetter (.tensor (.letter (some y)) Wr) a c *ᵥ relTensorVec
          (I₁ := fun m => Φ.Idx codeLetter a m) (I₂ := fun m => Φ.Idx (.tensor (.letter (some y)) Wr) m c) a
          (C.pv a i) (Φ.J (.letter (some y)) Wr a c *ᵥ relTensorVec (I₁ := fun m => Φ.Idx (.letter (some y)) a m)
            (I₂ := fun m => Φ.Idx Wr m c) b η₁ η₂)) =
      Φ.J (.tensor (.letter (some y)) Wr) codeLetter a c *ᵥ relTensorVec
        (I₁ := fun m => Φ.Idx (.tensor (.letter (some y)) Wr) a m) (I₂ := fun m => Φ.Idx codeLetter m c) c
        (Φ.J (.letter (some y)) Wr a c *ᵥ relTensorVec (I₁ := fun m => Φ.Idx (.letter (some y)) a m)
          (I₂ := fun m => Φ.Idx Wr m c) b η₁ η₂) (C.pv c i) := by
    intro b η₁ η₂
    unfold passCons
    rw [map_mul5_mulVec (mem_assoc_symm _ _ _) (F.tensor_mem (O.crossKY_real y).mem (F.one_mem Wr))
      (mem_assoc' _ _ _) (F.tensor_mem (F.one_mem _) hw.mem) (mem_assoc_symm _ _ _)]
    rw [assoc_symm_mulVec codeLetter (.letter (some y)) Wr a a b c (C.pv a i) η₁ η₂]
    have hk := hO.crossKY y a b i η₁
    simp only [CodeOps.crossKYH] at hk
    rw [kron_one_mulVec ⟨O.crossKY y, (O.crossKY_real y).mem⟩ a b c, hk]
    rw [Φ.J_assoc (.letter (some y)) codeLetter Wr a b b c η₁ (C.pv b i) η₂]
    rw [one_kron_mulVec ⟨Mw, hw.mem⟩ a b c η₁, hpass b c i η₂]
    rw [assoc_symm_mulVec (.letter (some y)) Wr codeLetter a b c c η₁ η₂ (C.pv c i)]
  rw [J_combination (.letter (some y)) Wr a c η]
  simp only [relTensorVec_sum_right', relTensorVec_sum_left', relTensorVec_smul_right',
    relTensorVec_smul_left', Matrix.mulVec_sum, Matrix.mulVec_smul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [key r.1 (Pi.single r.2.1 1) (Pi.single r.2.2 1)]


/-- **The literal passage of the code past a word of letters.** -/
theorem passage_ofList {O : CodeOps F} (hO : OpsLiteral C O) {n : ℕ} (σ' : Fin n → ι) :
    ∀ w : List (Fin n), ∃ (M : Mat F.dim (.tensor codeLetter (ofList (fun x => some (σ' x)) w))
      (.tensor (ofList (fun x => some (σ' x)) w) codeLetter)) (hM : RReal M), Passage C M hM.mem
  | [] => ⟨passNil, passNil_real, passage_nil⟩
  | y :: w => by
    obtain ⟨Mw, hw, hp⟩ := passage_ofList hO σ' w
    exact ⟨passCons O (σ' y) Mw, passCons_real _ hw, passage_cons hO _ hw hp⟩

variable (C) in
/-- **A literal passage of `κ^m` past a word** at the opened points. -/
def PassageK {W : Word (Option ι)} (m : ℕ) (M : Mat F.dim (.tensor (kWord m) W) (.tensor W (kWord m)))
    (hM : M ∈ F.homSpan _ _) : Prop :=
  ∀ (a c : J₀) (j : PIdx D (kWord (ι := ι) m)) (η : Φ.Idx W a c → ℂ),
    Φ.map ⟨M, hM⟩ a c *ᵥ (Φ.J (kWord m) W a c *ᵥ
        relTensorVec (I₁ := fun b => Φ.Idx (kWord m) a b) (I₂ := fun b => Φ.Idx W b c) a (ptW C (kWord m) a j) η) =
      Φ.J W (kWord m) a c *ᵥ
        relTensorVec (I₁ := fun b => Φ.Idx W a b) (I₂ := fun b => Φ.Idx (kWord m) b c) c η (ptW C (kWord m) c j)

/-- **The literal passage of `κ^m` past a word** from that of the code. -/
theorem passageK_exists {W : Word (Option ι)} {M₁ : Mat F.dim (.tensor codeLetter W) (.tensor W codeLetter)}
    (h₁ : RReal M₁) (hp : Passage C M₁ h₁.mem) :
    ∀ m : ℕ, ∃ (M : Mat F.dim (.tensor (kWord m) W) (.tensor W (kWord m))) (hM : RReal M), PassageK C m M hM.mem
  | 0 => by
    refine ⟨ofEquiv (Equiv.prodUnique (Index F.dim W) Unit).symm * ofEquiv (Equiv.uniqueProd (Index F.dim W) Unit),
      ((RReal.of_diagram (.unitL W)).comp ((RReal.of_diagram (.adjoint (.unitR W))).congr (ofEquiv_adj _))),
      fun a c j η => ?_⟩
    change Φ.map (X := .tensor .empty W) (Y := .tensor W .empty)
        ⟨ofEquiv (Equiv.prodUnique (Index F.dim W) Unit).symm * ofEquiv (Equiv.uniqueProd (Index F.dim W) Unit), _⟩
        a c *ᵥ (Φ.J .empty W a c *ᵥ relTensorVec (I₁ := fun b => Φ.Idx (.empty : Word (Option ι)) a b)
          (I₂ := fun b => Φ.Idx W b c) a (Pi.single (Φ.unitPt a) 1) η) =
      Φ.J W .empty a c *ᵥ relTensorVec (I₁ := fun b => Φ.Idx W a b)
        (I₂ := fun b => Φ.Idx (.empty : Word (Option ι)) b c) c η (Pi.single (Φ.unitPt c) 1)
    refine (map_mul_mulVec (mem_unitL' W) (mem_unitR_symm W) (F.comp_mem (mem_unitL' W) (mem_unitR_symm W))
      a c _).trans ?_
    rw [Φ.J_unitL W a c η, unitR_symm_mulVec]
  | m + 1 => by
    obtain ⟨MK, hK, hpK⟩ := passageK_exists h₁ hp m
    let A₁ := (ofEquiv (Equiv.prodAssoc (Index F.dim codeLetter) (Index F.dim (kWord (ι := ι) m)) (Index F.dim W)) :
      Mat F.dim (.tensor (.tensor codeLetter (kWord m)) W) (.tensor codeLetter (.tensor (kWord m) W)))
    let A₂ := ((1 : Mat F.dim codeLetter codeLetter) ⊗ₖ MK :
      Mat F.dim (.tensor codeLetter (.tensor (kWord m) W)) (.tensor codeLetter (.tensor W (kWord m))))
    let A₃ := (ofEquiv (Equiv.prodAssoc (Index F.dim codeLetter) (Index F.dim W) (Index F.dim (kWord (ι := ι) m))).symm :
      Mat F.dim (.tensor codeLetter (.tensor W (kWord m))) (.tensor (.tensor codeLetter W) (kWord m)))
    let A₄ := (M₁ ⊗ₖ (1 : Mat F.dim (kWord (ι := ι) m) (kWord m)) :
      Mat F.dim (.tensor (.tensor codeLetter W) (kWord m)) (.tensor (.tensor W codeLetter) (kWord m)))
    let A₅ := (ofEquiv (Equiv.prodAssoc (Index F.dim W) (Index F.dim codeLetter) (Index F.dim (kWord (ι := ι) m))) :
      Mat F.dim (.tensor (.tensor W codeLetter) (kWord m)) (.tensor W (.tensor codeLetter (kWord m))))
    have hr : RReal (A₅ * (A₄ * (A₃ * (A₂ * A₁)))) :=
      ((((rreal_assoc _ _ _).comp ((RReal.one _).kron hK)).comp (rreal_assoc_symm _ _ _)).comp
        (h₁.kron (RReal.one _))).comp (rreal_assoc _ _ _)
    refine ⟨A₅ * (A₄ * (A₃ * (A₂ * A₁))), hr, ?_⟩
    rintro a c ⟨i, j⟩ η
    change Φ.map ⟨A₅ * (A₄ * (A₃ * (A₂ * A₁))), hr.mem⟩ a c *ᵥ (Φ.J (.tensor codeLetter (kWord m)) W a c *ᵥ
        relTensorVec (I₁ := fun b => Φ.Idx (.tensor codeLetter (kWord m)) a b) (I₂ := fun b => Φ.Idx W b c) a
          (Φ.J codeLetter (kWord m) a a *ᵥ relTensorVec (I₁ := fun b => Φ.Idx codeLetter a b)
            (I₂ := fun b => Φ.Idx (kWord m) b a) a (C.pv a i) (ptW C (kWord m) a j)) η) =
      Φ.J W (.tensor codeLetter (kWord m)) a c *ᵥ
        relTensorVec (I₁ := fun b => Φ.Idx W a b) (I₂ := fun b => Φ.Idx (.tensor codeLetter (kWord m)) b c) c η
          (Φ.J codeLetter (kWord m) c c *ᵥ relTensorVec (I₁ := fun b => Φ.Idx codeLetter c b)
            (I₂ := fun b => Φ.Idx (kWord m) b c) c (C.pv c i) (ptW C (kWord m) c j))
    rw [map_mul5_mulVec (mem_assoc' _ _ _) (F.tensor_mem (F.one_mem _) hK.mem) (mem_assoc_symm _ _ _)
      (F.tensor_mem h₁.mem (F.one_mem _)) (mem_assoc' _ _ _)]
    rw [Φ.J_assoc codeLetter (kWord m) W a a a c (C.pv a i) (ptW C (kWord m) a j) η]
    rw [one_kron_mulVec ⟨MK, hK.mem⟩ a a c (C.pv a i), hpK a c j η]
    rw [assoc_symm_mulVec codeLetter W (kWord m) a a c c (C.pv a i) η (ptW C (kWord m) c j)]
    rw [kron_one_mulVec ⟨M₁, h₁.mem⟩ a c c, hp a c i η]
    exact Φ.J_assoc W codeLetter (kWord m) a c c c η (C.pv c i) (ptW C (kWord m) c j)

end SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
