module

public import SymPlGH.Decision.Even.CertRead
public import SymPlGH.Decision.Even.GenPlane
public import SymPlGH.Decision.Even.Open.OldCollect

@[expose] public section

attribute [local simp] Function.swap

/-!
# Generated maps between old words, read on assignments

Section 42 and Lemma 43.1, with scalar coefficients and no symmetric letters: an old word uses only entire
letters, and each diagram is a finite expression in the listed maps, identities, composition, tensor
and adjoint. In a flat reading with trivial reference (`Cert.TrivFlat`: identity
flat projections, every coherence map reads as an identity), the reading of a map between two words of letters at
two valid assignments is a calculus on assignments (`rvT_id`, `rvT_comp`, `rvT_adjoint`, `rvT_tensorW`), as soon as
the letters of positive dimension are read with their dimension. Letters of dimension zero have no assignment, so
nothing is asked of them.

* `RGenMap`: a map on assignments is the reading of a generated map between the objects of two words; closed under
  the operations of the plane calculus (`RGenMap.comp`, `RGenMap.tensor`, `RGenMap.adj`, ...).
* `rGenMap_genState`: a generated state is a generated map from the empty word.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Record.Direct Finset

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {κ Λ : Type} {R : κ → C} {D : Λ → C} {d : MonoidalDagger C} {r : FlatCat d} {ℓ : Letter → Λ ⊕ κ} {dim : ℕ → ℕ}

/-- Inside the box, the entry of a Kronecker product at row-major indices is the product of
    entries. -/
theorem nfFkron_apply {r₁ c₁ r₂ c₂ : ℕ} (A B : FM) {i₁ i₂ j₁ j₂ : ℕ} (hi₁ : i₁ < r₁) (hi₂ : i₂ < r₂)
    (hj₁ : j₁ < c₁) (hj₂ : j₂ < c₂) :
    fkron r₁ c₁ r₂ c₂ A B (i₁ * r₂ + i₂) (j₁ * c₂ + j₂) = A i₁ j₁ * B i₂ j₂ := by
  have b1 : i₁ * r₂ + i₂ < r₁ * r₂ := by nlinarith
  have b2 : j₁ * c₂ + j₂ < c₁ * c₂ := by nlinarith
  simp only [fkron, b1, b2, and_self, ↓reduceIte]
  rw [Nat.add_comm (i₁ * r₂), Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi₂, zero_add,
    Nat.add_comm (j₁ * c₂), Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj₂, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi₂, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj₂]

/-- **The letters of positive dimension are read with their dimension.** -/
def LetterSizes (r : FlatCat d) (R : κ → C) (D : Λ → C) (ℓ : Letter → Λ ⊕ κ) (dim : ℕ → ℕ) : Prop :=
  ∀ a : Letter, dim a.1 ≠ 0 → r.osz (Spaces.Words.gl R D (ℓ a)) = dim a.1

/-- If a word has a valid assignment, all its letters have nonzero dimension. -/
theorem pos_of_valid {W : Word} {w : List ℕ} (hw : Valid dim W w) : ∀ a ∈ W, dim a.1 ≠ 0 := by
  intro a ha
  induction hw with
  | nil => exact absurd ha List.not_mem_nil
  | @cons b i W' w' hi _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha'
    · omega
    · exact ih ha'

section Trivial

variable (ht : Cert.TrivFlat r) (hsz : LetterSizes r R D ℓ dim)
include ht hsz

/-- The object of a word of letters of nonzero dimension has its word size. -/
theorem osz_wobj_pos : ∀ W : Word, (∀ a ∈ W, dim a.1 ≠ 0) → r.osz (wobj R D ℓ W) = wordSize dim W
  | [], _ => Cert.osz_unit' ht
  | a :: W, hW => by
    show r.osz (Spaces.Words.gl R D (ℓ a) ⊗ wobj R D ℓ W) = _
    rw [Cert.osz_tensor' ht, hsz a (hW a List.mem_cons_self),
      osz_wobj_pos W fun b hb => hW b (List.mem_cons_of_mem a hb), wordSize_cons]

/-- The word number of a valid assignment is below the size of the realized word. -/
theorem num_lt_osz {W : Word} {w : List ℕ} (hw : Valid dim W w) : wordNum dim W w < r.osz (wobj R D ℓ W) := by
  rw [osz_wobj_pos ht hsz W (pos_of_valid hw)]; exact wordNum_lt hw

omit hsz in
/-- The size of the object of an appended word is the product of the sizes. -/
theorem osz_wobj_append : ∀ u v : Word, r.osz (wobj R D ℓ (u ++ v)) = r.osz (wobj R D ℓ u) * r.osz (wobj R D ℓ v)
  | [], v => by show _ = r.osz (𝟙_ C) * _; rw [Cert.osz_unit' ht, one_mul]; rfl
  | a :: u, v => by
    show r.osz (Spaces.Words.gl R D (ℓ a) ⊗ wobj R D ℓ (u ++ v)) =
      r.osz (Spaces.Words.gl R D (ℓ a) ⊗ wobj R D ℓ u) * _
    rw [Cert.osz_tensor' ht, Cert.osz_tensor' ht, osz_wobj_append u v, Nat.mul_assoc]

omit hsz in
/-- The reassociation of two words reads as an identity. -/
theorem read_joinW_triv : ∀ u v : Word, r.read (joinW R D ℓ u v) = fid (r.osz (wobj R D ℓ (u ++ v)))
  | [], v => Cert.read_leftUnitor_hom ht _
  | a :: u, v => by
    show r.read ((α_ _ _ _).hom ≫ (𝟙 (Spaces.Words.gl R D (ℓ a)) ⊗ₘ joinW R D ℓ u v)) = _
    have hs : r.osz (Spaces.Words.real (Spaces.Words.gl R D) (.tensor (balWord ℓ u) (balWord ℓ v))) =
        r.osz (wobj R D ℓ (u ++ v)) := by
      show r.osz (wobj R D ℓ u ⊗ wobj R D ℓ v) = _
      rw [Cert.osz_tensor' ht, osz_wobj_append ht]
    rw [Cert.read_comp_fid_right ht _ _ (Cert.read_assoc_hom ht _ _ _) (by simp only [Cert.osz_tensor' ht]; ring),
      Cert.read_tensor' ht, Cert.read_id' ht, read_joinW_triv u v, hs, fkron_fid]
    exact (congrArg fid (Cert.osz_tensor' ht _ _)).symm

omit hsz in
/-- The reading of the tensor of two maps between word objects is the Kronecker product of the
    readings. -/
theorem read_tensorW_triv {X Y X' Y' : Word} (f : wobj R D ℓ X ⟶ wobj R D ℓ Y) (g : wobj R D ℓ X' ⟶ wobj R D ℓ Y') :
    r.read (tensorW (d := d) R D ℓ f g) =
      fkron (r.osz (wobj R D ℓ Y)) (r.osz (wobj R D ℓ X)) (r.osz (wobj R D ℓ Y')) (r.osz (wobj R D ℓ X'))
        (r.read f) (r.read g) := by
  unfold tensorW
  have hX : r.osz (Spaces.Words.real (Spaces.Words.gl R D) (.tensor (balWord ℓ X) (balWord ℓ X'))) =
      r.osz (wobj R D ℓ (X ++ X')) := by
    show r.osz (wobj R D ℓ X ⊗ wobj R D ℓ X') = _; rw [Cert.osz_tensor' ht, osz_wobj_append ht]
  have hY : r.osz (Spaces.Words.real (Spaces.Words.gl R D) (.tensor (balWord ℓ Y) (balWord ℓ Y'))) =
      r.osz (wobj R D ℓ (Y ++ Y')) := by
    show r.osz (wobj R D ℓ Y ⊗ wobj R D ℓ Y') = _; rw [Cert.osz_tensor' ht, osz_wobj_append ht]
  have hadj : r.read (d.adjoint (joinW R D ℓ X X')) = fid (r.osz (wobj R D ℓ (X ++ X'))) := by
    rw [r.read_adjoint, read_joinW_triv ht]
    show fadj (r.osz (wobj R D ℓ (X ++ X')))
      (r.osz (Spaces.Words.real (Spaces.Words.gl R D) (.tensor (balWord ℓ X) (balWord ℓ X'))))
      (fid (r.osz (wobj R D ℓ (X ++ X')))) = _
    rw [hX, fadj_fid]
  have hjY : r.read (joinW R D ℓ Y Y') =
      fid (r.osz (Spaces.Words.real (Spaces.Words.gl R D) (.tensor (balWord ℓ Y) (balWord ℓ Y')))) := by
    rw [read_joinW_triv ht, hY]
  rw [Cert.read_comp_fid_right ht _ _ hadj hX, Cert.read_comp_fid_left ht _ _ hjY hY.symm, Cert.read_tensor' ht]

/-! ### Readings at valid assignments -/

/-- The identity has entry `1` at equal valid assignments and `0` otherwise. -/
theorem rvT_id {Y : Word} {y x : List ℕ} (hy : Valid dim Y y) (hx : Valid dim Y x) :
    rv r dim (𝟙 (wobj R D ℓ Y)) y x = if y = x then 1 else 0 := by
  unfold rv
  rw [Cert.read_id' ht]
  by_cases e : y = x
  · subst e; simp [fid, num_lt_osz ht hsz hy]
  · have : wordNum dim Y y ≠ wordNum dim Y x := fun h' => e (wordNum_inj hy hx h')
    simp [fid, this, e]

/-- The entries of a composite are the sums over the middle assignments of products of entries. -/
theorem rvT_comp {X Y Z : Word} (f : wobj R D ℓ X ⟶ wobj R D ℓ Y) (g : wobj R D ℓ Y ⟶ wobj R D ℓ Z)
    {z x : List ℕ} (hz : Valid dim Z z) (hx : Valid dim X x) (hY : ∀ a ∈ Y, dim a.1 ≠ 0) :
    rv r dim (f ≫ g) z x = sumOver dim Y fun m => rv r dim g z m * rv r dim f m x := by
  unfold rv
  rw [read_comp_apply f g (num_lt_osz ht hsz hz) (num_lt_osz ht hsz hx), osz_wobj_pos ht hsz Y hY,
    sum_range_wordNum]

omit ht hsz in
/-- The entries of an adjoint are the conjugate transposed entries. -/
theorem rvT_adjoint {X Y : Word} (f : wobj R D ℓ X ⟶ wobj R D ℓ Y) {y x : List ℕ}
    (hy : wordNum dim Y y < r.osz (wobj R D ℓ Y)) (hx : wordNum dim X x < r.osz (wobj R D ℓ X)) :
    rv r dim (d.adjoint f) x y = star (rv r dim f y x) := by
  unfold rv
  rw [read_adjoint_apply f hx hy]

/-- The entries of a tensor of maps at concatenated assignments are products of entries. -/
theorem rvT_tensorW {X Y X' Y' : Word} (f : wobj R D ℓ X ⟶ wobj R D ℓ Y) (g : wobj R D ℓ X' ⟶ wobj R D ℓ Y')
    {y₁ y₂ x₁ x₂ : List ℕ} (hy₁ : Valid dim Y y₁) (hy₂ : Valid dim Y' y₂) (hx₁ : Valid dim X x₁)
    (hx₂ : Valid dim X' x₂) :
    rv r dim (tensorW (d := d) R D ℓ f g) (y₁ ++ y₂) (x₁ ++ x₂) = rv r dim f y₁ x₁ * rv r dim g y₂ x₂ := by
  unfold rv
  rw [read_tensorW_triv ht, wordNum_append hy₁, wordNum_append hx₁,
    ← osz_wobj_pos ht hsz Y' (pos_of_valid hy₂), ← osz_wobj_pos ht hsz X' (pos_of_valid hx₂)]
  exact nfFkron_apply _ _ (num_lt_osz ht hsz hy₁) (num_lt_osz ht hsz hy₂) (num_lt_osz ht hsz hx₁)
    (num_lt_osz ht hsz hx₂)

end Trivial

/-! ### Generated maps on assignments -/

variable (R D d r ℓ dim) in
/-- **A generated map on assignments**: the reading, at the valid assignments, of a generated map between the
objects of two words. -/
def RGenMap (G : ∀ X Y : Spaces.Word (Λ ⊕ κ),
      Set (Spaces.Words.real (Spaces.Words.gl R D) X ⟶ Spaces.Words.real (Spaces.Words.gl R D) Y))
    (X Y : Word) (J : List ℕ → List ℕ → ℂ) : Prop :=
  ∃ g : wobj R D ℓ X ⟶ wobj R D ℓ Y, Spaces.Words.Generated d G g ∧
    ∀ y x, Valid dim Y y → Valid dim X x → J y x = rv r dim g y x

namespace RGenMap

variable {G : ∀ X Y : Spaces.Word (Λ ⊕ κ),
  Set (Spaces.Words.real (Spaces.Words.gl R D) X ⟶ Spaces.Words.real (Spaces.Words.gl R D) Y)}

/-- Generated kernels are invariant under changing the kernel off valid assignments. -/
theorem congr {X Y : Word} {J J' : List ℕ → List ℕ → ℂ} (h : RGenMap R D d r ℓ dim G X Y J)
    (e : ∀ y x, Valid dim Y y → Valid dim X x → J y x = J' y x) : RGenMap R D d r ℓ dim G X Y J' := by
  obtain ⟨g, hg, hv⟩ := h
  exact ⟨g, hg, fun y x hy hx => (e y x hy hx).symm.trans (hv y x hy hx)⟩

/-- Generated kernels are closed under scalar multiplication. -/
theorem smul {X Y : Word} {J : List ℕ → List ℕ → ℂ} (c : ℂ) (h : RGenMap R D d r ℓ dim G X Y J) :
    RGenMap R D d r ℓ dim G X Y fun y x => c * J y x := by
  obtain ⟨g, hg, hv⟩ := h
  refine ⟨c • g, Spaces.Words.Generated.smul c hg, fun y x hy hx => ?_⟩
  show c * J y x = _
  rw [hv y x hy hx]
  unfold rv
  rw [map_smul]; rfl

/-- Every kernel between words one of which has no valid assignment is generated. -/
theorem zero_of_noValid {X Y : Word} {J : List ℕ → List ℕ → ℂ}
    (hno : (∀ x, ¬ Valid dim X x) ∨ (∀ y, ¬ Valid dim Y y)) : RGenMap R D d r ℓ dim G X Y J := by
  refine ⟨0, Spaces.Words.Generated.zero, fun y x hy hx => ?_⟩
  rcases hno with h | h
  · exact absurd hx (h x)
  · exact absurd hy (h y)

variable (ht : Cert.TrivFlat r) (hsz : LetterSizes r R D ℓ dim)
include ht hsz

/-- The identity kernel of every word is generated. -/
theorem id (W : Word) : RGenMap R D d r ℓ dim G W W idMap :=
  ⟨𝟙 _, Spaces.Words.Generated.id _, fun _ _ hy hx => (rvT_id ht hsz hy hx).symm⟩

/-- Generated kernels are closed under composition. -/
theorem comp {X Y Z : Word} {f g : List ℕ → List ℕ → ℂ} (hf : RGenMap R D d r ℓ dim G X Y f)
    (hg : RGenMap R D d r ℓ dim G Y Z g) : RGenMap R D d r ℓ dim G X Z (compMap dim Y f g) := by
  by_cases hY : ∀ a ∈ Y, dim a.1 ≠ 0
  · obtain ⟨F, hF, vF⟩ := hf
    obtain ⟨G', hG', vG⟩ := hg
    refine ⟨F ≫ G', Spaces.Words.Generated.comp hF hG', fun z x hz hx => ?_⟩
    rw [rvT_comp ht hsz F G' hz hx hY]
    exact sumOver_congr dim Y fun m hm => by rw [vG z m hz hm, vF m x hm hx]
  · push Not at hY
    obtain ⟨a, ha, h0⟩ := hY
    refine ⟨0, Spaces.Words.Generated.zero, fun _z _x _ _ => ?_⟩
    simp only [compMap]
    rw [nfSumOver_eq_zero (fun l hl => pos_of_valid hl a ha h0) _]
    simp [rv]

/-- Generated kernels are closed under tensor products. -/
theorem tensor {X₁ Y₁ X₂ Y₂ : Word} {f g : List ℕ → List ℕ → ℂ} (hf : RGenMap R D d r ℓ dim G X₁ Y₁ f)
    (hg : RGenMap R D d r ℓ dim G X₂ Y₂ g) :
    RGenMap R D d r ℓ dim G (X₁ ++ X₂) (Y₁ ++ Y₂) (tensorMap X₁ Y₁ f g) := by
  obtain ⟨F, hF, vF⟩ := hf
  obtain ⟨G', hG', vG⟩ := hg
  refine ⟨tensorW (d := d) R D ℓ F G', tensorW_generated hF hG', fun o i ho hi => ?_⟩
  have vo1 := Valid.take_append ho
  have vo2 := Valid.drop_append ho
  have vi1 := Valid.take_append hi
  have vi2 := Valid.drop_append hi
  have eo : o = o.take Y₁.length ++ o.drop Y₁.length := (List.take_append_drop _ _).symm
  have ei : i = i.take X₁.length ++ i.drop X₁.length := (List.take_append_drop _ _).symm
  simp only [tensorMap]
  rw [vF _ _ vo1 vi1, vG _ _ vo2 vi2]
  conv_rhs => rw [eo, ei]
  rw [rvT_tensorW ht hsz F G' vo1 vo2 vi1 vi2]

/-- Generated kernels are closed under adjoints. -/
theorem adj {X Y : Word} {f : List ℕ → List ℕ → ℂ} (hf : RGenMap R D d r ℓ dim G X Y f) :
    RGenMap R D d r ℓ dim G Y X (adjMap f) := by
  obtain ⟨F, hF, vF⟩ := hf
  refine ⟨d.adjoint F, Spaces.Words.Generated.adjoint hF, fun x y hx hy => ?_⟩
  simp only [adjMap]
  rw [rvT_adjoint F (num_lt_osz ht hsz hy) (num_lt_osz ht hsz hx), vF y x hy hx]

omit ht hsz in
/-- **A generated state is a generated map from the empty word.** -/
theorem genState_iff {Y : Word} {t : List ℕ → ℂ} :
    GenState R D r ℓ dim G Y t ↔ RGenMap R D d r ℓ dim G [] Y (fun y _ => t y) := by
  constructor
  · rintro ⟨g, hg, hv⟩
    exact ⟨g, hg, fun y x hy hx => by cases hx; exact hv y hy⟩
  · rintro ⟨g, hg, hv⟩
    exact ⟨g, hg, fun l hl => hv l [] hl List.Forall₂.nil⟩

end RGenMap

end SymPlGH.Decision.Even.Open
