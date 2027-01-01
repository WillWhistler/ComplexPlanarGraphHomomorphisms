module

public import SymPlGH.Tensor.Symmetry.ColoredPerm

/-!
# Concatenation of coloured words

Words of letters are left nested (`Wd`). The concatenation `Wd.app k u v` places `v` on top of
`u`; on objects it is the tensor product up to the comparison `catIso`, which is coherent with the
associator (`catIso_assoc`). A map on a middle segment of a word is placed in a context by
whiskering below (`bctx`) and above (`topW`, iterated right whiskering). A tensor product of two
maps placed in a context splits into the two maps in shifted contexts (`bctx_absorb_right`,
`bctx_absorb_left`). Transports between words of possibly different presented lengths are
`sigCast`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory

universe u v w

variable {L : Type w}

namespace Wd

/-- Concatenation: `app k u v` is `v` placed on top of `u`. -/
@[reducible] def app : (k : ℕ) → {n : ℕ} → Wd L n → Wd L k → Wd L (n + k)
  | 0, _, u, _ => u
  | k + 1, _, u, v => (app k u v.1, v.2)

/-- Extending equal dependent words by the same letter keeps them equal. -/
theorem sig_succ {a a' : ℕ} {w : Wd L a} {w' : Wd L a'}
    (h : (⟨a, w⟩ : Σ n, Wd L n) = ⟨a', w'⟩) (b : L) :
    (⟨a + 1, ((w, b) : Wd L (a + 1))⟩ : Σ n, Wd L n) = ⟨a' + 1, ((w', b) : Wd L (a' + 1))⟩ := by
  cases h; rfl

/-- Concatenation is associative. -/
theorem app_assoc {p n : ℕ} (u : Wd L p) (x : Wd L n) : ∀ (q : ℕ) (v : Wd L q),
    (⟨p + (n + q), app (n + q) u (app q x v)⟩ : Σ n, Wd L n) = ⟨p + n + q, app q (app n u x) v⟩
  | 0, _ => rfl
  | q + 1, v => sig_succ (app_assoc u x q v.1) v.2

/-- The empty word is a left unit for concatenation. -/
theorem app_nil : ∀ (n : ℕ) (x : Wd L n),
    (⟨0 + n, app n (PUnit.unit : Wd L 0) x⟩ : Σ n, Wd L n) = ⟨n, x⟩
  | 0, _ => rfl
  | n + 1, x => sig_succ (app_nil n x.1) x.2

end Wd

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (V : L → C)

/-- Transport along an equality of words of possibly different presented lengths. -/
def sigCast {p q : Σ n, Wd L n} (h : p = q) : word V p.1 p.2 ⟶ word V q.1 q.2 :=
  eqToHom (congrArg (fun r : Σ n, Wd L n => word V r.1 r.2) h)

/-- A cast along a reflexive equality of sigma words is the identity. -/
@[simp] theorem sigCast_rfl {p : Σ n, Wd L n} (h : p = p) : sigCast V h = 𝟙 _ := by
  simp [sigCast]

/-- Casts compose. -/
@[reassoc (attr := simp)] theorem sigCast_trans {p q r : Σ n, Wd L n} (h : p = q) (h' : q = r) :
    sigCast V h ≫ sigCast V h' = sigCast V (h.trans h') := by
  simp [sigCast]

/-- The inverse cast followed by the cast is the identity. -/
@[simp] theorem sigCast_symm_comp {p q : Σ n, Wd L n} (h : p = q) :
    sigCast V h.symm ≫ sigCast V h = 𝟙 _ := by
  simp [sigCast]

/-- A cast followed by its inverse cast is the identity. -/
@[simp] theorem sigCast_comp_symm {p q : Σ n, Wd L n} (h : p = q) :
    sigCast V h ≫ sigCast V h.symm = 𝟙 _ := by
  simp [sigCast]

/-- Whiskering a sigma cast on the right is the sigma cast of the extended words. -/
theorem sigCast_whiskerRight {a a' : ℕ} {w : Wd L a} {w' : Wd L a'}
    (h : (⟨a, w⟩ : Σ n, Wd L n) = ⟨a', w'⟩) (b : L) :
    (sigCast V h ▷ V b : word V a w ⊗ V b ⟶ word V a' w' ⊗ V b) =
      sigCast V (Wd.sig_succ h b) := by
  cases h; simp

/-- A word cast is a sigma cast. -/
theorem castW_eq_sigCast {n : ℕ} {w w' : Wd L n} (h : w = w') :
    castW V h = sigCast V (p := ⟨n, w⟩) (q := ⟨n, w'⟩) (by rw [h]) := rfl

/-- **The concatenation comparison** `word u ⊗ word v ≅ word (app u v)`. -/
def catIso {n : ℕ} (u : Wd L n) : (k : ℕ) → (v : Wd L k) →
    (word V n u ⊗ word V k v ≅ word V (n + k) (Wd.app k u v))
  | 0, _ => ρ_ _
  | k + 1, v => (α_ _ _ _).symm ≪≫ whiskerRightIso (catIso u k v.1) (V v.2)

/-- Concatenating with the empty word is the right unitor. -/
theorem catIso_zero_hom {n : ℕ} (u : Wd L n) (v : Wd L 0) :
    (catIso V u 0 v).hom = (ρ_ _).hom := rfl

/-- Concatenating with a longer word is the associator after concatenating with its prefix. -/
theorem catIso_succ_hom {n : ℕ} (u : Wd L n) (k : ℕ) (v : Wd L (k + 1)) :
    (catIso V u (k + 1) v).hom = (α_ _ _ _).inv ≫ ((catIso V u k v.1).hom ▷ V v.2) := rfl

/-- The inverse concatenation with a longer word is the inverse concatenation with its prefix
    followed by the associator. -/
theorem catIso_succ_inv {n : ℕ} (u : Wd L n) (k : ℕ) (v : Wd L (k + 1)) :
    (catIso V u (k + 1) v).inv = ((catIso V u k v.1).inv ▷ V v.2) ≫ (α_ _ _ _).hom := rfl

/-- **Coherence of the concatenation comparison with the associator.** -/
theorem catIso_assoc {p n : ℕ} (u : Wd L p) (x : Wd L n) : ∀ (q : ℕ) (v : Wd L q),
    ((catIso V u n x).hom ▷ word V q v) ≫ (catIso V (Wd.app n u x) q v).hom =
      (α_ _ _ _).hom ≫ (word V p u ◁ (catIso V x q v).hom) ≫
        (catIso V u (n + q) (Wd.app q x v)).hom ≫ sigCast V (Wd.app_assoc u x q v)
  | 0, v => by
    simp only [catIso_zero_hom, sigCast_rfl, Category.comp_id]
    show ((catIso V u n x).hom ▷ 𝟙_ C) ≫ (ρ_ _).hom =
      (α_ _ _ (𝟙_ C)).hom ≫ (word V p u ◁ (ρ_ (word V n x)).hom) ≫ (catIso V u n x).hom
    have t : (ρ_ (word V p u ⊗ word V n x)).hom =
        (α_ _ _ (𝟙_ C)).hom ≫ (word V p u ◁ (ρ_ (word V n x)).hom) := by monoidal
    rw [rightUnitor_naturality, ← reassoc_of% t]
  | q + 1, v => by
    have ih := congrArg (· ▷ V v.2) (catIso_assoc u x q v.1)
    simp only [comp_whiskerRight, sigCast_whiskerRight] at ih
    rw [show catIso V u (n + (q + 1)) (Wd.app (q + 1) x v) =
      catIso V u (n + q + 1) (Wd.app (q + 1) x v) from rfl]
    simp only [catIso_succ_hom, whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_left_assoc, ih, associator_inv_naturality_middle_assoc]
    have pent : (α_ (word V p u ⊗ word V n x) (word V q v.1) (V v.2)).inv ≫
        ((α_ (word V p u) (word V n x) (word V q v.1)).hom ▷ V v.2) =
        (α_ (word V p u) (word V n x) (word V q v.1 ⊗ V v.2)).hom ≫
          (word V p u ◁ (α_ (word V n x) (word V q v.1) (V v.2)).inv) ≫
          (α_ (word V p u) (word V n x ⊗ word V q v.1) (V v.2)).inv := by
      monoidal
    rw [reassoc_of% pent]

/-- The comparison of a concatenation, in terms of the comparisons of its parts. -/
theorem catIso_hom_eq {p n : ℕ} (u : Wd L p) (x : Wd L n) (q : ℕ) (v : Wd L q) :
    (catIso V u (n + q) (Wd.app q x v)).hom =
      (word V p u ◁ (catIso V x q v).inv) ≫ (α_ _ _ _).inv ≫ ((catIso V u n x).hom ▷ word V q v) ≫
        (catIso V (Wd.app n u x) q v).hom ≫ sigCast V (Wd.app_assoc u x q v).symm := by
  rw [reassoc_of% (catIso_assoc V u x q v)]
  simp

/-- The inverse concatenation isomorphism of a longer word decomposes through shorter ones. -/
theorem catIso_inv_eq {p n : ℕ} (u : Wd L p) (x : Wd L n) (q : ℕ) (v : Wd L q) :
    (catIso V u (n + q) (Wd.app q x v)).inv =
      sigCast V (Wd.app_assoc u x q v) ≫ (catIso V (Wd.app n u x) q v).inv ≫
        ((catIso V u n x).inv ▷ word V q v) ≫ (α_ _ _ _).hom ≫ (word V p u ◁ (catIso V x q v).hom) := by
  rw [← cancel_mono (catIso V u (n + q) (Wd.app q x v)).hom, Iso.inv_hom_id, catIso_hom_eq]
  simp only [Category.assoc, ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id,
    Category.id_comp, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, id_whiskerRight,
    Iso.inv_hom_id_assoc, sigCast_comp_symm, sigCast_trans]
  simp

/-- A map placed on top of a word below it. -/
def bctx {p n n' : ℕ} (u : Wd L p) {x : Wd L n} {y : Wd L n'} (g : word V n x ⟶ word V n' y) :
    word V (p + n) (Wd.app n u x) ⟶ word V (p + n') (Wd.app n' u y) :=
  (catIso V u n x).inv ≫ (word V p u ◁ g) ≫ (catIso V u n' y).hom

/-- The bracket context functor preserves composition. -/
theorem bctx_comp {p n n' n'' : ℕ} (u : Wd L p) {x : Wd L n} {y : Wd L n'} {z : Wd L n''}
    (g : word V n x ⟶ word V n' y) (g' : word V n' y ⟶ word V n'' z) :
    bctx V u (g ≫ g') = bctx V u g ≫ bctx V u g' := by
  simp [bctx]

/-- The bracket context functor preserves identities. -/
theorem bctx_id {p n : ℕ} (u : Wd L p) (x : Wd L n) : bctx V u (𝟙 (word V n x)) = 𝟙 _ := by
  simp [bctx]

/-- A map placed below a word on top of it: iterated right whiskering. -/
def topW {a a' : ℕ} {X : Wd L a} {Y : Wd L a'} (F : word V a X ⟶ word V a' Y) :
    (q : ℕ) → (v : Wd L q) → (word V (a + q) (Wd.app q X v) ⟶ word V (a' + q) (Wd.app q Y v))
  | 0, _ => F
  | q + 1, v => topW F q v.1 ▷ V v.2

/-- The top whiskering is conjugation by the concatenation isomorphisms. -/
theorem topW_eq {a a' : ℕ} {X : Wd L a} {Y : Wd L a'} (F : word V a X ⟶ word V a' Y) :
    ∀ (q : ℕ) (v : Wd L q),
      topW V F q v = (catIso V X q v).inv ≫ (F ▷ word V q v) ≫ (catIso V Y q v).hom
  | 0, v => by
    simp only [topW, catIso_zero_hom]
    simp [catIso]
  | q + 1, v => by
    rw [topW, topW_eq F q v.1, catIso_succ_inv, catIso_succ_hom]
    simp only [comp_whiskerRight, Category.assoc, whiskerRight_tensor, Iso.hom_inv_id_assoc]

/-- **A map tensored with an identity on the right, placed in context.** -/
theorem bctx_absorb_right {p n1 n1' n2 : ℕ} (u : Wd L p) {x1 : Wd L n1} {y1 : Wd L n1'}
    (x2 : Wd L n2) (A : word V n1 x1 ⟶ word V n1' y1) :
    bctx V u ((catIso V x1 n2 x2).inv ≫ (A ▷ word V n2 x2) ≫ (catIso V y1 n2 x2).hom) =
      sigCast V (Wd.app_assoc u x1 n2 x2) ≫ topW V (bctx V u A) n2 x2 ≫
        sigCast V (Wd.app_assoc u y1 n2 x2).symm := by
  rw [topW_eq, bctx, catIso_inv_eq V u x1 n2 x2, catIso_hom_eq V u y1 n2 x2, bctx]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  simp only [← whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, whiskerLeft_id,
    Category.id_comp]
  rw [associator_inv_naturality_middle_assoc, Iso.hom_inv_id_assoc]

/-- **An identity tensored with a map on the right, placed in context.** -/
theorem bctx_absorb_left {p n1 n2 n2' : ℕ} (u : Wd L p) (y1 : Wd L n1) {x2 : Wd L n2}
    {y2 : Wd L n2'} (B : word V n2 x2 ⟶ word V n2' y2) :
    bctx V u ((catIso V y1 n2 x2).inv ≫ (word V n1 y1 ◁ B) ≫ (catIso V y1 n2' y2).hom) =
      sigCast V (Wd.app_assoc u y1 n2 x2) ≫ bctx V (Wd.app n1 u y1) B ≫
        sigCast V (Wd.app_assoc u y1 n2' y2).symm := by
  rw [bctx, catIso_inv_eq V u y1 n2 x2, catIso_hom_eq V u y1 n2' y2, bctx]
  simp only [Category.assoc, whiskerLeft_comp]
  simp only [← whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, whiskerLeft_id,
    Category.id_comp]
  rw [associator_inv_naturality_right_assoc, Iso.hom_inv_id_assoc,
    whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp]

/-- The comparison with the empty word below is the left unitor. -/
theorem catIso_nil : ∀ (n : ℕ) (x : Wd L n),
    (catIso V (n := 0) PUnit.unit n x).hom = (λ_ (word V n x)).hom ≫ sigCast V (Wd.app_nil n x).symm
  | 0, x => by
    simp only [catIso_zero_hom, sigCast_rfl, Category.comp_id]
    exact unitors_equal.symm
  | n + 1, x => by
    rw [catIso_succ_hom, catIso_nil n x.1, comp_whiskerRight, sigCast_whiskerRight,
      leftUnitor_tensor_hom]
    simp

/-- The inverse concatenation with the empty word is the inverse right unitor. -/
theorem catIso_zero_inv {n : ℕ} (u : Wd L n) (v : Wd L 0) :
    (catIso V u 0 v).inv = (ρ_ _).inv := rfl

/-- The inverse concatenation of the empty word with a word is a cast followed by the inverse left
    unitor. -/
theorem catIso_nil_inv (n : ℕ) (x : Wd L n) :
    (catIso V (n := 0) PUnit.unit n x).inv = sigCast V (Wd.app_nil n x) ≫ (λ_ (word V n x)).inv := by
  rw [← cancel_mono (catIso V (n := 0) PUnit.unit n x).hom, Iso.inv_hom_id, catIso_nil]
  simp

end SymPlGH.Tensor.Symmetry
