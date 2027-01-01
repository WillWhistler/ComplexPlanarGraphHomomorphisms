module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QReadCalc
public import SymPlGH.Evaluation.Ordinary.Record.ConjActLaws
public import SymPlGH.Decision.Spaces.Graded.Presented

/-!
# The laws of the actions of a letter on a word, from the laws of their readings

Lemma 17.16 (`F'` is a dagger tensor functor with the tensor structure `J`),
Lemma 17.27.

Let generated maps `act : N ⊗ X → X`, `ν : X ⊗ N → X`, `μ : N ⊗ N → N`, `η : 1 → N` and `P : X → X` read at a
generated reading as `l`, `r`, `m`, `e` and `p` between the tensor comparisons. A generated map is determined by its
reading, so the associativity of the actions, their mutual associativity, the unit laws with the projection `p` and the
adjoints through the cup `m† e` hold as matrix identities when they hold for the readings (`act_assoc_of_read`,
`act_assocR_of_read`, `act_assocLR_of_read`, `act_unitL_of_read`, `act_unitR_of_read`, `act_dagL_of_read`,
`act_dagR_of_read`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {L : Type} {F : Alphabet L} (Rd : GeneratedReading d F) {N X : Word L}
  {μ : F.homSpan (.tensor N N) N} {η : F.homSpan .empty N} {act : F.homSpan (.tensor N X) X}
  {ν : F.homSpan (.tensor X N) X} {P : F.homSpan X X}
  {m : Rd.w N ⊗ Rd.w N ⟶ Rd.w N} {e : 𝟙_ Q ⟶ Rd.w N} {l : Rd.w N ⊗ Rd.w X ⟶ Rd.w X}
  {r : Rd.w X ⊗ Rd.w N ⟶ Rd.w X} {p : Rd.w X ⟶ Rd.w X}
  (hm : Rd.G μ = (Rd.e N N).hom ≫ m) (he : Rd.G η = Rd.e₀.hom ≫ e) (hl : Rd.G act = (Rd.e N X).hom ≫ l)
  (hr : Rd.G ν = (Rd.e X N).hom ≫ r) (hp : Rd.G P = p)

/-- The reading sends the associator of words to the associator, conjugated by the tensorators. -/
theorem G_assocW (X Y Z : Word L) :
    Rd.G ⟨ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)), F.read_mem (.assoc X Y Z)⟩ =
      (Rd.e (.tensor X Y) Z).hom ≫ ((Rd.e X Y).hom ▷ Rd.w Z) ≫ (α_ (Rd.w X) (Rd.w Y) (Rd.w Z)).hom ≫
        (Rd.w X ◁ (Rd.e Y Z).inv) ≫ (Rd.e X (.tensor Y Z)).inv :=
  Rd.G_assoc X Y Z

/-- The reading preserves composition. -/
theorem G_qcomp {X Y Z : Word L} (f : F.homSpan X Y) (g : F.homSpan Y Z) :
    Rd.G (qcomp f g) = Rd.G f ≫ Rd.G g :=
  Rd.G_comp f g

include hm hl in
/-- **The left action is associative** when its reading is. -/
theorem act_assoc_of_read (h : (Rd.w N ◁ l) ≫ l = (α_ _ _ _).inv ≫ (m ▷ Rd.w X) ≫ l) :
    act.1 * ((1 : Mat F.dim N N) ⊗ₖ act.1) * ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N)
      (Index F.dim X)) = act.1 * (μ.1 ⊗ₖ (1 : Mat F.dim X X)) := by
  have key : qcomp (qcomp (⟨ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim X)),
      F.read_mem (.assoc N N X)⟩ :
        F.homSpan (.tensor (.tensor N N) X) (.tensor N (.tensor N X)))
      ⟨(1 : Mat F.dim N N) ⊗ₖ act.1, F.tensor_mem (F.one_mem N) act.2⟩) act =
      qcomp ⟨μ.1 ⊗ₖ (1 : Mat F.dim X X), F.tensor_mem μ.2 (F.one_mem X)⟩ act := Palette.reading_G_injective Rd (by
      rw [G_qcomp, G_qcomp, G_qcomp, G_assocW, G_oneKron, G_kronOne, hl, hm]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
        MonoidalCategory.whiskerLeft_inv_hom_assoc]
      rw [h, Iso.hom_inv_id_assoc])
  have h2 : act.1 * (((1 : Mat F.dim N N) ⊗ₖ act.1) * ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N)
      (Index F.dim X))) = act.1 * (μ.1 ⊗ₖ (1 : Mat F.dim X X)) := congrArg Subtype.val key
  rw [Matrix.mul_assoc, h2]

include hm hr in
/-- **The right action is associative** when its reading is. -/
theorem act_assocR_of_read (h : (r ▷ Rd.w N) ≫ r = (α_ _ _ _).hom ≫ (Rd.w X ◁ m) ≫ r) :
    ν.1 * (ν.1 ⊗ₖ (1 : Mat F.dim N N)) = ν.1 * ((1 : Mat F.dim X X) ⊗ₖ μ.1) *
      ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim N) (Index F.dim N)) := by
  have key : qcomp ⟨ν.1 ⊗ₖ (1 : Mat F.dim N N), F.tensor_mem ν.2 (F.one_mem N)⟩ ν =
      qcomp (qcomp (⟨ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim N) (Index F.dim N)),
      F.read_mem (.assoc X N N)⟩ :
        F.homSpan (.tensor (.tensor X N) N) (.tensor X (.tensor N N)))
      ⟨(1 : Mat F.dim X X) ⊗ₖ μ.1, F.tensor_mem (F.one_mem X) μ.2⟩) ν := Palette.reading_G_injective Rd (by
      rw [G_qcomp, G_qcomp, G_qcomp, G_assocW, G_oneKron, G_kronOne, hr, hm]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
        MonoidalCategory.whiskerLeft_inv_hom_assoc]
      rw [h])
  have h2 : ν.1 * (ν.1 ⊗ₖ (1 : Mat F.dim N N)) = ν.1 * (((1 : Mat F.dim X X) ⊗ₖ μ.1) *
      ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim N) (Index F.dim N))) := congrArg Subtype.val key
  rw [h2, Matrix.mul_assoc]

include hl hr in
/-- **The left and the right action are associative with each other** when their readings are. -/
theorem act_assocLR_of_read (h : (α_ _ _ _).hom ≫ (Rd.w N ◁ r) ≫ l = (l ▷ Rd.w N) ≫ r) :
    act.1 * ((1 : Mat F.dim N N) ⊗ₖ ν.1) * ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim X)
      (Index F.dim N)) = ν.1 * (act.1 ⊗ₖ (1 : Mat F.dim N N)) := by
  have key : qcomp (qcomp (⟨ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim X) (Index F.dim N)),
      F.read_mem (.assoc N X N)⟩ :
        F.homSpan (.tensor (.tensor N X) N) (.tensor N (.tensor X N)))
      ⟨(1 : Mat F.dim N N) ⊗ₖ ν.1, F.tensor_mem (F.one_mem N) ν.2⟩) act =
      qcomp ⟨act.1 ⊗ₖ (1 : Mat F.dim N N), F.tensor_mem act.2 (F.one_mem N)⟩ ν := Palette.reading_G_injective Rd (by
      rw [G_qcomp, G_qcomp, G_qcomp, G_assocW, G_oneKron, G_kronOne, hl, hr]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
        MonoidalCategory.whiskerLeft_inv_hom_assoc]
      rw [h])
  have h2 : act.1 * (((1 : Mat F.dim N N) ⊗ₖ ν.1) * ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim X)
      (Index F.dim N))) = ν.1 * (act.1 ⊗ₖ (1 : Mat F.dim N N)) := congrArg Subtype.val key
  rw [Matrix.mul_assoc, h2]

include he hl hp in
/-- **The unit acts on the left by the projection** when it does so at the reading. -/
theorem act_unitL_of_read (h : (e ▷ Rd.w X) ≫ l = (λ_ _).hom ≫ p) :
    act.1 * (η.1 ⊗ₖ (1 : Mat F.dim X X)) = P.1 * ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit) := by
  have key : qcomp ⟨η.1 ⊗ₖ (1 : Mat F.dim X X), F.tensor_mem η.2 (F.one_mem X)⟩ act =
      qcomp (⟨ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit), F.read_mem (.unitL X)⟩ :
        F.homSpan (.tensor .empty X) X) P := Palette.reading_G_injective Rd (by
      rw [G_qcomp, G_qcomp, G_kronOne, Rd.G_unitL, hl, he, hp]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, comp_whiskerRight]
      rw [h])
  exact congrArg Subtype.val key

include he hr hp in
/-- **The unit acts on the right by the projection** when it does so at the reading. -/
theorem act_unitR_of_read (h : (Rd.w X ◁ e) ≫ r = (ρ_ _).hom ≫ p) :
    ν.1 * ((1 : Mat F.dim X X) ⊗ₖ η.1) = P.1 * ofEquiv (Equiv.prodUnique (Index F.dim X) Unit) := by
  have key : qcomp ⟨(1 : Mat F.dim X X) ⊗ₖ η.1, F.tensor_mem (F.one_mem X) η.2⟩ ν =
      qcomp (⟨ofEquiv (Equiv.prodUnique (Index F.dim X) Unit), F.read_mem (.unitR X)⟩ :
        F.homSpan (.tensor X .empty) X) P := Palette.reading_G_injective Rd (by
      rw [G_qcomp, G_qcomp, G_oneKron, Rd.G_unitR, hr, he, hp]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp]
      rw [h])
  exact congrArg Subtype.val key

include hm he hl in
/-- **The adjoint of the left action is the action on the second leg of the cup** when it is so at the reading. -/
theorem act_dagL_of_read
    (h : d.adjoint l = (λ_ _).inv ≫ ((e ≫ d.adjoint m) ▷ Rd.w X) ≫ (α_ _ _ _).hom ≫ (Rd.w N ◁ l)) :
    act.1ᴴ = ((1 : Mat F.dim N N) ⊗ₖ act.1) * ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N)
      (Index F.dim X)) * ((μ.1ᴴ * η.1) ⊗ₖ (1 : Mat F.dim X X)) *
        (ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit))ᴴ := by
  have key : ⟨act.1ᴴ, F.adjoint_mem act.2⟩ =
      qcomp (qcomp (qcomp (⟨(ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit))ᴴ,
        F.adjoint_mem (show ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit) ∈
          F.homSpan (.tensor .empty X) X from F.read_mem (.unitL X))⟩ : F.homSpan X (.tensor .empty X))
      ⟨(μ.1ᴴ * η.1) ⊗ₖ (1 : Mat F.dim X X), F.tensor_mem (F.comp_mem η.2 (F.adjoint_mem μ.2)) (F.one_mem X)⟩)
      (⟨ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim X)), F.read_mem (.assoc N N X)⟩ :
        F.homSpan (.tensor (.tensor N N) X) (.tensor N (.tensor N X))))
      ⟨(1 : Mat F.dim N N) ⊗ₖ act.1, F.tensor_mem (F.one_mem N) act.2⟩ := Palette.reading_G_injective Rd (by
      rw [G_qcomp, G_qcomp, G_qcomp, G_oneKron, G_assocW,
        G_kronOne Rd ⟨μ.1ᴴ * η.1, F.comp_mem η.2 (F.adjoint_mem μ.2)⟩,
        Rd.G_comp η ⟨μ.1ᴴ, F.adjoint_mem μ.2⟩, Rd.G_adjoint μ,
        Rd.G_adjoint (⟨ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit), F.read_mem (.unitL X)⟩ :
          F.homSpan (.tensor .empty X) X),
        Rd.G_unitL, Rd.G_adjoint act, hl, hm, he, d.adjoint_comp, h]
      simp only [d.adjoint_comp, Rd.e_unitary, d.adjoint_whiskerRight, d.adjoint_leftUnitor, Rd.e₀_unitary,
        Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
        MonoidalCategory.whiskerLeft_inv_hom_assoc, MonoidalCategory.inv_hom_whiskerRight_assoc])
  have h2 : act.1ᴴ = ((1 : Mat F.dim N N) ⊗ₖ act.1) * (ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N)
      (Index F.dim X)) * (((μ.1ᴴ * η.1) ⊗ₖ (1 : Mat F.dim X X)) *
        (ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit))ᴴ)) := congrArg Subtype.val key
  rw [h2]
  simp only [Matrix.mul_assoc]

include hm he hr in
/-- **The adjoint of the right action is the action on the first leg of the cup** when it is so at the reading. -/
theorem act_dagR_of_read
    (h : d.adjoint r = (ρ_ _).inv ≫ (Rd.w X ◁ (e ≫ d.adjoint m)) ≫ (α_ _ _ _).inv ≫ (r ▷ Rd.w N)) :
    ν.1ᴴ = (ν.1 ⊗ₖ (1 : Mat F.dim N N)) * (ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim N)
      (Index F.dim N)))ᴴ * ((1 : Mat F.dim X X) ⊗ₖ (μ.1ᴴ * η.1)) *
        (ofEquiv (Equiv.prodUnique (Index F.dim X) Unit))ᴴ := by
  have key : ⟨ν.1ᴴ, F.adjoint_mem ν.2⟩ =
      qcomp (qcomp (qcomp (⟨(ofEquiv (Equiv.prodUnique (Index F.dim X) Unit))ᴴ,
        F.adjoint_mem (show ofEquiv (Equiv.prodUnique (Index F.dim X) Unit) ∈
          F.homSpan (.tensor X .empty) X from F.read_mem (.unitR X))⟩ : F.homSpan X (.tensor X .empty))
      ⟨(1 : Mat F.dim X X) ⊗ₖ (μ.1ᴴ * η.1), F.tensor_mem (F.one_mem X) (F.comp_mem η.2 (F.adjoint_mem μ.2))⟩)
      (⟨(ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim N) (Index F.dim N)))ᴴ,
        F.adjoint_mem (show ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim N) (Index F.dim N)) ∈
          F.homSpan (.tensor (.tensor X N) N) (.tensor X (.tensor N N)) from
            F.read_mem (.assoc X N N))⟩ : F.homSpan (.tensor X (.tensor N N)) (.tensor (.tensor X N) N)))
      ⟨ν.1 ⊗ₖ (1 : Mat F.dim N N), F.tensor_mem ν.2 (F.one_mem N)⟩ := Palette.reading_G_injective Rd (by
      rw [G_qcomp, G_qcomp, G_qcomp, G_kronOne,
        Rd.G_adjoint (⟨ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim N) (Index F.dim N)),
          F.read_mem (.assoc X N N)⟩ : F.homSpan (.tensor (.tensor X N) N) (.tensor X (.tensor N N))), G_assocW,
        G_oneKron Rd X ⟨μ.1ᴴ * η.1, F.comp_mem η.2 (F.adjoint_mem μ.2)⟩,
        Rd.G_comp η ⟨μ.1ᴴ, F.adjoint_mem μ.2⟩, Rd.G_adjoint μ,
        Rd.G_adjoint (⟨ofEquiv (Equiv.prodUnique (Index F.dim X) Unit), F.read_mem (.unitR X)⟩ :
          F.homSpan (.tensor X .empty) X),
        Rd.G_unitR, Rd.G_adjoint ν, hr, hm, he, d.adjoint_comp, h]
      simp only [d.adjoint_comp, Rd.e_unitary, adjoint_e_inv', d.adjoint_whiskerRight, d.adjoint_whiskerLeft,
        d.adjoint_rightUnitor, d.adjoint_associator, Rd.e₀_unitary, Category.assoc, Iso.inv_hom_id_assoc,
        MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, MonoidalCategory.whiskerLeft_inv_hom_assoc,
        MonoidalCategory.inv_hom_whiskerRight_assoc])
  have h2 : ν.1ᴴ = (ν.1 ⊗ₖ (1 : Mat F.dim N N)) * ((ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim N)
      (Index F.dim N)))ᴴ * (((1 : Mat F.dim X X) ⊗ₖ (μ.1ᴴ * η.1)) *
        (ofEquiv (Equiv.prodUnique (Index F.dim X) Unit))ᴴ)) := congrArg Subtype.val key
  rw [h2]
  simp only [Matrix.mul_assoc]

include hm in
/-- **The product is Frobenius**, `μ† μ = (1 ⊗ μ) α (μ† ⊗ 1)`, when its reading is. -/
theorem mul_frob_of_read (h : m ≫ d.adjoint m = (d.adjoint m ▷ Rd.w N) ≫ (α_ _ _ _).hom ≫ (Rd.w N ◁ m)) :
    μ.1ᴴ * μ.1 = ((1 : Mat F.dim N N) ⊗ₖ μ.1) * (ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N)
      (Index F.dim N)) * (μ.1ᴴ ⊗ₖ (1 : Mat F.dim N N))) := by
  have key : qcomp μ ⟨μ.1ᴴ, F.adjoint_mem μ.2⟩ =
      qcomp (qcomp ⟨μ.1ᴴ ⊗ₖ (1 : Mat F.dim N N), F.tensor_mem (F.adjoint_mem μ.2) (F.one_mem N)⟩
        (⟨ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)), F.read_mem (.assoc N N N)⟩ :
          F.homSpan (.tensor (.tensor N N) N) (.tensor N (.tensor N N))))
        ⟨(1 : Mat F.dim N N) ⊗ₖ μ.1, F.tensor_mem (F.one_mem N) μ.2⟩ :=
      Palette.reading_G_injective Rd (by
      rw [G_qcomp, G_qcomp, G_qcomp, G_assocW, G_oneKron, G_kronOne Rd ⟨μ.1ᴴ, F.adjoint_mem μ.2⟩,
        Rd.G_adjoint μ, hm, d.adjoint_comp, Rd.e_unitary]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
        MonoidalCategory.whiskerLeft_inv_hom_assoc, MonoidalCategory.inv_hom_whiskerRight_assoc]
      rw [reassoc_of% h])
  have h2 : μ.1ᴴ * μ.1 = ((1 : Mat F.dim N N) ⊗ₖ μ.1) * (ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N)
      (Index F.dim N)) * (μ.1ᴴ ⊗ₖ (1 : Mat F.dim N N))) := congrArg Subtype.val key
  exact h2

section Conj

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (dC : MonoidalDagger C) {a x a' x' : C}
  (ia : a' ⟶ a) (oa : a ⟶ a') (ix : x' ⟶ x) (ox : x ⟶ x')
  (hia : dC.adjoint ia = oa) (hix : dC.adjoint ix = ox) (hoa : oa ≫ ia = 𝟙 a) (hox : ox ≫ ix = 𝟙 x)

include hia hix hoa hox in
/-- **The Frobenius form of the adjoint of a left action, read through unitary isomorphisms.** -/
theorem conj_act_dagL (e : 𝟙_ C ⟶ a) (m : a ⊗ a ⟶ a) (l : a ⊗ x ⟶ x)
    (h : dC.adjoint l = (λ_ x).inv ≫ ((e ≫ dC.adjoint m) ▷ x) ≫ (α_ a a x).hom ≫ (a ◁ l)) :
    dC.adjoint ((ia ⊗ₘ ix) ≫ l ≫ ox) = (λ_ x').inv ≫ (((e ≫ oa) ≫ dC.adjoint ((ia ⊗ₘ ia) ≫ m ≫ oa)) ▷ x') ≫
      (α_ a' a' x').hom ≫ (a' ◁ ((ia ⊗ₘ ix) ≫ l ≫ ox)) := by
  have hoa' : dC.adjoint oa = ia := by rw [← hia, dC.adjoint_adjoint]
  have hox' : dC.adjoint ox = ix := by rw [← hix, dC.adjoint_adjoint]
  rw [dC.adjoint_comp, dC.adjoint_comp, SymPlGH.Decision.Spaces.Graded.adjoint_tensorHom, hia, hix, hox', h,
    dC.adjoint_comp, dC.adjoint_comp, SymPlGH.Decision.Spaces.Graded.adjoint_tensorHom, hoa', hia]
  simp only [Category.assoc, reassoc_of% hoa]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_comp_tensorHom']
  simp only [comp_whiskerRight, Category.assoc]
  rw [← tensorHom_id (oa ⊗ₘ oa), associator_naturality_assoc, tensorHom_comp_whiskerLeft',
    tensorHom_comp_tensorHom_assoc, hoa, Category.id_comp, id_tensorHom]

include hia hix hoa hox in
/-- **The Frobenius form of the adjoint of a right action, read through unitary isomorphisms.** -/
theorem conj_act_dagR (e : 𝟙_ C ⟶ a) (m : a ⊗ a ⟶ a) (r : x ⊗ a ⟶ x)
    (h : dC.adjoint r = (ρ_ x).inv ≫ (x ◁ (e ≫ dC.adjoint m)) ≫ (α_ x a a).inv ≫ (r ▷ a)) :
    dC.adjoint ((ix ⊗ₘ ia) ≫ r ≫ ox) = (ρ_ x').inv ≫ (x' ◁ ((e ≫ oa) ≫ dC.adjoint ((ia ⊗ₘ ia) ≫ m ≫ oa))) ≫
      (α_ x' a' a').inv ≫ (((ix ⊗ₘ ia) ≫ r ≫ ox) ▷ a') := by
  have hoa' : dC.adjoint oa = ia := by rw [← hia, dC.adjoint_adjoint]
  have hox' : dC.adjoint ox = ix := by rw [← hix, dC.adjoint_adjoint]
  rw [dC.adjoint_comp, dC.adjoint_comp, SymPlGH.Decision.Spaces.Graded.adjoint_tensorHom, hia, hix, hox', h,
    dC.adjoint_comp, dC.adjoint_comp, SymPlGH.Decision.Spaces.Graded.adjoint_tensorHom, hoa', hia]
  simp only [Category.assoc, reassoc_of% hoa]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, whiskerRight_comp_tensorHom']
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← id_tensorHom x' (oa ⊗ₘ oa), associator_inv_naturality_assoc, tensorHom_comp_whiskerRight',
    tensorHom_comp_tensorHom_assoc, hoa, Category.id_comp, tensorHom_id]

end Conj

end SymPlGH.Evaluation.Ordinary.TypedRecord
