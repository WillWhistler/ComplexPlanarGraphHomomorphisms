module

public import SymPlGH.Decision.Spaces.Pair.RelabelPass

/-!
# The constructions of the word lemma along a relabelling word functor

See Lemma 43.2. The maps on which the finite tests of Lemma 43.2 are stated are
composites of whiskerings, associators, unitors and adjoints of the data. A relabelling word
functor carries each of them to the same construction on the image data: `term`, `pair`,
`star'`, `qmap`, `bHat`, the transitions `trans`, the tests `bTest` and the prefixes `pre`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Words

universe u v u' v'

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K]
variable {K' : Type u'} [Category.{v'} K'] [MonoidalCategory K'] [Preadditive K'] [Linear ℂ K']
  [MonoidalPreadditive K'] [MonoidalLinear ℂ K']
variable {dK : MonoidalDagger K} {dK' : MonoidalDagger K'}
variable {κ Λ κ' Λ' : Type} {eΛ : Λ ≃ Λ'} {eκ : κ ≃ κ'}
variable {R : κ → K} {D : Λ → K} {R' : κ' → K'} {D' : Λ' → K'}

namespace RelabelFunctor

variable (Φ : RelabelFunctor dK dK' (gl R D) (gl R' D') (Sum.map eΛ eκ))
  (P : LetterPassages κ Λ R D)

/-- Relabelling sends the term of `H` built from `b` and `s` to the term of the relabelled maps. -/
theorem nrmR_term {i j : Option κ} {B U V : Word Λ} (b : rem R i ⊗ real D B ⟶ rem R j)
    (s : real D U ⟶ real D B ⊗ real D V) :
    Φ.nrmR (Words.term b s) = Words.term (Φ.bmapR rfl rfl b) (Φ.symR (V := .tensor B V) rfl rfl s) := by
  unfold nrmR Words.term
  rw [Φ.on_comp_at (.tensor (remW Λ i) (symW κ (.tensor B V))) (rem R i ⊗ (real D B ⊗ real D V))
      (rem R' (i.map eκ) ⊗ (real D' (wmap eΛ B) ⊗ real D' (wmap eΛ V))),
    Φ.on_comp_at (.tensor (.tensor (remW Λ i) (symW κ B)) (symW κ V))
      ((rem R i ⊗ real D B) ⊗ real D V)
      ((rem R' (i.map eκ) ⊗ real D' (wmap eΛ B)) ⊗ real D' (wmap eΛ V)),
    Φ.on_whiskerLeft, Φ.on_associator_inv (X := remW Λ i) (Y := symW κ B) (Z := symW κ V),
    Φ.on_whiskerRight]
  all_goals relabel_word_ident

/-- Relabelling sends the pair `b'(b 1)` to the pair of the relabelled maps. -/
theorem nrmR_pair {i j k : Option κ} {B B' : Word Λ} (b : rem R i ⊗ real D B ⟶ rem R j)
    (b' : rem R j ⊗ real D B' ⟶ rem R k) :
    Φ.nrmR (Words.pair b b') = Words.pair (Φ.bmapR rfl rfl b) (Φ.bmapR rfl rfl b') := by
  unfold nrmR Words.pair
  rw [Φ.on_comp_at (.tensor (.tensor (remW Λ i) (symW κ B)) (symW κ B'))
      ((rem R i ⊗ real D B) ⊗ real D B')
      ((rem R' (i.map eκ) ⊗ real D' (wmap eΛ B)) ⊗ real D' (wmap eΛ B')),
    Φ.on_comp_at (.tensor (remW Λ j) (symW κ B')) (rem R j ⊗ real D B')
      (rem R' (j.map eκ) ⊗ real D' (wmap eΛ B')),
    Φ.on_comp_at (remW Λ k) (rem R k) (rem R' (k.map eκ)),
    Φ.on_associator_inv (X := remW Λ i) (Y := symW κ B) (Z := symW κ B'),
    Φ.on_whiskerRight, Φ.on_rightUnitor_inv]
  all_goals relabel_word_ident

/-- Relabelling sends the adjoint term `b*` to that of the relabelled map. -/
theorem nrmR_star' {i j : Option κ} {B : Word Λ} (b : rem R i ⊗ real D B ⟶ rem R j) :
    Φ.nrmR (star' (d := dK) b) = star' (d := dK') (Φ.bmapR rfl rfl b) := by
  unfold nrmR star'
  rw [Φ.on_comp_at (remW Λ j) (rem R j) (rem R' (j.map eκ)), Φ.on_rightUnitor, Φ.on_adjoint]
  all_goals relabel_word_ident

/-- Relabelling sends `b̂` to the hat of the relabelled map. -/
theorem nrmR_bHat {i j : Option κ} {B : Word Λ} (b : rem R i ⊗ real D B ⟶ rem R j) :
    Φ.nrmR (bHat b) = bHat (Φ.bmapR rfl rfl b) := by
  unfold nrmR bHat
  rw [Φ.on_comp_at (remW Λ j) (rem R j) (rem R' (j.map eκ)), Φ.on_rightUnitor_inv]
  all_goals relabel_word_ident

/-- Relabelling sends the query map to the relabelled query map. -/
theorem nrmR_qmap (l : κ) {U W : Word Λ} (f : real D U ⟶ real D W) :
    Φ.nrmR (i := some l) (j := some l) (qmap (d := dK) P l f) =
      qmap (d := dK') (P.mapR Φ) (eκ l) (Φ.symR rfl rfl f) := by
  unfold nrmR qmap
  rw [Φ.on_comp_at (.tensor (symW κ U) (.letter (.inr l))) (real D U ⊗ R l)
      (real D' (wmap eΛ U) ⊗ R' (eκ l)),
    Φ.on_comp_at (.tensor (symW κ W) (.letter (.inr l))) (real D W ⊗ R l)
      (real D' (wmap eΛ W) ⊗ R' (eκ l)), Φ.on_adjoint]
  erw [Φ.on_passLetter P (.inr l) U, Φ.on_passLetter P (.inr l) W]
  rw [Φ.on_whiskerRight]
  all_goals rfl

/-- A relabelling word functor sends the transition through a block to the relabelled transition. -/
theorem on_trans {i : Option κ} {l : κ} (U : Word Λ) (x : Block R D (rem R i ⊗ gl R D (.inr l))) :
    Φ.on (X := .tensor (.tensor (remW Λ i) (symW κ U)) (.letter (.inr l)))
      (Y := .tensor (remW Λ x.1) (symW κ (.tensor x.2.1 U)))
      (A' := (rem R' (i.map eκ) ⊗ real D' (wmap eΛ U)) ⊗ R' (eκ l))
      (B' := normal R' D' (x.1.map eκ) (.tensor (wmap eΛ x.2.1) (wmap eΛ U)))
      (by relabel_word_ident) (by relabel_word_ident) (by relabel_word_ident) (by relabel_word_ident) (Words.trans P U x) =
      Words.trans (P.mapR Φ) (wmap eΛ U) (Φ.blockR rfl rfl x) := by
  unfold Words.trans
  rw [Φ.on_comp_at (.tensor (remW Λ i) (.tensor (symW κ U) (.letter (.inr l))))
      (rem R i ⊗ (real D U ⊗ R l)) (rem R' (i.map eκ) ⊗ (real D' (wmap eΛ U) ⊗ R' (eκ l))),
    Φ.on_comp_at (.tensor (remW Λ i) (.tensor (.letter (.inr l)) (symW κ U)))
      (rem R i ⊗ (R l ⊗ real D U)) (rem R' (i.map eκ) ⊗ (R' (eκ l) ⊗ real D' (wmap eΛ U))),
    Φ.on_comp_at (.tensor (.tensor (remW Λ i) (.letter (.inr l))) (symW κ U))
      ((rem R i ⊗ R l) ⊗ real D U) ((rem R' (i.map eκ) ⊗ R' (eκ l)) ⊗ real D' (wmap eΛ U)),
    Φ.on_comp_at (.tensor (.tensor (remW Λ x.1) (symW κ x.2.1)) (symW κ U))
      ((rem R x.1 ⊗ real D x.2.1) ⊗ real D U)
      ((rem R' (x.1.map eκ) ⊗ real D' (wmap eΛ x.2.1)) ⊗ real D' (wmap eΛ U)),
    Φ.on_associator (X := remW Λ i) (Y := symW κ U) (Z := .letter (.inr l)),
    Φ.on_whiskerLeft]
  erw [Φ.on_passLetter P (.inr l) U]
  rw [Φ.on_associator_inv (X := remW Λ i) (Y := .letter (.inr l)) (Z := symW κ U),
    Φ.on_whiskerRight, Φ.on_associator (X := remW Λ x.1) (Y := symW κ x.2.1) (Z := symW κ U)]
  all_goals first | rfl | relabel_word_ident

/-- Relabelling sends the test map of `b` to the test map of the relabelled data. -/
theorem nrmR_bTest {i j : Option κ} {l : κ} {B : Word Λ} (b : rem R i ⊗ real D B ⟶ rem R j)
    (x : Block R D (rem R i ⊗ gl R D (.inr l))) (y : Block R D (rem R j ⊗ gl R D (.inr l))) :
    Φ.nrmR (bTest (d := dK) P b x y) =
      bTest (d := dK') (P.mapR Φ) (Φ.bmapR rfl rfl b) (Φ.blockR rfl rfl x) (Φ.blockR rfl rfl y) := by
  unfold nrmR bTest
  rw [Φ.on_comp_at (.tensor (.tensor (remW Λ i) (symW κ B)) (.letter (.inr l)))
      ((rem R i ⊗ real D B) ⊗ R l) ((rem R' (i.map eκ) ⊗ real D' (wmap eΛ B)) ⊗ R' (eκ l)),
    Φ.on_comp_at (.tensor (.tensor (remW Λ j) (symW κ .empty)) (.letter (.inr l)))
      ((rem R j ⊗ real D .empty) ⊗ R l) ((rem R' (j.map eκ) ⊗ real D' .empty) ⊗ R' (eκ l)),
    Φ.on_adjoint]
  erw [Φ.on_trans P B x, Φ.on_trans P .empty y]
  rw [Φ.on_whiskerRight]
  erw [Φ.nrmR_bHat b]
  all_goals first | rfl | relabel_word_ident

/-- Relabelling sends the prefix map of two blocks to the prefix map of the relabelled blocks. -/
theorem nrmR_pre {i : Option κ} {m m' : κ} {U W : Word Λ}
    (x : Block R D (rem R i ⊗ gl R D (.inr m))) (y : Block R D (rem R i ⊗ gl R D (.inr m')))
    (g : gl R D (.inr m) ⊗ real D U ⟶ gl R D (.inr m') ⊗ real D W) :
    Φ.nrmR (pre (d := dK) x y g) =
      pre (d := dK') (Φ.blockR rfl rfl x) (Φ.blockR rfl rfl y)
        (Φ.nrmR (i := some m) (j := some m') g) := by
  unfold nrmR pre
  rw [Φ.on_comp_at (.tensor (.tensor (remW Λ x.1) (symW κ x.2.1)) (symW κ U))
      ((rem R x.1 ⊗ real D x.2.1) ⊗ real D U)
      ((rem R' (x.1.map eκ) ⊗ real D' (wmap eΛ x.2.1)) ⊗ real D' (wmap eΛ U)),
    Φ.on_comp_at (.tensor (.tensor (remW Λ i) (.letter (.inr m))) (symW κ U))
      ((rem R i ⊗ R m) ⊗ real D U) ((rem R' (i.map eκ) ⊗ R' (eκ m)) ⊗ real D' (wmap eΛ U)),
    Φ.on_comp_at (.tensor (remW Λ i) (.tensor (.letter (.inr m)) (symW κ U)))
      (rem R i ⊗ (R m ⊗ real D U)) (rem R' (i.map eκ) ⊗ (R' (eκ m) ⊗ real D' (wmap eΛ U))),
    Φ.on_comp_at (.tensor (remW Λ i) (.tensor (.letter (.inr m')) (symW κ W)))
      (rem R i ⊗ (R m' ⊗ real D W)) (rem R' (i.map eκ) ⊗ (R' (eκ m') ⊗ real D' (wmap eΛ W))),
    Φ.on_comp_at (.tensor (.tensor (remW Λ i) (.letter (.inr m'))) (symW κ W))
      ((rem R i ⊗ R m') ⊗ real D W) ((rem R' (i.map eκ) ⊗ R' (eκ m')) ⊗ real D' (wmap eΛ W)),
    Φ.on_comp_at (.tensor (.tensor (remW Λ y.1) (symW κ y.2.1)) (symW κ W))
      ((rem R y.1 ⊗ real D y.2.1) ⊗ real D W)
      ((rem R' (y.1.map eκ) ⊗ real D' (wmap eΛ y.2.1)) ⊗ real D' (wmap eΛ W)),
    Φ.on_associator_inv (X := remW Λ x.1) (Y := symW κ x.2.1) (Z := symW κ U),
    Φ.on_whiskerRight, Φ.on_adjoint,
    Φ.on_associator (X := remW Λ i) (Y := .letter (.inr m)) (Z := symW κ U),
    Φ.on_whiskerLeft,
    Φ.on_associator_inv (X := remW Λ i) (Y := .letter (.inr m')) (Z := symW κ W),
    Φ.on_whiskerRight,
    Φ.on_associator (X := remW Λ y.1) (Y := symW κ y.2.1) (Z := symW κ W)]
  all_goals first | rfl | relabel_word_ident

/-- Two composites of maps that agree pointwise give the same mapped list. -/
theorem map_map_congr {α β β' γ : Type*} {l : List α} {g : α → β} {f : β → γ} {k : α → β'}
    {h : β' → γ} (H : ∀ a, f (g a) = h (k a)) : (l.map g).map f = (l.map k).map h := by
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun a _ => H a

/-- Two maps into a normal word that agree as maps are equal. -/
theorem block_ext {C : Type*} [Category C] [MonoidalCategory C] {R₀ : κ' → C} {D₀ : Λ' → C}
    {A : C} {k : Option κ'} {V : Word Λ'} {f g : A ⟶ normal R₀ D₀ k V} (h : f = g) :
    (⟨k, V, f⟩ : Block R₀ D₀ A) = ⟨k, V, g⟩ := by
  rw [h]

/-- The image of a block of an encoding. -/
def encR {i : Option κ} {U : Word Λ} {Y : Word (Λ ⊕ κ)}
    (p : Block R D (normal R D i U ⊗ real (gl R D) Y)) :
    Block R' D' (normal R' D' (i.map eκ) (wmap eΛ U) ⊗ real (gl R' D') (wmap (Sum.map eΛ eκ) Y)) :=
  ⟨p.1.map eκ, wmap eΛ p.2.1, Φ.on (X := .tensor (.tensor (remW Λ i) (symW κ U)) Y)
    (Y := .tensor (remW Λ p.1) (symW κ p.2.1)) (by relabel_word_ident) (by relabel_word_ident) (by relabel_word_ident) (by relabel_word_ident) p.2.2⟩

/-- **The encodings of the image data are the images of the encodings.** -/
theorem enc_mapR (E : Decompositions κ Λ R D) : ∀ (Y : Word (Λ ⊕ κ)) (i : Option κ) (U : Word Λ),
    enc (P.mapR Φ) (E.mapR Φ) (wmap (Sum.map eΛ eκ) Y) (i.map eκ) (wmap eΛ U) =
      (enc P E Y i U).map Φ.encR
  | .empty, i, U => by
    simp only [wmap, enc]
    refine congrArg (· :: []) (block_ext ?_)
    exact (Φ.on_rightUnitor (X := .tensor (remW Λ i) (symW κ U)) (by relabel_word_ident) (by relabel_word_ident) _ _).symm
  | .letter (.inl a), i, U => by
    simp only [wmap, Sum.map_inl, enc]
    refine congrArg (· :: []) (block_ext ?_)
    symm
    rw [Φ.on_comp_at (.tensor (remW Λ i) (.tensor (symW κ U) (.letter (.inl a))))
        (rem R i ⊗ (real D U ⊗ D a))
        (rem R' (i.map eκ) ⊗ (real D' (wmap eΛ U) ⊗ gl R' D' (Sum.map eΛ eκ (.inl a)))),
      Φ.on_associator (X := remW Λ i) (Y := symW κ U) (Z := .letter (.inl a)),
      Φ.on_whiskerLeft]
    erw [Φ.on_passLetter P (.inl a) U]
    all_goals first | rfl | relabel_word_ident
  | .letter (.inr l), i, U => by
    simp only [wmap, Sum.map_inr, enc, Decompositions.blocks_mapR]
    refine map_map_congr fun x => ?_
    exact block_ext (Φ.on_trans P U x).symm
  | .tensor Y₁ Y₂, i, U => by
    simp only [wmap, enc]
    rw [enc_mapR E Y₁ i U, List.flatMap_map, List.map_flatMap]
    refine congrArg (fun F => List.flatMap F _) (funext fun p => ?_)
    erw [enc_mapR E Y₂ p.1 p.2.1]
    refine map_map_congr fun q => ?_
    refine block_ext ?_
    symm
    rw [Φ.on_comp_at (.tensor (.tensor (.tensor (remW Λ i) (symW κ U)) Y₁) Y₂)
        ((normal R D i U ⊗ real (gl R D) Y₁) ⊗ real (gl R D) Y₂)
        ((normal R' D' (i.map eκ) (wmap eΛ U) ⊗ real (gl R' D') (wmap (Sum.map eΛ eκ) Y₁)) ⊗
          real (gl R' D') (wmap (Sum.map eΛ eκ) Y₂)),
      Φ.on_comp_at (.tensor (.tensor (remW Λ p.1) (symW κ p.2.1)) Y₂)
        (normal R D p.1 p.2.1 ⊗ real (gl R D) Y₂)
        (normal R' D' (p.1.map eκ) (wmap eΛ p.2.1) ⊗ real (gl R' D') (wmap (Sum.map eΛ eκ) Y₂)),
      Φ.on_associator_inv (X := .tensor (remW Λ i) (symW κ U)) (Y := Y₁) (Z := Y₂),
      Φ.on_whiskerRight]
    all_goals first | rfl | relabel_word_ident

end RelabelFunctor

end SymPlGH.Decision.Spaces.Pair
