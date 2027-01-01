module

public import SymPlGH.Decision.Spaces.Graded.GComp
public import SymPlGH.Decision.Spaces.Graded.GWrap

/-!
# Reductions in a context

Lemma 44.1 (for intersecting occurrences the two tested paths are used inside the common context) and
Section 44 (to add a context the subword is first reduced. Its comparison remains admissible in that
context by the closure of the allowed maps).

A reduction of a string `o` gives a reduction of `a o` (`SPath.cons`, each step moved one letter to the right) and of
`o q` (`SPath.suf`). The map of a step after a letter is the wrap of the step by that letter (`StepD.map_cons`); the
comparison of two reductions is transported to the context (`SPath.adm_cons`, `SPath.adm_suf`): for the prefix by the
tensor closure of the allowed maps with the identity of the letter, for the suffix by inserting its cup at the
innermost gap.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Spaces.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

open PObj

variable {κ Λ : Type} {R : κ → C} {D : Λ → C}
  {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
  {Φ : Factors} {ltr : GLetter Φ.n → GLetS (d := d) G} (Rs : GRules ltr)

variable (ltr) in
/-- The splitting of the string of a concatenation. -/
abbrev splitE (x y : List (GLetter Φ.n)) : (strS ltr (x ++ y)).V ⟶ (strS ltr x).V ⊗ (strS ltr y).V :=
  (splitS ltr x y).e.hom

/-- A transport of strings along an equality with a head is the whiskered transport of the tails. -/
theorem eqToHom_cons (a : GLetter Φ.n) {x y : List (GLetter Φ.n)} (h : x = y) :
    eqToHom (congrArg (fun l => (strS ltr l).V) (congrArg (a :: ·) h)) =
      (ltr a).g.s ◁ eqToHom (congrArg (fun l => (strS ltr l).V) h) := by
  subst h; simp only [eqToHom_refl, whiskerLeft_id]; rfl

/-- The splitting map of `a :: x` and `y` is the splitting of `x` and `y` whiskered by `a`, then
    reassociated. -/
theorem splitE_cons (a : GLetter Φ.n) (x y : List (GLetter Φ.n)) :
    splitE ltr (a :: x) y = (ltr a).g.s ◁ splitE ltr x y ≫ (α_ _ _ _).inv := rfl

/-- Splitting off the empty prefix is the inverse left unitor. -/
theorem splitE_nil (y : List (GLetter Φ.n)) : splitE ltr [] y = (λ_ _).inv := rfl

/-- **The pentagon of the splittings.** -/
theorem split_pentagon : ∀ (x y z : List (GLetter Φ.n)),
    splitE ltr (x ++ y) z ≫ splitE ltr x y ▷ (strS ltr z).V ≫ (α_ _ _ _).hom =
      eqToHom (congrArg (fun l => (strS ltr l).V) (List.append_assoc x y z)) ≫ splitE ltr x (y ++ z) ≫
        (strS ltr x).V ◁ splitE ltr y z
  | [], y, z => by
    rw [splitE_nil, splitE_nil]
    simp only [eqToHom_refl, Category.id_comp]
    show splitE ltr y z ≫ (λ_ (strS ltr y).V).inv ▷ (strS ltr z).V ≫ (α_ _ _ _).hom =
      (λ_ _).inv ≫ 𝟙_ C ◁ splitE ltr y z
    monoidal
  | a :: x, y, z => by
    have ih := split_pentagon x y z
    show splitE ltr (a :: (x ++ y)) z ≫ splitE ltr (a :: x) y ▷ (strS ltr z).V ≫ (α_ _ _ _).hom =
      eqToHom (congrArg (fun l => (strS ltr l).V) (congrArg (a :: ·) (List.append_assoc x y z))) ≫
        splitE ltr (a :: x) (y ++ z) ≫ (strS ltr (a :: x)).V ◁ splitE ltr y z
    rw [splitE_cons, splitE_cons, splitE_cons, eqToHom_cons a (List.append_assoc x y z)]
    dsimp only [strS, GStrand.prod, GStrand.letter]
    calc ((ltr a).g.s ◁ splitE ltr (x ++ y) z ≫ (α_ _ _ _).inv) ≫
          ((ltr a).g.s ◁ splitE ltr x y ≫ (α_ _ _ _).inv) ▷ (strS ltr z).V ≫ (α_ _ _ _).hom
        = (ltr a).g.s ◁ (splitE ltr (x ++ y) z ≫ splitE ltr x y ▷ (strS ltr z).V ≫ (α_ _ _ _).hom) ≫
            (α_ _ _ _).inv := by monoidal
      _ = (ltr a).g.s ◁ (eqToHom (congrArg (fun l => (strS ltr l).V) (List.append_assoc x y z)) ≫
            splitE ltr x (y ++ z) ≫ (strS ltr x).V ◁ splitE ltr y z) ≫ (α_ _ _ _).inv := by rw [ih]
      _ = _ := by
        simp only [whiskerLeft_comp, Category.assoc]
        refine congrArg ((ltr a).g.s ◁ eqToHom (congrArg (fun l => (strS ltr l).V)
          (List.append_assoc x y z)) ≫ ·) ?_
        monoidal

/-- Splitting commutes with transports of the suffix. -/
theorem splitE_eqToHom (p : List (GLetter Φ.n)) {y y' : List (GLetter Φ.n)} (h : y = y') :
    splitE ltr p y ≫ (strS ltr p).V ◁ eqToHom (congrArg (fun l => (strS ltr l).V) h) =
      eqToHom (congrArg (fun l => (strS ltr l).V) (congrArg (p ++ ·) h)) ≫ splitE ltr p y' := by
  subst h; simp

/-- **Splitting off a suffix after a decomposition** (two pentagons). -/
theorem split_suffix (p u q₀ q : List (GLetter Φ.n)) :
    splitE ltr (p ++ (u ++ q₀)) q ≫ (splitE ltr p (u ++ q₀) ≫ (strS ltr p).V ◁ splitE ltr u q₀) ▷
        (strS ltr q).V ≫ (α_ _ _ _).hom ≫ (strS ltr p).V ◁ (α_ _ _ _).hom =
      eqToHom (congrArg (fun l => (strS ltr l).V)
          (by simp only [List.append_assoc] : p ++ (u ++ q₀) ++ q = p ++ (u ++ (q₀ ++ q)))) ≫
        splitE ltr p (u ++ (q₀ ++ q)) ≫ (strS ltr p).V ◁ splitE ltr u (q₀ ++ q) ≫
          (strS ltr p).V ◁ (strS ltr u).V ◁ splitE ltr q₀ q := by
  have P1 := split_pentagon (ltr := ltr) p (u ++ q₀) q
  have P2 := split_pentagon (ltr := ltr) u q₀ q
  calc splitE ltr (p ++ (u ++ q₀)) q ≫ (splitE ltr p (u ++ q₀) ≫ (strS ltr p).V ◁ splitE ltr u q₀) ▷
        (strS ltr q).V ≫ (α_ _ _ _).hom ≫ (strS ltr p).V ◁ (α_ _ _ _).hom
      = (splitE ltr (p ++ (u ++ q₀)) q ≫ splitE ltr p (u ++ q₀) ▷ (strS ltr q).V ≫ (α_ _ _ _).hom) ≫
          (strS ltr p).V ◁ (splitE ltr u q₀ ▷ (strS ltr q).V ≫ (α_ _ _ _).hom) := by monoidal
    _ = (eqToHom (congrArg (fun l => (strS ltr l).V) (List.append_assoc p (u ++ q₀) q)) ≫
          splitE ltr p (u ++ q₀ ++ q) ≫ (strS ltr p).V ◁ splitE ltr (u ++ q₀) q) ≫
          (strS ltr p).V ◁ (splitE ltr u q₀ ▷ (strS ltr q).V ≫ (α_ _ _ _).hom) := by rw [P1]
    _ = eqToHom (congrArg (fun l => (strS ltr l).V) (List.append_assoc p (u ++ q₀) q)) ≫
          splitE ltr p (u ++ q₀ ++ q) ≫ (strS ltr p).V ◁ (splitE ltr (u ++ q₀) q ≫
            splitE ltr u q₀ ▷ (strS ltr q).V ≫ (α_ _ _ _).hom) := by
        simp only [Category.assoc, whiskerLeft_comp]
    _ = eqToHom (congrArg (fun l => (strS ltr l).V) (List.append_assoc p (u ++ q₀) q)) ≫
          (splitE ltr p (u ++ q₀ ++ q) ≫ (strS ltr p).V ◁ eqToHom (congrArg (fun l => (strS ltr l).V)
            (List.append_assoc u q₀ q))) ≫
          (strS ltr p).V ◁ (splitE ltr u (q₀ ++ q) ≫ (strS ltr u).V ◁ splitE ltr q₀ q) := by
        rw [P2]; simp only [Category.assoc, whiskerLeft_comp]
    _ = _ := by
        rw [splitE_eqToHom p (List.append_assoc u q₀ q)]
        simp only [Category.assoc, whiskerLeft_comp, eqToHom_trans_assoc]

/-- Splitting a string with a suffix is compatible with splitting the inner part. -/
theorem split_suffix_in (p u q₀ q : List (GLetter Φ.n)) :
    eqToHom (congrArg (fun l => (strS ltr l).V)
        (by simp only [List.append_assoc] : p ++ (u ++ q₀) ++ q = p ++ (u ++ (q₀ ++ q)))) ≫
      splitE ltr p (u ++ (q₀ ++ q)) ≫ (strS ltr p).V ◁ splitE ltr u (q₀ ++ q) =
    splitE ltr (p ++ (u ++ q₀)) q ≫ (splitE ltr p (u ++ q₀) ≫ (strS ltr p).V ◁ splitE ltr u q₀) ▷
        (strS ltr q).V ≫ (α_ _ _ _).hom ≫ (strS ltr p).V ◁ (α_ _ _ _).hom ≫
      (strS ltr p).V ◁ (strS ltr u).V ◁ (splitS ltr q₀ q).e.inv := by
  rw [← cancel_mono ((strS ltr p).V ◁ (strS ltr u).V ◁ splitE ltr q₀ q)]
  have e := split_suffix (ltr := ltr) p u q₀ q
  simp only [Category.assoc] at e ⊢
  rw [← e]
  simp only [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]

/-- Joining a string with a suffix is compatible with joining the inner part. -/
theorem split_suffix_out (p u q₀ q : List (GLetter Φ.n)) :
    ((strS ltr p).V ◁ (splitS ltr u (q₀ ++ q)).e.inv ≫ (splitS ltr p (u ++ (q₀ ++ q))).e.inv) ≫
      eqToHom (congrArg (fun l => (strS ltr l).V)
        (by simp only [List.append_assoc] : p ++ (u ++ (q₀ ++ q)) = p ++ (u ++ q₀) ++ q)) ≫
        splitE ltr (p ++ (u ++ q₀)) q =
    (strS ltr p).V ◁ (strS ltr u).V ◁ splitE ltr q₀ q ≫ (strS ltr p).V ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
      ((strS ltr p).V ◁ (splitS ltr u q₀).e.inv ≫ (splitS ltr p (u ++ q₀)).e.inv) ▷ (strS ltr q).V := by
  rw [← cancel_epi (eqToHom (congrArg (fun l => (strS ltr l).V)
        (by simp only [List.append_assoc] : p ++ (u ++ q₀) ++ q = p ++ (u ++ (q₀ ++ q)))) ≫
      splitE ltr p (u ++ (q₀ ++ q)) ≫ (strS ltr p).V ◁ splitE ltr u (q₀ ++ q))]
  have e := split_suffix (ltr := ltr) p u q₀ q
  simp only [Category.assoc] at e ⊢
  rw [← reassoc_of% e]
  simp only [← whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc, whiskerLeft_id, Category.id_comp,
    Iso.hom_inv_id, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id]
  simp only [splitE, MonoidalCategory.whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, id_whiskerRight,
    Category.comp_id]
  rw [← comp_whiskerRight]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, id_whiskerRight,
    Category.comp_id]

/-- The inverse splitting of `a :: x` and `y` reassociates and then applies the inverse splitting
    of `x` and `y`. -/
theorem splitE_inv_cons (a : GLetter Φ.n) (x y : List (GLetter Φ.n)) :
    (splitS ltr (a :: x) y).e.inv = (α_ _ _ _).hom ≫ (ltr a).g.s ◁ (splitS ltr x y).e.inv := rfl

/-- The identification of the strands of `a :: x` and `a :: y` is the identification of `x` and `y`
    whiskered by `a`. -/
theorem eqToHom_cons' (a : GLetter Φ.n) {x y : List (GLetter Φ.n)} (h : x = y) (h' : a :: x = a :: y) :
    eqToHom (congrArg (fun l => (strS ltr l).V) h') =
      (ltr a).g.s ◁ eqToHom (congrArg (fun l => (strS ltr l).V) h) := by
  subst h; simp only [eqToHom_refl, whiskerLeft_id]; rfl

/-- The forward map of the first identification of a step is the splitting into prefix, rule side
    and suffix. -/
theorem StepD.ι₁_hom {x : List (GLetter Φ.n)} (s : StepD Φ x) :
    (s.ι₁ (ltr := ltr)).e.hom = splitE ltr s.p _ ≫ (strS ltr s.p).V ◁ splitE ltr _ s.q := rfl

/-- The inverse of the second identification of a step is the joining of prefix, rule side and
    suffix. -/
theorem StepD.ι₂_inv {x : List (GLetter Φ.n)} (s : StepD Φ x) :
    (s.ι₂ (ltr := ltr)).e.inv =
      (strS ltr s.p).V ◁ (splitS ltr s.r.rhs s.q).e.inv ≫ (splitS ltr s.p (s.r.rhs ++ s.q)).e.inv := rfl

/-- A step moved one letter to the right. -/
def StepD.cons (a : GLetter Φ.n) {x : List (GLetter Φ.n)} (s : StepD Φ x) : StepD Φ (a :: x) :=
  ⟨a :: s.p, s.q, s.r, s.h, congrArg (a :: ·) s.hw⟩

/-- **The map of a step after a letter is its wrap by the letter.** -/
theorem StepD.map_cons (a : GLetter Φ.n) {x : List (GLetter Φ.n)} (s : StepD Φ x) :
    (s.cons a).map Rs = (GStrand.letter (ltr a)).wrapO (s.obj Rs).X (s.map Rs) ≫
      d.adjoint ((GStrand.letter (ltr a)).eP (strS ltr s.p) (Rs.B s.r s.h).X) ▷
        (strS ltr (a :: s.out)).V := by
  obtain ⟨p, q, r, h, rfl⟩ := s
  simp only [StepD.cons, StepD.map]
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp]
  rw [RuleD.stepS_eq_wrapO, RuleD.stepS_eq_wrapO, GStrand.wrapO_pre_post]
  erw [GStrand.wrapO_prod]
  rw [StepD.ι₁_hom, StepD.ι₂_inv, StepD.ι₁_hom, StepD.ι₂_inv]
  dsimp only [StepD.cons]
  rw [splitE_cons, splitE_inv_cons]
  dsimp only [StepD.out, strS, GStrand.prod]
  simp only [whiskerLeft_comp, Category.assoc]
  conv_rhs => rw [whisker_exchange, whisker_exchange_assoc]
  rw [tensorHom_def]
  monoidal

/-- A step followed by a suffix. -/
def StepD.suf (q : List (GLetter Φ.n)) {x : List (GLetter Φ.n)} (s : StepD Φ x) : StepD Φ (x ++ q) :=
  ⟨s.p, s.q ++ q, s.r, s.h, (congrArg (· ++ q) s.hw).trans (by simp only [List.append_assoc])⟩

/-- The output of a step followed by a suffix is the output of the suffixed step. -/
theorem StepD.suf_out (q : List (GLetter Φ.n)) {x : List (GLetter Φ.n)} (s : StepD Φ x) :
    s.out ++ q = (s.suf q).out := by
  simp only [StepD.out, StepD.suf, List.append_assoc]

/-- **The map of a step followed by a suffix** is the map of the step with the suffix passing. -/
theorem StepD.map_suf (q : List (GLetter Φ.n)) {x : List (GLetter Φ.n)} (s : StepD Φ x) :
    (s.suf q).map Rs ≫ (s.obj Rs).X ◁ (eqToHom (congrArg (fun l => (strS ltr l).V) (s.suf_out q).symm) ≫
      splitE ltr s.out q) = splitE ltr x q ≫ s.map Rs ▷ (strS ltr q).V ≫ (α_ _ _ _).hom := by
  obtain ⟨p, q₀, r, h, rfl⟩ := s
  have hN := (Rs.rd r h).stepV_nat (strS ltr p) (splitE ltr q₀ q)
  have hS := (Rs.rd r h).stepV_suf (strS ltr p) (strS ltr q₀).V (strS ltr q).V
  simp only [RuleD.stepV] at hN hS
  have hN' : (strS ltr p).wrapO (Rs.B r h).X ((Rs.R r h) ▷ (strS ltr (q₀ ++ q)).V ≫ (α_ _ _ _).hom) =
      (strS ltr p).V ◁ (strS ltr (r.lhs Φ)).V ◁ splitE ltr q₀ q ≫
        (strS ltr p).wrapO (Rs.B r h).X ((Rs.R r h) ▷ ((strS ltr q₀).V ⊗ (strS ltr q).V) ≫ (α_ _ _ _).hom) ≫
          _ ◁ ((strS ltr p).V ◁ (strS ltr r.rhs).V ◁ (splitS ltr q₀ q).e.inv) := by
    rw [reassoc_of% hN]
    simp only [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]
  have hI := split_suffix_in (ltr := ltr) p (r.lhs Φ) q₀ q
  have hO := congrArg (((strS ltr p).V ⊗ ((Rs.B r h).X ⊗ (strS ltr p).Vb)) ◁ ·)
    (split_suffix_out (ltr := ltr) p r.rhs q₀ q)
  simp only [whiskerLeft_comp, Category.assoc] at hO hI
  simp only [StepD.map, StepD.suf, StepD.out]
  rw [StepD.ι₁_hom, StepD.ι₂_inv, StepD.ι₁_hom, StepD.ι₂_inv, RuleD.stepS_eq_wrapO, RuleD.stepS_eq_wrapO]
  dsimp only
  simp only [eqToHom_refl, Category.id_comp, Category.assoc, whiskerLeft_comp]
  rw [reassoc_of% hI, hN']
  simp only [Category.assoc]
  rw [hO]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
    Category.id_comp, Category.assoc]
  rw [hS]
  generalize (splitS ltr r.rhs q₀).e.inv = E₁
  generalize (splitS ltr p (r.rhs ++ q₀)).e.inv = E₂
  generalize splitE ltr p (Rule.lhs Φ r ++ q₀) = E₃
  generalize splitE ltr (Rule.lhs Φ r) q₀ = E₄
  generalize splitE ltr (p ++ (Rule.lhs Φ r ++ q₀)) q = E₅
  monoidal

namespace SPath

/-- A reduction moved one letter to the right. -/
def cons (a : GLetter Φ.n) : {x : List (GLetter Φ.n)} → SPath Φ x → SPath Φ (a :: x)
  | _, done _ => done _
  | _, step s rest => step (s.cons a) (cons a rest)

/-- Prefixing a reduction by a letter prefixes its final string. -/
theorem cons_last (a : GLetter Φ.n) : ∀ {x : List (GLetter Φ.n)} (P : SPath Φ x),
    (cons a P).last = a :: P.last
  | _, done _ => rfl
  | _, step _ rest => cons_last a rest

/-- A reduction with at least one step. -/
def IsStep : {x : List (GLetter Φ.n)} → SPath Φ x → Prop
  | _, done _ => False
  | _, step _ _ => True

/-- The regrouping of the objects of a reduction moved one letter to the right. -/
def νc (a : GLetter Φ.n) : {x : List (GLetter Φ.n)} → (P : SPath Φ x) →
    ((GStrand.letter (ltr a)).F (P.obj Rs)).X ⟶ ((cons a P).obj Rs).X
  | _, done _ => 0
  | _, step s (done _) => (GStrand.letter (ltr a)).V ◁ ((ρ_ (s.obj Rs).X).hom ▷ (GStrand.letter (ltr a)).Vb) ≫
      d.adjoint ((GStrand.letter (ltr a)).eP (strS ltr s.p) (Rs.B s.r s.h).X) ≫ (ρ_ _).inv
  | _, step s (step s' rest) =>
      d.adjoint (muE (GStrand.letter (ltr a)).ev (s.obj Rs).X ((step s' rest).obj Rs).X) ≫
        (d.adjoint ((GStrand.letter (ltr a)).eP (strS ltr s.p) (Rs.B s.r s.h).X) ⊗ₘ νc a (step s' rest))

/-- For a step, the map `νc` is a map of the presented objects. -/
theorem mem_νc (a : GLetter Φ.n) : ∀ {x : List (GLetter Φ.n)} (P : SPath Φ x), P.IsStep →
    Mem ((GStrand.letter (ltr a)).F (P.obj Rs)) ((cons a P).obj Rs) (P.νc Rs a)
  | _, done _, h => h.elim
  | _, step s (done _), _ =>
    ((GStrand.letter (ltr a)).mem_wrap (Mem.rightUnitor (s.obj Rs))).comp
      ((Pres.mem_ofUnitary_adjoint ((GStrand.letter (ltr a)).F ((strS ltr s.p).F (Rs.B s.r s.h)))
        ((GStrand.letter (ltr a)).eP (strS ltr s.p) (Rs.B s.r s.h).X) (GStrand.eProgram_u _ _ _)
        (GStrand.eProgram_u' _ _ _)).comp (GStrand.mem_rho_inv _))
  | _, step s (step s' rest), _ =>
    ((GStrand.letter (ltr a)).mem_mu _ _).adjoint.comp
      ((Pres.mem_ofUnitary_adjoint ((GStrand.letter (ltr a)).F ((strS ltr s.p).F (Rs.B s.r s.h)))
        ((GStrand.letter (ltr a)).eP (strS ltr s.p) (Rs.B s.r s.h).X) (GStrand.eProgram_u _ _ _)
        (GStrand.eProgram_u' _ _ _)).tensor (mem_νc a (step s' rest) trivial))

/-- **The map of a reduction moved one letter to the right** is the wrap of its map by the letter, followed by a
regrouping of the objects in `T`. -/
theorem cons_mapTo (a : GLetter Φ.n) : ∀ {x : List (GLetter Φ.n)} (P : SPath Φ x), P.IsStep →
    ∀ (y : List (GLetter Φ.n)) (h : P.last = y) (h' : (cons a P).last = a :: y),
      (cons a P).mapTo Rs h' = (GStrand.letter (ltr a)).wrapO (P.obj Rs).X (P.mapTo Rs h) ≫
        P.νc Rs a ▷ (strS ltr (a :: y)).V
  | _, done _, hs, _, _, _ => hs.elim
  | _, step s (done _), _, y, h, h' => by
    subst h
    show (step (s.cons a) (done (a :: s.out))).mapTo Rs h' =
      (GStrand.letter (ltr a)).wrapO ((s.obj Rs).X ⊗ (ofWord _ .empty).X)
        ((step s (done _)).mapTo Rs rfl) ≫ (step s (done _)).νc Rs a ▷ (strS ltr (a :: s.out)).V
    rw [mapTo_step]
    erw [mapTo_step]
    have e1 : (done (a :: s.out)).mapTo Rs h' = (λ_ _).inv := by
      simp only [mapTo, map]
      erw [eqToHom_refl, whiskerLeft_id, Category.comp_id]
    have e2 : (done s.out).mapTo Rs (rfl : (done s.out).last = s.out) = (λ_ _).inv := by
      simp only [mapTo, map]
      erw [eqToHom_refl, whiskerLeft_id, Category.comp_id]
    erw [e1, e2]
    rw [StepD.map_cons]
    exact GStrand.wrapO_unit' _ _ _
  | _, step s (step s' rest), _, y, h, h' => by
    subst h
    show (step (s.cons a) (cons a (step s' rest))).mapTo Rs h' =
      (GStrand.letter (ltr a)).wrapO ((s.obj Rs).X ⊗ ((step s' rest).obj Rs).X)
        ((step s (step s' rest)).mapTo Rs rfl) ≫
          (step s (step s' rest)).νc Rs a ▷ (strS ltr (a :: (step s' rest).last)).V
    rw [mapTo_step]
    erw [mapTo_step]
    erw [cons_mapTo a (step s' rest) trivial _ rfl h']
    rw [StepD.map_cons]
    exact GStrand.wrapO_comp' _ _ _ _ _

/-- **The comparison of two reductions is kept by a letter in front** (Section 44, prefix closure). -/
theorem adm_cons (a : GLetter Φ.n) {x y : List (GLetter Φ.n)} (H J : SPath Φ x) (hHs : H.IsStep)
    (hJs : J.IsStep) (hH : H.last = y) (hJ : J.last = y) (hH' : (cons a H).last = a :: y)
    (hJ' : (cons a J).last = a :: y)
    (hadm : (strS ltr y).Adm (A := J.obj Rs) (B := H.obj Rs) (d.adjoint (J.mapTo Rs hJ) ≫ H.mapTo Rs hH)) :
    (strS ltr (a :: y)).Adm (A := (cons a J).obj Rs) (B := (cons a H).obj Rs)
      (d.adjoint ((cons a J).mapTo Rs hJ') ≫ (cons a H).mapTo Rs hH') := by
  rw [cons_mapTo Rs a H hHs y hH hH', cons_mapTo Rs a J hJs y hJ hJ']
  have hT := GStrand.Adm.tensSl (GStrand.letter (ltr a)) (strS ltr y)
    (A := ofWord _ .empty) (B := ofWord _ .empty) (A' := J.obj Rs) (B' := H.obj Rs)
    (GStrand.Adm.id (S := GStrand.letter (ltr a)) (ofWord _ .empty)) hadm
  refine GStrand.Adm.congr (GStrand.wrapO_conj _ (strS ltr y) _ _ _ _) ?_
  refine GStrand.Adm.congr ?_ (GStrand.Adm.post ((Mem.leftUnitor _).comp (mem_νc Rs a H hHs))
    (GStrand.Adm.pre ((mem_νc Rs a J hJs).adjoint.comp (Mem.leftUnitor _).adjoint) hT))
  simp only [d.adjoint_leftUnitor, Category.assoc]
  exact (Category.assoc _ _ _).symm

end SPath

end SymPlGH.Decision.Spaces.Graded
