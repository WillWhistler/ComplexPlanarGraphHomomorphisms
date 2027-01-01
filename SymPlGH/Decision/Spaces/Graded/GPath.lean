module

public import SymPlGH.Decision.Spaces.Graded.GRule
public import SymPlGH.Decision.Spaces.Graded.GIso
public import SymPlGH.Decision.Spaces.Graded.Strings

/-!
# Reductions of strings

See Lemma 44.1. The strings of the grade words of Section 44 (`Factors`, `GLetter`, `Factors.Step`) are read as strands
through a choice of grading letter for each letter (`strS`); a concatenation is the nested product up to an
isomorphism of strands (`splitS`). The relations of Section 44 are given for the strings `lhs r`,
`rhs r` of the legal rules
(`GRules`). A step (`StepD`) is a legal rule at a bare occurrence `w = p (lhs r) q`; its map applies `R` and slides
`B_r` to the left of `p` (`stepMap`). A reduction is a sequence of steps (`Path`), with its accumulated presented
object (`Path.obj`) and its map `w → obj · last` (`Path.map`), an isometry up to a positive scalar (`Path.map_iso`).

Conjugating an admissible map by a step on both ends gives an admissible map (`StepD.adm`, Section 44), and
likewise for a reduction (`Path.adm_conj`). Every string has a complete reduction (`Path.exists_complete`).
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

namespace RuleD

variable {τ : Type} {L : τ → C} {T : WordCat L d} (r : RuleD T)

/-- The step is an isometry up to `κ λ_p`. -/
theorem stepS_iso (P Q : GStrand T) :
    r.stepS P Q ≫ d.adjoint (r.stepS P Q) = ((r.κ * P.lam : ℝ) : ℂ) • 𝟙 _ := by
  unfold stepS
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    adjoint_assoc_inv, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, GStrand.slide_iso]
  simp only [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id]
  rw [← whiskerLeft_comp, ← comp_whiskerRight, r.R_iso]
  simp only [MonoidalLinear.smul_whiskerRight, id_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    whiskerLeft_id, smul_smul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  push_cast; ring

end RuleD

variable {κ Λ : Type} {R : κ → C} {D : Λ → C}
  {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

section Strings

variable {Φ : Factors} (ltr : GLetter Φ.n → GLetS (d := d) G)

/-- **The strand of a string.** -/
def strS : List (GLetter Φ.n) → GStrand (genWordCat d G)
  | [] => GStrand.unit _
  | x :: w => (GStrand.letter (ltr x)).prod (strS w)

/-- **The strand of a concatenation** is the nested product. -/
def splitS : (x y : List (GLetter Φ.n)) → SIso (strS ltr (x ++ y)) ((strS ltr x).prod (strS ltr y))
  | [], y => SIso.unitL (strS ltr y)
  | a :: x, y => (SIso.prodLeft (GStrand.letter (ltr a)) (splitS x y)).trans
      (SIso.assoc (GStrand.letter (ltr a)) (strS ltr x) (strS ltr y))

/-- **The rules of a string system** (for Lemma 44.1): for each legal rule `r : u → v` a presented object `B_r` and an
isometry up to `κ_r > 0`, `R : u → B_r v`. -/
structure GRules where
  B : (r : Rule Φ.n) → r.Legal Φ → PObj (genWordCat d G)
  R : (r : Rule Φ.n) → (h : r.Legal Φ) → (strS ltr (r.lhs Φ)).V ⟶ (B r h).X ⊗ (strS ltr r.rhs).V
  κ : (r : Rule Φ.n) → r.Legal Φ → ℝ
  κ_pos : ∀ r h, 0 < κ r h
  R_iso : ∀ r h, R r h ≫ d.adjoint (R r h) = (κ r h : ℂ) • 𝟙 _

variable {ltr}

/-- The rule of a legal rule. -/
@[reducible] def GRules.rd (Rs : GRules ltr) (r : Rule Φ.n) (h : r.Legal Φ) : RuleD (genWordCat d G) :=
  ⟨strS ltr (r.lhs Φ), strS ltr r.rhs, Rs.B r h, Rs.R r h, Rs.κ r h, Rs.κ_pos r h, Rs.R_iso r h⟩

variable (Φ) in
/-- **A step**: a legal rule at a bare occurrence of its left side. -/
structure StepD (w : List (GLetter Φ.n)) where
  p : List (GLetter Φ.n)
  q : List (GLetter Φ.n)
  r : Rule Φ.n
  h : r.Legal Φ
  hw : w = p ++ (r.lhs Φ ++ q)

/-- The string after the step. -/
def StepD.out {w : List (GLetter Φ.n)} (s : StepD Φ w) : List (GLetter Φ.n) := s.p ++ (s.r.rhs ++ s.q)

/-- Every step datum is a step of the string system. -/
theorem StepD.step {w : List (GLetter Φ.n)} (s : StepD Φ w) : Φ.Step w s.out :=
  ⟨s.p, s.q, s.r, s.h, s.hw.trans (List.append_assoc _ _ _).symm, (List.append_assoc _ _ _).symm⟩

variable (Rs : GRules ltr)

/-- The presented object produced by a step: `B_r` slid to the left of `p`. -/
@[reducible] def StepD.obj {w : List (GLetter Φ.n)} (s : StepD Φ w) : PObj (genWordCat d G) :=
  (strS ltr s.p).F (Rs.B s.r s.h)

/-- The decomposition of the input string of a step. -/
def StepD.ι₁ {w : List (GLetter Φ.n)} (s : StepD Φ w) :
    SIso (strS ltr (s.p ++ (s.r.lhs Φ ++ s.q)))
      ((strS ltr s.p).prod ((strS ltr (s.r.lhs Φ)).prod (strS ltr s.q))) :=
  (splitS ltr s.p _).trans (SIso.prodLeft _ (splitS ltr _ s.q))

/-- The decomposition of the output string of a step. -/
def StepD.ι₂ {w : List (GLetter Φ.n)} (s : StepD Φ w) :
    SIso (strS ltr s.out) ((strS ltr s.p).prod ((strS ltr s.r.rhs).prod (strS ltr s.q))) :=
  (splitS ltr s.p _).trans (SIso.prodLeft _ (splitS ltr _ s.q))

/-- **The map of a step.** -/
def StepD.map {w : List (GLetter Φ.n)} (s : StepD Φ w) :
    (strS ltr w).V ⟶ (s.obj Rs).X ⊗ (strS ltr s.out).V :=
  eqToHom (congrArg (fun x => (strS ltr x).V) s.hw) ≫ (s.ι₁).e.hom ≫
    (Rs.rd s.r s.h).stepS (strS ltr s.p) (strS ltr s.q) ≫ (s.obj Rs).X ◁ (s.ι₂).e.inv

/-- The conjugation of a map by a step on both ends. -/
def StepD.conj {w : List (GLetter Φ.n)} (s : StepD Φ w) {A B₀ : C}
    (f : A ⊗ (strS ltr w).V ⟶ B₀ ⊗ (strS ltr w).V) :
    (A ⊗ (s.obj Rs).X) ⊗ (strS ltr s.out).V ⟶ (B₀ ⊗ (s.obj Rs).X) ⊗ (strS ltr s.out).V :=
  (α_ _ _ _).hom ≫ A ◁ d.adjoint (s.map Rs) ≫ f ≫ B₀ ◁ s.map Rs ≫ (α_ _ _ _).inv

/-- **A step preserves admissibility** (Section 44). -/
theorem StepD.adm {w : List (GLetter Φ.n)} (s : StepD Φ w) {A B₀ : PObj (genWordCat d G)}
    (hU : (Rs.rd s.r s.h).NMem (ofWord _ .empty))
    (hL : ∀ l, (Rs.rd s.r s.h).NMem (ofWord _ (.letter l)))
    {f : A.X ⊗ (strS ltr w).V ⟶ B₀.X ⊗ (strS ltr w).V} (hf : (strS ltr w).Adm f) :
    (strS ltr s.out).Adm (A := A.tensor (s.obj Rs)) (B := B₀.tensor (s.obj Rs)) (s.conj Rs f) := by
  obtain ⟨p, q, r, h, rfl⟩ := s
  have h1 := (StepD.ι₁ (ltr := ltr) ⟨p, q, r, h, rfl⟩).adm hf
  have h2 := RuleD.Adm.rule (Rs.rd r h) (strS ltr p) (strS ltr q) (A := A) (B₀ := B₀)
    (RuleD.NMem.all _ hU hL _) h1
  have h3 := (StepD.ι₂ (ltr := ltr) ⟨p, q, r, h, rfl⟩).symm.adm h2
  convert h3 using 1
  unfold StepD.conj StepD.map RuleD.ruleConj
  simp only [SIso.symm, Iso.symm_hom, Iso.symm_inv, eqToHom_refl, Category.id_comp, d.adjoint_comp,
    d.adjoint_whiskerLeft, (StepD.ι₁ (ltr := ltr) ⟨p, q, r, h, rfl⟩).e_adj, d.adjoint_id]
  have e2 : d.adjoint (StepD.ι₂ (ltr := ltr) ⟨p, q, r, h, rfl⟩).e.inv =
      (StepD.ι₂ (ltr := ltr) ⟨p, q, r, h, rfl⟩).e.hom := by
    rw [← (StepD.ι₂ (ltr := ltr) ⟨p, q, r, h, rfl⟩).e_adj, d.adjoint_adjoint]
  rw [e2]
  monoidal

/-- **The checks** of all legal rules at the unit and the letters. -/
def GRules.NChecks : Prop :=
  ∀ r h, (Rs.rd r h).NMem (ofWord _ .empty) ∧ ∀ l, (Rs.rd r h).NMem (ofWord _ (.letter l))

/-- A step is an isometry up to a positive scalar. -/
theorem StepD.map_iso {w : List (GLetter Φ.n)} (s : StepD Φ w) :
    s.map Rs ≫ d.adjoint (s.map Rs) = ((Rs.κ s.r s.h * (strS ltr s.p).lam : ℝ) : ℂ) • 𝟙 _ := by
  obtain ⟨p, q, r, h, rfl⟩ := s
  unfold StepD.map
  have e2 : d.adjoint (StepD.ι₂ (ltr := ltr) ⟨p, q, r, h, rfl⟩).e.inv =
      (StepD.ι₂ (ltr := ltr) ⟨p, q, r, h, rfl⟩).e.hom := by
    rw [← (StepD.ι₂ (ltr := ltr) ⟨p, q, r, h, rfl⟩).e_adj, d.adjoint_adjoint]
  simp only [eqToHom_refl, Category.id_comp, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_id,
    Category.comp_id, e2, (StepD.ι₁ (ltr := ltr) ⟨p, q, r, h, rfl⟩).e_adj, Category.assoc]
  rw [← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp,
    ← Category.assoc ((Rs.rd r h).stepS _ _), RuleD.stepS_iso, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Iso.hom_inv_id]

variable (Φ) in
/-- **A reduction**: a sequence of steps. -/
inductive SPath : List (GLetter Φ.n) → Type
  | done (w : List (GLetter Φ.n)) : SPath w
  | step {w : List (GLetter Φ.n)} (s : StepD Φ w) (rest : SPath s.out) : SPath w

namespace SPath

/-- The final string. -/
def last : {w : List (GLetter Φ.n)} → SPath Φ w → List (GLetter Φ.n)
  | w, done _ => w
  | _, step _ rest => rest.last

/-- The accumulated presented object. -/
def obj : {w : List (GLetter Φ.n)} → SPath Φ w → PObj (genWordCat d G)
  | _, done _ => ofWord _ .empty
  | _, step s rest => (s.obj Rs).tensor (obj rest)

/-- **The map of a reduction.** -/
def map : {w : List (GLetter Φ.n)} → (P : SPath Φ w) → (strS ltr w).V ⟶ (P.obj Rs).X ⊗ (strS ltr P.last).V
  | _, done _ => (λ_ _).inv
  | _, step s rest => s.map Rs ≫ (s.obj Rs).X ◁ map rest ≫ (α_ _ _ _).inv

/-- The positive scalar of a reduction. -/
def scal : {w : List (GLetter Φ.n)} → SPath Φ w → ℝ
  | _, done _ => 1
  | _, step s rest => Rs.κ s.r s.h * (strS ltr s.p).lam * scal rest

/-- The scale of every reduction path is positive. -/
theorem scal_pos : ∀ {w : List (GLetter Φ.n)} (P : SPath Φ w), 0 < P.scal Rs
  | _, done _ => one_pos
  | _, step _ rest => mul_pos (mul_pos (Rs.κ_pos _ _) (GStrand.lam_pos _)) (scal_pos rest)

/-- **A reduction is an isometry up to a positive scalar** (Section 44). -/
theorem map_iso : ∀ {w : List (GLetter Φ.n)} (P : SPath Φ w),
    P.map Rs ≫ d.adjoint (P.map Rs) = ((P.scal Rs : ℝ) : ℂ) • 𝟙 _
  | _, done _ => by
    show (λ_ _).inv ≫ d.adjoint (λ_ _).inv = _
    rw [adjoint_leftUnitor_inv]; simp [scal]
  | _, step s rest => by
    have ih := map_iso rest
    show (s.map Rs ≫ (s.obj Rs).X ◁ rest.map Rs ≫ (α_ _ _ _).inv) ≫
      d.adjoint (s.map Rs ≫ (s.obj Rs).X ◁ rest.map Rs ≫ (α_ _ _ _).inv) =
      ((Rs.κ s.r s.h * (strS ltr s.p).lam * rest.scal Rs : ℝ) : ℂ) • 𝟙 _
    rw [d.adjoint_comp, d.adjoint_comp, adjoint_assoc_inv, d.adjoint_whiskerLeft]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← whiskerLeft_comp_assoc, ih, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, StepD.map_iso, smul_smul]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    push_cast; ring

/-- The conjugation of a map by a reduction on both ends. -/
def conj {w : List (GLetter Φ.n)} (P : SPath Φ w) {A B₀ : C}
    (f : A ⊗ (strS ltr w).V ⟶ B₀ ⊗ (strS ltr w).V) :
    (A ⊗ (P.obj Rs).X) ⊗ (strS ltr P.last).V ⟶ (B₀ ⊗ (P.obj Rs).X) ⊗ (strS ltr P.last).V :=
  (α_ _ _ _).hom ≫ A ◁ d.adjoint (P.map Rs) ≫ f ≫ B₀ ◁ P.map Rs ≫ (α_ _ _ _).inv

/-- **A reduction preserves admissibility**: conjugating an admissible map by the same reduction on both
ends gives an admissible map (Section 44, iterated). -/
theorem adm_conj (hN : Rs.NChecks) : ∀ {w : List (GLetter Φ.n)} (P : SPath Φ w)
    {A B₀ : PObj (genWordCat d G)} {f : A.X ⊗ (strS ltr w).V ⟶ B₀.X ⊗ (strS ltr w).V},
    (strS ltr w).Adm f →
      (strS ltr P.last).Adm (A := A.tensor (P.obj Rs)) (B := B₀.tensor (P.obj Rs)) (P.conj Rs f)
  | _, done w, A, B₀, f, hf => by
    have h2 := GStrand.Adm.post (GStrand.mem_rho_inv B₀) (GStrand.Adm.pre (Mem.rightUnitor A) hf)
    have e : (done w).conj Rs f =
        (ρ_ A.X).hom ▷ (strS ltr w).V ≫ f ≫ (ρ_ B₀.X).inv ▷ (strS ltr w).V := by
      show (α_ A.X (𝟙_ C) (strS ltr w).V).hom ≫ A.X ◁ d.adjoint (λ_ (strS ltr w).V).inv ≫ f ≫
        B₀.X ◁ (λ_ (strS ltr w).V).inv ≫ (α_ B₀.X (𝟙_ C) (strS ltr w).V).inv = _
      rw [adjoint_leftUnitor_inv]
      monoidal
    rw [e, ← Category.assoc]
    exact h2
  | _, step s rest, A, B₀, f, hf => by
    have h := adm_conj hN rest (s.adm Rs (hN s.r s.h).1 (hN s.r s.h).2 hf)
    have h2 := GStrand.Adm.post (Mem.assoc _ _ _) (GStrand.Adm.pre (Grading.Mem.assoc_inv _ _ _) h)
    have e : (step s rest).conj Rs f = (α_ A.X (s.obj Rs).X (rest.obj Rs).X).inv ▷ (strS ltr rest.last).V ≫
        rest.conj Rs (s.conj Rs f) ≫ (α_ B₀.X (s.obj Rs).X (rest.obj Rs).X).hom ▷ (strS ltr rest.last).V := by
      show (α_ A.X ((s.obj Rs).X ⊗ (rest.obj Rs).X) (strS ltr rest.last).V).hom ≫
        A.X ◁ d.adjoint (s.map Rs ≫ (s.obj Rs).X ◁ rest.map Rs ≫ (α_ _ _ _).inv) ≫ f ≫
        B₀.X ◁ (s.map Rs ≫ (s.obj Rs).X ◁ rest.map Rs ≫ (α_ _ _ _).inv) ≫
        (α_ B₀.X ((s.obj Rs).X ⊗ (rest.obj Rs).X) (strS ltr rest.last).V).inv = _
      simp only [conj, StepD.conj, d.adjoint_comp, d.adjoint_whiskerLeft, adjoint_assoc_inv]
      monoidal
    rw [e, ← Category.assoc]
    exact h2

/-- Transport of a reduction along an equality of strings. -/
def castP {a b : List (GLetter Φ.n)} (h : a = b) (P : SPath Φ a) : SPath Φ b := h ▸ P

/-- Casting a path keeps its end. -/
theorem castP_last {a b : List (GLetter Φ.n)} (h : a = b) (P : SPath Φ a) : (castP h P).last = P.last := by
  subst h; rfl

/-- Every reduction gives a path ending at its result. -/
theorem exists_of_rtg {w w' : List (GLetter Φ.n)} (h : Relation.ReflTransGen Φ.Step w w') :
    ∃ P : SPath Φ w, P.last = w' := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨done _, rfl⟩
  | head hab _ ih =>
    obtain ⟨u, v, r, hr, hwa, rfl⟩ := hab
    obtain ⟨P, hP⟩ := ih
    let s : StepD Φ _ := ⟨u, v, r, hr, hwa.trans (List.append_assoc _ _ _)⟩
    exact ⟨step s (castP (List.append_assoc _ _ _) P), (castP_last _ P).trans hP⟩

/-- **Every string has a complete reduction.** -/
theorem exists_complete (w : List (GLetter Φ.n)) : ∃ P : SPath Φ w, Φ.Irreducible P.last := by
  obtain ⟨w', h, hi⟩ := Φ.exists_irreducible w
  obtain ⟨P, hP⟩ := exists_of_rtg h
  exact ⟨P, hP ▸ hi⟩

/-- The final string of a reduction path is reachable by steps. -/
theorem rtg : ∀ {w : List (GLetter Φ.n)} (P : SPath Φ w), Relation.ReflTransGen Φ.Step w P.last
  | _, done _ => .refl
  | _, step s rest => Relation.ReflTransGen.head s.step (rtg rest)

end SPath

end Strings

end SymPlGH.Decision.Spaces.Graded
