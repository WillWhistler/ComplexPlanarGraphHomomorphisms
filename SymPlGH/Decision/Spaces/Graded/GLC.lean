module

public import SymPlGH.Decision.Spaces.Graded.GSuf
public import SymPlGH.Decision.Spaces.Graded.GChecks

/-!
# Local confluence from the overlap tests

Lemma 44.1: otherwise let `i, j` be the two first choices ... When the occurrences are disjoint,
apply the two rules in both orders, with the new `T` factors left where they are ... When they intersect, use
the two tested paths within the shared context. Either way the closure of the allowed maps makes `H J^*`
admissible for the local composites `H, J`.

The local confluence of two distinct steps (`LCPair`) is kept by a letter in front, by a prefix and by a suffix
(`LCPair.cons`, `LCPair.consL`, `LCPair.suf`). Two intersecting steps are the context images of two steps of the
shortest string exhibiting the overlap (`exists_overlap_decomp`), so the overlap tests give their local confluence.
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

/-- Two steps with the same position, suffix and rule are equal. -/
theorem StepD.ext' {w : List (GLetter Φ.n)} {s t : StepD Φ w} (hp : s.p = t.p) (hq : s.q = t.q)
    (hr : s.r = t.r) : s = t := by
  obtain ⟨p, q, r, h, hw⟩ := s
  obtain ⟨p', q', r', h', hw'⟩ := t
  simp only at hp hq hr
  subst hp hq hr
  rfl

/-- A step after a prefix, moved one letter at a time. -/
def StepD.consL : (P : List (GLetter Φ.n)) → {x : List (GLetter Φ.n)} → StepD Φ x → StepD Φ (P ++ x)
  | [], _, s => s
  | a :: P, _, s => (StepD.consL P s).cons a

/-- The position of a step after a prefix. -/
theorem StepD.consL_p : ∀ (P : List (GLetter Φ.n)) {x : List (GLetter Φ.n)} (s : StepD Φ x),
    (s.consL P).p = P ++ s.p
  | [], _, _ => rfl
  | a :: P, _, s => congrArg (a :: ·) (StepD.consL_p P s)

/-- The suffix of a step after a prefix. -/
theorem StepD.consL_q : ∀ (P : List (GLetter Φ.n)) {x : List (GLetter Φ.n)} (s : StepD Φ x),
    (s.consL P).q = s.q
  | [], _, _ => rfl
  | _ :: P, _, s => StepD.consL_q P s

/-- The rule of a step after a prefix. -/
theorem StepD.consL_r : ∀ (P : List (GLetter Φ.n)) {x : List (GLetter Φ.n)} (s : StepD Φ x),
    (s.consL P).r = s.r
  | [], _, _ => rfl
  | _ :: P, _, s => StepD.consL_r P s

/-- The output of a step after a prefix. -/
theorem StepD.consL_out : ∀ (P : List (GLetter Φ.n)) {x : List (GLetter Φ.n)} (s : StepD Φ x),
    (s.consL P).out = P ++ s.out
  | [], _, _ => rfl
  | a :: P, _, s => congrArg (a :: ·) (StepD.consL_out P s)

/-- The final string of a reduction followed by a suffix. -/
theorem SPath.sufTo_last (q : List (GLetter Φ.n)) : ∀ {x : List (GLetter Φ.n)} (P : SPath Φ x)
    (x' : List (GLetter Φ.n)) (hx : x' = x ++ q), (P.sufTo q x' hx).last = P.last ++ q
  | _, SPath.done _, _, hx => hx
  | _, SPath.step _ rest, _, _ => sufTo_last q rest _ _

open SPath

/-- **Local confluence of two steps**: two reductions beginning with them reach a common string with an
admissible comparison. -/
def LCPair {w : List (GLetter Φ.n)} (s₁ s₂ : StepD Φ w) : Prop :=
  ∃ (x : List (GLetter Φ.n)) (H : SPath Φ s₁.out) (J : SPath Φ s₂.out)
    (hH : (step s₁ H).last = x) (hJ : (step s₂ J).last = x),
    (strS ltr x).Adm (A := (step s₂ J).obj Rs) (B := (step s₁ H).obj Rs)
      (d.adjoint ((step s₂ J).mapTo Rs hJ) ≫ (step s₁ H).mapTo Rs hH)

namespace LCPair

/-- Local confluence is symmetric (adjoint of the comparison). -/
theorem symm {w : List (GLetter Φ.n)} {s₁ s₂ : StepD Φ w} (h : LCPair Rs s₁ s₂) : LCPair Rs s₂ s₁ := by
  obtain ⟨x, H, J, hH, hJ, ha⟩ := h
  refine ⟨x, J, H, hJ, hH, ?_⟩
  have := GStrand.Adm.adjoint ha
  rwa [d.adjoint_comp, d.adjoint_adjoint] at this

/-- **Local confluence is kept by a letter in front.** -/
theorem cons (a : GLetter Φ.n) {w : List (GLetter Φ.n)} {s₁ s₂ : StepD Φ w} (h : LCPair Rs s₁ s₂) :
    LCPair Rs (s₁.cons a) (s₂.cons a) := by
  obtain ⟨x, H, J, hH, hJ, ha⟩ := h
  have hH' : (SPath.cons a (step s₁ H)).last = a :: x := (cons_last a (step s₁ H)).trans (by rw [hH])
  have hJ' : (SPath.cons a (step s₂ J)).last = a :: x := (cons_last a (step s₂ J)).trans (by rw [hJ])
  exact ⟨a :: x, SPath.cons a H, SPath.cons a J, hH', hJ',
    adm_cons Rs a (step s₁ H) (step s₂ J) trivial trivial hH hJ hH' hJ' ha⟩

/-- **Local confluence is kept by a prefix.** -/
theorem consL : ∀ (P : List (GLetter Φ.n)) {w : List (GLetter Φ.n)} {s₁ s₂ : StepD Φ w},
    LCPair Rs s₁ s₂ → LCPair Rs (s₁.consL P) (s₂.consL P)
  | [], _, _, _, h => h
  | a :: P, _, _, _, h => cons Rs a (consL P h)

/-- **Local confluence is kept by a suffix.** -/
theorem suf (q : List (GLetter Φ.n)) {w : List (GLetter Φ.n)} {s₁ s₂ : StepD Φ w} (h : LCPair Rs s₁ s₂) :
    LCPair Rs (s₁.suf q) (s₂.suf q) := by
  obtain ⟨x, H, J, hH, hJ, ha⟩ := h
  have hH' : ((step s₁ H).sufTo q (w ++ q) rfl).last = x ++ q :=
    (sufTo_last q (step s₁ H) _ rfl).trans (by rw [hH])
  have hJ' : ((step s₂ J).sufTo q (w ++ q) rfl).last = x ++ q :=
    (sufTo_last q (step s₂ J) _ rfl).trans (by rw [hJ])
  exact ⟨x ++ q, H.sufTo q _ _, J.sufTo q _ _, hH', hJ',
    adm_suf Rs q (step s₁ H) (step s₂ J) hH hJ ha hH' hJ'⟩

end LCPair

/-! ### Intersecting occurrences -/

/-- Two decompositions of a string share their first `k` letters. -/
theorem prefix_peel {w p₁ p₂ r₁ r₂ : List (GLetter Φ.n)} (h₁ : w = p₁ ++ r₁) (h₂ : w = p₂ ++ r₂) (k : ℕ)
    (hk₁ : k ≤ p₁.length) (hk₂ : k ≤ p₂.length) :
    p₁ = w.take k ++ p₁.drop k ∧ p₂ = w.take k ++ p₂.drop k := by
  constructor
  · conv_lhs => rw [← List.take_append_drop k p₁]
    rw [h₁, List.take_append_of_le_length hk₁]
  · conv_lhs => rw [← List.take_append_drop k p₂]
    rw [h₂, List.take_append_of_le_length hk₂]

/-- Two decompositions of a string share their last `m` letters. -/
theorem suffix_peel {w l₁ l₂ q₁ q₂ : List (GLetter Φ.n)} (h₁ : w = l₁ ++ q₁) (h₂ : w = l₂ ++ q₂) (m : ℕ)
    (hm₁ : m ≤ q₁.length) (hm₂ : m ≤ q₂.length) :
    q₁ = q₁.take (q₁.length - m) ++ w.drop (w.length - m) ∧
      q₂ = q₂.take (q₂.length - m) ++ w.drop (w.length - m) := by
  have e : ∀ (l q : List (GLetter Φ.n)), w = l ++ q → m ≤ q.length →
      q = q.take (q.length - m) ++ w.drop (w.length - m) := by
    intro l q hw hm
    have hlen : w.length - m = l.length + (q.length - m) := by
      rw [hw, List.length_append]; omega
    conv_lhs => rw [← List.take_append_drop (q.length - m) q]
    rw [hlen, hw, List.drop_append, List.drop_eq_nil_of_le (as := l) (by omega), List.nil_append,
      Nat.add_sub_cancel_left]
  exact ⟨e l₁ q₁ h₁ hm₁, e l₂ q₂ h₂ hm₂⟩

/-- **Two intersecting steps are context images of two covering steps** of the shortest string exhibiting the
overlap. -/
theorem exists_overlap_decomp {w : List (GLetter Φ.n)} (s₁ s₂ : StepD Φ w) (hov : s₁.Overlap s₂) :
    ∃ (P o Q : List (GLetter Φ.n)) (t₁ t₂ : StepD Φ o), w = P ++ (o ++ Q) ∧ t₁.Overlap t₂ ∧
      t₁.Covers t₂ ∧ P ++ t₁.p = s₁.p ∧ t₁.q ++ Q = s₁.q ∧ t₁.r = s₁.r ∧
        P ++ t₂.p = s₂.p ∧ t₂.q ++ Q = s₂.q ∧ t₂.r = s₂.r := by
  obtain ⟨p₁, q₁, r₁, h₁, hw₁⟩ := s₁
  obtain ⟨p₂, q₂, r₂, h₂, hw₂⟩ := s₂
  simp only [StepD.Overlap] at hov ⊢
  simp only [StepD.Covers]
  set k := min p₁.length p₂.length with hk
  set m := min q₁.length q₂.length with hm
  have hP := prefix_peel (r₁ := r₁.lhs Φ ++ q₁) (r₂ := r₂.lhs Φ ++ q₂) hw₁ hw₂ k (min_le_left _ _)
    (min_le_right _ _)
  have hQ := suffix_peel (l₁ := p₁ ++ r₁.lhs Φ) (l₂ := p₂ ++ r₂.lhs Φ) (hw₁.trans (List.append_assoc _ _ _).symm)
    (hw₂.trans (List.append_assoc _ _ _).symm) m (min_le_left _ _) (min_le_right _ _)
  set P := w.take k
  set Q := w.drop (w.length - m)
  set a₁ := p₁.drop k
  set a₂ := p₂.drop k
  set b₁ := q₁.take (q₁.length - m)
  set b₂ := q₂.take (q₂.length - m)
  have ho : a₁ ++ (r₁.lhs Φ ++ b₁) = a₂ ++ (r₂.lhs Φ ++ b₂) := by
    have e : P ++ ((a₁ ++ (r₁.lhs Φ ++ b₁)) ++ Q) = P ++ ((a₂ ++ (r₂.lhs Φ ++ b₂)) ++ Q) := by
      have e1 := hw₁.symm.trans hw₂
      rw [hP.1, hQ.1] at e1
      conv at e1 => rhs; rw [hP.2, hQ.2]
      simpa only [List.append_assoc] using e1
    exact List.append_cancel_right (List.append_cancel_left e)
  refine ⟨P, a₁ ++ (r₁.lhs Φ ++ b₁), Q, ⟨a₁, b₁, r₁, h₁, rfl⟩, ⟨a₂, b₂, r₂, h₂, ho⟩, ?_, ?_, ?_, ?_, ?_,
    rfl, ?_, ?_, rfl⟩
  · rw [hw₁, hP.1, hQ.1]; simp only [List.append_assoc]
  · simp only [a₁, a₂, List.length_drop]; omega
  · simp only [a₁, a₂, b₁, b₂, List.length_drop, List.length_take]; omega
  · exact hP.1.symm
  · exact hQ.1.symm
  · exact hP.2.symm
  · exact hQ.2.symm

/-- **Intersecting occurrences** (Lemma 44.1: for intersecting occurrences the two tested paths are used inside the
common context). -/
theorem lcPair_of_overlap (hT : OverlapTests Rs) {w : List (GLetter Φ.n)} (hv : Φ.Valid w)
    (s₁ s₂ : StepD Φ w) (hne : s₁ ≠ s₂) (hov : s₁.Overlap s₂) : LCPair Rs s₁ s₂ := by
  obtain ⟨P, o, Q, t₁, t₂, rfl, hov', hcov, hp₁, hq₁, hr₁, hp₂, hq₂, hr₂⟩ := exists_overlap_decomp s₁ s₂ hov
  have e₁ : s₁ = (t₁.suf Q).consL P := StepD.ext' ((StepD.consL_p P (t₁.suf Q)).trans hp₁).symm
    ((StepD.consL_q P (t₁.suf Q)).trans hq₁).symm ((StepD.consL_r P (t₁.suf Q)).trans hr₁).symm
  have e₂ : s₂ = (t₂.suf Q).consL P := StepD.ext' ((StepD.consL_p P (t₂.suf Q)).trans hp₂).symm
    ((StepD.consL_q P (t₂.suf Q)).trans hq₂).symm ((StepD.consL_r P (t₂.suf Q)).trans hr₂).symm
  have hvo : Φ.Valid o := ((Φ.valid_append.1 ((Φ.valid_append.1 hv).2)).1)
  have hne' : t₁ ≠ t₂ := fun h => hne (by rw [e₁, e₂, h])
  rw [e₁, e₂]
  exact LCPair.consL Rs P (LCPair.suf Rs Q (hT o hvo t₁ t₂ hne' hov' hcov))

/-! ### Disjoint occurrences -/

namespace GStrand

variable {τ : Type} {L : τ → C} {T : WordCat L d}

/-- The second cup of the unit strand. -/
theorem adjoint_unit_ev : d.adjoint (GStrand.unit T).ev = (λ_ (𝟙_ C)).inv := d.adjoint_leftUnitor _

/-- The slide through the unit strand is a coherence isomorphism. -/
theorem unit_slide (Z : C) : (GStrand.unit T).slide Z =
    (ρ_ _).inv ≫ (𝟙_ C ⊗ Z) ◁ (λ_ (𝟙_ C)).inv ≫ (α_ _ _ _).hom ≫ 𝟙_ C ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv := by
  unfold slide
  rw [adjoint_unit_ev]
  rfl

/-- The wrap by the unit strand. -/
theorem wrapO_unit {X Y : C} (Z : C) (h : X ⟶ Z ⊗ Y) : (GStrand.unit T).wrapO Z h =
    (λ_ X).hom ≫ h ≫ d.adjoint (uU Z) ▷ Y ≫ (𝟙_ C ⊗ (Z ⊗ 𝟙_ C)) ◁ (λ_ Y).inv := by
  unfold wrapO
  rw [unit_slide, adjoint_uU]
  dsimp only [GStrand.unit]
  monoidal

end GStrand

/-- The step of a rule at the front of the string. -/
theorem RuleD.stepS_unit {τ : Type} {L : τ → C} {T : WordCat L d} (r : RuleD T) (Q : GStrand T) :
    r.stepS (GStrand.unit T) Q = (λ_ _).hom ≫ r.R ▷ Q.V ≫ (α_ _ _ _).hom ≫
      d.adjoint (GStrand.uU r.B.X) ▷ _ ≫ (𝟙_ C ⊗ (r.B.X ⊗ 𝟙_ C)) ◁ (λ_ _).inv := by
  unfold RuleD.stepS
  rw [GStrand.unit_slide, GStrand.adjoint_uU]
  dsimp only [GStrand.unit]
  monoidal

/-- The regrouping of the object of a step after a prefix into the wrap of the object of the step by the
prefix. -/
def StepD.θc : (P : List (GLetter Φ.n)) → {x : List (GLetter Φ.n)} → (s : StepD Φ x) →
    ((s.consL P).obj Rs).X ⟶ ((strS ltr P).F (s.obj Rs)).X
  | [], _, s => d.adjoint (GStrand.uU (s.obj Rs).X)
  | a :: P, _, s =>
      (GStrand.letter (ltr a)).eP (strS ltr (s.consL P).p) (Rs.B (s.consL P).r (s.consL P).h).X ≫
        (GStrand.letter (ltr a)).V ◁ (StepD.θc P s ▷ (GStrand.letter (ltr a)).Vb) ≫
          d.adjoint ((GStrand.letter (ltr a)).eP (strS ltr P) (s.obj Rs).X)

/-- The regrouping belongs to `T`. -/
theorem StepD.mem_θc : ∀ (P : List (GLetter Φ.n)) {x : List (GLetter Φ.n)} (s : StepD Φ x),
    Mem ((s.consL P).obj Rs) ((strS ltr P).F (s.obj Rs)) (s.θc Rs P)
  | [], _, s => Pres.mem_ofUnitary_adjoint (s.obj Rs) (GStrand.uU _) (GStrand.uU_u _) (GStrand.uU_u' _)
  | a :: P, _, s => (Pres.mem_ofUnitary _ _ (GStrand.eProgram_u _ _ _) (GStrand.eProgram_u' _ _ _)).comp
      (((GStrand.letter (ltr a)).mem_wrap (StepD.mem_θc P s)).comp
        (Pres.mem_ofUnitary_adjoint _ _ (GStrand.eProgram_u _ _ _) (GStrand.eProgram_u' _ _ _)))

/-- The adjoint regrouping after a letter. -/
theorem StepD.adjoint_θc_cons (a : GLetter Φ.n) (P : List (GLetter Φ.n)) {x : List (GLetter Φ.n)}
    (s : StepD Φ x) : d.adjoint (s.θc Rs (a :: P)) =
      (GStrand.letter (ltr a)).eP (strS ltr P) (s.obj Rs).X ≫
        (GStrand.letter (ltr a)).V ◁ (d.adjoint (s.θc Rs P) ▷ (GStrand.letter (ltr a)).Vb) ≫
          d.adjoint ((GStrand.letter (ltr a)).eP (strS ltr (s.consL P).p)
            (Rs.B (s.consL P).r (s.consL P).h).X) := by
  show d.adjoint ((GStrand.letter (ltr a)).eP (strS ltr (s.consL P).p)
      (Rs.B (s.consL P).r (s.consL P).h).X ≫
        (GStrand.letter (ltr a)).V ◁ (s.θc Rs P ▷ (GStrand.letter (ltr a)).Vb) ≫
          d.adjoint ((GStrand.letter (ltr a)).eP (strS ltr P) (s.obj Rs).X)) = _
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
    Category.assoc]

/-- The regrouping is unitary. -/
theorem StepD.θc_u' : ∀ (P : List (GLetter Φ.n)) {x : List (GLetter Φ.n)} (s : StepD Φ x),
    d.adjoint (s.θc Rs P) ≫ s.θc Rs P = 𝟙 _
  | [], _, s => by
    show d.adjoint (d.adjoint (GStrand.uU (s.obj Rs).X)) ≫ d.adjoint (GStrand.uU (s.obj Rs).X) = 𝟙 _
    rw [d.adjoint_adjoint]; exact GStrand.uU_u _
  | a :: P, _, s => by
    rw [StepD.adjoint_θc_cons]
    show ((GStrand.letter (ltr a)).eP (strS ltr P) (s.obj Rs).X ≫
        (GStrand.letter (ltr a)).V ◁ (d.adjoint (s.θc Rs P) ▷ (GStrand.letter (ltr a)).Vb) ≫
          d.adjoint ((GStrand.letter (ltr a)).eP (strS ltr (s.consL P).p)
            (Rs.B (s.consL P).r (s.consL P).h).X)) ≫
      ((GStrand.letter (ltr a)).eP (strS ltr (s.consL P).p) (Rs.B (s.consL P).r (s.consL P).h).X ≫
        (GStrand.letter (ltr a)).V ◁ (s.θc Rs P ▷ (GStrand.letter (ltr a)).Vb) ≫
          d.adjoint ((GStrand.letter (ltr a)).eP (strS ltr P) (s.obj Rs).X)) = 𝟙 _
    simp only [Category.assoc]
    rw [← Category.assoc (d.adjoint ((GStrand.letter (ltr a)).eP _ _)), GStrand.eProgram_u', Category.id_comp,
      ← whiskerLeft_comp_assoc, ← comp_whiskerRight, StepD.θc_u' P s, id_whiskerRight, whiskerLeft_id,
      Category.id_comp, GStrand.eProgram_u]

/-- The transport of the output after a letter. -/
theorem eqToHom_consL_out (a : GLetter Φ.n) (P : List (GLetter Φ.n)) {x : List (GLetter Φ.n)}
    (s : StepD Φ x) :
    eqToHom (congrArg (fun l => (strS ltr l).V) (s.consL_out (a :: P)).symm) =
      (GStrand.letter (ltr a)).V ◁ eqToHom (congrArg (fun l => (strS ltr l).V) (s.consL_out P).symm) :=
  eqToHom_cons' a (s.consL_out P).symm (s.consL_out (a :: P)).symm

/-- **The map of a step after a prefix is its wrap by the prefix** (the iterate of `StepD.map_cons`). -/
theorem StepD.map_consL : ∀ (P : List (GLetter Φ.n)) {y : List (GLetter Φ.n)} (s : StepD Φ y),
    (s.consL P).map Rs = splitE ltr P y ≫ (strS ltr P).wrapO (s.obj Rs).X (s.map Rs) ≫
      d.adjoint (s.θc Rs P) ▷ ((strS ltr P).V ⊗ (strS ltr s.out).V) ≫
        ((s.consL P).obj Rs).X ◁ ((splitS ltr P s.out).e.inv ≫
          eqToHom (congrArg (fun l => (strS ltr l).V) (s.consL_out P).symm))
  | [], y, s => by
    have e : eqToHom (congrArg (fun l => (strS ltr l).V) (s.consL_out []).symm) =
      𝟙 (strS ltr s.out).V := rfl
    rw [e]
    show s.map Rs = (λ_ (strS ltr y).V).inv ≫ (GStrand.unit (genWordCat d G)).wrapO (s.obj Rs).X (s.map Rs) ≫
      d.adjoint (d.adjoint (GStrand.uU (s.obj Rs).X)) ▷ (𝟙_ C ⊗ (strS ltr s.out).V) ≫
        (s.obj Rs).X ◁ ((λ_ (strS ltr s.out).V).hom ≫ 𝟙 _)
    rw [d.adjoint_adjoint, GStrand.wrapO_unit, GStrand.adjoint_uU]
    unfold GStrand.uU
    monoidal
  | a :: P, y, s => by
    have ih := StepD.map_consL P s
    have e := StepD.map_cons Rs a (s.consL P)
    rw [ih, GStrand.wrapO_pre, ← Category.assoc ((strS ltr P).wrapO _ _), GStrand.wrapO_post,
      GStrand.wrapO_obj] at e
    refine e.trans ?_
    rw [StepD.adjoint_θc_cons, eqToHom_consL_out]
    erw [GStrand.wrapO_prod]
    rw [splitE_cons, splitE_inv_cons]
    unfold GStrand.eP
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_associator, adjoint_assoc_inv]
    dsimp only [strS, GStrand.prod]
    monoidal

/-- The step at the front of a string. -/
def StepD.front (r : Rule Φ.n) (h : r.Legal Φ) (y : List (GLetter Φ.n)) : StepD Φ (r.lhs Φ ++ y) :=
  ⟨[], y, r, h, rfl⟩

/-- **The map of a step at the front**: the rule on the first factor. -/
theorem StepD.map_front (r : Rule Φ.n) (h : r.Legal Φ) (q : List (GLetter Φ.n)) {w : List (GLetter Φ.n)}
    (hw : w = [] ++ (r.lhs Φ ++ q)) :
    (⟨[], q, r, h, hw⟩ : StepD Φ w).map Rs = eqToHom (congrArg (fun l => (strS ltr l).V) hw) ≫
      splitE ltr (r.lhs Φ) q ≫ Rs.R r h ▷ (strS ltr q).V ≫ (α_ _ _ _).hom ≫
        d.adjoint (GStrand.uU (Rs.B r h).X) ▷ _ ≫ _ ◁ (splitS ltr r.rhs q).e.inv := by
  subst hw
  have h1 : (StepD.ι₁ (ltr := ltr) (⟨[], q, r, h, rfl⟩ : StepD Φ ([] ++ (r.lhs Φ ++ q)))).e.hom =
      (λ_ _).inv ≫ 𝟙_ C ◁ splitE ltr (r.lhs Φ) q := rfl
  have h2 : (StepD.ι₂ (ltr := ltr) (⟨[], q, r, h, rfl⟩ : StepD Φ ([] ++ (r.lhs Φ ++ q)))).e.inv =
      𝟙_ C ◁ (splitS ltr r.rhs q).e.inv ≫ (λ_ _).hom := rfl
  unfold StepD.map
  rw [h1, h2]
  show eqToHom _ ≫ ((λ_ _).inv ≫ 𝟙_ C ◁ splitE ltr (r.lhs Φ) q) ≫
      (Rs.rd r h).stepS (GStrand.unit _) (strS ltr q) ≫ _ = _
  rw [RuleD.stepS_unit, GStrand.adjoint_uU]
  simp only [eqToHom_refl, Category.id_comp]
  monoidal

namespace RuleD

variable {τ : Type} {L : τ → C} {T : WordCat L d} (r : RuleD T)

/-- **The mate identity**: the second cup of `v` followed by the adjoint mate is the second cup of `u`
followed by `R`. -/
theorem mate_ev : d.adjoint r.U'.ev ≫ d.adjoint r.mate ▷ r.U'.V =
    d.adjoint r.U.ev ≫ r.U.Vb ◁ r.R ≫ (α_ _ _ _).inv := by
  have e1 : d.adjoint r.U'.ev ≫ d.adjoint r.mate ▷ r.U'.V =
      𝟙 (𝟙_ C) ⊗≫ (𝟙_ C ◁ d.adjoint r.U'.ev ≫ d.adjoint r.U.ev ▷ (r.U'.Vb ⊗ r.U'.V)) ⊗≫
        (r.U.Vb ◁ r.R) ▷ (r.U'.Vb ⊗ r.U'.V) ⊗≫ ((r.U.Vb ⊗ r.B.X) ◁ d.adjoint r.U'.c) ▷ r.U'.V ⊗≫
          𝟙 ((r.U.Vb ⊗ r.B.X) ⊗ r.U'.V) := by
    unfold mate
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
      adjoint_assoc_inv, d.adjoint_leftUnitor, adjoint_rightUnitor_inv, d.adjoint_adjoint]
    monoidal
  rw [e1, whisker_exchange]
  have e2 : 𝟙 (𝟙_ C) ⊗≫ (d.adjoint r.U.ev ▷ 𝟙_ C ≫ (r.U.Vb ⊗ r.U.V) ◁ d.adjoint r.U'.ev) ⊗≫
        (r.U.Vb ◁ r.R) ▷ (r.U'.Vb ⊗ r.U'.V) ⊗≫ ((r.U.Vb ⊗ r.B.X) ◁ d.adjoint r.U'.c) ▷ r.U'.V ⊗≫
          𝟙 ((r.U.Vb ⊗ r.B.X) ⊗ r.U'.V) =
      𝟙 (𝟙_ C) ⊗≫ d.adjoint r.U.ev ⊗≫
        ((r.U.Vb ⊗ r.U.V) ◁ d.adjoint r.U'.ev ≫ (r.U.Vb ◁ r.R) ▷ (r.U'.Vb ⊗ r.U'.V)) ⊗≫
          ((r.U.Vb ⊗ r.B.X) ◁ d.adjoint r.U'.c) ▷ r.U'.V ⊗≫ 𝟙 ((r.U.Vb ⊗ r.B.X) ⊗ r.U'.V) := by
    monoidal
  rw [e2, whisker_exchange]
  have e3 : 𝟙 (𝟙_ C) ⊗≫ d.adjoint r.U.ev ⊗≫
        ((r.U.Vb ◁ r.R) ▷ 𝟙_ C ≫ (r.U.Vb ⊗ (r.B.X ⊗ r.U'.V)) ◁ d.adjoint r.U'.ev) ⊗≫
          ((r.U.Vb ⊗ r.B.X) ◁ d.adjoint r.U'.c) ▷ r.U'.V ⊗≫ 𝟙 ((r.U.Vb ⊗ r.B.X) ⊗ r.U'.V) =
      𝟙 (𝟙_ C) ⊗≫ d.adjoint r.U.ev ⊗≫ r.U.Vb ◁ r.R ⊗≫ (r.U.Vb ⊗ r.B.X) ◁ ((ρ_ r.U'.V).inv ≫
        r.U'.V ◁ d.adjoint r.U'.ev ≫ (α_ _ _ _).inv ≫ d.adjoint r.U'.c ▷ r.U'.V ≫ (λ_ r.U'.V).hom) ⊗≫
          𝟙 ((r.U.Vb ⊗ r.B.X) ⊗ r.U'.V) := by
    monoidal
  rw [e3, r.U'.snake']
  monoidal

/-- **A rule at the front commutes with a wrapped map up to the rule maps**: applying `R` and then wrapping by `v` and
applying the adjoint of `N_r` is `κ` times wrapping by `u` and then applying `R`. -/
theorem front_wrap {Y Y' Z : C} (g : Y ⟶ Z ⊗ Y') :
    r.R ▷ Y ≫ (α_ _ _ _).hom ≫ r.B.X ◁ r.U'.wrapO Z g ≫ (α_ _ _ _).inv ≫
        d.adjoint (r.N Z) ▷ (r.U'.V ⊗ Y') =
      (r.κ : ℂ) • (r.U.wrapO Z g ≫ (r.U.V ⊗ (Z ⊗ r.U.Vb)) ◁ (r.R ▷ Y' ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv) := by
  let K : Y ⟶ ((Z ⊗ r.U.Vb) ⊗ r.B.X) ⊗ (r.U'.V ⊗ Y') :=
    g ≫ Z ◁ ((λ_ Y').inv ≫ (d.adjoint r.U'.ev ≫ d.adjoint r.mate ▷ r.U'.V) ▷ Y') ⊗≫
      𝟙 (((Z ⊗ r.U.Vb) ⊗ r.B.X) ⊗ (r.U'.V ⊗ Y'))
  have e1 : r.R ▷ Y ≫ (α_ _ _ _).hom ≫ r.B.X ◁ r.U'.wrapO Z g ≫ (α_ _ _ _).inv ≫
        d.adjoint (r.N Z) ▷ (r.U'.V ⊗ Y') =
      𝟙 (r.U.V ⊗ Y) ⊗≫ (r.R ▷ Y ≫ (r.B.X ⊗ r.U'.V) ◁ K) ⊗≫
        d.adjoint r.R ▷ (((Z ⊗ r.U.Vb) ⊗ r.B.X) ⊗ (r.U'.V ⊗ Y')) ⊗≫
          𝟙 (((r.U.V ⊗ (Z ⊗ r.U.Vb)) ⊗ r.B.X) ⊗ (r.U'.V ⊗ Y')) := by
    simp only [K, GStrand.wrapO, GStrand.slide, RuleD.N, d.adjoint_comp, d.adjoint_whiskerLeft,
      d.adjoint_whiskerRight, d.adjoint_associator, adjoint_assoc_inv]
    monoidal
  rw [e1, ← whisker_exchange]
  have e2 : 𝟙 (r.U.V ⊗ Y) ⊗≫ (r.U.V ◁ K ≫ r.R ▷ (((Z ⊗ r.U.Vb) ⊗ r.B.X) ⊗ (r.U'.V ⊗ Y'))) ⊗≫
        d.adjoint r.R ▷ (((Z ⊗ r.U.Vb) ⊗ r.B.X) ⊗ (r.U'.V ⊗ Y')) ⊗≫
          𝟙 (((r.U.V ⊗ (Z ⊗ r.U.Vb)) ⊗ r.B.X) ⊗ (r.U'.V ⊗ Y')) =
      r.U.V ◁ K ≫ (r.R ≫ d.adjoint r.R) ▷ (((Z ⊗ r.U.Vb) ⊗ r.B.X) ⊗ (r.U'.V ⊗ Y')) ≫
        (α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ _ := by
    monoidal
  rw [e2, r.R_iso, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul]
  congr 1
  simp only [K, r.mate_ev, GStrand.wrapO, GStrand.slide]
  monoidal

end RuleD

end SymPlGH.Decision.Spaces.Graded
