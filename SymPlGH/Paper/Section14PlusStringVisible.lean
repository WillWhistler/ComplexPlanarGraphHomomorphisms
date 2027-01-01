module

public import SymPlGH.Paper.Section14PlusStringMatchOf
public import SymPlGH.Paper.TotalPiece
public import SymPlGH.Evaluation.Odd.Record.VisibleReach

/-!
# The class that a string reaches, at the visible classes of the pairs of a lift and a block (proof of Lemma 14.36)

The visible classes of a kit of loops (`LoopCaps.visibleClasses`) are classes of pairs of a lift and a block. The data
of the strings are read there (`visReach`): the summands are the pairs, a station of an offset `ς` is a pair at the
lift `ς`, the class of a pair is its visible class, the chosen summand of a class is its representative. A leaf `Y` of
the program is a line letter `letterOf Y`; its name `x` selects a slot of the letter at every lift (`slotOf`), and its
matching takes the pair `(σ_a l, c)` to the pair `(l, e_l c)`, `e_l` the bijection of the blocks of the letter at the
slot (`letterPerm`, `TotalLines.exists_equiv`). The offsets are read by the permutations of the nodes (`nodePerm`): a
letter moves the right lift `ς` to `σ_a⁻¹ ς`, a concatenation by its second part and then its first, a dual by the
inverse.

* `visOffLaws`: the offsets of the nodes satisfy `OffLaws`;
* `visLetterLaws`: every letter takes the pairs at the lift of its right end bijectively onto those at the lift of its
  left end, and carries visible classes bijectively (`TotalPiece.classOf_letter_eq_iff`, Lemma 14.22);
* `visRep`: the representative of the class of a pair lies at the lift of the pair, in its class;
* `visMatch`: **the matchings of the nodes at the visible classes** (`stringMatchOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Decorations SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

attribute [local instance] Classical.propDecidable

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H] [Finite H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {act : H → R.Perms → R.Perms}
  (M : MoritaLines R laws) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) {dual : Fin n → Fin n}
  (hL : T.TotalLines M dual)

/-- The visible classes of the kit at its Morita lines. -/
abbrev visVC : WordClasses T M := K.visibleClasses readers hreaders M hA hT hL

/-- **The bijection of the blocks of a line letter at a slot**, at every lift. -/
def letterEquiv (a : Fin n) (l : H) (hx : M.isLine (T.lo l a)) (i : Fin (R.readerCount (T.lo l a))) :
    Equiv.Perm (Fin M.blocks) :=
  Classical.choose (hL.exists_equiv l a hx i)

theorem letterEquiv_spec (a : Fin n) (l : H) (hx : M.isLine (T.lo l a)) (i : Fin (R.readerCount (T.lo l a)))
    (c : Fin M.blocks) : M.leftOf [⟨T.lo l a, i⟩] c = some (letterEquiv M hL a l hx i c) :=
  Classical.choose_spec (hL.exists_equiv l a hx i) c

/-- **The matching of a line letter on the pairs**: the pair `(σ_a l, c)` goes to `(l, e_l c)`. -/
def letterPerm (a : Fin n) (hx : ∀ l, M.isLine (T.lo l a)) (slot : ∀ l, Fin (R.readerCount (T.lo l a))) :
    Equiv.Perm (H × Fin M.blocks) where
  toFun p := ((T.σ a)⁻¹ * p.1, letterEquiv M hL a ((T.σ a)⁻¹ * p.1) (hx _) (slot _) p.2)
  invFun q := (T.σ a * q.1, (letterEquiv M hL a q.1 (hx _) (slot _)).symm q.2)
  left_inv p := by
    obtain ⟨l', c⟩ := p
    simp only [mul_inv_cancel_left, Equiv.symm_apply_apply]
  right_inv q := by
    obtain ⟨l, d⟩ := q
    have key : ∀ l₁ l₂ (h : l₁ = l₂), letterEquiv M hL a l₁ (hx l₁) (slot l₁) =
        letterEquiv M hL a l₂ (hx l₂) (slot l₂) := by
      intro l₁ l₂ h; subst h; rfl
    refine Prod.ext (inv_mul_cancel_left _ _) ?_
    show letterEquiv M hL a _ (hx _) (slot _) _ = d
    rw [key _ l (inv_mul_cancel_left _ _), Equiv.apply_symm_apply]

/-- **The matching of a line letter on the pairs carries the visible classes at the lift of its right end
bijectively** (`TotalPiece.classOf_letter_eq_iff`, Lemma 14.22). -/
theorem letterPerm_carries (a : Fin n) (hx : ∀ l, M.isLine (T.lo l a)) (slot : ∀ l, Fin (R.readerCount (T.lo l a)))
    (l' : H) (c c' : Fin M.blocks) :
    (visVC K readers hreaders M hA hT hL).classOf (letterPerm M hL a hx slot (l', c)).1
        (letterPerm M hL a hx slot (l', c)).2 =
      (visVC K readers hreaders M hA hT hL).classOf (letterPerm M hL a hx slot (l', c')).1
        (letterPerm M hL a hx slot (l', c')).2 ↔
      (visVC K readers hreaders M hA hT hL).classOf l' c = (visVC K readers hreaders M hA hT hL).classOf l' c' := by
  have hl : T.σ a * ((T.σ a)⁻¹ * l') = l' := mul_inv_cancel_left _ _
  obtain ⟨e, he, hiff⟩ := TotalPiece.classOf_letter_eq_iff K M hA hT hL ((T.σ a)⁻¹ * l') a (slot _) (hx _)
  have heq : ∀ b, letterEquiv M hL a ((T.σ a)⁻¹ * l') (hx _) (slot _) b = e b :=
    fun b => Option.some.inj ((letterEquiv_spec M hL a _ (hx _) (slot _) b).symm.trans (he b))
  show (visVC K readers hreaders M hA hT hL).classOf ((T.σ a)⁻¹ * l')
        (letterEquiv M hL a ((T.σ a)⁻¹ * l') (hx _) (slot _) c) =
      (visVC K readers hreaders M hA hT hL).classOf ((T.σ a)⁻¹ * l')
        (letterEquiv M hL a ((T.σ a)⁻¹ * l') (hx _) (slot _) c') ↔ _
  rw [heq, heq]
  have := hiff c c'
  rw [hl] at this
  exact this.symm

variable (D : RibbonDiagram) {Z G Nm : Type*} [Group G] [SMul G Nm]

/-- **The permutation of a node of the program**: a letter its own permutation, a concatenation that of its second
part followed by that of its first, a dual the inverse. -/
def nodePerm (letterOf : ℕ → Fin n) : ℕ → H
  | Y => match D.progNode Y with
    | .leaf => T.σ (letterOf Y)
    | .cat Y₁ Y₂ => if h : Y₁ < Y ∧ Y₂ < Y then nodePerm letterOf Y₂ * nodePerm letterOf Y₁
        else if _h' : Y₁ < Y ∧ Y₂ = Y then nodePerm letterOf Y₁ else 1
    | .dual Y₁ => if h : Y₁ < Y then (nodePerm letterOf Y₁)⁻¹ else 1
    | .empty => 1
termination_by Y => Y
decreasing_by all_goals omega

/-- **The data of the strings at the visible classes of the pairs**: the pairs as summands, a pair at the lift `ς` as a
station of `ς`, its visible class, the representative of a class; the offsets moved by the permutations of the nodes;
the letters matched on the pairs at the slots of their names. -/
def visReach (c₀ : Fin M.blocks) (lv : Z → ℕ → G) (nu : ℕ → Z → Nm) (letterOf : ℕ → Fin n)
    (hx : ∀ Y l, M.isLine (T.lo l (letterOf Y))) (slotOf : ∀ Y, Nm → ∀ l, Fin (R.readerCount (T.lo l (letterOf Y)))) :
    StringReach D Z (H × Fin M.blocks) (Option (Fin (visVC K readers hreaders M hA hT hL).classes)) G Nm H where
  lv := lv
  nu := nu
  cls p := (visVC K readers hreaders M hA hT hL).classOf p.1 p.2
  station ς p := p.1 = ς ∧ T.Reached M p.1 p.2
  rep o cl := match cl with
    | some k => (visVC K readers hreaders M hA hT hL).rep k
    | none => (o, c₀)
  offR Y ς := (nodePerm (T := T) D letterOf Y)⁻¹ * ς
  offD Y ς := nodePerm (T := T) D letterOf Y * ς
  lm Y x _ p := letterPerm M hL (letterOf Y) (hx Y) (slotOf Y x) p

variable (c₀ : Fin M.blocks) (lv : Z → ℕ → G) (nu : ℕ → Z → Nm) (letterOf : ℕ → Fin n)
  (hx : ∀ Y l, M.isLine (T.lo l (letterOf Y))) (slotOf : ∀ Y, Nm → ∀ l, Fin (R.readerCount (T.lo l (letterOf Y))))

theorem nodePerm_eq (Y : ℕ) : nodePerm (T := T) D letterOf Y = match D.progNode Y with
    | .leaf => T.σ (letterOf Y)
    | .cat Y₁ Y₂ => if h : Y₁ < Y ∧ Y₂ < Y then nodePerm (T := T) D letterOf Y₂ * nodePerm (T := T) D letterOf Y₁
        else if _h' : Y₁ < Y ∧ Y₂ = Y then nodePerm (T := T) D letterOf Y₁ else 1
    | .dual Y₁ => if h : Y₁ < Y then (nodePerm (T := T) D letterOf Y₁)⁻¹ else 1
    | .empty => 1 := by
  rw [nodePerm]

/-- **The offsets of the nodes at the visible classes satisfy the laws of the offsets.** -/
theorem visOffLaws : OffLaws (visReach K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf) where
  cat Y Y₁ Y₂ ς hY h₁ h₂ := by
    show (nodePerm (T := T) D letterOf Y)⁻¹ * ς = (nodePerm (T := T) D letterOf Y₁)⁻¹ *
      ((nodePerm (T := T) D letterOf Y₂)⁻¹ * ς)
    rw [nodePerm_eq D letterOf Y]; simp only [hY, h₁, h₂, and_self, ↓reduceDIte, mul_inv_rev, mul_assoc]
  dual Y Y₁ ς hY h₁ := by
    refine ⟨?_, ?_⟩
    · show (nodePerm (T := T) D letterOf Y)⁻¹ * ς = nodePerm (T := T) D letterOf Y₁ * ς
      rw [nodePerm_eq D letterOf Y]; simp only [hY, h₁, ↓reduceDIte, inv_inv]
    · show (nodePerm (T := T) D letterOf Y₁)⁻¹ * (nodePerm (T := T) D letterOf Y₁ * ς) = ς
      rw [inv_mul_cancel_left]
  empty Y ς hY := by
    show (nodePerm (T := T) D letterOf Y)⁻¹ * ς = ς
    rw [nodePerm_eq D letterOf Y]; simp only [hY, inv_one, one_mul]
  catLate Y Y₁ Y₂ ς hY hl hd := by
    show (nodePerm (T := T) D letterOf Y)⁻¹ * ς = ς
    rw [nodePerm_eq D letterOf Y]; simp only [hY, hl, hd, ↓reduceDIte, inv_one, one_mul]
  deco Y Y₁ ς hY h₁ := by
    show (nodePerm (T := T) D letterOf Y)⁻¹ * ς = (nodePerm (T := T) D letterOf Y₁)⁻¹ * ς
    rw [nodePerm_eq D letterOf Y]; simp only [hY, h₁, lt_irrefl, and_false, and_self, ↓reduceDIte]
  dualLate Y Y₁ ς hY hl := by
    show (nodePerm (T := T) D letterOf Y)⁻¹ * ς = ς
    rw [nodePerm_eq D letterOf Y]; simp only [hY, hl, ↓reduceDIte, inv_one, one_mul]

/-- **The letters take the pairs at the lift of their right end bijectively onto those at the lift of their left end,
and carry visible classes bijectively** (`TotalPiece.classOf_letter_eq_iff`, Lemma 14.22). -/
theorem visLetterLaws : LetterLaws (visReach K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf)
    (fun Y x _ => letterPerm M hL (letterOf Y) (hx Y) (slotOf Y x)) where
  station Y x ς ω hY h := by
    obtain ⟨l', c⟩ := ω
    obtain ⟨h1, h2⟩ := h
    have hn : (nodePerm (T := T) D letterOf Y)⁻¹ * ς = (T.σ (letterOf Y))⁻¹ * l' := by
      rw [nodePerm_eq D letterOf Y]; simp only [hY]; rw [show l' = ς from h1]
    refine ⟨hn.symm, ?_⟩
    show T.Reached M ((T.σ (letterOf Y))⁻¹ * l')
      (letterEquiv M hL (letterOf Y) ((T.σ (letterOf Y))⁻¹ * l') (hx Y _) (slotOf Y x _) c)
    refine LiftedLetters.Reached.step (letterOf Y) (slotOf Y x _) (hx Y _) ?_
      (letterEquiv_spec M hL (letterOf Y) _ (hx Y _) (slotOf Y x _) c)
    rw [mul_inv_cancel_left]
    exact h2
  station_symm Y x ς ω hY h := by
    obtain ⟨l, d⟩ := ω
    obtain ⟨h1, h2⟩ := h
    have h' : l = (T.σ (letterOf Y))⁻¹ * ς := by
      have h1' : l = (nodePerm (T := T) D letterOf Y)⁻¹ * ς := h1
      rw [nodePerm_eq D letterOf Y] at h1'; simp only [hY] at h1'; exact h1'
    subst h'
    have hl : T.σ (letterOf Y) * ((T.σ (letterOf Y))⁻¹ * ς) = ς := mul_inv_cancel_left _ _
    refine ⟨?_, ?_⟩
    · show T.σ (letterOf Y) * ((T.σ (letterOf Y))⁻¹ * ς) = ς
      exact hl
    · show T.Reached M (T.σ (letterOf Y) * ((T.σ (letterOf Y))⁻¹ * ς))
        ((letterEquiv M hL (letterOf Y) ((T.σ (letterOf Y))⁻¹ * ς) (hx Y _) (slotOf Y x _)).symm d)
      have hstep : T.lineStep M (T.σ (letterOf Y) * ((T.σ (letterOf Y))⁻¹ * ς),
          (letterEquiv M hL (letterOf Y) ((T.σ (letterOf Y))⁻¹ * ς) (hx Y _) (slotOf Y x _)).symm d)
          ((T.σ (letterOf Y))⁻¹ * ς, d) := by
        refine ⟨letterOf Y, slotOf Y x _, hx Y _, rfl, ?_⟩
        rw [letterEquiv_spec M hL (letterOf Y) _ (hx Y _) (slotOf Y x _), Equiv.apply_symm_apply]
      exact LiftedLetters.Reached.of_reflTransGen (hL.reach_symm (Relation.ReflTransGen.single hstep)) h2
  carries Y x ς ω ω' hY h h' := by
    obtain ⟨l', c⟩ := ω
    obtain ⟨l'', c'⟩ := ω'
    have e : l'' = l' := (show l'' = ς from h'.1).trans (show l' = ς from h.1).symm
    subst e
    exact letterPerm_carries K readers hreaders M hA hT hL (letterOf Y) (hx Y) (slotOf Y x) _ c c'

/-- **The representative of the class of a pair lies at the lift of the pair, in its class.** -/
theorem visRep : ∀ o ω, (visReach K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf).station o ω →
    (visReach K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf).station o
      ((visReach K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf).rep o
        ((visReach K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf).cls ω)) ∧
    (visReach K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf).cls
        ((visReach K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf).rep o
          ((visReach K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf).cls ω)) =
      (visReach K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf).cls ω := by
  intro o ω h
  obtain ⟨l, c⟩ := ω
  obtain ⟨e, hr⟩ := h
  have e' : l = o := e
  subst e'
  obtain ⟨k, hk⟩ : ∃ k, (visVC K readers hreaders M hA hT hL).classOf l c = some k := ⟨_, rfl⟩
  have hlift := (visVC K readers hreaders M hA hT hL).lift_eq l c k hk
  have hcls := (visVC K readers hreaders M hA hT hL).classOf_rep k
  have hvis := (K.visibleClasses_classOf_eq_iff M hA hT hL l ((visVC K readers hreaders M hA hT hL).rep k).1 c
    ((visVC K readers hreaders M hA hT hL).rep k).2).mp (hk.trans hcls.symm)
  have hreach : T.Reached M ((visVC K readers hreaders M hA hT hL).rep k).1
      ((visVC K readers hreaders M hA hT hL).rep k).2 :=
    LiftedLetters.Reached.of_reflTransGen (p := (l, c)) (hL.reach_of_eqvGen hvis.1) hr
  show (((match (visVC K readers hreaders M hA hT hL).classOf l c with
      | some k => (visVC K readers hreaders M hA hT hL).rep k
      | none => (l, c₀)) : H × Fin M.blocks).1 = l ∧ T.Reached M _ _) ∧ _
  simp only [visReach, hk]
  exact ⟨⟨hlift, hreach⟩, hcls⟩

/-- **The matchings of the nodes at the visible classes of the pairs** (Lemmas 14.22 and 14.48). -/
def visMatch : (visReach K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf).StringMatch :=
  stringMatchOf (fun _ _ _ _ => rfl) (visOffLaws K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf)
    (visLetterLaws K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf)
    (visRep K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf)

end SymPlGH.Paper.Section14Record
