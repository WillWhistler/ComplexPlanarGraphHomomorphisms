module

public import SymPlGH.Evaluation.Odd.Record.PhysicalFrameTensor

/-!
# Physical realization of the coherence maps

See Lemma 17.24. The associators of shapes, the splitting and dropping of the empty word and the
concatenation of words are realized by the coherence diagrams of the palette (associators and unitors),
every block staying with its reference (`physHolds_assoc`, `physHolds_assoc_symm`, `physHolds_split`,
`physHolds_drop`, `physHolds_appendRows`, `physHolds_appendCols`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Shape SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word PhysicalFrame OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {q : ℕ} {PF : PhysicalFrame R q}

local notation "⟦" s "⟧" => Idx R.Reg R.letterDim s

/-- Entries of the conjugate transpose of a permutation matrix are Kronecker deltas. -/
theorem ofEquiv_conjTranspose_apply {X Y : Type} [Fintype X] [DecidableEq Y] (e : X ≃ Y) (x : X) (y : Y) :
    (ofEquiv e)ᴴ x y = if y = e x then 1 else 0 := by
  rw [Matrix.conjTranspose_apply, ofEquiv_apply]
  split_ifs <;> simp

/-- A column of a permutation picks one row. -/
theorem mul_ofEquiv_apply {α X Y : Type} [Fintype X] [DecidableEq X] [DecidableEq Y]
    (M : Matrix α X ℂ) (e : Y ≃ X) (r : α) (y : Y) : (M * ofEquiv e) r y = M r (e y) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e y) (fun x _ hx => by
    rw [ofEquiv_apply]
    simp [hx]) (by simp)]
  rw [ofEquiv_apply]
  simp

/-- The rows of the literal map without legs, the legs passing unchanged. -/
theorem withSpectators_zero_apply {s t : Shape R.letters} {k k' : ℕ} {σ : Fin k → PF.LegSort}
    {σ' : Fin k' → PF.LegSort} (h : k' = 0 + k) (T : Matrix ⟦t⟧ ⟦s⟧ ℂ)
    (y : ⟦t⟧ × PF.Typed σ') (x : ⟦s⟧ × PF.Typed σ) :
    PF.withSpectators (P := 0) (σ := σ) (σ' := σ') (finCongr h) (fun _ => T) y x =
      if (fun i => y.2.1 (Fin.cast (by omega) i)) = x.2.1 then T y.1 x.1 else 0 := by
  have e : (fun i => y.2.1 ((finCongr h).symm (Fin.natAdd 0 i))) = (fun i => y.2.1 (Fin.cast (by omega) i)) :=
    funext fun i => congrArg y.2.1 (Fin.ext (by simp))
  simp only [withSpectators, Matrix.of_apply, e]

/-- **A coherence map from a permutation of the palette**: if a diagram reads as the permutation
`E` of physical coordinates, and the opening of the target at `E` is the opening of the source at the
literal permutation of rows (the legs passing unchanged), then the diagram realizes the literal
permutation. -/
theorem physHolds_perm {s t : Shape R.letters} {Z : Type} [Fintype Z] [DecidableEq Z]
    (f : ⟦t⟧ → Z) (g : ⟦s⟧ ≃ Z)
    (h : ∀ a : PF.Attach s, ∃ (b : PF.Attach t) (hb : Attach.legs PF b = Attach.legs PF a)
      (F : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b))
      (E : Index PF.B.dim (PF.physWord s a) ≃ Index PF.B.dim (PF.physWord t b)),
      (∀ i, Attach.sorts PF b i = Attach.sorts PF a (Fin.cast hb i)) ∧
      PF.B.read' F = ofEquiv E ∧
      ∀ (y : ⟦t⟧) (u : PF.Typed (Attach.sorts PF b)) (u' : PF.Typed (Attach.sorts PF a)),
        (∀ i, u'.1 i = u.1 (Fin.cast hb.symm i)) → ∀ col,
          PF.opening t b (y, u) (E col) = PF.opening s a (g.symm (f y), u') col) :
    PhysHolds PF (m := 0) fun _ => (1 : Matrix Z Z L.K).submatrix f g := by
  apply physHolds_const
  intro a
  obtain ⟨b, hb, F, E, hsort, hF, hO⟩ := h a
  refine ⟨b, hb, F, 1, one_ne_zero, hsort, ?_⟩
  refine Matrix.ext fun r col => ?_
  obtain ⟨y, u⟩ := r
  rw [one_smul, hF, mul_ofEquiv_apply]
  let u' : PF.Typed (Attach.sorts PF a) := ⟨fun i => u.1 (Fin.cast hb.symm i), fun i => by
    have := u.2 (Fin.cast hb.symm i)
    rw [hsort] at this
    simpa using this⟩
  rw [hO y u u' (fun i => rfl) col]
  erw [Matrix.mul_apply, Finset.sum_eq_single (g.symm (f y), u')
    (fun r' _ hr' => ?_) (fun h => absurd (Finset.mem_univ _) h)]
  · rw [withSpectators_zero_apply]
    have hc : (fun l => u.1 (Fin.cast (by omega) l)) = u'.1 := rfl
    simp only [hc, ↓reduceIte, Matrix.map_apply, Matrix.submatrix_apply]
    rw [Equiv.apply_symm_apply, Matrix.one_apply_eq, map_one, one_mul]
  · obtain ⟨x, u''⟩ := r'
    rw [withSpectators_zero_apply]
    split_ifs with hcond
    · have hu : u'' = u' := Subtype.ext (funext fun i => (congrFun hcond i).symm)
      subst hu
      have hx : ¬ f y = g x := fun e => hr' (by rw [e, Equiv.symm_apply_apply])
      simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.one_apply_ne hx, map_zero, zero_mul]
    · rw [zero_mul]

/-- The conjugate transpose of the permutation matrix of `e` is the permutation matrix of `e.symm`.
-/
theorem ofEquiv_conjTranspose {X Y : Type} [Fintype X] [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) :
    (ofEquiv e)ᴴ = ofEquiv e.symm := by
  ext y x
  rw [ofEquiv_conjTranspose_apply, ofEquiv_apply]
  by_cases h : x = e y
  · subst h
    simp
  · have : ¬ y = e.symm x := fun e' => h (by rw [e', Equiv.apply_symm_apply])
    simp [h, this]

/-- **The associator is realized** by the associator of the palette, every block with its reference. -/
theorem physHolds_assoc {a b c : Shape R.letters} :
    PhysHolds PF (m := 0) (s := .prod a (.prod b c)) (t := .prod (.prod a b) c)
      fun _ => (1 : Matrix ⟦.prod (.prod a b) c⟧ ⟦.prod (.prod a b) c⟧ L.K).submatrix
        id (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧).symm := by
  apply physHolds_perm (s := .prod a (.prod b c)) (t := .prod (.prod a b) c) (Z := ⟦.prod (.prod a b) c⟧)
    id (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧).symm
  rintro ⟨x, ⟨y, z⟩⟩
  have hb : Attach.legs PF (s := .prod (.prod a b) c) ((x, y), z) =
      Attach.legs PF (s := .prod a (.prod b c)) (x, (y, z)) := by
    change Attach.legs PF x + Attach.legs PF y + Attach.legs PF z =
      Attach.legs PF x + (Attach.legs PF y + Attach.legs PF z)
    omega
  refine ⟨((x, y), z), hb, .adjoint (.assoc (PF.physWord a x) (PF.physWord b y) (PF.physWord c z)),
    (Equiv.prodAssoc (Index PF.B.dim (PF.physWord a x)) (Index PF.B.dim (PF.physWord b y))
      (Index PF.B.dim (PF.physWord c z))).symm, fun i => ?_, ?_, ?_⟩
  · change Fin.append (Fin.append _ _) _ i = Fin.append _ (Fin.append _ _) (Fin.cast hb i)
    rw [Fin.append_assoc]
    rfl
  · exact ofEquiv_conjTranspose _
  · rintro ⟨⟨i, j⟩, k⟩ u u' hu ⟨p, ⟨p', p''⟩⟩
    have e₁ : TypedLegs.left u' = TypedLegs.left (TypedLegs.left u) :=
      Subtype.ext (funext fun l => by
        rw [TypedLegs.left_val, hu]
        exact congrArg u.1 (Fin.ext (by simp only [Fin.val_cast, Fin.val_castAdd])))
    have e₂ : TypedLegs.left (TypedLegs.right u') = TypedLegs.right (TypedLegs.left u) :=
      Subtype.ext (funext fun l => by
        rw [TypedLegs.left_val, TypedLegs.right_val, hu]
        exact congrArg u.1 (Fin.ext (by simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd])))
    have e₃ : TypedLegs.right (TypedLegs.right u') = TypedLegs.right u :=
      Subtype.ext (funext fun l => by
        rw [TypedLegs.right_val, TypedLegs.right_val, hu]
        exact congrArg u.1 (Fin.ext (by
          simp only [Fin.val_cast, Fin.val_natAdd, Attach.legs]
          omega)))
    change PF.opening a x (i, (u.left).left) p * PF.opening b y (j, (u.left).right) p' *
        PF.opening c z (k, u.right) p'' =
      PF.opening a x (i, u'.left) p * (PF.opening b y (j, (u'.right).left) p' *
        PF.opening c z (k, (u'.right).right) p'')
    rw [e₁, e₂, e₃, mul_assoc]

/-- **The inverse associator is realized** by the associator of the palette. -/
theorem physHolds_assoc_symm {a b c : Shape R.letters} :
    PhysHolds PF (m := 0) (s := .prod (.prod a b) c) (t := .prod a (.prod b c))
      fun _ => (1 : Matrix ⟦.prod (.prod a b) c⟧ ⟦.prod (.prod a b) c⟧ L.K).submatrix
        (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧).symm id := by
  apply physHolds_perm (s := .prod (.prod a b) c) (t := .prod a (.prod b c)) (Z := ⟦.prod (.prod a b) c⟧)
    (Equiv.prodAssoc ⟦a⟧ ⟦b⟧ ⟦c⟧).symm (Equiv.refl _)
  rintro ⟨⟨x, y⟩, z⟩
  have hb : Attach.legs PF (s := .prod a (.prod b c)) (x, (y, z)) =
      Attach.legs PF (s := .prod (.prod a b) c) ((x, y), z) := by
    change Attach.legs PF x + (Attach.legs PF y + Attach.legs PF z) =
      Attach.legs PF x + Attach.legs PF y + Attach.legs PF z
    omega
  refine ⟨(x, (y, z)), hb, .assoc (PF.physWord a x) (PF.physWord b y) (PF.physWord c z),
    Equiv.prodAssoc (Index PF.B.dim (PF.physWord a x)) (Index PF.B.dim (PF.physWord b y))
      (Index PF.B.dim (PF.physWord c z)), fun i => ?_, rfl, ?_⟩
  · change Fin.append _ (Fin.append _ _) i = Fin.append (Fin.append _ _) _ (Fin.cast hb i)
    rw [Fin.append_assoc]
    simp only [Function.comp_apply]
    congr 1
  · rintro ⟨i, ⟨j, k⟩⟩ u u' hu ⟨⟨p, p'⟩, p''⟩
    have e₁ : TypedLegs.left (TypedLegs.left u') = TypedLegs.left u :=
      Subtype.ext (funext fun l => by
        rw [TypedLegs.left_val, TypedLegs.left_val, hu]
        exact congrArg u.1 (Fin.ext (by simp only [Fin.val_cast, Fin.val_castAdd])))
    have e₂ : TypedLegs.right (TypedLegs.left u') = TypedLegs.left (TypedLegs.right u) :=
      Subtype.ext (funext fun l => by
        rw [TypedLegs.right_val, TypedLegs.left_val, hu]
        exact congrArg u.1 (Fin.ext (by simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd])))
    have e₃ : TypedLegs.right u' = TypedLegs.right (TypedLegs.right u) :=
      Subtype.ext (funext fun l => by
        rw [TypedLegs.right_val, hu]
        exact congrArg u.1 (Fin.ext (by
          simp only [Fin.val_cast, Fin.val_natAdd, Attach.legs]
          omega)))
    change PF.opening a x (i, u.left) p * (PF.opening b y (j, (u.right).left) p' *
        PF.opening c z (k, (u.right).right) p'') =
      PF.opening a x (i, (u'.left).left) p * PF.opening b y (j, (u'.left).right) p' *
        PF.opening c z (k, u'.right) p''
    rw [e₁, e₂, e₃, mul_assoc]

/-- **The splitting of the empty word is realized** by a unitor of the palette. -/
theorem physHolds_split :
    PhysHolds PF (m := 0) (s := (Shape.word [] : Shape R.letters)) (t := .prod (.word []) (.word []))
      fun _ => Matrix.of fun (_ : Unit × Unit) (_ : Unit) => (1 : L.K) := by
  have e : (Matrix.of fun (_ : Unit × Unit) (_ : Unit) => (1 : L.K)) =
      (1 : Matrix Unit Unit L.K).submatrix (fun _ => ()) (Equiv.refl Unit) := by
    ext x y
    rfl
  rw [e]
  apply physHolds_perm (s := (Shape.word [] : Shape R.letters)) (t := .prod (.word []) (.word []))
    (Z := Unit) (fun _ => ()) (Equiv.refl Unit)
  rintro ⟨⟩
  refine ⟨((), ()), rfl, .adjoint (.unitL _), (Equiv.uniqueProd Unit Unit).symm, fun i => i.elim0, ?_, ?_⟩
  · exact ofEquiv_conjTranspose _
  · rintro ⟨⟨⟩, ⟨⟩⟩ u u' _ ⟨⟩
    change (1 : ℂ) * 1 = 1
    rw [mul_one]

/-- **The dropping of the empty word is realized** by a unitor of the palette. -/
theorem physHolds_drop :
    PhysHolds PF (m := 0) (s := (Shape.prod .ref (.word []) : Shape R.letters)) (t := .ref)
      fun _ => Matrix.of fun i (p : R.Reg × Unit) => if i = p.1 then (1 : L.K) else 0 := by
  have e : (Matrix.of fun i (p : R.Reg × Unit) => if i = p.1 then (1 : L.K) else 0) =
      (1 : Matrix R.Reg R.Reg L.K).submatrix id (Equiv.prodPUnit R.Reg) := by
    ext i ⟨j, ⟨⟩⟩
    simp [Matrix.one_apply]
  rw [e]
  apply physHolds_perm (s := (Shape.prod .ref (.word []) : Shape R.letters)) (t := .ref) (Z := R.Reg)
    id (Equiv.prodPUnit R.Reg)
  rintro ⟨⟨p, β⟩, ⟨⟩⟩
  refine ⟨⟨p, β⟩, rfl, .unitR _, Equiv.prodUnique _ Unit, fun i => ?_, rfl, ?_⟩
  · change PF.blockSort β i = Fin.append (PF.blockSort β) Fin.elim0 (Fin.cast rfl i)
    rw [Fin.append_elim0]
    rfl
  · rintro i u u' hu c
    have e₁ : TypedLegs.left u' = u := Subtype.ext (funext fun l => by
      rw [TypedLegs.left_val, hu]
      exact congrArg u.1 (Fin.ext (by simp only [Fin.val_cast, Fin.val_castAdd])))
    change PF.blockOpen β (i, u) c.1 = PF.blockOpen β (i, u'.left) c.1 * 1
    rw [e₁, mul_one]

/-- The identity tensored with the permutation matrix of `e` is the permutation matrix of `id × e`.
-/
theorem one_kronecker_ofEquiv {A X Y : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    [DecidableEq Y] (e : X ≃ Y) :
    (1 : Matrix A A ℂ) ⊗ₖ ofEquiv e = ofEquiv ((Equiv.refl A).prodCongr e) := by
  ext ⟨a, y⟩ ⟨a', x⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ofEquiv_apply, Equiv.prodCongr_apply,
    Equiv.coe_refl, Prod.map, id, Prod.mk.injEq]
  by_cases h₁ : a = a' <;> by_cases h₂ : y = e x <;> simp [h₁, h₂]

section Concat

namespace PhysicalFrame

variable (PF)

/-- The coordinates of two words of letters side by side are those of their concatenation. -/
def concatEquiv : ∀ v v' : List (Fin R.letters),
    Index PF.B.dim (.tensor (PF.lettersWord v) (PF.lettersWord v')) ≃ Index PF.B.dim (PF.lettersWord (v ++ v'))
  | [], _ => Equiv.uniqueProd _ Unit
  | _ :: v, v' => (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (concatEquiv v v'))

/-- **The concatenation of two words of letters**: associators and a unitor of the palette. -/
def concatDiag : ∀ v v' : List (Fin R.letters),
    Diagram PF.B.Gen (.tensor (PF.lettersWord v) (PF.lettersWord v')) (PF.lettersWord (v ++ v'))
  | [], _ => .unitL _
  | _ :: v, v' => .comp (.assoc _ _ _) (.tensor (.id _) (concatDiag v v'))

/-- The reading of the concatenation diagram is the permutation matrix of the concatenation
equivalence. -/
theorem read_concatDiag : ∀ v v' : List (Fin R.letters),
    PF.B.read' (PF.concatDiag v v') = ofEquiv (PF.concatEquiv v v')
  | [], _ => rfl
  | a :: v, v' => by
    simp only [concatDiag, Alphabet.read', read_concatDiag v v']
    erw [one_kronecker_ofEquiv, ofEquiv_trans]
    rfl

/-- The letters chart of `v ++ v'` is the product of the letters charts of the two parts. -/
theorem lettersChart_concat : ∀ (v v' : List (Fin R.letters)) (x : WordIdx R.letterDim (v ++ v'))
    (y : Index PF.B.dim (PF.lettersWord v)) (y' : Index PF.B.dim (PF.lettersWord v')),
    PF.lettersChart (v ++ v') x (PF.concatEquiv v v' (y, y')) =
      PF.lettersChart v (appendEquiv R.letterDim v v' x).1 y *
        PF.lettersChart v' (appendEquiv R.letterDim v v' x).2 y'
  | [], v', x, y, y' => by
    change _ = 1 * _
    rw [one_mul]
    rfl
  | a :: v, v', (xa, x), (ya, y), y' => by
    change PF.letChart a xa ya * PF.lettersChart (v ++ v') x (PF.concatEquiv v v' (y, y')) =
      (PF.letChart a xa ya * PF.lettersChart v (appendEquiv R.letterDim v v' x).1 y) *
        PF.lettersChart v' (appendEquiv R.letterDim v v' x).2 y'
    rw [lettersChart_concat v v', mul_assoc]

end PhysicalFrame

end Concat

/-- **The concatenation of two words after a reference is realized** by the associators of the
palette. -/
theorem physHolds_appendRows (v v' : List (Fin R.letters)) :
    PhysHolds PF (m := 0) (s := .prod .ref (.prod (.word v) (.word v'))) (t := .prod .ref (.word (v ++ v')))
      fun _ => (1 : Matrix (R.Reg × (WordIdx R.letterDim v × WordIdx R.letterDim v'))
        (R.Reg × (WordIdx R.letterDim v × WordIdx R.letterDim v')) L.K).submatrix
        (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim v v')) id := by
  apply physHolds_perm (s := .prod .ref (.prod (.word v) (.word v'))) (t := .prod .ref (.word (v ++ v')))
    (Z := R.Reg × (WordIdx R.letterDim v × WordIdx R.letterDim v'))
    (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim v v')) (Equiv.refl _)
  rintro ⟨⟨p, β⟩, ⟨⟨⟩, ⟨⟩⟩⟩
  refine ⟨(⟨p, β⟩, ()), rfl, .tensor (.id _) (PF.concatDiag v v'),
    (Equiv.refl _).prodCongr (PF.concatEquiv v v'), fun i => ?_, ?_, ?_⟩
  · change Fin.append (PF.blockSort β) Fin.elim0 i =
      Fin.append (PF.blockSort β) (Fin.append Fin.elim0 Fin.elim0) (Fin.cast rfl i)
    have hi : i.val < p := i.isLt
    rw [show i = Fin.castAdd 0 ⟨i.val, hi⟩ from Fin.ext rfl, Fin.append_left,
      show Fin.cast rfl (Fin.castAdd 0 ⟨i.val, hi⟩) = Fin.castAdd (0 + 0) ⟨i.val, hi⟩ from Fin.ext rfl,
      Fin.append_left]
  · change PF.B.read' (.id _) ⊗ₖ PF.B.read' (PF.concatDiag v v') = _
    rw [PF.read_concatDiag, Alphabet.read', one_kronecker_ofEquiv]
    rfl
  · rintro ⟨i, x⟩ u u' hu ⟨c, ⟨y, y'⟩⟩
    have e₁ : TypedLegs.left u' = TypedLegs.left u := Subtype.ext (funext fun l => by
      rw [TypedLegs.left_val, TypedLegs.left_val, hu]
      exact congrArg u.1 (Fin.ext (by simp only [Fin.val_cast, Fin.val_castAdd])))
    change PF.blockOpen β (i, u.left) c * PF.lettersChart (v ++ v') x (PF.concatEquiv v v' (y, y')) =
      PF.blockOpen β (i, u'.left) c *
        (PF.lettersChart v (appendEquiv R.letterDim v v' x).1 y *
          PF.lettersChart v' (appendEquiv R.letterDim v v' x).2 y')
    rw [e₁]
    erw [PF.lettersChart_concat]

/-- **The splitting of a word after two references is realized** by the associators of the palette. -/
theorem physHolds_appendCols (w w' : List (Fin R.letters)) :
    PhysHolds PF (m := 0) (s := .prod (.prod .ref .ref) (.word (w ++ w')))
      (t := .prod (.prod .ref .ref) (.prod (.word w) (.word w')))
      fun _ => (1 : Matrix ((R.Reg × R.Reg) × (WordIdx R.letterDim w × WordIdx R.letterDim w'))
        ((R.Reg × R.Reg) × (WordIdx R.letterDim w × WordIdx R.letterDim w')) L.K).submatrix id
        (Equiv.prodCongr (Equiv.refl (R.Reg × R.Reg)) (appendEquiv R.letterDim w w')) := by
  apply physHolds_perm (s := .prod (.prod .ref .ref) (.word (w ++ w')))
    (t := .prod (.prod .ref .ref) (.prod (.word w) (.word w')))
    (Z := (R.Reg × R.Reg) × (WordIdx R.letterDim w × WordIdx R.letterDim w')) id
    (Equiv.prodCongr (Equiv.refl (R.Reg × R.Reg)) (appendEquiv R.letterDim w w'))
  rintro ⟨⟨b₁, b₂⟩, ⟨⟩⟩
  have hb : Attach.legs PF (s := .prod (.prod .ref .ref) (.prod (.word w) (.word w'))) ((b₁, b₂), ((), ())) =
      Attach.legs PF (s := .prod (.prod .ref .ref) (.word (w ++ w'))) ((b₁, b₂), ()) := rfl
  refine ⟨((b₁, b₂), ((), ())), hb, .tensor (.id _) (.adjoint (PF.concatDiag w w')),
    (Equiv.refl _).prodCongr (PF.concatEquiv w w').symm, fun i => ?_, ?_, ?_⟩
  · change Fin.append (Fin.append _ _) (Fin.append Fin.elim0 Fin.elim0) i =
      Fin.append (Fin.append _ _) Fin.elim0 (Fin.cast hb i)
    have hi : i.val < b₁.1 + b₂.1 := i.isLt
    rw [show i = Fin.castAdd (0 + 0) ⟨i.val, hi⟩ from Fin.ext rfl, Fin.append_left,
      show Fin.cast hb (Fin.castAdd (0 + 0) ⟨i.val, hi⟩) = Fin.castAdd 0 ⟨i.val, hi⟩ from Fin.ext rfl,
      Fin.append_left]
  · change PF.B.read' (.id _) ⊗ₖ (PF.B.read' (PF.concatDiag w w'))ᴴ = _
    rw [PF.read_concatDiag, ofEquiv_conjTranspose, Alphabet.read', one_kronecker_ofEquiv]
    rfl
  · rintro ⟨ij, ⟨x₁, x₂⟩⟩ u u' hu ⟨c, z⟩
    have e₁ : TypedLegs.left u' = TypedLegs.left u := Subtype.ext (funext fun l => by
      rw [TypedLegs.left_val, TypedLegs.left_val, hu]
      exact congrArg u.1 (Fin.ext (by simp only [Fin.val_cast, Fin.val_castAdd])))
    have hz := PF.lettersChart_concat w w' ((appendEquiv R.letterDim w w').symm (x₁, x₂))
      ((PF.concatEquiv w w').symm z).1 ((PF.concatEquiv w w').symm z).2
    rw [Prod.mk.eta] at hz
    erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hz
    change PF.opening (.prod .ref .ref) (b₁, b₂) (ij, u.left) c *
        (PF.lettersChart w x₁ ((PF.concatEquiv w w').symm z).1 *
          PF.lettersChart w' x₂ ((PF.concatEquiv w w').symm z).2) =
      PF.opening (.prod .ref .ref) (b₁, b₂) (ij, u'.left) c *
        PF.lettersChart (w ++ w') ((appendEquiv R.letterDim w w').symm (x₁, x₂)) z
    rw [e₁]
    erw [hz]

end SymPlGH.Evaluation.Odd.Record
