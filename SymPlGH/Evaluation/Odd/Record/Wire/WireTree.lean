module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Lifted

/-!
# The words of the letters `W` and `Wᵛ` as trees, and their realization (Section 44; Lemma 15.16)

Section 44 (the category whose objects are the products of `W` and `Wᵛ`) and Lemma 15.16 (a word is
a tensor word `T = T_1 ⋯ T_n` with every letter `W` or `Wᵛ`; `Q` is realised inside a word on
`W` and `Wᵛ` by an isometric
inclusion).

* `WireTree`: a word of the letters `W`, `Wᵛ` as a tree (the unit, a letter, or a tensor product), with the list of
  its letters (`WireTree.letters`) and the tree of a list, nested to the right with the unit last
  (`WireTree.ofList`); `WireTree.eval`: the word of a tree in a monoidal category with the two letters. In a full
  monoidal subcategory containing the letters it is the word of the ambient category (`WireTree.eval_obj`).
* `wire f l`: the word `W_{b₁} ⊗ (W_{b₂} ⊗ (… ⊗ 𝟙))` of a list of letters, in the words over an alphabet whose letters
  `inl b` are `W` (`b = false`) and `Wᵛ` (`b = true`); in a full monoidal subcategory of the words containing the
  letters, the word of the list is `wire f l` (`wire_obj`).
* Over the realized alphabet of the detectors (`liftAlphabet`), the letters `W`, `Wᵛ` are realized by themselves,
  by the inclusion `ρ⁻¹` into their one-letter words. So the reading of `wire f l` is the word of `l` in `W`, `Wᵛ`
  (`aread_wire`), its realization word is `l` (`rword_wire`), its realization is the coherence isomorphism
  (`rincl_wire`: at a first letter `b` the realization is `W_b ◁` the realization of the rest, by the triangle
  identity, `rincl_wire_cons`), and the realization of a map between two such words is the map itself read through
  the two coherence isomorphisms (`realize_wire`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory

/-- **A word of the letters `W`, `Wᵛ`** as a tree: the unit, a letter, or a tensor product. -/
inductive WireTree
  | unit
  | letter (b : Bool)
  | tensor (x y : WireTree)

namespace WireTree

/-- The list of the letters of a tree, from left to right. -/
def letters : WireTree → List Bool
  | unit => []
  | letter b => [b]
  | tensor x y => letters x ++ letters y

/-- The tree of a list of letters, nested to the right with the unit last. -/
def ofList : List Bool → WireTree
  | [] => unit
  | b :: l => tensor (letter b) (ofList l)

section Eval

variable {𝒜 : Type*} [Category 𝒜] [MonoidalCategory 𝒜]

/-- **The word of a tree** in a monoidal category with the letters `W` (`false`) and `Wᵛ` (`true`): the unit, the
letter, or the tensor product of the words of the two subtrees. -/
def eval (letter : Bool → 𝒜) : WireTree → 𝒜
  | .unit => 𝟙_ 𝒜
  | .letter b => letter b
  | .tensor x y => eval letter x ⊗ eval letter y

/-- **In a full monoidal subcategory containing the letters, the word of a tree is the word of the ambient
category.** -/
theorem eval_obj (P : ObjectProperty 𝒜) [P.IsMonoidal] (letter : Bool → 𝒜) (h : ∀ b, P (letter b)) :
    ∀ x : WireTree, (eval (fun b => (⟨letter b, h b⟩ : P.FullSubcategory)) x).obj = eval letter x
  | .unit => rfl
  | .letter _ => rfl
  | .tensor x y => congrArg₂ (· ⊗ ·) (eval_obj P letter h x) (eval_obj P letter h y)

end Eval

end WireTree

/-! ### The word of a list over an alphabet with the letters `W` and `Wᵛ` -/

open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Odd.Detectors.Alpha

universe u v

section Wire

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The word of a list of the letters `W`, `Wᵛ`** in the words over an alphabet whose letters `inl b` are `W`
(`b = false`) and `Wᵛ` (`b = true`): `W_{b₁} ⊗ (W_{b₂} ⊗ (… ⊗ 𝟙))`, the word of the tree of the list. -/
abbrev wire {β : Type} (f : Bool ⊕ β → C) (l : List Bool) : AWords f :=
  WireTree.eval (fun b => (FreeMonoidalCategory.of (Sum.inl b) : AWords f)) (WireTree.ofList l)

/-- **In a full monoidal subcategory of the words containing the letters `W`, `Wᵛ`, the word of a list is
`wire f l`.** -/
theorem wire_obj {β : Type} (f : Bool ⊕ β → C) (P : ObjectProperty (AWords f)) [P.IsMonoidal]
    (h : ∀ b, P (FreeMonoidalCategory.of (Sum.inl b))) (l : List Bool) :
    (WireTree.eval (fun b => (⟨FreeMonoidalCategory.of (Sum.inl b), h b⟩ : P.FullSubcategory))
      (WireTree.ofList l)).obj = wire f l :=
  WireTree.eval_obj P _ h _

end Wire

/-! ### The words of the letters `W` and `Wᵛ` over the realized alphabet of the detectors -/

section Realized

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}
variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)

/-- **The reading of the word of a list over the letters of the detectors is the word of the list** in `W`, `Wᵛ`
(Section 44): the letters `W`, `Wᵛ` are read as themselves. -/
theorem aread_wire : ∀ l : List Bool, aread (lobj X) (wire (lobj X) l) = D.wordObj l
  | [] => rfl
  | b :: l => congrArg (D.letter b ⊗ ·) (aread_wire l)

/-- **The realization word of the word of a list is the list** (Lemma 15.16: the letters `W`, `Wᵛ` are realized in
their one-letter words). -/
theorem rword_wire : ∀ l : List Bool, (liftAlphabet real ru X hru fix).rword (wire (lobj X) l) = l
  | [] => rfl
  | b :: l => congrArg (b :: ·) (rword_wire l)

/-- The reading of the word of a list is the word of its realization word. -/
theorem aread_wire_rword (l : List Bool) :
    aread (lobj X) (wire (lobj X) l) = D.wordObj ((liftAlphabet real ru X hru fix).rword (wire (lobj X) l)) :=
  (aread_wire X l).trans (congrArg D.wordObj (rword_wire real ru X hru fix l).symm)

/-- **The realization of the word of a list with a first letter is that letter beside the realization of the rest**:
the inclusion `ρ⁻¹` of the letter into its one-letter word followed by the comparison of the words is the identity of
the letter (the triangle identity). -/
theorem rincl_wire_cons (b : Bool) (l : List Bool) :
    (liftAlphabet real ru X hru fix).rincl (wire (lobj X) (b :: l)) =
      D.letter b ◁ (liftAlphabet real ru X hru fix).rincl (wire (lobj X) l) := by
  change ((ρ_ (D.letter b)).inv ⊗ₘ (liftAlphabet real ru X hru fix).rincl (wire (lobj X) l)) ≫
      (α_ (D.letter b) (𝟙_ C) _).hom ≫ (D.letter b ◁ (λ_ _).hom) = _
  monoidal

/-- **The realization of the word of a list is the coherence isomorphism** (Lemma 15.16 at the letters `W`, `Wᵛ`, which
are realized by themselves). -/
theorem rincl_wire : ∀ l : List Bool,
    (liftAlphabet real ru X hru fix).rincl (wire (lobj X) l) = eqToHom (aread_wire_rword real ru X hru fix l)
  | [] => (eqToHom_refl _ _).symm
  | b :: l => (rincl_wire_cons real ru X hru fix b l).trans
      ((congrArg (D.letter b ◁ ·) (rincl_wire l)).trans (whiskerLeft_eqToHom _ _))

end Realized

end SymPlGH.Evaluation.Odd.Record
