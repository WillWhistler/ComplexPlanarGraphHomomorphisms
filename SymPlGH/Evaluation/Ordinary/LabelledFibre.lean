module

public import SymPlGH.Decision.Spaces.Diagram

/-!
# The labelled fermionic fibre consumed by the record theorem

Lemma 17.16, in the
form in which Lemmas 17.19 and 17.27 use them. The category is that of the generated
maps of a typed alphabet (`Alphabet`, letters typed by sort: the even sort
`A`, the odd sort `X`, the field lines and the neutral letters), after the
opening of Lemma 17.16.

A labelled super fibre assigns to every word `W` and every pair of labels
`a, b` of a finite set `J₀` a coordinate space `Idx W a b` (the fibre
`F'(W)_{(a,b)} = Hom(a, W ⊗ b) ⊕ Hom(a, W ⊗ f ⊗ b)` of Lemma 17.16), with a
parity, and to every generated map a label-preserving even matrix on each
block. The tensor structure `J` is a unitary from the relative tensor product
over `k^{J₀}` (the sum over the middle label) to the fibre of the tensor
word; it is natural for generated maps. The items read by the record theorem
are:

* `faithful`, `map_comp`, `map_one`, `map_adjoint`: identities between
  generated maps hold in the fibre and conversely (Lemma 17.16);
* `even`: every generated map is even (Lemma 17.16), so the identities
  of the block actions in Lemma 17.19 carry no sign;
* `unit_dim`, `closed`: the unit fibre is `k^{J₀}` and a closed value is the
  scalar on every label (Lemma 17.16); this gives the averaged trace
  `[D] = tr(D) / |J₀|` of Lemma 17.19;
* `line_dim`: a field line has a one-dimensional fibre over every right
  label, at exactly one left label (Lemma 17.16);
* `J_assoc`: the fibre of a word is the iterated relative tensor product
  of its letter fibres, independent of the bracketing (Theorem 17.23, and the
  contraction of Lemma 17.27 along the bracketing of each coupon);
* `unitPt`, `J_unitL`, `J_unitR`: the unit constraints of the relative
  tensor product with the unit `k^{J₀}` (Lemma 17.16); with `J_assoc` they fix
  `J` on every layer `id ⊗ cap ⊗ id` of a Kronecker reading;
* `even_commutant`: at fixed labels and grade an even strand is a simple
  bimodule up to the centres of the neutral fibres (Lemma 17.16 and Theorem 17.23); the centre tags of Lemma 17.19 are
  chosen inside the fibre; this is where pointedness enters the contraction of Lemma 17.27;
* `grade_label`: a grade reader at a right label has at most one left label
  (Lemma 17.16);
* `passage_flip`: on two neutral letters the passage is the super flip,
  `F'(c)(J(x ⊗ y)) = (-1)^{|x||y|} J(y ⊗ x)` for homogeneous `x, y` at
  `(b, b)` (Lemma 17.16); it gives the centre tags `P_Z` of Lemma 17.19;
* `fermion_grading`: the passage of the transparent fermion through any word
  is the grading operator, `F'(c_{f,W}) J(1_f ⊗ y) = (-1)^{|y|} J(y ⊗ 1_f)`
  (Lemma 17.16); it is the operator `P` of Lemma 17.8;
* `neutral_diagonal`: neutral fibres vanish off the diagonal (Lemma 17.16).

The field lines, the neutral letters and the fermion are range letters of
the alphabet: summands of words of the palette, entered with the isometries
onto their actual projections among the specified maps, so that their
passages are generated maps; `passage_natural` is the naturality of these
passages for every generated map Lemma 17.9. The grade readers are the
grade projectors `P̂_a` of whole physical grade components; `grade_label`
holds in the fermionic fibre because the structural invertibles of one
physical grade differ at most by the fermion and `J₀` contains
one label of each fermion pair (Lemma 17.16). The unit vectors `oneF b` are the
vectors `1_f = i (ε* ⊗ I_b)` of Lemma 17.16 at every label; `fermion_grading`
relates the labels `a` and `c` and holds for this choice.

The records are issued for one fixed problem, so the computation reads the
finitely many fibre matrices of the palette as fixed tables: the record
theorem consumes the existence of a labelled super fibre
(`Nonempty (LabelledSuperFibre F J₀ …)`), not a construction of `J`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open scoped Matrix Kronecker

/-- The vector `x ⊗ y` in the relative tensor product over `k^{J₀}`: the
block of the middle label `b`. -/
def relTensorVec {J₀ : Type} [DecidableEq J₀] {I₁ I₂ : J₀ → Type} (b : J₀)
    (x : I₁ b → ℂ) (y : I₂ b → ℂ) : (Σ m : J₀, I₁ m × I₂ m) → ℂ :=
  fun p => if h : p.1 = b then x (h ▸ p.2.1) * y (h ▸ p.2.2) else 0

/-- **The labelled fermionic fibre of Lemma 17.16** on the generated maps of
a typed alphabet `F`, with labels `J₀`, field lines `line`, neutral letters
`neutral`, grade readers `reader`. -/
structure LabelledSuperFibre {L : Type} (F : Alphabet L) (J₀ : Type) [Fintype J₀]
    [DecidableEq J₀] (line neutral evenSort : L → Prop)
    (reader : ∀ W : Word L, Set (Mat F.dim W W)) where
  /-- The coordinates of the fibre `F'(W)_{(a,b)}`. -/
  Idx : Word L → J₀ → J₀ → Type
  idxFintype : ∀ W a b, Fintype (Idx W a b)
  idxDecEq : ∀ W a b, DecidableEq (Idx W a b)
  /-- The parity of the fibre. -/
  parity : ∀ W a b, Matrix (Idx W a b) (Idx W a b) ℂ
  /-- The reading of generated maps, block by block. -/
  map : ∀ {X Y : Word L}, F.homSpan X Y → ∀ a b, Matrix (Idx Y a b) (Idx X a b) ℂ
  /-- The tensor structure from the relative tensor product. -/
  J : ∀ (X Y : Word L) (a c : J₀), Matrix (Idx (.tensor X Y) a c) (Σ b : J₀, Idx X a b × Idx Y b c) ℂ
  parity_involution : ∀ W a b, parity W a b * parity W a b = 1
  parity_selfAdjoint : ∀ W a b, (parity W a b)ᴴ = parity W a b
  map_add : ∀ {X Y : Word L} (f g : F.homSpan X Y) a b, map (f + g) a b = map f a b + map g a b
  map_smul : ∀ {X Y : Word L} (r : ℂ) (f : F.homSpan X Y) a b, map (r • f) a b = r • map f a b
  /-- Faithfulness: a generated map vanishing on every block is zero. -/
  faithful : ∀ {X Y : Word L} (f : F.homSpan X Y), (∀ a b, map f a b = 0) → f = 0
  map_one : ∀ (X : Word L) a b, map ⟨1, F.one_mem X⟩ a b = 1
  map_comp : ∀ {X Y Z : Word L} (f : F.homSpan X Y) (g : F.homSpan Y Z) a b,
    map ⟨g.1 * f.1, F.comp_mem f.2 g.2⟩ a b = map g a b * map f a b
  map_adjoint : ∀ {X Y : Word L} (f : F.homSpan X Y) a b,
    map ⟨f.1ᴴ, F.adjoint_mem f.2⟩ a b = (map f a b)ᴴ
  /-- Every generated map is even. -/
  even : ∀ {X Y : Word L} (f : F.homSpan X Y) a b,
    map f a b * parity X a b = parity Y a b * map f a b
  j_unitary : ∀ X Y a c, (J X Y a c)ᴴ * J X Y a c = 1 ∧ J X Y a c * (J X Y a c)ᴴ = 1
  /-- `J` is even: the parity of `x ⊗ y` is the sum of the parities. -/
  J_even : ∀ X Y a c b (x : Idx X a b → ℂ) (y : Idx Y b c → ℂ) (s t : ℂ),
    parity X a b *ᵥ x = s • x → parity Y b c *ᵥ y = t • y →
      parity (.tensor X Y) a c *ᵥ (J X Y a c *ᵥ relTensorVec b x y) =
        (s * t) • (J X Y a c *ᵥ relTensorVec b x y)
  /-- `J` is natural for generated maps. -/
  j_natural : ∀ {X X' Y Y' : Word L} (f : F.homSpan X X') (g : F.homSpan Y Y') a c b
    (x : Idx X a b → ℂ) (y : Idx Y b c → ℂ),
    map ⟨f.1 ⊗ₖ g.1, F.tensor_mem f.2 g.2⟩ a c *ᵥ (J X Y a c *ᵥ relTensorVec b x y) =
      J X' Y' a c *ᵥ relTensorVec b (map f a b *ᵥ x) (map g b c *ᵥ y)
  /-- `J` is associative: `F'(α)(J(J(x ⊗ y) ⊗ z)) = J(x ⊗ J(y ⊗ z))`. -/
  J_assoc : ∀ (X Y Z : Word L) a b c d (x : Idx X a b → ℂ) (y : Idx Y b c → ℂ)
    (z : Idx Z c d → ℂ),
    map ⟨ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)),
        F.read_mem (.assoc X Y Z)⟩ a d *ᵥ
      (J (.tensor X Y) Z a d *ᵥ relTensorVec c (J X Y a c *ᵥ relTensorVec b x y) z) =
      J X (.tensor Y Z) a d *ᵥ relTensorVec b x (J Y Z b d *ᵥ relTensorVec c y z)
  /-- The unit point of the unit fibre `k^{J₀}` at a label. -/
  unitPt : ∀ b, Idx .empty b b
  /-- The left unit constraint: `F'(λ)(J(1_a ⊗ x)) = x`. -/
  J_unitL : ∀ (X : Word L) a c (x : Idx X a c → ℂ),
    map ⟨ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit), F.read_mem (.unitL X)⟩ a c *ᵥ
      (J .empty X a c *ᵥ relTensorVec a (Pi.single (unitPt a) 1) x) = x
  /-- The right unit constraint: `F'(ρ)(J(x ⊗ 1_c)) = x`. -/
  J_unitR : ∀ (X : Word L) a c (x : Idx X a c → ℂ),
    map ⟨ofEquiv (Equiv.prodUnique (Index F.dim X) Unit), F.read_mem (.unitR X)⟩ a c *ᵥ
      (J X .empty a c *ᵥ relTensorVec c x (Pi.single (unitPt c) 1)) = x
  /-- The unit fibre is `k^{J₀}`. -/
  unit_dim : ∀ a b, Fintype.card (Idx .empty a b) = if a = b then 1 else 0
  /-- A closed value is the scalar on every label. -/
  closed : ∀ (z : F.homSpan .empty .empty) b, map z b b = z.1 () () • 1
  /-- A field line has one-dimensional fibre over every right label, at
  exactly one left label. -/
  line_dim : ∀ ℓ, line ℓ → ∀ b, ∃! a, Fintype.card (Idx (.letter ℓ) a b) = 1 ∧
    ∀ a', a' ≠ a → Fintype.card (Idx (.letter ℓ) a' b) = 0
  /-- A grade reader at a right label has at most one left label. -/
  grade_label : ∀ (W : Word L) (p : F.homSpan W W), p.1 ∈ reader W → ∀ b a a',
    map p a b ≠ 0 → map p a' b ≠ 0 → a = a'
  /-- Neutral fibres vanish off the diagonal. -/
  neutral_diagonal : ∀ ν, neutral ν → ∀ a b, a ≠ b → Fintype.card (Idx (.letter ν) a b) = 0
  /-- The passage of a neutral letter through a word, a generated map
  (the neutral passages of Lemmas 17.7 and 17.16, and the half-braiding of the
  fermion). -/
  passage : ∀ ν, neutral ν → ∀ W : Word L, F.homSpan (.tensor (.letter ν) W) (.tensor W (.letter ν))
  /-- The passages are natural for every generated map Lemmas 17.7 and 17.9:
  `(g ⊗ I) c_{ν,W} = c_{ν,W'} (I ⊗ g)`. -/
  passage_natural : ∀ ν (hν : neutral ν) {W W' : Word L} (g : F.homSpan W W'),
    (g.1 ⊗ₖ (1 : Mat F.dim (.letter ν) (.letter ν))) * (passage ν hν W).1 =
      (passage ν hν W').1 * ((1 : Mat F.dim (.letter ν) (.letter ν)) ⊗ₖ g.1)
  /-- On two neutral letters the passage is the super flip (Lemma 17.16). -/
  passage_flip : ∀ ν (hν : neutral ν) ν' (_ : neutral ν') b (x : Idx (.letter ν) b b → ℂ)
    (y : Idx (.letter ν') b b → ℂ) (s t : ℂ),
      parity (.letter ν) b b *ᵥ x = s • x → parity (.letter ν') b b *ᵥ y = t • y →
      (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
      map (passage ν hν (.letter ν')) b b *ᵥ (J (.letter ν) (.letter ν') b b *ᵥ relTensorVec b x y) =
        (if s = -1 ∧ t = -1 then (-1 : ℂ) else 1) •
          (J (.letter ν') (.letter ν) b b *ᵥ relTensorVec b y x)
  /-- The left and right actions of a neutral letter on an even letter (the
  restrictions of the balanced products). -/
  leftAct : ∀ ν, neutral ν → ∀ ℓ, evenSort ℓ →
    F.homSpan (.tensor (.letter ν) (.letter ℓ)) (.letter ℓ)
  rightAct : ∀ ν, neutral ν → ∀ ℓ, evenSort ℓ →
    F.homSpan (.tensor (.letter ℓ) (.letter ν)) (.letter ℓ)
  /-- The product of a neutral letter (the restricted COPY product of Lemma 17.16). -/
  neutralMul : ∀ ν, neutral ν → F.homSpan (.tensor (.letter ν) (.letter ν)) (.letter ν)
  /-- **An even strand at fixed labels and grade is a simple bimodule up to the
  centres** (for Lemma 17.27): an operator commuting with a
  grade reader and with all neutral actions is, on the range of the reader, a
  sum of products of left and right multiplications by central vectors of the
  neutral fibres. -/
  even_commutant : ∀ ℓ (hℓ : evenSort ℓ) (p : F.homSpan (.letter ℓ) (.letter ℓ)),
    p.1 ∈ reader (.letter ℓ) → ∀ a b (T : Matrix (Idx (.letter ℓ) a b) (Idx (.letter ℓ) a b) ℂ),
    T * map p a b = map p a b * T →
    (∀ ν (hν : neutral ν) (x : Idx (.letter ν) a a → ℂ) (v : Idx (.letter ℓ) a b → ℂ),
      T *ᵥ (map (leftAct ν hν ℓ hℓ) a b *ᵥ (J (.letter ν) (.letter ℓ) a b *ᵥ relTensorVec a x v)) =
        map (leftAct ν hν ℓ hℓ) a b *ᵥ (J (.letter ν) (.letter ℓ) a b *ᵥ relTensorVec a x (T *ᵥ v))) →
    (∀ ν (hν : neutral ν) (x : Idx (.letter ν) b b → ℂ) (v : Idx (.letter ℓ) a b → ℂ),
      T *ᵥ (map (rightAct ν hν ℓ hℓ) a b *ᵥ (J (.letter ℓ) (.letter ν) a b *ᵥ relTensorVec b v x)) =
        map (rightAct ν hν ℓ hℓ) a b *ᵥ (J (.letter ℓ) (.letter ν) a b *ᵥ relTensorVec b (T *ᵥ v) x)) →
    ∃ (ν : L) (hν : neutral ν) (ν' : L) (hν' : neutral ν') (m : ℕ)
      (zl : Fin m → Idx (.letter ν) a a → ℂ) (zr : Fin m → Idx (.letter ν') b b → ℂ),
      (∀ k (x : Idx (.letter ν) a a → ℂ),
        map (neutralMul ν hν) a a *ᵥ (J (.letter ν) (.letter ν) a a *ᵥ relTensorVec a (zl k) x) =
          map (neutralMul ν hν) a a *ᵥ (J (.letter ν) (.letter ν) a a *ᵥ relTensorVec a x (zl k))) ∧
      (∀ k (x : Idx (.letter ν') b b → ℂ),
        map (neutralMul ν' hν') b b *ᵥ (J (.letter ν') (.letter ν') b b *ᵥ relTensorVec b (zr k) x) =
          map (neutralMul ν' hν') b b *ᵥ (J (.letter ν') (.letter ν') b b *ᵥ relTensorVec b x (zr k))) ∧
      ∀ v : Idx (.letter ℓ) a b → ℂ, T *ᵥ (map p a b *ᵥ v) =
        ∑ k, map (leftAct ν hν ℓ hℓ) a b *ᵥ (J (.letter ν) (.letter ℓ) a b *ᵥ
          relTensorVec a (zl k) (map (rightAct ν' hν' ℓ hℓ) a b *ᵥ
            (J (.letter ℓ) (.letter ν') a b *ᵥ relTensorVec b (map p a b *ᵥ v) (zr k))))
  /-- The transparent fermion (Lemma 17.16), when present: a neutral letter
  `φ` whose fibre is one-dimensional and odd at every diagonal label, spanned
  by `oneF b`, whose passage through any word is the grading operator. -/
  fermion : Option {φ : L // neutral φ}
  oneF : ∀ φ : {φ : L // neutral φ}, fermion = some φ → ∀ b, Idx (.letter φ.1) b b → ℂ
  fermion_odd : ∀ φ (h : fermion = some φ) b,
    parity (.letter φ.1) b b *ᵥ oneF φ h b = -oneF φ h b
  fermion_unit : ∀ φ (h : fermion = some φ) b, ∑ i, star (oneF φ h b i) * oneF φ h b i = 1
  fermion_dim : ∀ φ (_ : fermion = some φ) b, Fintype.card (Idx (.letter φ.1) b b) = 1
  fermion_grading : ∀ φ (h : fermion = some φ) (W : Word L) a c (y : Idx W a c → ℂ) (t : ℂ),
    parity W a c *ᵥ y = t • y → (t = 1 ∨ t = -1) →
      map (passage φ.1 φ.2 W) a c *ᵥ (J (.letter φ.1) W a c *ᵥ relTensorVec a (oneF φ h a) y) =
        t • (J W (.letter φ.1) a c *ᵥ relTensorVec c y (oneF φ h c))

end SymPlGH.Evaluation.Ordinary
