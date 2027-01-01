module

public import SymPlGH.Evaluation.Ordinary.Record.GeneratedProduct

/-!
# The generated exchange of the strand past a line

Lemmas 17.9 and 17.19, the module law of the line multiplication.

From coupons of the cup of the odd letter (`[a]` to `[x, y]`) and of the exchanges of a line past the odd letter and
its dual (`[l, x]` to `[x, l]`, `[l, y]` to `[y, l]`), the exchange of the strand past the line is the generated map
that cups the strand into the odd letter and its dual, exchanges the line past both and closes the cup again
(`genSwap`). Its laws (`SwapLaws`) are the naturality against a product of the strand (Lemma 17.8 for a map from two
strands to one), the unit law, and unitarity, as matrix identities.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

namespace GenHom

variable {L : Type} {F : Alphabet L}

/-- The composite of generated maps (first `f`, then `g`). -/
def comp {X Y Z : Word L} (f : F.homSpan X Y) (g : F.homSpan Y Z) : F.homSpan X Z := ⟨g.1 * f.1, F.comp_mem f.2 g.2⟩

/-- The tensor product of generated maps. -/
def tensor {X X' Y Y' : Word L} (f : F.homSpan X X') (g : F.homSpan Y Y') : F.homSpan (.tensor X Y) (.tensor X' Y') :=
  ⟨f.1 ⊗ₖ g.1, F.tensor_mem f.2 g.2⟩

/-- The identity of a word. -/
def id (X : Word L) : F.homSpan X X := ⟨1, F.one_mem X⟩

/-- The adjoint of a generated map. -/
def adj {X Y : Word L} (f : F.homSpan X Y) : F.homSpan Y X := ⟨f.1ᴴ, F.adjoint_mem f.2⟩

/-- The associator of three words. -/
def assoc (X Y Z : Word L) : F.homSpan (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z)) :=
  ⟨ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)), F.read_mem (.assoc X Y Z)⟩

/-- The left unitor of a word. -/
def unitL (X : Word L) : F.homSpan (.tensor .empty X) X :=
  ⟨ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit), F.read_mem (.unitL X)⟩

/-- The right unitor of a word. -/
def unitR (X : Word L) : F.homSpan (.tensor X .empty) X :=
  ⟨ofEquiv (Equiv.prodUnique (Index F.dim X) Unit), F.read_mem (.unitR X)⟩

end GenHom

open GenHom in
/-- **The generated exchange of the strand past a line**: the cup of the strand into the odd letter and its dual, the
exchanges of the line past both, and the adjoint cup. -/
def swapMat {L : Type} {F : Alphabet L} {X Y Ll A : Word L} (cup : F.homSpan A (.tensor X Y))
    (e₁ : F.homSpan (.tensor Ll X) (.tensor X Ll)) (e₂ : F.homSpan (.tensor Ll Y) (.tensor Y Ll)) :
    F.homSpan (.tensor Ll A) (.tensor A Ll) :=
  comp (tensor (id Ll) cup) (comp (adj (assoc Ll X Y)) (comp (tensor e₁ (id Y)) (comp (assoc X Ll Y)
    (comp (tensor (id X) e₂) (comp (adj (assoc X Y Ll)) (tensor (adj cup) (id Ll)))))))

variable {L : Type} {F : Alphabet L} {n : ℕ} (σ : Fin n → L)

/-- The right unitor inside a word of two letters, as a generated map to the tensor product of the letters. -/
def twoRead (x y : Fin n) : F.homSpan (ofList σ [x, y]) (.tensor (.letter (σ x)) (.letter (σ y))) :=
  GenHom.tensor (GenHom.id _) (oneRead σ y)

/-- A coupon on the words `[a]`, `[x, y]` as a generated map from the letter to the tensor product of two letters. -/
def gen12 (w₁ w₂ : List (Fin n)) (a x y : Fin n) (hw₁ : w₁ = [a]) (hw₂ : w₂ = [x, y])
    (c : F.homSpan (ofList σ w₁) (ofList σ w₂)) :
    F.homSpan (.letter (σ a)) (.tensor (.letter (σ x)) (.letter (σ y))) := by
  subst hw₁ hw₂
  exact GenHom.comp (GenHom.adj (oneRead σ a)) (GenHom.comp c (twoRead σ x y))

/-- A coupon on the words `[l, x]`, `[x, l]` as a generated map between tensor products of two letters. -/
def gen22 (w₁ w₂ : List (Fin n)) (l x : Fin n) (hw₁ : w₁ = [l, x]) (hw₂ : w₂ = [x, l])
    (c : F.homSpan (ofList σ w₁) (ofList σ w₂)) :
    F.homSpan (.tensor (.letter (σ l)) (.letter (σ x))) (.tensor (.letter (σ x)) (.letter (σ l))) := by
  subst hw₁ hw₂
  exact GenHom.comp (GenHom.adj (twoRead σ l x)) (GenHom.comp c (twoRead σ x l))

/-- **The generated exchange of the strand past a line from coupons** of the cup of the odd letter and of the
exchanges of the line past the odd letter and its dual. -/
def genSwap (wc₁ wc₂ we₁ we₂ wf₁ wf₂ : List (Fin n)) (l a x y : Fin n) (hc₁ : wc₁ = [a]) (hc₂ : wc₂ = [x, y])
    (he₁ : we₁ = [l, x]) (he₂ : we₂ = [x, l]) (hf₁ : wf₁ = [l, y]) (hf₂ : wf₂ = [y, l])
    (cc : F.homSpan (ofList σ wc₁) (ofList σ wc₂)) (ce : F.homSpan (ofList σ we₁) (ofList σ we₂))
    (cf : F.homSpan (ofList σ wf₁) (ofList σ wf₂)) :
    F.homSpan (.tensor (.letter (σ l)) (.letter (σ a))) (.tensor (.letter (σ a)) (.letter (σ l))) :=
  swapMat (gen12 σ wc₁ wc₂ a x y hc₁ hc₂ cc) (gen22 σ we₁ we₂ l x he₁ he₂ ce) (gen22 σ wf₁ wf₂ l y hf₁ hf₂ cf)

/-- **The laws of an exchange of the strand past a line** (for Lemma 17.27): natural against the product `μ` of the
strand, carrying its unit `η` through, and unitary, as matrix identities. -/
def SwapLaws {Ll A : Word L} (s : F.homSpan (.tensor Ll A) (.tensor A Ll)) (μ : F.homSpan (.tensor A A) A)
    (η : F.homSpan .empty A) : Prop :=
  s.1 * ((1 : Mat F.dim Ll Ll) ⊗ₖ μ.1) =
      (μ.1 ⊗ₖ (1 : Mat F.dim Ll Ll)) *
        (ofEquiv (Equiv.prodAssoc (Index F.dim A) (Index F.dim A) (Index F.dim Ll)))ᴴ *
        ((1 : Mat F.dim A A) ⊗ₖ s.1) * ofEquiv (Equiv.prodAssoc (Index F.dim A) (Index F.dim Ll) (Index F.dim A)) *
        (s.1 ⊗ₖ (1 : Mat F.dim A A)) *
        (ofEquiv (Equiv.prodAssoc (Index F.dim Ll) (Index F.dim A) (Index F.dim A)))ᴴ ∧
    s.1 * ((1 : Mat F.dim Ll Ll) ⊗ₖ η.1) * (ofEquiv (Equiv.prodUnique (Index F.dim Ll) Unit))ᴴ =
      (η.1 ⊗ₖ (1 : Mat F.dim Ll Ll)) * (ofEquiv (Equiv.uniqueProd (Index F.dim Ll) Unit))ᴴ ∧
    s.1ᴴ * s.1 = 1 ∧ s.1 * s.1ᴴ = 1

end SymPlGH.Evaluation.Ordinary.TypedRecord
