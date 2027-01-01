module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CupStandardKron
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LoopGauge
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitGaugeShape
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GaugeTransfer
public import SymPlGH.Evaluation.Ordinary.Record.Strands.WordGauge

@[expose] public section

attribute [local simp] Function.swap

/-!
# Gauges trivial on the letters

Section 17 (fixed coefficients). A gauge of a regular fibre that is the identity on the
coordinates of every letter (`FibreGauge.LetterTrivial`, as the word gauge is) keeps every map between letters, the tags
of the letters and the components of the controlled projectors of the letters; the operators at the positions of a
word are conjugated by the unitary of the word (`shapeAt_gauge_letter`); the identification of a one-letter word with
its letter moves by the unitary of the word (`oneIso_gauge_letter`), and so the blocks of the cups and caps of the
letters are kept (`cupKB_gauge_letter`, `capKB_gauge_letter`). The literal passages of the code past a word stay
literal in every gauge (`PassageK.gauge`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

section Regular

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] {R : RegularFibre F Lab}

/-- **A gauge trivial on the letters**: the identity on the coordinates of every letter at every pair of labels. -/
def FibreGauge.LetterTrivial (g : FibreGauge R) : Prop :=
  ∀ (y : L) (a b : Lab), g.U (.letter y) a b = 1

/-- The word gauge is trivial on the letters. -/
theorem RegularFibre.wordGauge_letterTrivial (R : RegularFibre F Lab) : R.wordGauge.LetterTrivial :=
  R.wordGauge_U_letter

variable {g : FibreGauge R}

/-- A gauge trivial on letters is the identity on each letter. -/
theorem FibreGauge.LetterTrivial.U_letter (hL : g.LetterTrivial) (y : L) (a b : Lab) : g.U (.letter y) a b = 1 :=
  hL y a b

/-- The gauge of the relative tensor product of a letter and the empty word is the identity. -/
theorem FibreGauge.sum_letter_empty (hL : g.LetterTrivial) (y : L) (a c : Lab) :
    g.sum (.letter y) .empty a c = 1 := by
  rw [FibreGauge.sum]
  simp only [hL.U_letter, g.U_empty, one_kronecker_one]
  exact blockDiagonal'_one

end Regular

namespace TypedRecord

namespace Ribbon

section Tags

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {R : RegularFibre F J₀}
  {g : FibreGauge R} {Gy : L → Type}

/-- **The tags of the letters are kept by a gauge trivial on the letters.** -/
theorem gaugeTf_letter (hL : g.LetterTrivial)
    (Tf : ∀ y, Gy y → ∀ a b, Matrix (R.Idx (.letter y) a b) (R.Idx (.letter y) a b) ℂ) : gaugeTf g Tf = Tf := by
  funext y t a b
  simp only [gaugeTf, hL.U_letter, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

end Tags

end Ribbon

namespace CodeLegs

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} {P : PlainPalette R line neutral evenSort reader} {g : FibreGauge R} {D : ℕ}
  (C : CodeFibre P.fibre D)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **The components of a controlled projector of a letter are kept by a gauge trivial on the letters.** -/
theorem codeCompOf_gauge_letter (hL : g.LetterTrivial) {y y' : Option ι}
    (f : F.homSpan (.letter y) (.tensor codeLetter (.letter y'))) (a c : J₀) (i : Fin D) :
    codeCompOf (CodeFibre.gauge P g C) f a c i = codeCompOf C f a c i := by
  rw [codeCompOf_gauge]
  simp only [hL.U_letter, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- **A literal passage of `κ^m` past a word stays literal in a gauge.** -/
theorem PassageK.gauge {W : Word (Option ι)} {m : ℕ} {M : Mat F.dim (.tensor (kWord m) W) (.tensor W (kWord m))}
    {hM : M ∈ F.homSpan _ _} (h : PassageK C m M hM) : PassageK (CodeFibre.gauge P g C) m M hM := by
  intro a c j η
  have e := h a c j ((g.U W a c)ᴴ *ᵥ η)
  change R.map ⟨M, hM⟩ a c *ᵥ (R.J (kWord m) W a c *ᵥ
      relTensorVec (I₁ := fun b => R.Idx (kWord m) a b) (I₂ := fun b => R.Idx W b c) a (ptW C (kWord m) a j)
        ((g.U W a c)ᴴ *ᵥ η)) =
    R.J W (kWord m) a c *ᵥ relTensorVec (I₁ := fun b => R.Idx W a b) (I₂ := fun b => R.Idx (kWord m) b c) c
      ((g.U W a c)ᴴ *ᵥ η) (ptW C (kWord m) c j) at e
  rw [ptW_gauge, ptW_gauge]
  change (R.gauge g).map ⟨M, hM⟩ a c *ᵥ ((R.gauge g).J (kWord m) W a c *ᵥ
      relTensorVec (I₁ := fun b => R.Idx (kWord m) a b) (I₂ := fun b => R.Idx W b c) a
        (g.U (kWord m) a a *ᵥ ptW C (kWord m) a j) η) =
    (R.gauge g).J W (kWord m) a c *ᵥ relTensorVec (I₁ := fun b => R.Idx W a b) (I₂ := fun b => R.Idx (kWord m) b c) c
      η (g.U (kWord m) c c *ᵥ ptW C (kWord m) c j)
  rw [RegularFibre.gauge_J_mulVec, RegularFibre.gauge_map_mulVec, g.U_inv_mulVec, g.U_inv_mulVec,
    RegularFibre.gauge_J_mulVec, g.U_inv_mulVec, e]

end CodeLegs

namespace Ribbon

section Shapes

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) {g : FibreGauge R}
  {n : ℕ} (σ : Fin n → L)

attribute [local instance] RegularFibre.idxFintype RegularFibre.idxDecEq

/-- Blocks on the letters conjugated by a gauge trivial on the letters are the blocks. -/
theorem conj_letter_eq (hL : g.LetterTrivial)
    (H : ∀ x : Fin n, ∀ a b : J₀, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ) :
    (fun x a b => g.U (.letter (σ x)) a b * H x a b * (g.U (.letter (σ x)) a b)ᴴ) = H := by
  funext x a b
  simp only [hL.U_letter, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- **The operator at a position of a word in a gauge trivial on the letters** is the operator in the fibre
conjugated by the unitary of the word. -/
theorem shapeAt_gauge_letter (hL : g.LetterTrivial)
    (H : ∀ x : Fin n, ∀ a b : J₀, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)
    (u : List (Fin n)) (m : ℕ) (a c : J₀) :
    shapeAt (P.gauge g).fibre σ H u m a c = g.U (ofList σ u) a c * shapeAt P.fibre σ H u m a c *
      (g.U (ofList σ u) a c)ᴴ := by
  have h := shapeAt_gauge P g σ H u m a c
  rwa [conj_letter_eq σ hL H] at h

variable {wo wi : List (Fin n)} (a c : J₀)
  (H H' : ∀ x : Fin n, ∀ a b : J₀, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)
  (Ψ : Matrix (R.Idx (ofList σ wo) a c) (R.Idx (ofList σ wi) a c) ℂ)

/-- **A fibre map commuting with operators at positions commutes in a gauge trivial on the letters**, after its
conjugation by the unitaries of its words. -/
theorem shapeAt_comm_gauge_letter (hL : g.LetterTrivial) (m m' : ℕ)
    (h : shapeAt P.fibre σ H wo m a c * Ψ = Ψ * shapeAt P.fibre σ H' wi m' a c) :
    shapeAt (P.gauge g).fibre σ H wo m a c * (g.U (ofList σ wo) a c * Ψ * (g.U (ofList σ wi) a c)ᴴ) =
      (g.U (ofList σ wo) a c * Ψ * (g.U (ofList σ wi) a c)ᴴ) * shapeAt (P.gauge g).fibre σ H' wi m' a c := by
  have e := shapeAt_comm_gauge P g σ a c H H' Ψ m m' h
  rwa [conj_letter_eq σ hL H, conj_letter_eq σ hL H'] at e

/-- **Two operators at positions of the output acting alike on a fibre map act alike in a gauge trivial on the
letters.** -/
theorem shapeAt_out_gauge_letter (hL : g.LetterTrivial) (m m' : ℕ)
    (h : shapeAt P.fibre σ H wo m a c * Ψ = shapeAt P.fibre σ H' wo m' a c * Ψ) :
    shapeAt (P.gauge g).fibre σ H wo m a c * (g.U (ofList σ wo) a c * Ψ * (g.U (ofList σ wi) a c)ᴴ) =
      shapeAt (P.gauge g).fibre σ H' wo m' a c * (g.U (ofList σ wo) a c * Ψ * (g.U (ofList σ wi) a c)ᴴ) := by
  have e := shapeAt_out_gauge P g σ a c H H' Ψ m m' h
  rwa [conj_letter_eq σ hL H, conj_letter_eq σ hL H'] at e

/-- **Two operators at positions of the input acting alike after a fibre map act alike in a gauge trivial on the
letters.** -/
theorem shapeAt_in_gauge_letter (hL : g.LetterTrivial) (m m' : ℕ)
    (h : Ψ * shapeAt P.fibre σ H wi m a c = Ψ * shapeAt P.fibre σ H' wi m' a c) :
    (g.U (ofList σ wo) a c * Ψ * (g.U (ofList σ wi) a c)ᴴ) * shapeAt (P.gauge g).fibre σ H wi m a c =
      (g.U (ofList σ wo) a c * Ψ * (g.U (ofList σ wi) a c)ᴴ) * shapeAt (P.gauge g).fibre σ H' wi m' a c := by
  have e := shapeAt_in_gauge P g σ a c H H' Ψ m m' h
  rwa [conj_letter_eq σ hL H, conj_letter_eq σ hL H'] at e

omit [DecidableEq J₀] in
/-- A unitary and its adjoint cancel before a matrix. -/
theorem unitary_cancel {m k : Type} [Fintype m] [DecidableEq m] {U : Matrix m m ℂ} (hU : Uᴴ * U = 1)
    (X : Matrix m k ℂ) : Uᴴ * (U * X) = X := by
  rw [← Matrix.mul_assoc, hU, Matrix.one_mul]

omit [DecidableEq J₀] in
/-- A vanishing product of conjugated matrices: two operators and a map on one side, an operator on the other. -/
theorem conj4_eq_zero {m k : Type} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] {U : Matrix m m ℂ}
    {V : Matrix k k ℂ} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) {S₁ S₂ : Matrix m m ℂ} {Φ' : Matrix m k ℂ}
    {S₃ : Matrix k k ℂ} (h : S₁ * S₂ * Φ' * S₃ = 0) :
    U * S₁ * Uᴴ * (U * S₂ * Uᴴ) * (U * Φ' * Vᴴ) * (V * S₃ * Vᴴ) = 0 := by
  have e : U * S₁ * Uᴴ * (U * S₂ * Uᴴ) * (U * Φ' * Vᴴ) * (V * S₃ * Vᴴ) = U * (S₁ * S₂ * Φ' * S₃) * Vᴴ := by
    simp only [Matrix.mul_assoc, unitary_cancel hU, unitary_cancel hV]
  rw [e, h, Matrix.mul_zero, Matrix.zero_mul]

omit [DecidableEq J₀] in
/-- If `V` is an isometry and `Φ' * S = 0`, the conjugates `U * Φ' * Vᴴ` and `V * S * Vᴴ` multiply
    to zero. -/
theorem conj_map_shape_eq_zero {m k : Type} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {U : Matrix m m ℂ} {V : Matrix k k ℂ} (hV : Vᴴ * V = 1) {Φ' : Matrix m k ℂ} {S : Matrix k k ℂ}
    (h : Φ' * S = 0) : (U * Φ' * Vᴴ) * (V * S * Vᴴ) = 0 := by
  have e : (U * Φ' * Vᴴ) * (V * S * Vᴴ) = U * (Φ' * S) * Vᴴ := by
    simp only [Matrix.mul_assoc, unitary_cancel hV]
  rw [e, h, Matrix.mul_zero, Matrix.zero_mul]

omit [DecidableEq J₀] in
/-- If `U` is an isometry and `S * Φ' = 0`, the conjugates `U * S * Uᴴ` and `U * Φ' * Vᴴ` multiply
    to zero. -/
theorem conj_shape_map_eq_zero {m k : Type} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {U : Matrix m m ℂ} {V : Matrix k k ℂ} (hU : Uᴴ * U = 1) {S : Matrix m m ℂ} {Φ' : Matrix m k ℂ}
    (h : S * Φ' = 0) : (U * S * Uᴴ) * (U * Φ' * Vᴴ) = 0 := by
  have e : (U * S * Uᴴ) * (U * Φ' * Vᴴ) = U * (S * Φ') * Vᴴ := by
    simp only [Matrix.mul_assoc, unitary_cancel hU]
  rw [e, h, Matrix.mul_zero, Matrix.zero_mul]

/-- **A vanishing product of two operators at positions of the output, a fibre map and an operator at a position of
the input vanishes in a gauge trivial on the letters**, the fibre map conjugated by the unitaries of its words. -/
theorem shapeAt_prod_gauge_letter (hL : g.LetterTrivial) (H₁ H₂ H₃ : ∀ x : Fin n, ∀ a b : J₀,
      Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ) (m₁ m₂ m₃ : ℕ)
    (h : shapeAt P.fibre σ H₁ wo m₁ a c * shapeAt P.fibre σ H₂ wo m₂ a c * Ψ * shapeAt P.fibre σ H₃ wi m₃ a c = 0) :
    shapeAt (P.gauge g).fibre σ H₁ wo m₁ a c * shapeAt (P.gauge g).fibre σ H₂ wo m₂ a c *
        (g.U (ofList σ wo) a c * Ψ * (g.U (ofList σ wi) a c)ᴴ) * shapeAt (P.gauge g).fibre σ H₃ wi m₃ a c = 0 := by
  rw [shapeAt_gauge_letter P σ hL, shapeAt_gauge_letter P σ hL, shapeAt_gauge_letter P σ hL]
  exact conj4_eq_zero (g.U_unitary _ a c).1 (g.U_unitary _ a c).1 h

/-- **A fibre map vanishing before an operator at a position of the input vanishes so in a gauge trivial on the
letters.** -/
theorem map_shapeAt_gauge_letter (hL : g.LetterTrivial) (m : ℕ) (h : Ψ * shapeAt P.fibre σ H wi m a c = 0) :
    (g.U (ofList σ wo) a c * Ψ * (g.U (ofList σ wi) a c)ᴴ) * shapeAt (P.gauge g).fibre σ H wi m a c = 0 := by
  rw [shapeAt_gauge_letter P σ hL]
  exact conj_map_shape_eq_zero (g.U_unitary _ a c).1 h

/-- **An operator at a position of the output vanishing before a fibre map vanishes so in a gauge trivial on the
letters.** -/
theorem shapeAt_map_gauge_letter (hL : g.LetterTrivial) (m : ℕ) (h : shapeAt P.fibre σ H wo m a c * Ψ = 0) :
    shapeAt (P.gauge g).fibre σ H wo m a c * (g.U (ofList σ wo) a c * Ψ * (g.U (ofList σ wi) a c)ᴴ) = 0 := by
  rw [shapeAt_gauge_letter P σ hL]
  exact conj_shape_map_eq_zero (g.U_unitary _ a c).1 h

end Shapes

section Cups

open LabelProp CodeLegs

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) {g : FibreGauge R}
  {n : ℕ} (σ : Fin n → L)

/-- **The identification of a one-letter word with its letter in a gauge trivial on the letters** moves by the
unitary of the word. -/
theorem oneIso_gauge_letter (hL : g.LetterTrivial) (x : Fin n) (a c : J₀) :
    oneIso (P.gauge g).fibre σ x a c = g.U (ofList σ [x]) a c * oneIso P.fibre σ x a c := by
  show g.U (.tensor (.letter (σ x)) .empty) a c * R.J (.letter (σ x)) .empty a c *
      (g.sum (.letter (σ x)) .empty a c)ᴴ * oneRel P.fibre σ x a c =
    g.U (.tensor (.letter (σ x)) .empty) a c * (R.J (.letter (σ x)) .empty a c * oneRel P.fibre σ x a c)
  rw [FibreGauge.sum_letter_empty hL, conjTranspose_one, Matrix.mul_one, Matrix.mul_assoc]

end Cups

section CupBlocks

open LabelProp CodeLegs

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σ' : Fin T.letters → ι) (B : LetterBends ρ F σ')

/-- **The block of the cap of a letter is the conjugate of the block of the cup of its dual**, through the
identification of the double dual. -/
theorem capKB_eq_star_cupKB [NeZero N] (x : CompiledLetter N) (b a : J₀)
    (i : Φ.Idx (.letter (someL σ' (ρ.letter x))) b a)
    (i' : Φ.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.dualL x)))) a b) :
    capKB ρ Φ σ' B x b a i i' =
      star (cupKB ρ Φ σ' B (CompiledLetter.dualL x) b a
        ((letterCast Φ σ' (congrArg ρ.letter (CompiledLetter.dualL_dualL x)) b a).symm i) i') := by
  show capK ρ Φ σ' B x b _ _ = _
  rw [cupK_dual_of_cap, totEquiv_cast Φ σ' (congrArg ρ.letter (CompiledLetter.dualL_dualL x))]
  rfl

end CupBlocks

section CupGauge

open LabelProp CodeLegs

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) {g : FibreGauge R}
  {σ' : Fin T.letters → ι} (B : LetterBends ρ F σ')

/-- **The block of the cup of a letter is kept by a gauge trivial on the letters**: the component of the cup moves
by the transposed unitary of the one-letter word, and the identification of that word with its letter by the
unitary itself. -/
theorem cupKB_gauge_letter (hL : g.LetterTrivial) (x : CompiledLetter N) (l m : J₀) :
    cupKB ρ (P.gauge g).fibre σ' B x l m = cupKB ρ P.fibre σ' B x l m := by
  rw [cupKB_eq_cupComp ρ (P.gauge g) B, cupKB_eq_cupComp ρ P B, cupComp_gauge, oneIso_gauge_letter P _ hL,
    hL.U_letter, Matrix.one_mul]
  have e : ∀ {α β : Type} [Fintype α] [Fintype β] (A : Matrix α β ℂ), A.map star = (Aᴴ)ᵀ := fun A => by
    ext i j
    simp
  rw [e, e, conjTranspose_mul, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (cupComp R _ l m),
    ← transpose_mul, (g.U_unitary _ m l).1, transpose_one, Matrix.mul_one]

/-- **The block of the cup of `A` is kept by a gauge trivial on the letters.** -/
theorem cupKBA_gauge_letter (hL : g.LetterTrivial) (l m : J₀) :
    cupKBA ρ (P.gauge g).fibre σ' B l m = cupKBA ρ P.fibre σ' B l m :=
  cupKB_gauge_letter ρ P B hL .even l m

/-- **The block of the cap of a letter is kept by a gauge trivial on the letters.** -/
theorem capKB_gauge_letter [NeZero N] (hL : g.LetterTrivial) (x : CompiledLetter N) (b a : J₀) :
    capKB ρ (P.gauge g).fibre σ' B x b a = capKB ρ P.fibre σ' B x b a := by
  ext i i'
  rw [capKB_eq_star_cupKB ρ (P.gauge g).fibre σ' B x b a i i', capKB_eq_star_cupKB ρ P.fibre σ' B x b a i i',
    cupKB_gauge_letter ρ P B hL]
  rfl

end CupGauge

end Ribbon

end TypedRecord

end SymPlGH.Evaluation.Ordinary
