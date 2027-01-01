module

public import SymPlGH.Decision.Compile.Bal.Univ.SymModel
public import SymPlGH.Decision.Compile.Bal.Spanning

@[expose] public section

attribute [local simp] Function.swap

/-!
# The identities of the symmetry as expressions, and their values

See Lemma 43.1. The token lists of the identities of the symmetry
(`Shape.symPairs`) are the tokens of diagram expressions (`Spanning.encT`): the snakes, the exchange
of the cups, the swap identities and the slides, with the passage of a letter through a word
written as an expression (`passT`, `passTok_eq`). The value of an expression in a model is computed
constructor by constructor (`Model.tv_comp_eq`, ...), and two expressions whose values agree as
diagrams of the symmetry have equal values (`Model.val_eq_of_pair`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile

/-! ### Expressions of the identities -/

/-- The passage through the empty word as an expression. -/
def passE (a : ℕ) : UTm := .comp (.ru (.letter a)) (.luI (.letter a))

/-- **The passage of the letter `a` through a word** as an expression, the swaps starting at the
generator `g0`. -/
def passT (a g0 : ℕ) : Word ℕ → UTm
  | .empty => passE a
  | .letter c => if c < 2 then .gen (g0 + 2 * a + c) else passE a
  | .tensor U V => .comp (.assocI (.letter a) U V) (.comp (.tensor (passT a g0 U) (.id V))
      (.comp (.assoc U (.letter a) V) (.comp (.tensor (.id U) (passT a g0 V))
        (.assocI U V (.letter a)))))

/-- The token word of the encoding of a word is its term encoding. -/
theorem encWT_eq (W : Word ℕ) : Tok.w (encW W) = encWT W := rfl

/-- The word fold of the passage data gives the encoding of the word and of its passage term. -/
theorem wcata_pass (a g0 : ℕ) : ∀ W : Word ℕ,
    Prog.wcata (([0] : List ℕ), pE a) (pL (a, g0)) (pN (a, g0)) W = (encW W, encT (passT a g0 W))
  | .empty => rfl
  | .letter c => by
    simp only [Prog.wcata, pL, passT, encW]
    split_ifs <;> rfl
  | .tensor U V => by
    simp only [Prog.wcata, wcata_pass a g0 U, wcata_pass a g0 V, pN, passT, encW]
    simp only [Tok.comp, Tok.tens, Tok.idt, Tok.assoc, Tok.assocI, encT, encWT_eq]
    rfl

/-- The passage token `passTok a g0 u` is the code of the passage term of the decoded word. -/
theorem passTok_eq (a g0 : ℕ) (u : List ℕ) : passTok a g0 u = encT (passT a g0 (decW u)) := by
  rw [passTok, wcata_pass]

/-- The first snake as an expression. -/
def snake1T : UTm :=
  .comp (.luI (.letter 0)) (.comp (.tensor (.gen 0) (.id (.letter 0)))
    (.comp (.assoc (.letter 0) (.letter 1) (.letter 0))
      (.comp (.tensor (.id (.letter 0)) (.adj (.gen 1))) (.ru (.letter 0)))))

/-- The second snake as an expression. -/
def snake2T : UTm :=
  .comp (.luI (.letter 1)) (.comp (.tensor (.gen 1) (.id (.letter 1)))
    (.comp (.assoc (.letter 1) (.letter 0) (.letter 1))
      (.comp (.tensor (.id (.letter 1)) (.adj (.gen 0))) (.ru (.letter 1)))))

/-- The first snake pair is the coded pair of the first snake term and the identity of letter `0`. -/
theorem snake1_eq : snake1 = (encT snake1T, encT (.id (.letter 0))) := rfl
/-- The second snake pair is the coded pair of the second snake term and the identity of letter
    `1`. -/
theorem snake2_eq : snake2 = (encT snake2T, encT (.id (.letter 1))) := rfl
/-- The exchange pair is the coded pair of the first cup followed by the swap, and the second cup. -/
theorem exchPair_eq (g0 : ℕ) :
    exchPair g0 = (encT (.comp (.gen 0) (.gen (swI g0 0 1))), encT (.gen 1)) := rfl
/-- The first swap pair is the coded pair of the adjoint swap and the reversed swap. -/
theorem swapPair1_eq (g0 a b : ℕ) :
    (Tok.adj (Tok.gen (swI g0 a b)), Tok.gen (swI g0 b a)) =
      (encT (.adj (.gen (swI g0 a b))), encT (.gen (swI g0 b a))) := rfl
/-- The second swap pair is the coded pair of a swap followed by its reverse and the identity. -/
theorem swapPair2_eq (g0 a b : ℕ) :
    (Tok.comp (Tok.gen (swI g0 a b)) (Tok.gen (swI g0 b a)), Tok.idt [a + 2, b + 2, 1]) =
      (encT (.comp (.gen (swI g0 a b)) (.gen (swI g0 b a))),
        encT (.id (.tensor (.letter a) (.letter b)))) := rfl

/-- The slide pair of generator `k` past letter `a` is the coded pair of the two sides of the
    slide. -/
theorem slidePair_eq (g0 k a : ℕ) (g : List ℕ × List ℕ × ℕ) :
    slidePair g0 k a g =
      (encT (.comp (.tensor (.id (.letter a)) (.gen k)) (passT a g0 (decW g.2.1))),
        encT (.comp (passT a g0 (decW g.1)) (.tensor (.gen k) (.id (.letter a))))) := by
  simp only [slidePair, passTok_eq]
  rfl

namespace Shape

variable (s : Shape)

/-- The first snake pair is among the symmetric pairs. -/
theorem snake1_mem : snake1 ∈ s.symPairs := by simp [symPairs, symPairsOf, fixedPairs]
/-- The second snake pair is among the symmetric pairs. -/
theorem snake2_mem : snake2 ∈ s.symPairs := by simp [symPairs, symPairsOf, fixedPairs]
/-- The exchange pair is among the symmetric pairs. -/
theorem exchPair_mem : exchPair s.symGens.length ∈ s.symPairs := by
  simp [symPairs, symPairsOf, fixedPairs]

/-- Every swap pair of two letters is among the symmetric pairs. -/
theorem swapPairs_mem {a b : ℕ} (ha : a < 2) (hb : b < 2) {q : List ℕ × List ℕ}
    (hq : q ∈ swapPairs s.symGens.length a b) : q ∈ s.symPairs := by
  simp only [symPairs, symPairsOf, fixedPairs, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inl (Or.inr ⟨a, ha, b, hb, hq⟩)

/-- The slide pair of every listed generator past either letter is among the symmetric pairs. -/
theorem slidePair_mem {k a : ℕ} (hk : k < s.allSym.length) (ha : a < 2) :
    slidePair s.symGens.length k a (s.allSym.getD k ([], [], 0)) ∈ s.symPairs := by
  simp only [symPairs, symPairsOf, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
  exact Or.inr ⟨k, hk, a, ha, rfl⟩

end Shape

/-! ### Values of expressions -/

namespace Model

variable {s : Shape} {A : ℕ → FM} (M : Model s A)

variable {M}

/-- The value of a composite term is the composite of the values. -/
theorem tv_comp_eq {f g : UTm} {U V W : Word s.Sym} {φ : real M.D U ⟶ real M.D V}
    {ψ : real M.D V ⟶ real M.D W} (hf : M.tv f = some ⟨U, V, φ⟩) (hg : M.tv g = some ⟨V, W, ψ⟩) :
    M.tv (.comp f g) = some ⟨U, W, φ ≫ ψ⟩ := by
  simp [tv, hf, hg]

/-- The value of a tensor term is the tensor of the values. -/
theorem tv_tensor_eq {f g : UTm} {U V U' V' : Word s.Sym} {φ : real M.D U ⟶ real M.D V}
    {ψ : real M.D U' ⟶ real M.D V'} (hf : M.tv f = some ⟨U, V, φ⟩) (hg : M.tv g = some ⟨U', V', ψ⟩) :
    M.tv (.tensor f g) = some ⟨.tensor U U', .tensor V V', φ ⊗ₘ ψ⟩ := by
  simp [tv, hf, hg]

/-- The value of an adjoint term is the adjoint of the value. -/
theorem tv_adj_eq {f : UTm} {U V : Word s.Sym} {φ : real M.D U ⟶ real M.D V}
    (hf : M.tv f = some ⟨U, V, φ⟩) : M.tv (.adj f) = some ⟨V, U, M.d.adjoint φ⟩ := by
  simp [tv, hf]

/-- A composite term with a value has components with composable values whose composite is that
    value. -/
theorem tv_comp_inv {f g : UTm} {U W : Word s.Sym} {F : real M.D U ⟶ real M.D W}
    (h : M.tv (.comp f g) = some ⟨U, W, F⟩) :
    ∃ (V : Word s.Sym) (φ : real M.D U ⟶ real M.D V) (ψ : real M.D V ⟶ real M.D W),
      M.tv f = some ⟨U, V, φ⟩ ∧ M.tv g = some ⟨V, W, ψ⟩ ∧ F = φ ≫ ψ := by
  simp only [tv] at h
  rcases hf : M.tv f with _ | ⟨U₁, V₁, φ⟩ <;> rcases hg : M.tv g with _ | ⟨V₂, W₂, ψ⟩ <;>
    rw [hf, hg] at h <;> simp only [reduceCtorEq] at h
  by_cases hv : V₁ = V₂
  · subst hv
    rw [dite_of rfl] at h
    simp only [Option.some.injEq, Sigma.mk.inj_iff] at h
    obtain ⟨rfl, h2⟩ := h
    simp only [heq_eq_eq, Sigma.mk.inj_iff] at h2
    obtain ⟨rfl, h3⟩ := h2
    refine ⟨V₁, φ, ψ, rfl, rfl, ?_⟩
    simpa using h3.symm
  · rw [dite_of_not hv] at h; exact absurd h (by simp)

/-- A tensor term with a value has components with values whose tensor is that value. -/
theorem tv_tensor_inv {f g : UTm} {X Y : Word s.Sym} {F : real M.D X ⟶ real M.D Y}
    (h : M.tv (.tensor f g) = some ⟨X, Y, F⟩) :
    ∃ (U V U' V' : Word s.Sym) (φ : real M.D U ⟶ real M.D V) (ψ : real M.D U' ⟶ real M.D V'),
      M.tv f = some ⟨U, V, φ⟩ ∧ M.tv g = some ⟨U', V', ψ⟩ ∧
        (⟨X, Y, F⟩ : Σ U V : Word s.Sym, real M.D U ⟶ real M.D V) = ⟨.tensor U U', .tensor V V', φ ⊗ₘ ψ⟩ := by
  simp only [tv] at h
  rcases hf : M.tv f with _ | ⟨U, V, φ⟩ <;> rcases hg : M.tv g with _ | ⟨U', V', ψ⟩ <;>
    rw [hf, hg] at h <;> simp only [reduceCtorEq] at h
  simp only [Option.some.injEq] at h
  exact ⟨U, V, U', V', φ, ψ, rfl, rfl, h.symm⟩

/-- An adjoint term with a value has a component whose adjoint value is that value. -/
theorem tv_adj_inv {f : UTm} {X Y : Word s.Sym} {F : real M.D X ⟶ real M.D Y}
    (h : M.tv (.adj f) = some ⟨X, Y, F⟩) :
    ∃ φ : real M.D Y ⟶ real M.D X, M.tv f = some ⟨Y, X, φ⟩ ∧ F = M.d.adjoint φ := by
  simp only [tv] at h
  rcases hf : M.tv f with _ | ⟨U, V, φ⟩ <;> rw [hf] at h <;> simp only [Option.map_none,
    Option.map_some, reduceCtorEq, Option.some.injEq, Sigma.mk.inj_iff] at h
  obtain ⟨rfl, h2⟩ := h
  simp only [heq_eq_eq, Sigma.mk.inj_iff] at h2
  obtain ⟨rfl, h3⟩ := h2
  exact ⟨φ, rfl, (eq_of_heq h3).symm⟩

/-- Two maps between equal words with the same reading give equal triples. -/
theorem sigma_eq_of_read {U V U' V' : Word s.Sym} (hU : U = U') (hV : V = V')
    (f : real M.D U ⟶ real M.D V) (g : real M.D U' ⟶ real M.D V') (h : M.r.read f = M.r.read g) :
    (⟨U, V, f⟩ : Σ U V : Word s.Sym, real M.D U ⟶ real M.D V) = ⟨U', V', g⟩ := by
  subst hU hV
  rw [M.r.read_injective h]

/-- **Two expressions with a common value have equal values.** -/
theorem val_eq_of_pair {t₁ t₂ : UTm} {U V : Word s.Sym} {a b : real M.D U ⟶ real M.D V}
    (h₁ : M.tv t₁ = some ⟨U, V, a⟩) (h₂ : M.tv t₂ = some ⟨U, V, b⟩)
    (h : ∃ (U' V' : Word s.Sym) (f : real M.D U' ⟶ real M.D V'),
      M.tv t₁ = some ⟨U', V', f⟩ ∧ M.tv t₂ = some ⟨U', V', f⟩) : a = b := by
  obtain ⟨U', V', f, e₁, e₂⟩ := h
  have := (h₁.symm.trans e₁).trans (h₂.symm.trans e₂).symm
  simp only [Option.some.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at this
  exact this

end Model

end SymPlGH.Decision.Compile.Bal
