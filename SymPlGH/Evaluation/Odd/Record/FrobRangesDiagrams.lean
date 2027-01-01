module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBundles
public import SymPlGH.Evaluation.Odd.Codes.FrobLinePass
public import SymPlGH.Evaluation.Odd.Codes.FrobPermDiagrams
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedMerges
public import SymPlGH.Evaluation.Odd.Fine.PaletteFrameBank
public import SymPlGH.Evaluation.Odd.Record.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The code diagrams of a family placed by ranges are members

Theorem 13.16 and Lemma 13.19 (the code diagrams: the products, units and crossings of the codes, and their
spans), Lemma 15.8 (a supported realisable map is the restriction of a realisable map to the ranges of realisable
orthogonal projections at its two ends), Lemma 15.16.

A family of codes placed by ranges (`CodeRanges`) places every word in the codes on the ambient words of its letters,
side by side (`CodeRanges.wordAmb`), at the ordered product of the ambient charts (`CodeRanges.wordAmbChart`:
isometric, vanishing off the typed tuples, with algebraic entries, and with its identity a member when the identity of
the empty word is one), and embeds the coordinates of the word into the ambient coordinates by the Kronecker product
of the isometries of its letters (`CodeRanges.wordEmb`). A map between two words in the codes is a member
(`CodeRanges.WordMem`) when its pushforward along these isometries is a member between the ambient words. The members
are closed under composition, the Kronecker product of words and, for a palette closed under adjoints, adjoints. The
identity of every word, the product, the unit and the crossings of the codes are members: their pushforwards are the
members of the placement compressed to the ranges of the member projections of the codes
(`CodeRanges.wordMem_wordProj`, `CodeRanges.wordMem_mulGen`, `CodeRanges.wordMem_unitGen`,
`CodeRanges.wordMem_crossGen`).

Hence every code diagram drawn from the products, units and crossings by composition, Kronecker products and the
identifications of equal words is a member (`CodeRanges.DiagMem`): the crossing of a letter back past a word, the units
and the slotwise product of a word, the moves of a letter to the front, the permutation diagrams, the slot embeddings
before the regular projection, and the crossing of a code line over a word.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Decision.Spaces Word CategoryTheory MonoidalCategory
open SymPlGH.Record.Direct (emptyChart)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period]

open scoped Notation.Lp

namespace CodeRanges

/-- Appended tuples reassociate, with the casts of their lengths. -/
private theorem append_append_cast {T : Type} {a b c n : ℕ} (h : n = b + c) (h' : a + n = a + b + c)
    (x : Fin a → T) (y : Fin b → T) (z : Fin c → T) :
    Fin.append (Fin.append x y) z ∘ Fin.cast h' = Fin.append x (Fin.append y z ∘ Fin.cast h) := by
  subst h
  rw [Fin.append_assoc]
  rfl

/-- The entry of an ordered product of charts at appended pins. -/
private theorem orderedProductChart_append_apply {n m : ℕ} {X Y : Type}
    (U : Matrix (Fin n → Fin q ⊕ Fin q) X ℂ) (V : Matrix (Fin m → Fin q ⊕ Fin q) Y ℂ)
    (x : Fin n → Fin q ⊕ Fin q) (y : Fin m → Fin q ⊕ Fin q) (i : X) (j : Y) :
    orderedProductChart U V (Fin.append x y) (i, j) = U x i * V y j := by
  change (U ⊗ₖ V) ((Fin.appendEquiv n m).symm (Fin.appendEquiv n m (x, y))) (i, j) = _
  rw [Equiv.symm_apply_apply, Matrix.kronecker_apply]

/-- Three reindexed matrices multiply to the reindexed product. -/
private theorem submatrix_sandwich {l m n o p n' o' p' : Type} [Fintype n] [Fintype o] [Fintype n'] [Fintype o']
    (A : Matrix m n ℂ) (B : Matrix n o ℂ) (C : Matrix p o ℂ) (e₁ : l → m) (e₂ : n' ≃ n) (e₃ : o' ≃ o)
    (e₄ : p' → p) :
    A.submatrix e₁ e₂ * B.submatrix e₂ e₃ * (C.submatrix e₄ e₃)ᴴ = (A * B * Cᴴ).submatrix e₁ e₄ := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

variable (D period) in
/-- **The identity of the empty word is a member of the local palette.** -/
def EmptyWire : Prop :=
  (1 : Matrix Unit Unit ℂ) ∈ (Lp).currentCodeMapBank (shores (.empty : Word (Letter (Lp))))
    (shores (.empty : Word (Letter (Lp)))) (currents (.empty : Word (Letter (Lp))))
    (currents (.empty : Word (Letter (Lp)))) (emptyChart q) (emptyChart q)

section Words

variable {τ : Type} [Fintype τ] [DecidableEq τ] {F : Codes.FrobCodeFamily τ} {V W : ℕ → F.Carrier (Fin q)}
  (Cr : CodeRanges D period F V W)

/-! ### The ambient words, charts and isometries of the words in the codes -/

/-- **The ambient word of a word in the codes**: the ambient words of its letters, side by side. -/
def wordAmb : List τ → Word (Letter (Lp))
  | [] => .empty
  | t :: w => .tensor (Cr.amb t) (wordAmb w)

/-- **The ambient chart of a word in the codes**: the ordered product of the ambient charts of its letters. -/
def wordAmbChart : ∀ w : List τ, Matrix (Fin (len (Cr.wordAmb w)) → Fin q ⊕ Fin q) (wordOf Cr.I w) ℂ
  | [] => emptyChart q
  | t :: w => orderedProductChart (Cr.ambChart t) (wordAmbChart w)

/-- **The isometry of the coordinates of a word in the codes into its ambient coordinates**: the Kronecker product of
the isometries of its letters. -/
def wordEmb : ∀ w : List τ, Matrix (wordOf Cr.I w) (F.word w) ℂ
  | [] => Matrix.of fun _ _ => 1
  | t :: w => Cr.emb t ⊗ₖ wordEmb w

/-- **The range projection of a code** in its ambient coordinates. -/
abbrev ambProj (t : τ) : Matrix (Cr.I t) (Cr.I t) ℂ := Cr.emb t * (F.code t).P * (Cr.emb t)ᴴ

/-- The embedding of the empty word is `1`. -/
theorem wordEmb_nil_apply (i : wordOf Cr.I []) (x : F.word []) : Cr.wordEmb [] i x = 1 := rfl

/-- The identification of the ambient coordinates of the empty word with its coordinates in the codes. -/
def nilEquiv : wordOf Cr.I [] ≃ F.word [] :=
  @Equiv.mk (wordOf Cr.I []) (F.word []) (fun _ => ()) (fun _ => ()) (fun _ => rfl) (fun _ => rfl)

/-- A map into the empty word followed by the adjoint of its isometry. -/
theorem mul_conj_wordEmb_nil {X : Type} (M : Matrix X (F.word []) ℂ) :
    M * (Cr.wordEmb [])ᴴ = M.submatrix id Cr.nilEquiv := by
  have : Unique (F.word []) := ⟨⟨()⟩, fun _ => rfl⟩
  ext x u
  rw [Matrix.mul_apply, Fintype.sum_unique]
  simp only [Matrix.conjTranspose_apply, wordEmb_nil_apply, star_one, mul_one]
  rfl

/-- The ambient chart of a word is an isometry. -/
theorem wordAmbChart_iso : ∀ w : List τ, (Cr.wordAmbChart w)ᴴ * Cr.wordAmbChart w = 1
  | [] => Fine.emptyChart_iso
  | t :: w => orderedProductChart_isometry _ _ (Cr.ambIso t) (wordAmbChart_iso w)

/-- The ambient chart of a word vanishes at pins whose shore sides differ from those of the ambient word. -/
theorem wordAmbChart_typed : ∀ (w : List τ) (z : Fin (len (Cr.wordAmb w)) → Fin q ⊕ Fin q),
    ¬ (∀ j, shoreSide (z j) = shores (Cr.wordAmb w) j) → ∀ x, Cr.wordAmbChart w z x = 0
  | [], _, hz, _ => absurd (fun j => j.elim0) hz
  | t :: w, z, hz, x =>
    orderedProductChart_typed (Cr.amb t) (Cr.wordAmb w) _ _ (Cr.ambTyped t) (wordAmbChart_typed w) z hz x

/-- The ambient chart of a word has algebraic entries. -/
theorem wordAmbChart_algebraic : ∀ (w : List τ) z x, IsAlgebraic ℚ (Cr.wordAmbChart w z x)
  | [], _, _ => isAlgebraic_one
  | t :: w, z, x => orderedProductChart_algebraic (Cr.ambAlgebraic t) (wordAmbChart_algebraic w) z x

/-- The embedding of a word is an isometry. -/
theorem wordEmb_iso : ∀ w : List τ, (Cr.wordEmb w)ᴴ * Cr.wordEmb w = 1
  | [] => by
    have : Unique (wordOf Cr.I []) := ⟨⟨()⟩, fun _ => rfl⟩
    have : Unique (F.word []) := ⟨⟨()⟩, fun _ => rfl⟩
    ext i j
    obtain rfl : i = j := Subsingleton.elim _ _
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.one_apply_eq]
    simp only [Matrix.conjTranspose_apply, wordEmb_nil_apply, star_one, mul_one]
  | t :: w => by
    show (Cr.emb t ⊗ₖ Cr.wordEmb w)ᴴ * (Cr.emb t ⊗ₖ Cr.wordEmb w) = 1
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Cr.embIso, wordEmb_iso w,
      Matrix.one_kronecker_one]

/-- The embedding of a word has algebraic entries. -/
theorem wordEmb_algebraic : ∀ (w : List τ) i x, IsAlgebraic ℚ (Cr.wordEmb w i x)
  | [], _, _ => isAlgebraic_one
  | t :: w, i, x => SymPlGH.AlgEntries.kronecker (Cr.embAlgebraic t) (wordEmb_algebraic w) i x

/-! ### Appended words -/

/-- The ambient word of a concatenation has the summed length. -/
theorem len_wordAmb_append : ∀ u v : List τ,
    len (Cr.wordAmb (u ++ v)) = len (Cr.wordAmb u) + len (Cr.wordAmb v)
  | [], _ => (Nat.zero_add _).symm
  | t :: u, v => by
    show len (Cr.amb t) + len (Cr.wordAmb (u ++ v)) = len (Cr.amb t) + len (Cr.wordAmb u) + len (Cr.wordAmb v)
    rw [len_wordAmb_append u v, Nat.add_assoc]

/-- The shores (or the currents) of the ambient word of an appended word are those of the two parts. -/
theorem pins_wordAmb_append {T : Type} (g : ∀ X : Word (Letter (Lp)), Fin (len X) → T)
    (hg : ∀ X Y, g (.tensor X Y) = Fin.append (g X) (g Y)) : ∀ u v : List τ,
    Fin.append (g (Cr.wordAmb u)) (g (Cr.wordAmb v)) ∘ Fin.cast (Cr.len_wordAmb_append u v) =
      g (Cr.wordAmb (u ++ v))
  | [], v => by
    rw [Fin.append_left_nil (g (Cr.wordAmb [])) (g (Cr.wordAmb v)) rfl]
    rfl
  | t :: u, v => by
    show Fin.append (g (.tensor (Cr.amb t) (Cr.wordAmb u))) (g (Cr.wordAmb v)) ∘ Fin.cast _ =
      g (.tensor (Cr.amb t) (Cr.wordAmb (u ++ v)))
    rw [hg, hg, ← pins_wordAmb_append g hg u v]
    exact append_append_cast _ _ _ _ _

/-- The ambient chart of an appended word at appended pins. -/
theorem wordAmbChart_append_apply : ∀ (u v : List τ) (p : Fin (len (Cr.wordAmb u)) → Fin q ⊕ Fin q)
    (p' : Fin (len (Cr.wordAmb v)) → Fin q ⊕ Fin q) (x : wordOf Cr.I (u ++ v)),
    Cr.wordAmbChart (u ++ v) (Fin.append p p' ∘ Fin.cast (Cr.len_wordAmb_append u v)) x =
      Cr.wordAmbChart u p (wordAppend Cr.I u v x).1 * Cr.wordAmbChart v p' (wordAppend Cr.I u v x).2
  | [], v, p, p', x => by
    have e : Fin.append p p' ∘ Fin.cast (Cr.len_wordAmb_append [] v) = p' := by
      rw [Fin.append_left_nil p p' rfl]
      rfl
    refine (congrArg (fun pins => Cr.wordAmbChart v pins x) e).trans ?_
    exact (one_mul _).symm
  | t :: u, v, p, p', x => by
    obtain ⟨⟨p₁, p₂⟩, rfl⟩ := (Fin.appendEquiv (len (Cr.amb t)) (len (Cr.wordAmb u))).surjective p
    obtain ⟨a, y⟩ := x
    have e : Fin.append (Fin.append p₁ p₂) p' ∘ Fin.cast (Cr.len_wordAmb_append (t :: u) v) =
        Fin.append p₁ (Fin.append p₂ p' ∘ Fin.cast (Cr.len_wordAmb_append u v)) :=
      append_append_cast _ _ _ _ _
    refine (congrArg (fun pins => Cr.wordAmbChart (t :: (u ++ v)) pins (a, y)) e).trans ?_
    show orderedProductChart (Cr.ambChart t) (Cr.wordAmbChart (u ++ v))
        (Fin.append p₁ (Fin.append p₂ p' ∘ Fin.cast (Cr.len_wordAmb_append u v))) (a, y) =
      orderedProductChart (Cr.ambChart t) (Cr.wordAmbChart u) (Fin.append p₁ p₂) (a, (wordAppend Cr.I u v y).1) *
        Cr.wordAmbChart v p' (wordAppend Cr.I u v y).2
    rw [orderedProductChart_append_apply, orderedProductChart_append_apply, wordAmbChart_append_apply u v,
      mul_assoc]

/-- **The ambient chart of an appended word** is the ordered product of the ambient charts of the two parts. -/
theorem wordAmbChart_append (u v : List τ) :
    (orderedProductChart (Cr.wordAmbChart u) (Cr.wordAmbChart v)).submatrix
      (fun pins => pins ∘ Fin.cast (Cr.len_wordAmb_append u v).symm) (wordAppend Cr.I u v) =
      Cr.wordAmbChart (u ++ v) := by
  ext pins x
  obtain ⟨⟨p, p'⟩, hp⟩ :=
    (Fin.appendEquiv (len (Cr.wordAmb u)) (len (Cr.wordAmb v))).surjective
      (pins ∘ Fin.cast (Cr.len_wordAmb_append u v).symm)
  have hpins : pins = Fin.append p p' ∘ Fin.cast (Cr.len_wordAmb_append u v) := by
    funext i
    exact (congrFun hp (Fin.cast (Cr.len_wordAmb_append u v) i)).symm
  rw [Matrix.submatrix_apply, ← hp]
  show orderedProductChart (Cr.wordAmbChart u) (Cr.wordAmbChart v) (Fin.append p p')
      ((wordAppend Cr.I u v x).1, (wordAppend Cr.I u v x).2) = _
  rw [orderedProductChart_append_apply, hpins, wordAmbChart_append_apply]

/-- **The isometry of an appended word** is the Kronecker product of the isometries of the two parts. -/
theorem wordEmb_append : ∀ u v : List τ, Cr.wordEmb (u ++ v) =
    (Cr.wordEmb u ⊗ₖ Cr.wordEmb v).submatrix (wordAppend Cr.I u v) (wordAppend (fun s => (F.code s).H) u v)
  | [], v => by
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, wordEmb_nil_apply, one_mul]
    rfl
  | t :: u, v => by
    show Cr.emb t ⊗ₖ Cr.wordEmb (u ++ v) = _
    rw [wordEmb_append u v]
    ext x y
    simp only [wordEmb, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    rw [← mul_assoc]
    rfl

/-! ### One-letter and two-letter words -/

omit [Fintype τ] [DecidableEq τ] in
/-- The shores (or the currents) of a word beside the empty word are its own. -/
theorem pins_tensor_empty {T : Type} (g : ∀ X : Word (Letter (Lp)), Fin (len X) → T)
    (hg : ∀ X Y, g (.tensor X Y) = Fin.append (g X) (g Y)) (X : Word (Letter (Lp))) : g (.tensor X .empty) = g X := by
  rw [hg]
  funext i
  exact Fin.append_left (g X) (g .empty) i

/-- The pins of the ambient word of a one-letter word are those of the ambient word of the letter. -/
theorem pins_single {T : Type} (g : ∀ X : Word (Letter (Lp)), Fin (len X) → T)
    (hg : ∀ X Y, g (.tensor X Y) = Fin.append (g X) (g Y)) (t : τ) (h : len (Cr.wordAmb [t]) = len (Cr.amb t)) :
    g (Cr.amb t) ∘ Fin.cast h = g (Cr.wordAmb [t]) := by
  have e := pins_tensor_empty g hg (Cr.amb t)
  funext i
  exact (congrFun e i).symm

/-- The pins of the ambient word of a two-letter word are those of the two letters, appended. -/
theorem pins_pair {T : Type} (g : ∀ X : Word (Letter (Lp)), Fin (len X) → T)
    (hg : ∀ X Y, g (.tensor X Y) = Fin.append (g X) (g Y)) (s t : τ)
    (h : len (Cr.wordAmb [s, t]) = len (Cr.amb s) + len (Cr.amb t)) :
    Fin.append (g (Cr.amb s)) (g (Cr.amb t)) ∘ Fin.cast h = g (Cr.wordAmb [s, t]) := by
  have e := pins_tensor_empty g hg (Cr.amb t)
  funext i
  show Fin.append (g (Cr.amb s)) (g (Cr.amb t)) (Fin.cast h i) =
    g (.tensor (Cr.amb s) (.tensor (Cr.amb t) .empty)) i
  rw [hg (Cr.amb s)]
  exact congrFun (congrArg (Fin.append (g (Cr.amb s))) e.symm) i

/-- The ambient chart of a one-letter word is the chart of the letter, reindexed. -/
theorem chart_single (t : τ) (h : len (Cr.wordAmb [t]) = len (Cr.amb t)) :
    (Cr.ambChart t).submatrix (fun pins => pins ∘ Fin.cast h.symm) (wordOne Cr.I t) = Cr.wordAmbChart [t] :=
  Fine.chart_emptyRight (Cr.ambChart t)

/-- The ambient chart of a two-letter word is the ordered product of the charts of the letters, reindexed. -/
theorem chart_pair (s t : τ) (h : len (Cr.wordAmb [s, t]) = len (Cr.amb s) + len (Cr.amb t)) :
    (orderedProductChart (Cr.ambChart s) (Cr.ambChart t)).submatrix (fun pins => pins ∘ Fin.cast h.symm)
      (wordTwo Cr.I s t) = Cr.wordAmbChart [s, t] := by
  ext pins z
  show Cr.ambChart s _ z.1 * Cr.ambChart t _ z.2.1 = Cr.ambChart s (fun i => pins (Fin.castAdd _ i)) z.1 *
    (Cr.ambChart t (fun i => pins (Fin.natAdd _ (Fin.castAdd 0 i))) z.2.1 * 1)
  rw [mul_one]
  rfl

/-- The embedding of a one-letter word is the embedding of the letter, reindexed. -/
theorem wordEmb_single (t : τ) :
    Cr.wordEmb [t] = (Cr.emb t).submatrix (wordOne Cr.I t) (wordOne (fun s => (F.code s).H) t) := by
  ext ⟨i, ⟨⟩⟩ ⟨x, ⟨⟩⟩
  show Cr.emb t i x * 1 = Cr.emb t i x
  rw [mul_one]

/-- The embedding of a two-letter word is the Kronecker product of the embeddings of the letters, reindexed. -/
theorem wordEmb_pair (s t : τ) :
    Cr.wordEmb [s, t] =
      (Cr.emb s ⊗ₖ Cr.emb t).submatrix (wordTwo Cr.I s t) (wordTwo (fun s => (F.code s).H) s t) := by
  ext ⟨i, j, ⟨⟩⟩ ⟨x, y, ⟨⟩⟩
  show Cr.emb s i x * (Cr.emb t j y * 1) = Cr.emb s i x * Cr.emb t j y
  rw [mul_one]

/-! ### The members between words in the codes -/

/-- **A member between two words in the codes**: its pushforward along the isometries of the words is a member between
their ambient words. -/
def WordMem {u u' : List τ} (M : Matrix (F.word u') (F.word u) ℂ) : Prop :=
  Cr.wordEmb u' * M * (Cr.wordEmb u)ᴴ ∈ (Lp).currentCodeMapBank (shores (Cr.wordAmb u)) (shores (Cr.wordAmb u'))
    (currents (Cr.wordAmb u)) (currents (Cr.wordAmb u')) (Cr.wordAmbChart u) (Cr.wordAmbChart u')

/-- Pushing a Kronecker product of maps of words through the embeddings gives the Kronecker product of the pushed
maps. -/
theorem push_wordKron {u u' v v' : List τ} (M : Matrix (F.word u') (F.word u) ℂ)
    (N : Matrix (F.word v') (F.word v) ℂ) :
    Cr.wordEmb (u' ++ v') * wordKron M N * (Cr.wordEmb (u ++ v))ᴴ =
      ((Cr.wordEmb u' * M * (Cr.wordEmb u)ᴴ) ⊗ₖ (Cr.wordEmb v' * N * (Cr.wordEmb v)ᴴ)).submatrix
        (wordAppend Cr.I u' v') (wordAppend Cr.I u v) := by
  rw [Cr.wordEmb_append u' v', Cr.wordEmb_append u v, wordKron, submatrix_sandwich, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

/-- The Kronecker product of two ambient projections is the push of the product of the code projections. -/
theorem kron_ambProj (s t : τ) : Cr.ambProj s ⊗ₖ Cr.ambProj t =
    (Cr.emb s ⊗ₖ Cr.emb t) * ((F.code s).P ⊗ₖ (F.code t).P) * (Cr.emb s ⊗ₖ Cr.emb t)ᴴ := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

/-- The push of the projection generator is the ambient projection. -/
theorem push_projGen (t : τ) :
    Cr.wordEmb [t] * F.projGen t * (Cr.wordEmb [t])ᴴ = (Cr.ambProj t).submatrix (wordOne Cr.I t) (wordOne Cr.I t) := by
  rw [Cr.wordEmb_single, FrobCodeFamily.projGen, submatrix_sandwich]

/-- The push of the product generator is the ambient product between ambient projections. -/
theorem push_mulGen (s : τ) : Cr.wordEmb [s] * F.mulGen s * (Cr.wordEmb [s, s])ᴴ =
    (Cr.ambProj s * Cr.mulW s * (Cr.ambProj s ⊗ₖ Cr.ambProj s)).submatrix (wordOne Cr.I s) (wordTwo Cr.I s s) := by
  rw [Cr.wordEmb_single, Cr.wordEmb_pair, FrobCodeFamily.mulGen, submatrix_sandwich, Cr.kron_ambProj,
    ← Cr.mulEq s]
  simp only [ambProj, Matrix.mul_assoc]

/-- The push of the unit generator is the ambient unit after the ambient projection. -/
theorem push_unitGen (s : τ) : Cr.wordEmb [s] * F.unitGen s * (Cr.wordEmb [])ᴴ =
    (Cr.ambProj s * Cr.unitW s).submatrix (wordOne Cr.I s) (fun _ : wordOf Cr.I [] => ()) := by
  have hu : F.unitGen s = ((F.code s).P * (F.code s).η).submatrix (wordOne (fun s => (F.code s).H) s)
      (fun _ : F.word [] => ()) := rfl
  rw [Cr.mul_conj_wordEmb_nil, Cr.wordEmb_single, hu, Matrix.submatrix_mul_equiv, Matrix.submatrix_submatrix,
    ← Cr.unitEq s]
  simp only [ambProj, Matrix.mul_assoc]
  rfl

/-- The push of the crossing generator is the ambient crossing between ambient projections. -/
theorem push_crossGen (a c : τ) : Cr.wordEmb [c, a] * F.crossGen a c * (Cr.wordEmb [a, c])ᴴ =
    ((Cr.ambProj c ⊗ₖ Cr.ambProj a) * Cr.crossW a c * (Cr.ambProj a ⊗ₖ Cr.ambProj c)).submatrix
      (wordTwo Cr.I c a) (wordTwo Cr.I a c) := by
  have hT : ((F.code c).P ⊗ₖ (F.code a).P) * F.T a c * ((F.code a).P ⊗ₖ (F.code c).P) =
      F.T a c * ((F.code a).P ⊗ₖ (F.code c).P) := by
    rw [Matrix.mul_assoc, F.T_support a c, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, (F.code c).idem,
      (F.code a).idem]
  rw [Cr.wordEmb_pair c a, Cr.wordEmb_pair a c, FrobCodeFamily.crossGen, submatrix_sandwich, Cr.kron_ambProj c a,
    Cr.kron_ambProj a c, ← hT, ← Cr.crossEq a c]
  simp only [Matrix.mul_assoc]

/-- The product of a code compressed to the ranges of its projection is a member. -/
theorem mulAmb_mem (s : τ) : Cr.ambProj s * Cr.mulW s * (Cr.ambProj s ⊗ₖ Cr.ambProj s) ∈
    (Lp).currentCodeMapBank (Fin.append (shores (Cr.amb s)) (shores (Cr.amb s))) (shores (Cr.amb s))
      (Fin.append (currents (Cr.amb s)) (currents (Cr.amb s))) (currents (Cr.amb s))
      (orderedProductChart (Cr.ambChart s) (Cr.ambChart s)) (Cr.ambChart s) := by
  have h := (Lp).currentCodeMapBank_series (by convert Cr.ambIso s)
    ((Lp).currentCodeMapBank_series (by convert orderedProductChart_isometry _ _ (Cr.ambIso s) (Cr.ambIso s))
      ((Lp).currentCodeMapBank_parallel (Cr.proj s) (Cr.proj s)) (Cr.mulMem s)) (Cr.proj s)
  simpa only [Matrix.mul_assoc] using h

/-- The unit of a code compressed to the range of its projection is a member. -/
theorem unitAmb_mem (s : τ) : Cr.ambProj s * Cr.unitW s ∈
    (Lp).currentCodeMapBank (shores (.empty : Word (Letter (Lp)))) (shores (Cr.amb s))
      (currents (.empty : Word (Letter (Lp)))) (currents (Cr.amb s)) (emptyChart q) (Cr.ambChart s) :=
  (Lp).currentCodeMapBank_series (by convert Cr.ambIso s) (Cr.unitMem s) (Cr.proj s)

/-- The crossing of two codes compressed to the ranges of their projections is a member. -/
theorem crossAmb_mem (a c : τ) :
    (Cr.ambProj c ⊗ₖ Cr.ambProj a) * Cr.crossW a c * (Cr.ambProj a ⊗ₖ Cr.ambProj c) ∈
      (Lp).currentCodeMapBank (Fin.append (shores (Cr.amb a)) (shores (Cr.amb c)))
        (Fin.append (shores (Cr.amb c)) (shores (Cr.amb a))) (Fin.append (currents (Cr.amb a)) (currents (Cr.amb c)))
        (Fin.append (currents (Cr.amb c)) (currents (Cr.amb a))) (orderedProductChart (Cr.ambChart a) (Cr.ambChart c))
        (orderedProductChart (Cr.ambChart c) (Cr.ambChart a)) := by
  have h := (Lp).currentCodeMapBank_series (by convert orderedProductChart_isometry _ _ (Cr.ambIso c) (Cr.ambIso a))
    ((Lp).currentCodeMapBank_series (by convert orderedProductChart_isometry _ _ (Cr.ambIso a) (Cr.ambIso c))
      ((Lp).currentCodeMapBank_parallel (Cr.proj a) (Cr.proj c)) (Cr.crossMem a c))
    ((Lp).currentCodeMapBank_parallel (Cr.proj c) (Cr.proj a))
  simpa only [Matrix.mul_assoc] using h

/-- The projection generator is a member. -/
theorem wordMem_projGen (t : τ) : Cr.WordMem (F.projGen t) := by
  unfold WordMem
  rw [Cr.push_projGen]
  exact (Lp).currentCodeMapBank_recastCuts (Cr.proj t) rfl rfl (Cr.pins_single shores shores_tensor t rfl)
    (Cr.pins_single shores shores_tensor t rfl) (Cr.pins_single currents currents_tensor t rfl)
    (Cr.pins_single currents currents_tensor t rfl) (wordOne Cr.I t) (wordOne Cr.I t) (Cr.chart_single t rfl)
    (Cr.chart_single t rfl)

/-- **The product of a code is a member.** -/
theorem wordMem_mulGen (s : τ) : Cr.WordMem (F.mulGen s) := by
  unfold WordMem
  rw [Cr.push_mulGen]
  exact (Lp).currentCodeMapBank_recastCuts (Cr.mulAmb_mem s) rfl rfl (Cr.pins_pair shores shores_tensor s s rfl)
    (Cr.pins_single shores shores_tensor s rfl) (Cr.pins_pair currents currents_tensor s s rfl)
    (Cr.pins_single currents currents_tensor s rfl) (wordTwo Cr.I s s) (wordOne Cr.I s) (Cr.chart_pair s s rfl)
    (Cr.chart_single s rfl)

/-- **The unit of a code is a member.** -/
theorem wordMem_unitGen (s : τ) : Cr.WordMem (F.unitGen s) := by
  unfold WordMem
  rw [Cr.push_unitGen]
  exact (Lp).currentCodeMapBank_recastCuts (Cr.unitAmb_mem s) rfl rfl rfl
    (Cr.pins_single shores shores_tensor s rfl) rfl (Cr.pins_single currents currents_tensor s rfl) (Equiv.refl Unit)
    (wordOne Cr.I s) rfl (Cr.chart_single s rfl)

/-- **The crossing of two codes is a member.** -/
theorem wordMem_crossGen (a c : τ) : Cr.WordMem (F.crossGen a c) := by
  unfold WordMem
  rw [Cr.push_crossGen]
  exact (Lp).currentCodeMapBank_recastCuts (Cr.crossAmb_mem a c) rfl rfl
    (Cr.pins_pair shores shores_tensor a c rfl) (Cr.pins_pair shores shores_tensor c a rfl)
    (Cr.pins_pair currents currents_tensor a c rfl) (Cr.pins_pair currents currents_tensor c a rfl)
    (wordTwo Cr.I a c) (wordTwo Cr.I c a) (Cr.chart_pair a c rfl) (Cr.chart_pair c a rfl)

variable {Cr}

/-- **The members are closed under composition.** -/
theorem WordMem.comp {u v w : List τ} {M : Matrix (F.word v) (F.word u) ℂ} {N : Matrix (F.word w) (F.word v) ℂ}
    (hM : Cr.WordMem M) (hN : Cr.WordMem N) : Cr.WordMem (N * M) := by
  have h := (Lp).currentCodeMapBank_series (by convert Cr.wordAmbChart_iso v) hM hN
  have e : Cr.wordEmb w * N * (Cr.wordEmb v)ᴴ * (Cr.wordEmb v * M * (Cr.wordEmb u)ᴴ) =
      Cr.wordEmb w * (N * M) * (Cr.wordEmb u)ᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Cr.wordEmb v)ᴴ, Cr.wordEmb_iso, Matrix.one_mul]
  unfold WordMem
  rwa [e] at h

/-- **The members are closed under the Kronecker product of words.** -/
theorem WordMem.kron {u u' v v' : List τ} {M : Matrix (F.word u') (F.word u) ℂ}
    {N : Matrix (F.word v') (F.word v) ℂ} (hM : Cr.WordMem M) (hN : Cr.WordMem N) : Cr.WordMem (wordKron M N) := by
  unfold WordMem
  rw [Cr.push_wordKron]
  exact (Lp).currentCodeMapBank_recastCuts ((Lp).currentCodeMapBank_parallel hM hN) (Cr.len_wordAmb_append u v)
    (Cr.len_wordAmb_append u' v') (Cr.pins_wordAmb_append shores shores_tensor u v)
    (Cr.pins_wordAmb_append shores shores_tensor u' v') (Cr.pins_wordAmb_append currents currents_tensor u v)
    (Cr.pins_wordAmb_append currents currents_tensor u' v') (wordAppend Cr.I u v) (wordAppend Cr.I u' v')
    (Cr.wordAmbChart_append u v) (Cr.wordAmbChart_append u' v')

/-- **The members are closed under adjoints**, on a palette closed under adjoints. -/
theorem WordMem.adjoint (adj : (Lp).AdjointClosed) {u u' : List τ} {M : Matrix (F.word u') (F.word u) ℂ}
    (hM : Cr.WordMem M) : Cr.WordMem Mᴴ := by
  unfold WordMem at hM ⊢
  have h := adj hM
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc] at h

variable (Cr)

/-- **The identity of every word in the codes is a member.** -/
theorem wordMem_wordProj (ew : EmptyWire D period) : ∀ w : List τ, Cr.WordMem (F.wordProj w)
  | [] => by
    unfold WordMem
    have e : Cr.wordEmb [] * F.wordProj [] * (Cr.wordEmb [])ᴴ = (1 : Matrix (wordOf Cr.I []) (wordOf Cr.I []) ℂ) := by
      rw [Cr.mul_conj_wordEmb_nil, FrobCodeFamily.wordProj_nil, Matrix.mul_one]
      ext ⟨⟩ ⟨⟩
      rfl
    rw [e]
    exact ew
  | t :: w => by
    rw [FrobCodeFamily.wordProj_cons]
    exact (Cr.wordMem_projGen t).kron (wordMem_wordProj ew w)

/-! ### The code diagrams -/

/-- **A code diagram is a member** when its matrix is a member between its two words. -/
def DiagMem {X Y : F.Diag} (f : X ⟶ Y) : Prop := Cr.WordMem f.1

/-- Every identity diagram is a member. -/
theorem diagMem_id (ew : EmptyWire D period) (X : F.Diag) : Cr.DiagMem (𝟙 X) := Cr.wordMem_wordProj ew X.word

/-- Every identity along an equality of diagrams is a member. -/
theorem diagMem_eqToHom (ew : EmptyWire D period) {X Y : F.Diag} (h : X = Y) : Cr.DiagMem (eqToHom h) := by
  subst h
  rw [eqToHom_refl]
  exact Cr.diagMem_id ew X

/-- The product diagram is a member. -/
theorem diagMem_mul (s : τ) : Cr.DiagMem (F.mul s) := Cr.wordMem_mulGen s

/-- The unit diagram is a member. -/
theorem diagMem_unit (s : τ) : Cr.DiagMem (F.unit s) := Cr.wordMem_unitGen s

/-- The crossing diagram is a member. -/
theorem diagMem_sym (a c : τ) : Cr.DiagMem (F.sym a c) := Cr.wordMem_crossGen a c

variable {Cr}

/-- The composite of members is a member. -/
theorem DiagMem.comp {X Y Z : F.Diag} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Cr.DiagMem f) (hg : Cr.DiagMem g) :
    Cr.DiagMem (f ≫ g) :=
  WordMem.comp hf hg

/-- The tensor product of members is a member. -/
theorem DiagMem.tensor {X Y Z U : F.Diag} {f : X ⟶ Y} {g : Z ⟶ U} (hf : Cr.DiagMem f) (hg : Cr.DiagMem g) :
    Cr.DiagMem (f ⊗ₘ g) :=
  WordMem.kron hf hg

/-- The adjoint of a member is a member when the bank is closed under adjoints. -/
theorem DiagMem.adjoint (adj : (Lp).AdjointClosed) {X Y : F.Diag} {f : X ⟶ Y} (hf : Cr.DiagMem f) :
    Cr.DiagMem ((FrobCodeFamily.Diag.monoidalDagger F).adjoint f) := by
  show Cr.WordMem ((FrobCodeFamily.Diag.monoidalDagger F).adjoint f).1
  rw [FrobCodeFamily.Diag.monoidalDagger_adjoint_val]
  exact WordMem.adjoint adj hf

variable (Cr)

/-- A member acting on the rest of a word after a letter is a member. -/
theorem diagMem_onRest (ew : EmptyWire D period) (c : τ) {w w' : List τ} {f : (⟨w⟩ : F.Diag) ⟶ ⟨w'⟩}
    (hf : Cr.DiagMem f) : Cr.DiagMem (F.onRest c f) :=
  (Cr.diagMem_id ew _).tensor hf

/-- A member acting on the first two letters of a word is a member. -/
theorem diagMem_onFirstTwo (ew : EmptyWire D period) {a b a' b' : τ} (w : List τ)
    {f : (⟨[a, b]⟩ : F.Diag) ⟶ ⟨[a', b']⟩} (hf : Cr.DiagMem f) : Cr.DiagMem (F.onFirstTwo w f) :=
  hf.tensor (Cr.diagMem_id ew _)

/-- **The crossing of a letter back past a word is a member.** -/
theorem diagMem_crossBack (ew : EmptyWire D period) (c : τ) : ∀ w rest : List τ, Cr.DiagMem (F.crossBack c w rest)
  | [], _ => Cr.diagMem_id ew _
  | b :: w, rest =>
    (Cr.diagMem_onRest ew b (diagMem_crossBack ew c w rest)).comp (Cr.diagMem_onFirstTwo ew _ (Cr.diagMem_sym b c))

/-- **The units of the letters of a word are a member.** -/
theorem diagMem_wordUnit (ew : EmptyWire D period) : ∀ w : List τ, Cr.DiagMem (F.wordUnit w)
  | [] => Cr.diagMem_id ew _
  | c :: w => (Cr.diagMem_unit c).tensor (diagMem_wordUnit ew w)

/-- **The slotwise product of two copies of a word is a member.** -/
theorem diagMem_wordMul (ew : EmptyWire D period) : ∀ w : List τ, Cr.DiagMem (F.wordMul w)
  | [] => Cr.diagMem_id ew _
  | c :: w => (Cr.diagMem_onRest ew c (Cr.diagMem_crossBack ew c w w)).comp
      ((Cr.diagMem_mul c).tensor (diagMem_wordMul ew w))

/-- **The move of the letter at a place of a word to the front is a member.** -/
theorem diagMem_toFront (ew : EmptyWire D period) : ∀ (u : List τ) (j : Fin u.length), Cr.DiagMem (F.toFront u j)
  | _ :: _, ⟨0, _⟩ => Cr.diagMem_id ew _
  | c :: u, ⟨j + 1, hj⟩ =>
    (Cr.diagMem_onRest ew c (diagMem_toFront ew u ⟨j, Nat.lt_of_succ_lt_succ hj⟩)).comp
      (Cr.diagMem_onFirstTwo ew _ (Cr.diagMem_sym _ _))

/-- **The permutation diagram of a bijection of places keeping the letters is a member.** -/
theorem diagMem_permDiag (ew : EmptyWire D period) : ∀ (v u : List τ) (π : Fin v.length ≃ Fin u.length)
    (h : ∀ i, u.get (π i) = v.get i), Cr.DiagMem (F.permDiag v u π h)
  | [], _, _, _ => Cr.diagMem_eqToHom ew _
  | d :: v, u, π, _ =>
    (Cr.diagMem_toFront ew u (π 0)).comp ((Cr.diagMem_eqToHom ew _).comp
      (Cr.diagMem_onRest ew d (diagMem_permDiag ew v _ _ _)))

/-- **The slot embedding of a code into a place of a word, before the regular projection, is a member.** -/
theorem diagMem_insertAt (ew : EmptyWire D period) : ∀ (w : List τ) (p : Fin w.length) (s : τ) (h : w.get p = s),
    Cr.DiagMem (F.insertAt w p s h)
  | [], p, _, _ => p.elim0
  | c :: w, ⟨0, _⟩, s, h => by
    subst h
    exact (Cr.diagMem_id ew _).tensor (Cr.diagMem_wordUnit ew w)
  | c :: _, ⟨q + 1, hq⟩, s, h =>
    (Cr.diagMem_unit c).tensor (diagMem_insertAt ew _ ⟨q, Nat.lt_of_succ_lt_succ hq⟩ s h)

/-- **The crossing of a code line over a word is a member.** -/
theorem diagMem_crossOver (ew : EmptyWire D period) (s : τ) : ∀ w : List τ, Cr.DiagMem (F.crossOver s w)
  | [] => Cr.diagMem_id ew _
  | a :: w => (Cr.diagMem_onFirstTwo ew w (Cr.diagMem_sym s a)).comp (Cr.diagMem_onRest ew a (diagMem_crossOver ew s w))

end Words

end CodeRanges

end SymPlGH.Evaluation.Odd.Record
