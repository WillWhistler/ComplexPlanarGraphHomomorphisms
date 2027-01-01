module

public import SymPlGH.Paper.OpeningPeriod
public import SymPlGH.Decision.Mixed.Replica
public import SymPlGH.Decision.Arithmetic.MixedUnit
public import SymPlGH.Decision.RealTest.Solver
public import SymPlGH.Decision.Run.SheetCode

/-!
# Kinds of certificate (Section 41.4) and the soundness half of the linear test

Let `D` be a twinned Hadamard matrix and `ℓ` a period of a choice for `D`. The tensors at two
terminals of the synchronised power at `ℓ` are the functions of tuples, one entry for each of
the exponents `mixedExp ℓ` of Section 41.1, of pairs of colours (`PowerTensor ℓ`; colours are
read through their codes `0, 1, …`). The synchronised power of a table `f` with values in
`ℚ(ζ_ℓ)` is `pw(f)(w) = ∏ₜ σ_{λₜ}(f(wₜ))` (`syncPower`). A *head–tail difference* at two
assignments `x, y` of the two terminals is the difference of the coordinates at the head tuple
`(x, …, x, y)` and at the tail tuple `(y, …, y, x)`.

* `EdgeProblem.ExactValue ℓ τ`: `τ` is the value, on colour codes of the left side, of a
  connected gadget of `D` with two distinct left terminals of degree exactly `ℓ` (zero at codes
  that are not colours).
* `EdgeProblem.ContainsPowers ℓ V`: for the value `f` of every such gadget, the space `V`
  contains a nonzero multiple of `pw(f)` or of its complex conjugate.
* `frt_of_linearTest`: **Theorem 41.3(a), the soundness of the linear test**: a space on which
  every head–tail difference vanishes and which contains the powers gives finite type.
* `CertificateKind`: a kind of certificate in the words of Section 41.4: shapes, their
  validity, their completion, the unknown matrices of a shape with its identities and its
  certified space, and the sentence of a shape, a sentence about real numbers whose truth is
  the existence of matrices satisfying the identities with every head–tail difference vanishing
  on the certified space (`sentence_iff`).
* `CertificateKind.Sound`: for every valid shape the identities imply, whatever the matrix of the
  case is, that the certified space contains the powers at the period of the kind.
* `CertificateKind.Sound.frt`: then the truth of one sentence implies finite type.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.DoubleSearch

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Arithmetic
open SymPlGH.Decision.Replica SymPlGH.Assembly SymPlGH.FiniteType SymPlGH

/-! ### Tensors of the synchronised power -/

/-- **Tensors at two terminals of the synchronised power** at a period `ℓ`: functions of tuples,
one entry for each exponent, of pairs of colour codes. -/
abbrev PowerTensor (ℓ : ℕ) := (Fin (mixedPrefix ℓ + 1) → ℕ × ℕ) → ℂ

/-- **The synchronised power** of a table with values in `ℚ(ζ_ℓ)`, at the exponents of
Section 41.1. -/
def syncPower (ℓ : ℕ) (f : ℕ × ℕ → cycField ℓ) : PowerTensor ℓ := mixedReplica ℓ (mixedExp ℓ) f

/-- A pair of colour codes below `n`: an assignment of the two terminals. -/
def IsAssignment (n : ℕ) (z : ℕ × ℕ) : Prop := z.1 < n ∧ z.2 < n

/-- **Every head–tail difference vanishes** on a space of tensors, at all assignments of the two
terminals by colours below `n`. -/
def HeadTailVanish (n ℓ : ℕ) (V : Submodule ℂ (PowerTensor ℓ)) : Prop :=
  ∀ T ∈ V, ∀ x y : ℕ × ℕ, IsAssignment n x → IsAssignment n y →
    T (replicaHead (mixedPrefix ℓ) x y) = T (replicaTail (mixedPrefix ℓ) x y)

/-- **The value of a connected gadget with two distinct left terminals of degree exactly `ℓ`**,
in `ℂ`, on colour codes of the left side, and zero at codes that are not colours. -/
def _root_.SymPlGH.Assembly.EdgeProblem.ExactValue : EdgeProblem → ℕ → (ℕ × ℕ → ℂ) → Prop
  | .ordinary (q := q) P, ℓ, τ => ∃ t ∈ ordinaryExactTables (Matrix.of P.interaction.table) ℓ,
      ∀ z, τ z = if h : z.1 < q ∧ z.2 < q then
        P.field.complexEmbedding (t ⟨z.1, h.1⟩ ⟨z.2, h.2⟩) else 0
  | .sorted (l := l) F B, ℓ, τ => ∃ t ∈ sortedExactTables (Matrix.of B) ℓ,
      ∀ z, τ z = if h : z.1 < l ∧ z.2 < l then F.complexEmbedding (t ⟨z.1, h.1⟩ ⟨z.2, h.2⟩) else 0

/-- **A space containing the powers** at the period `ℓ`: for the value `f` of every connected
gadget with two distinct left terminals of degree exactly `ℓ`, the values of `f` lie in
`ℚ(ζ_ℓ)` and the space contains a nonzero multiple of `pw(f)` or of its complex conjugate. -/
def _root_.SymPlGH.Assembly.EdgeProblem.ContainsPowers (S : EdgeProblem) (ℓ : ℕ)
    (V : Submodule ℂ (PowerTensor ℓ)) : Prop :=
  ∀ τ, S.ExactValue ℓ τ → ∃ f : ℕ × ℕ → cycField ℓ, (∀ z, (f z : ℂ) = τ z) ∧
    ∃ c : ℂ, c ≠ 0 ∧ (c • syncPower ℓ f ∈ V ∨ c • (fun w => star (syncPower ℓ f w)) ∈ V)

/-! ### The soundness half of the linear test -/

/-- From a space with vanishing head–tail differences containing a nonzero multiple of `pw(f)` or
of its conjugate: the head and tail coordinates of `pw(f)` agree. -/
theorem syncPower_headTail {n ℓ : ℕ} {V : Submodule ℂ (PowerTensor ℓ)} (hV : HeadTailVanish n ℓ V)
    {f : ℕ × ℕ → cycField ℓ} {c : ℂ} (hc : c ≠ 0)
    (hm : c • syncPower ℓ f ∈ V ∨ c • (fun w => star (syncPower ℓ f w)) ∈ V)
    {x y : ℕ × ℕ} (hx : IsAssignment n x) (hy : IsAssignment n y) :
    syncPower ℓ f (replicaHead (mixedPrefix ℓ) x y) =
      syncPower ℓ f (replicaTail (mixedPrefix ℓ) x y) := by
  rcases hm with hm | hm
  · have h := hV _ hm x y hx hy
    simp only [Pi.smul_apply, smul_eq_mul] at h
    exact mul_left_cancel₀ hc h
  · have h := hV _ hm x y hx hy
    simp only [Pi.smul_apply, smul_eq_mul] at h
    exact star_injective (mul_left_cancel₀ hc h)

/-- Torsion of a table over a field read in `ℂ` through `ℚ(ζ_ℓ)`, from the agreement of head and
tail coordinates of the power. -/
theorem hasTorsionRatios_of_syncPower {K : Type} [Field K] (e : K →+* ℂ) {n ℓ : ℕ}
    (hℓ : 0 < ℓ) (he : Even ℓ) (t : Fin n → Fin n → K) (f : ℕ × ℕ → cycField ℓ)
    (hf : ∀ (a b : Fin n), (f (a.val, b.val) : ℂ) = e (t a b))
    (hht : ∀ x y : ℕ × ℕ, IsAssignment n x → IsAssignment n y →
      syncPower ℓ f (replicaHead (mixedPrefix ℓ) x y) =
        syncPower ℓ f (replicaTail (mixedPrefix ℓ) x y)) :
    HasTorsionRatios fun p : Fin n × Fin n => t p.1 p.2 := by
  rw [← hasTorsionRatios_map_iff e]
  intro p p' hp hp'
  have hx : IsAssignment n (p.1.val, p.2.val) := ⟨p.1.isLt, p.2.isLt⟩
  have hy : IsAssignment n (p'.1.val, p'.2.val) := ⟨p'.1.isLt, p'.2.isLt⟩
  have key := (mixedReplica_head_tail_iff (detectsTorsion_mixedExp hℓ he) f _ _).1 (hht _ _ hx hy)
  have h0 : f (p.1.val, p.2.val) ≠ 0 := fun h => hp (by
    show e (t p.1 p.2) = 0
    rw [← hf]; simp only [h, ZeroMemClass.coe_zero])
  have h0' : f (p'.1.val, p'.2.val) ≠ 0 := fun h => hp' (by
    show e (t p'.1 p'.2) = 0
    rw [← hf]; simp only [h, ZeroMemClass.coe_zero])
  rcases key with k | k | k
  · exact absurd k h0
  · exact absurd k h0'
  · have := ((cycField ℓ).val.toRingHom.toMonoidHom).isOfFinOrder k
    simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_div₀] at this
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IntermediateField.coe_val] at this
    rw [hf, hf] at this
    exact this

/-- **The soundness half of the linear test** (Theorem 41.3(a)): let `ℓ` be a period of a
choice for `D`, and let `V` be a space of tensors at two terminals of the synchronised power on
which every head–tail difference vanishes. If, for the value `f` of every connected gadget of
`D` with two distinct left terminals of degree `ℓ`, the space `V` contains a nonzero multiple of
`pw(f)` or of its complex conjugate, then `D` has finite type. -/
theorem frt_of_linearTest {S : EdgeProblem} {ℓ : ℕ} (hℓ : S.IsPeriod ℓ)
    {V : Submodule ℂ (PowerTensor ℓ)} (hV : HeadTailVanish S.rows ℓ V)
    (hc : S.ContainsPowers ℓ V) : S.FRT := by
  rw [S.frt_iff_exactFlat_of_isPeriod hℓ]
  cases S with
  | ordinary P =>
    rename_i q
    obtain ⟨L, hL⟩ := hℓ
    change OrdinaryExactFlat (Matrix.of P.interaction.table) ℓ
    intro t ht
    obtain ⟨f, hf, c, hc0, hm⟩ := hc _ ⟨t, ht, fun _ => rfl⟩
    refine hasTorsionRatios_of_syncPower P.field.complexEmbedding hL.pos hL.even
      (fun a b => t a b) f (fun a b => by rw [hf]; simp) ?_
    intro x y hx hy
    exact syncPower_headTail hV hc0 hm hx hy
  | sorted F B =>
    rename_i l r
    obtain ⟨L, hL⟩ := hℓ
    change SortedExactFlat (Matrix.of B) ℓ
    intro t ht
    obtain ⟨f, hf, c, hc0, hm⟩ := hc _ ⟨t, ht, fun _ => rfl⟩
    refine hasTorsionRatios_of_syncPower F.complexEmbedding hL.pos hL.even
      (fun a b => t a b) f (fun a b => by rw [hf]; simp) ?_
    intro x y hx hy
    exact syncPower_headTail hV hc0 hm hx hy

/-! ### Kinds of certificate -/

/-- **A twinned Hadamard matrix with scalar `1`**: the edge is a periodic lift in its own mode
whose scalar is `1`. -/
def _root_.SymPlGH.Assembly.EdgeProblem.HasScalarOne : EdgeProblem → Prop
  | .ordinary P =>
      ∃ L : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y),
        L.scale = 1
  | .sorted F B => ∃ L : PeriodicLift fun x y => F.complexEmbedding (B x y), L.scale = 1

theorem _root_.SymPlGH.Assembly.EdgeProblem.HasScalarOne.isSheet {S : EdgeProblem}
    (h : S.HasScalarOne) : S.IsSheet := by
  cases S with
  | ordinary P => obtain ⟨L, -⟩ := h; exact ⟨L⟩
  | sorted F B => obtain ⟨L, -⟩ := h; exact ⟨L⟩

/-- **A kind of certificate** for the twinned Hadamard matrices of one case (Section 41.4).

An input is a code of the matrix, together with candidate data in the bipartite kind (`code`
reads the code of the matrix); `case` says that the input belongs to the case, and `period` is
the period at which the kind proves containment. A shape is a finite object (`Primcodable`);
`valid` is the finite check of a shape for an input, and `complete` completes a shape where the
kind asks for it (the identity elsewhere). A shape names unknown complex matrices (`Unknowns`),
the identities that they are to satisfy (`identities`), and the rule by which the certified
space is computed from them (`certified`). The sentence of a valid shape, completed, is a
sentence about real numbers (`sentence`, in the postfix code of the real solver), and it says
that there are matrices satisfying the identities for which every head–tail difference
vanishes on the certified space (`sentence_iff`). -/
structure CertificateKind where
  /-- The inputs: a code of the matrix, with candidate data in the bipartite kind. -/
  Input : Type
  [inputCode : Primcodable Input]
  /-- The code of the matrix of an input. -/
  code : Input → SheetCode
  code_computable : Computable code
  /-- The inputs of the case of the kind. -/
  case : Input → Prop
  /-- The period at which the kind proves containment. -/
  period : Input → ℕ
  /-- The shapes. -/
  Shape : Type
  [shapeCode : Primcodable Shape]
  /-- Validity of a shape for an input, a finite check of its integer data. -/
  valid : Input → Shape → Bool
  valid_computable : Computable₂ valid
  /-- The completion of a shape. -/
  complete : Shape → Shape
  complete_computable : Computable complete
  /-- The unknown complex matrices of a shape, with their sizes. -/
  Unknowns : Input → Shape → Type
  /-- The identities between the unknown matrices and the entries of the synchronised power. -/
  identities : (i : Input) → (s : Shape) → Unknowns i s → Prop
  /-- The certified space, computed from the unknown matrices. -/
  certified : (i : Input) → (s : Shape) → Unknowns i s → Submodule ℂ (PowerTensor (period i))
  /-- The sentence of a shape for an input. -/
  sentence : Input → Shape → List Token
  sentence_computable : Computable₂ sentence
  /-- What the sentence of a valid shape, completed, says. -/
  sentence_iff : ∀ i s, valid i s = true →
    (TokenHolds (sentence i (complete s)) ↔ ∃ X : Unknowns i (complete s),
      identities i (complete s) X ∧ HeadTailVanish (code i).rows (period i) (certified i (complete s) X))

attribute [instance] CertificateKind.inputCode CertificateKind.shapeCode

namespace CertificateKind

variable (K : CertificateKind)

/-- **A sound kind of certificate**: for every input of the case whose code denotes a twinned
Hadamard matrix `D` with scalar `1`, the period of the kind is a period of a choice for `D`, and
for every valid shape the identities imply that the certified space of the completed shape
contains the powers: it is then a space as in the soundness half of the linear test. -/
def Sound : Prop :=
  ∀ i, K.case i → ∀ S : EdgeProblem, Denotes (K.code i) S → S.HasScalarOne →
    S.IsPeriod (K.period i) ∧ ∀ s, K.valid i s = true → ∀ X : K.Unknowns i (K.complete s),
      K.identities i (K.complete s) X → S.ContainsPowers (K.period i) (K.certified i (K.complete s) X)

/-- A valid shape for an input whose sentence, completed, is true. -/
def HasTrueSentence (i : K.Input) : Prop :=
  ∃ s, K.valid i s = true ∧ TokenHolds (K.sentence i (K.complete s))

variable {K}

/-- **For a sound kind the truth of one sentence implies finite type.** -/
theorem Sound.frt (hK : K.Sound) {i : K.Input} (hcase : K.case i) {S : EdgeProblem}
    (hd : Denotes (K.code i) S) (hS : S.HasScalarOne) {s : K.Shape} (hs : K.valid i s = true)
    (ht : TokenHolds (K.sentence i (K.complete s))) : S.FRT := by
  obtain ⟨X, hX, hV⟩ := (K.sentence_iff i s hs).1 ht
  obtain ⟨hper, hcont⟩ := hK i hcase S hd hS
  have hrows : (K.code i).rows = S.rows := hd.2.1
  rw [hrows] at hV
  exact frt_of_linearTest hper hV (hcont s hs X hX)

end CertificateKind

end SymPlGH.Paper.DoubleSearch
