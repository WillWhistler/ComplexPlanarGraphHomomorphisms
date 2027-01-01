module

public import SymPlGH.Evaluation.Ordinary.ClassCodePasses
public import SymPlGH.Evaluation.Ordinary.ClassStatePlace

@[expose] public section

attribute [local simp] Function.swap

/-!
# Placing the passage of a state of a word

Lemma 17.7, for a state of
any word of strands. The structural alphabet with one further state of a word `Z`
(`wordStateAlphabet`) is placed in a library whenever the state is
(`exists_placed_read_wordState`). The cable of the strand past `Z` is the read of a structural
diagram (`wordCableDiagram`, `read_wordCableDiagram`): past `Z₁ Z₂` the strand passes `Z₁` and then
`Z₂`, through the associators. So the passage `W = c (1 ⊗ t)` is the read of a diagram
(`wordStateWDiagram`, `read_wordStateWDiagram`).
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- The further state generator on a word `Z`. -/
inductive WordStateGen (Z : Word Unit) : Word Unit → Word Unit → Type
  | state : WordStateGen Z .empty Z

variable {n : ℕ} (D : TriangleData n) (Z : Word Unit)
  (tv : Matrix (Index (fun _ : Unit => n) Z) Unit ℂ)

/-- **The structural alphabet with one state of the word `Z`.** -/
def wordStateAlphabet : Alphabet Unit where
  dim _ := n
  Gen X Y := StructuralGen X Y ⊕ WordStateGen Z X Y
  read
    | .inl g => (structuralAlphabet D).read g
    | .inr .state => tv

section Placement

variable {Lib : OrderedTensorLibrary (Fin n) ℂ}

local notation "PR" => PlacedRectangular Lib (RingHom.id ℂ)

/-- **Every diagram of the word state alphabet is placed** when the state is. -/
theorem exists_placed_read_wordState (hn : 0 < n)
    (hstar : ∀ m f, f ∈ Lib.values m → (fun y => star (f y)) ∈ Lib.values m)
    (hunit : (fun _ : Fin 1 → Fin n => (1 : ℂ)) ∈ Lib.values 1)
    (hwire : (fun y : Fin 2 → Fin n => if y 1 = y 0 then (1 : ℂ) else 0) ∈ Lib.values 2)
    (hcopy : (fun y : Fin 3 → Fin n => if y 1 = y 0 ∧ y 2 = y 0 then (1 : ℂ) else 0) ∈
      Lib.values 3)
    (hfour : (fun y : Fin 4 → Fin n => D.H (y 2) (y 3) * D.H (y 1) (y 0) *
      star (D.H (y 2) (y 1)) * star (D.H (y 3) (y 0))) ∈ Lib.values 4)
    (hT : Nonempty (PR (rectOf n (X := .empty) (Y := Z) tv)))
    {X Y : Word Unit} (d : Diagram (wordStateAlphabet D Z tv).Gen X Y) :
    Nonempty (PR (rectOf n ((wordStateAlphabet D Z tv).read' d))) := by
  induction d with
  | gen g =>
    rcases g with g | g
    · cases g with
      | copy => exact ⟨copyPlace D hcopy⟩
      | unit => exact ⟨unitStructPlace D hunit⟩
      | four => exact ⟨fourPlace D hn hfour⟩
    · cases g with
      | state => exact hT
  | id X =>
    exact ⟨(idPlace hunit hwire hn (wlen X)).congr (rectOf_one n X).symm⟩
  | assoc X Y Z =>
    exact ⟨(castPlace hunit hwire hn (Nat.add_assoc (wlen X) (wlen Y) (wlen Z))).congr
      (rectOf_ofEquiv n _ _ (flat_assoc n X Y Z)).symm⟩
  | unitL X =>
    exact ⟨(castPlace hunit hwire hn (Nat.zero_add (wlen X))).congr
      (rectOf_ofEquiv n _ _ (flat_unitL n X)).symm⟩
  | unitR X =>
    exact ⟨(castPlace hunit hwire hn (Nat.add_zero (wlen X))).congr
      (rectOf_ofEquiv n _ _ (flat_unitR n X)).symm⟩
  | comp g h ihg ihh =>
    obtain ⟨Fg⟩ := ihg
    obtain ⟨Fh⟩ := ihh
    exact ⟨(Fg.series Fh).congr (rectOf_mul n _ _).symm⟩
  | tensor g h ihg ihh =>
    obtain ⟨Fg⟩ := ihg
    obtain ⟨Fh⟩ := ihh
    exact ⟨(Fg.parallel Fh).congr (rectOf_kronecker n _ _).symm⟩
  | adjoint g ih =>
    obtain ⟨F⟩ := ih
    exact ⟨(conjPlace hstar F).transpose.congr (rectOf_conjTranspose n _).symm⟩

end Placement

section Diagrams

local notation "Ast" => (Word.letter () : Word Unit)

/-- The cable of the strand past a word, as a structural diagram: past `Z₁ Z₂` the strand passes
`Z₁` and then `Z₂`. -/
def wordCableDiagram : (Y : Word Unit) →
    Diagram (wordStateAlphabet D Z tv).Gen (.tensor Ast Y) (.tensor Y Ast)
  | .empty => .comp (.unitR Ast) (.adjoint (.unitL Ast))
  | .letter () => .gen (Sum.inl StructuralGen.four)
  | .tensor Y₁ Y₂ =>
    .comp (.comp (.comp (.comp (.adjoint (.assoc Ast Y₁ Y₂))
      (.tensor (wordCableDiagram Y₁) (.id Y₂))) (.assoc Y₁ Ast Y₂))
      (.tensor (.id Y₁) (wordCableDiagram Y₂))) (.adjoint (.assoc Y₁ Y₂ Ast))

/-- The cable of the strand past a word on the word state alphabet. -/
abbrev wordCableS (Y : Word Unit) :
    Matrix (Index (fun _ : Unit => n) Y × Fin n) (Fin n × Index (fun _ : Unit => n) Y) ℂ :=
  cable (wordStateAlphabet D Z tv) n (fun _ => fourCycle D) Y

/-- The reading of the word cable diagram of every word is the word cable. -/
theorem read_wordCableDiagram : ∀ Y : Word Unit,
    (wordStateAlphabet D Z tv).read' (wordCableDiagram D Z tv Y) = wordCableS D Z tv Y
  | .empty => by
    ext ⟨u, e'⟩ ⟨e, u'⟩
    simp only [wordCableDiagram, Alphabet.read', ofEquiv_adj, Matrix.mul_apply, ofEquiv_apply,
      Fintype.sum_prod_type]
    change _ = if e' = e then (1 : ℂ) else 0
    simp [Equiv.uniqueProd, Equiv.prodUnique, eq_comm]
  | .letter () => rfl
  | .tensor Y₁ Y₂ => by
    have ih₁ := read_wordCableDiagram Y₁
    have ih₂ := read_wordCableDiagram Y₂
    simp only [wordCableDiagram, Alphabet.read', ih₁, ih₂]
    change (ofEquiv (Equiv.prodAssoc (Index (fun _ : Unit => n) Y₁) (Index (fun _ : Unit => n) Y₂)
        (Fin n)))ᴴ * (((1 : Matrix (Index (fun _ : Unit => n) Y₁) (Index (fun _ : Unit => n) Y₁) ℂ) ⊗ₖ
        wordCableS D Z tv Y₂) * (ofEquiv (Equiv.prodAssoc (Index (fun _ : Unit => n) Y₁) (Fin n)
        (Index (fun _ : Unit => n) Y₂)) * ((wordCableS D Z tv Y₁ ⊗ₖ
        (1 : Matrix (Index (fun _ : Unit => n) Y₂) (Index (fun _ : Unit => n) Y₂) ℂ)) *
        (ofEquiv (Equiv.prodAssoc (Fin n) (Index (fun _ : Unit => n) Y₁)
          (Index (fun _ : Unit => n) Y₂)))ᴴ))) = wordCableS D Z tv (.tensor Y₁ Y₂)
    ext ⟨⟨y₁, y₂⟩, e'⟩ ⟨e, x₁, x₂⟩
    rw [ofEquiv_adj, ofEquiv_mul_apply, Matrix.mul_apply]
    simp only [ofEquiv_mul_apply, mul_ofEquiv_apply', Equiv.symm_symm, Equiv.prodAssoc_apply,
      Equiv.prodAssoc_symm_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, ofEquiv_adj]
    change _ = ∑ e₁, wordCableS D Z tv Y₁ (y₁, e₁) (e, x₁) * wordCableS D Z tv Y₂ (y₂, e') (e₁, x₂)
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The passage of the state: `W = c (1 ⊗ t)`, as a diagram of the word state alphabet. -/
def wordStateWDiagram : Diagram (wordStateAlphabet D Z tv).Gen Ast (.tensor Z Ast) :=
  .comp (.comp (.adjoint (.unitR Ast)) (.tensor (.id Ast) (.gen (Sum.inr WordStateGen.state))))
    (wordCableDiagram D Z tv Z)

/-- The reading of the word state passage diagram is the cable passage of the word cable. -/
theorem read_wordStateWDiagram (t : Index (fun _ : Unit => n) Z → ℂ) :
    (wordStateAlphabet D Z (Matrix.of fun x _ => t x)).read'
        (wordStateWDiagram D Z (Matrix.of fun x _ => t x)) =
      cableW (wordCableS D Z (Matrix.of fun x _ => t x) Z) t := by
  simp only [wordStateWDiagram, Alphabet.read']
  rw [read_wordCableDiagram]
  change wordCableS D Z (Matrix.of fun x _ => t x) Z *
      (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (Matrix.of fun x _ => t x :
        Matrix (Index (fun _ : Unit => n) Z) Unit ℂ)) *
        (ofEquiv (Equiv.prodUnique (Fin n) Unit))ᴴ) = _
  ext o e
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [ofEquiv_adj, mul_ofEquiv_apply', Equiv.symm_symm, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, cableW]
  rfl

end Diagrams

section Gluing

open SymPlGH.TwoSorted (operatorContour)

/-- The word of five strands carrying the bent split star: a pair, then a pair and a strand. -/
abbrev Z5 : Word Unit := .tensor pair (.tensor pair (.letter ()))

variable {Lib : OrderedTensorLibrary (Fin n) ℂ}

local notation "PR" => PlacedRectangular Lib (RingHom.id ℂ)
local notation "Ast" => (Word.letter () : Word Unit)

theorem z5_frontPorts (x y : Fin 2 → Fin n) (z : Fin 5 → Fin n) :
    Fin.append (fun i : Fin 2 => ((operatorContour x y ∘ (finAddFlip : Fin (1 + 3) ≃ Fin (3 + 1))) ∘
        Fin.rev) (Fin.castAdd 2 i)) z ∘ (finAddFlip : Fin (6 + 1) ≃ Fin (1 + 6)) =
      operatorContour ![x 0] ![z 0, z 1, z 2, z 3, z 4, y 0] := by
  funext i
  fin_cases i <;> rfl

theorem z5_backPorts (x y : Fin 2 → Fin n) (z : Fin 5 → Fin n) :
    Fin.append (fun j : Fin 2 => ((operatorContour x y ∘ (finAddFlip : Fin (1 + 3) ≃ Fin (3 + 1))) ∘
        Fin.rev) (Fin.natAdd 2 j.rev)) z ∘ (finAddFlip : Fin (6 + 1) ≃ Fin (1 + 6)) =
      operatorContour ![x 1] ![z 0, z 1, z 2, z 3, z 4, y 1] := by
  funext i
  fin_cases i <;> rfl

/-- Entrywise formula for the cable channel as a sum of products of cable passages and their
    conjugates. -/
theorem cableChannel_apply {Y : Type} [Fintype Y] [DecidableEq Y] (c : Y × Fin n → Fin n × Y → ℂ)
    (t : Y → ℂ) (i i' j j' : Fin n) :
    cableChannel c t (i, i') (j, j') = ∑ a, cableW c t (a, i) j * star (cableW c t (a, i') j') := by
  simp [cableChannel, normalizedGramChannel, adjacentChoiOperator, Matrix.mul_apply,
    Matrix.conjTranspose_apply, cableKraus]

/-- **The channel of the passage of a state of five strands is placed**: glue the placed passage
with its conjugate along the contiguous arc of the five strands. -/
def z5ChannelPlace (c : Index (fun _ : Unit => n) Z5 × Fin n → Fin n × Index (fun _ : Unit => n) Z5 → ℂ)
    (t : Index (fun _ : Unit => n) Z5 → ℂ)
    (F : PR (rectOf n (X := Ast) (Y := .tensor Z5 Ast) (Matrix.of (cableW c t))))
    (G : PR ((rectOf n (X := Ast) (Y := .tensor Z5 Ast) (Matrix.of (cableW c t))).map star)) :
    PR ((cableChannel c t).submatrix (finTwoArrowEquiv (Fin n)) (finTwoArrowEquiv (Fin n))) := by
  let first := ordinaryRectangularTensor (a := 1) (b := 6) F.table
  let second := ordinaryRectangularTensor (a := 1) (b := 6) G.table
  let front (p : Fin 7 → Fin n) := first (p ∘ (finAddFlip : Fin (6 + 1) ≃ Fin (1 + 6)))
  let back (p : Fin 7 → Fin n) := second (p ∘ (finAddFlip : Fin (6 + 1) ≃ Fin (1 + 6)))
  have frontActual : front ∈ Lib.values 7 := Lib.rotateBlocks (a := 6) (b := 1) F.actual
  have backActual : back ∈ Lib.values 7 := Lib.rotateBlocks (a := 6) (b := 1) G.actual
  let glued := boundarySeamContraction (a := 2) (b := 5) (c := 2) front back
  have gluedActual : glued ∈ Lib.values 4 :=
    Lib.joinSeam (a := 2) (b := 5) (c := 2) frontActual backActual
  let result (p : Fin 4 → Fin n) :=
    glued ((p ∘ (finAddFlip : Fin (1 + 3) ≃ Fin (3 + 1))) ∘ Fin.rev)
  have actual : result ∈ Lib.values 4 :=
    Lib.rotateBlocks (a := 1) (b := 3) (Lib.reflect gluedActual)
  refine ⟨ordinaryRectangularTable (a := 2) (b := 2) result,
    Lib.rectangular_of_boundary (a := 2) (b := 2) result actual,
    F.scale * G.scale, mul_ne_zero F.nonzero G.nonzero, ?_⟩
  ext y x
  let p := (operatorContour x y ∘ (finAddFlip : Fin (1 + 3) ≃ Fin (3 + 1))) ∘ Fin.rev
  change glued p = (F.scale * G.scale) * cableChannel c t (y 0, y 1) (x 0, x 1)
  have summand (z : Fin 5 → Fin n) :
      front (Fin.append (fun i => p (Fin.castAdd 2 i)) z) *
        back (Fin.append (fun i : Fin 2 => p (Fin.natAdd 2 i.rev)) z) =
        (F.scale * G.scale) *
          (cableW c t (((z 0, z 1), ((z 2, z 3), z 4)), y 0) (x 0) *
            star (cableW c t (((z 0, z 1), ((z 2, z 3), z 4)), y 1) (x 1))) := by
    change first (Fin.append (fun i => p (Fin.castAdd 2 i)) z ∘
        (finAddFlip : Fin (6 + 1) ≃ Fin (1 + 6))) *
      second (Fin.append (fun i : Fin 2 => p (Fin.natAdd 2 i.rev)) z ∘
        (finAddFlip : Fin (6 + 1) ≃ Fin (1 + 6))) = _
    rw [z5_frontPorts x y z, z5_backPorts x y z]
    dsimp only [first, second]
    erw [ordinaryRectangularTensor_contour, ordinaryRectangularTensor_contour]
    have firstRead := congrArg (fun M : Matrix (Fin 6 → Fin n) (Fin 1 → Fin n) ℂ =>
      M ![z 0, z 1, z 2, z 3, z 4, y 0] ![x 0]) F.read
    have secondRead := congrArg (fun M : Matrix (Fin 6 → Fin n) (Fin 1 → Fin n) ℂ =>
      M ![z 0, z 1, z 2, z 3, z 4, y 1] ![x 1]) G.read
    change F.table _ _ = F.scale * cableW c t (((z 0, z 1), ((z 2, z 3), z 4)), y 0) (x 0)
      at firstRead
    change G.table _ _ = G.scale * star (cableW c t (((z 0, z 1), ((z 2, z 3), z 4)), y 1) (x 1))
      at secondRead
    rw [firstRead, secondRead]
    ring
  change ∑ z : Fin 5 → Fin n, front (Fin.append (fun i => p (Fin.castAdd 2 i)) z) *
    back (Fin.append (fun i : Fin 2 => p (Fin.natAdd 2 i.rev)) z) = _
  simp_rw [summand]
  rw [← Finset.mul_sum, cableChannel_apply]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact Fintype.sum_equiv (flat n Z5).symm _ _ (fun _ => rfl)

end Gluing


section Expectation

variable {Lib : OrderedTensorLibrary (Fin n) ℂ}

local notation "PR" => PlacedRectangular Lib (RingHom.id ℂ)
local notation "Ast" => (Word.letter () : Word Unit)

/-- **The channel of the passage of a state of five strands is an anchored expectation of the
library** (for Lemma 17.7): placed, unital in both directions, fixing `η η*`, with the identity among
its Kraus operators; finite raw type at arity four makes it idempotent. -/
theorem z5Channel_mem [NeZero n]
    (hstar : ∀ m f, f ∈ Lib.values m → (fun y => star (f y)) ∈ Lib.values m)
    {c : Index (fun _ : Unit => n) Z5 × Fin n → Fin n × Index (fun _ : Unit => n) Z5 → ℂ}
    (h : CableLaws c) {t : Index (fun _ : Unit => n) Z5 → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (hs : ∑ x, t x ≠ 0)
    (F : PR (rectOf n (X := Ast) (Y := .tensor Z5 Ast) (Matrix.of (cableW c t))))
    (finite : (projectiveRay ℂ '' Lib.values 4).Finite) :
    cableChannel c t ∈ PlacedAnchoredChannel.expectationFamily Lib (RingHom.id ℂ) := by
  let e := finTwoArrowEquiv (Fin n)
  let A := cableChannel c t
  let P := z5ChannelPlace c t F (conjPlace hstar F)
  let adjoint : PR (Aᴴ.submatrix e e) :=
    ((conjPlace hstar P).transpose).congr (by
      rw [← Matrix.conjTranspose_submatrix]
      ext i j
      rfl)
  let returnPlacement := (P.series adjoint).congr (Matrix.submatrix_mul_equiv Aᴴ A e e e)
  have rays := returnPlacement.finite_pairPowerRays (Aᴴ * A) finite
  have forward := cableChannel_forward h ht
  have backward := cableChannel_backward h ht
  have anchor := cableChannel_uniform h ht
  have anchorAdj := cableChannel_uniform_adj h ht
  have live : (fun _ : Fin n × Fin n => (1 : ℂ)) ≠ 0 := by
    intro zero
    exact one_ne_zero (congrFun zero (0, 0))
  have init := (channel_returns_of_finite_fixed_powerRays A _ _ live anchor anchorAdj rays).1
  have identity := cableKraus_identity h t hs
  have same : A = Aᴴ * A :=
    normalizedGramChannel_eq_return_of_identity_in_krausSpan (cableKraus c t) one_pos forward
      backward init identity
  have hermitian := Matrix.isHermitian_conjTranspose_mul_self A
  rw [← same] at hermitian init
  exact ⟨⟨PlacedRectangular.toPairPlacement_of_uniform A P anchor,
    ⟨Index (fun _ : Unit => n) Z5, inferInstance, cableKraus c t, 1, one_pos, rfl⟩, forward, backward,
      anchor⟩, hermitian, init⟩

end Expectation

section Lift

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **The Kraus operators of the passage of a state of a word lie in the code** (Lemma 17.7,
maximality Theorem 17.5), when its channel is an anchored expectation of the class library. -/
theorem cableKraus_mem_code (S : PlacedUniformCodeModel (classLibrary L) (RingHom.id ℂ))
    {Y : Type} [Fintype Y] [DecidableEq Y] {c : Y × Fin L.order → Fin L.order × Y → ℂ}
    (h : CableLaws c) {t : Y → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (member : cableChannel c t ∈
      PlacedAnchoredChannel.expectationFamily (classLibrary L) (RingHom.id ℂ))
    (a : Y) :
    cableBlock c t a ∈ (codeAtomsOf S).code := by
  rw [← cableKraus_eq_block]
  apply mem_code_of_fixed
  apply S.split.commutantChannel_fixes_of_commutes
  intro Z hZ
  have fixF : cableChannel c t *ᵥ ChannelProjection.entries Z = ChannelProjection.entries Z := by
    obtain ⟨_, h2⟩ := S.common _ member
    rw [← hZ, Matrix.mulVec_mulVec, h2]
  exact ((normalizedGramChannel_fixed_iff_commutes_of_identities
    (cableKraus c t) one_pos (cableChannel_forward h ht) (cableChannel_backward h ht) Z).mp
      fixF a).1

end Lift

end SymPlGH.Evaluation.Ordinary
