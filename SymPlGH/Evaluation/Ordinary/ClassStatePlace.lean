module

public import SymPlGH.Evaluation.Ordinary.ClassStateExpectation
public import SymPlGH.Evaluation.Ordinary.ClassCodeRays
public import SymPlGH.Evaluation.Ordinary.OddReads

@[expose] public section

attribute [local simp] Function.swap

/-!
# Placing the passage of a state

See Section 17. The structural
alphabet with one further state of the even pair (`stateAlphabet`) is placed in a library whenever
the state is (`exists_placed_read_state`). The passage `W = c (1 ⊗ t)` is the read of a diagram of it
(`stateWDiagram`, `read_stateWDiagram`).
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- The further state generator. -/
inductive StateGen : Word Unit → Word Unit → Type
  | state : StateGen .empty pair

variable {n : ℕ} (D : TriangleData n) (tv : Matrix (Fin n × Fin n) Unit ℂ)

/-- **The structural alphabet with one state of the even pair.** -/
def stateAlphabet : Alphabet Unit where
  dim _ := n
  Gen X Y := StructuralGen X Y ⊕ StateGen X Y
  read
    | .inl g => (structuralAlphabet D).read g
    | .inr .state => tv

section Placement

variable {Lib : OrderedTensorLibrary (Fin n) ℂ}

local notation "PR" => PlacedRectangular Lib (RingHom.id ℂ)

/-- **Every diagram of the state alphabet is placed** when the state is. -/
theorem exists_placed_read_state (hn : 0 < n)
    (hstar : ∀ m f, f ∈ Lib.values m → (fun y => star (f y)) ∈ Lib.values m)
    (hunit : (fun _ : Fin 1 → Fin n => (1 : ℂ)) ∈ Lib.values 1)
    (hwire : (fun y : Fin 2 → Fin n => if y 1 = y 0 then (1 : ℂ) else 0) ∈ Lib.values 2)
    (hcopy : (fun y : Fin 3 → Fin n => if y 1 = y 0 ∧ y 2 = y 0 then (1 : ℂ) else 0) ∈
      Lib.values 3)
    (hfour : (fun y : Fin 4 → Fin n => D.H (y 2) (y 3) * D.H (y 1) (y 0) *
      star (D.H (y 2) (y 1)) * star (D.H (y 3) (y 0))) ∈ Lib.values 4)
    (hT : Nonempty (PR (rectOf n (X := .empty) (Y := pair) tv)))
    {X Y : Word Unit} (d : Diagram (stateAlphabet D tv).Gen X Y) :
    Nonempty (PR (rectOf n ((stateAlphabet D tv).read' d))) := by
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

/-- The cable of the strand past the even pair, as a structural diagram of the state alphabet. -/
def cableDiagram : Diagram (stateAlphabet D tv).Gen (.tensor Ast (.tensor Ast Ast))
    (.tensor (.tensor Ast Ast) Ast) :=
  .comp (.comp (.comp (.comp (.adjoint (.assoc Ast Ast Ast))
    (.tensor (.gen (Sum.inl StructuralGen.four)) (.id Ast))) (.assoc Ast Ast Ast))
    (.tensor (.id Ast) (.gen (Sum.inl StructuralGen.four)))) (.adjoint (.assoc Ast Ast Ast))

/-- The reading of the cable diagram is the pair cable. -/
theorem read_cableDiagram : (stateAlphabet D tv).read' (cableDiagram D tv) = pairCable D := by
  change (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))ᴴ *
      (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ fourCycle D) *
        (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) *
          ((fourCycle D ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
            (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))ᴴ))) = pairCable D
  ext ⟨⟨y₁, y₂⟩, e'⟩ ⟨e, x₁, x₂⟩
  rw [ofEquiv_adj, ofEquiv_mul_apply, Matrix.mul_apply]
  simp only [ofEquiv_mul_apply, mul_ofEquiv_apply', Equiv.symm_symm, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, pairCable, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _


/-- The passage of the state: `W = c (1 ⊗ t)`, as a diagram of the state alphabet. -/
def stateWDiagram : Diagram (stateAlphabet D tv).Gen Ast (.tensor (.tensor Ast Ast) Ast) :=
  .comp (.comp (.adjoint (.unitR Ast)) (.tensor (.id Ast) (.gen (Sum.inr StateGen.state))))
    (cableDiagram D tv)

/-- The reading of the state passage diagram is the state passage `stateW`. -/
theorem read_stateWDiagram (t : Fin n × Fin n → ℂ) :
    (stateAlphabet D (Matrix.of fun x _ => t x)).read' (stateWDiagram D (Matrix.of fun x _ => t x)) =
      stateW D t := by
  rw [stateW_eq]
  simp only [stateWDiagram, Alphabet.read']
  rw [read_cableDiagram]
  congr 1
  ext ⟨e', x⟩ e
  rw [ofEquiv_adj, mul_ofEquiv_apply']
  change ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (Matrix.of fun x _ => t x : Matrix (Fin n × Fin n) Unit ℂ))
    ((e' : Fin n), (x : Fin n × Fin n)) ((e : Fin n), ()) = stateCol t (e', x) e
  simp [stateCol, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
  rfl

end Diagrams

section Gluing

open SymPlGH.TwoSorted (operatorContour)

variable {Lib : OrderedTensorLibrary (Fin n) ℂ}

local notation "PR" => PlacedRectangular Lib (RingHom.id ℂ)
local notation "Ast" => (Word.letter () : Word Unit)

theorem state_frontPorts (x y z : Fin 2 → Fin n) :
    Fin.append (fun i : Fin 2 => ((operatorContour x y ∘ (finAddFlip : Fin (1 + 3) ≃ Fin (3 + 1))) ∘
        Fin.rev) (Fin.castAdd 2 i)) z ∘ (finAddFlip : Fin (3 + 1) ≃ Fin (1 + 3)) =
      operatorContour ![x 0] ![z 0, z 1, y 0] := by
  funext i
  fin_cases i <;> rfl

theorem state_backPorts (x y z : Fin 2 → Fin n) :
    Fin.append (fun j : Fin 2 => ((operatorContour x y ∘ (finAddFlip : Fin (1 + 3) ≃ Fin (3 + 1))) ∘
        Fin.rev) (Fin.natAdd 2 j.rev)) z ∘ (finAddFlip : Fin (3 + 1) ≃ Fin (1 + 3)) =
      operatorContour ![x 1] ![z 0, z 1, y 1] := by
  funext i
  fin_cases i <;> rfl

/-- The entries of the state channel. -/
theorem stateChannel_apply (t : Fin n × Fin n → ℂ) (i i' j j' : Fin n) :
    stateChannel D t (i, i') (j, j') = ∑ a, stateW D t (a, i) j * star (stateW D t (a, i') j') := by
  simp [stateChannel, normalizedGramChannel, adjacentChoiOperator, Matrix.mul_apply,
    Matrix.conjTranspose_apply, stateKraus]

/-- **The channel of the passage of a state is placed**: glue the placed passage with its
conjugate along the contiguous arc of the even pair. -/
def stateChannelPlace (t : Fin n × Fin n → ℂ)
    (F : PR (rectOf n (X := Ast) (Y := .tensor (.tensor Ast Ast) Ast) (stateW D t)))
    (G : PR ((rectOf n (X := Ast) (Y := .tensor (.tensor Ast Ast) Ast) (stateW D t)).map star)) :
    PR ((stateChannel D t).submatrix (finTwoArrowEquiv (Fin n)) (finTwoArrowEquiv (Fin n))) := by
  let first := ordinaryRectangularTensor (a := 1) (b := 3) F.table
  let second := ordinaryRectangularTensor (a := 1) (b := 3) G.table
  let front (p : Fin 4 → Fin n) := first (p ∘ (finAddFlip : Fin (3 + 1) ≃ Fin (1 + 3)))
  let back (p : Fin 4 → Fin n) := second (p ∘ (finAddFlip : Fin (3 + 1) ≃ Fin (1 + 3)))
  have frontActual : front ∈ Lib.values 4 := Lib.rotateBlocks (a := 3) (b := 1) F.actual
  have backActual : back ∈ Lib.values 4 := Lib.rotateBlocks (a := 3) (b := 1) G.actual
  let glued := boundarySeamContraction (a := 2) (b := 2) (c := 2) front back
  have gluedActual : glued ∈ Lib.values 4 :=
    Lib.joinSeam (a := 2) (b := 2) (c := 2) frontActual backActual
  let result (p : Fin 4 → Fin n) :=
    glued ((p ∘ (finAddFlip : Fin (1 + 3) ≃ Fin (3 + 1))) ∘ Fin.rev)
  have actual : result ∈ Lib.values 4 :=
    Lib.rotateBlocks (a := 1) (b := 3) (Lib.reflect gluedActual)
  refine ⟨ordinaryRectangularTable (a := 2) (b := 2) result,
    Lib.rectangular_of_boundary (a := 2) (b := 2) result actual,
    F.scale * G.scale, mul_ne_zero F.nonzero G.nonzero, ?_⟩
  ext y x
  let p := (operatorContour x y ∘ (finAddFlip : Fin (1 + 3) ≃ Fin (3 + 1))) ∘ Fin.rev
  change glued p = (F.scale * G.scale) * stateChannel D t (y 0, y 1) (x 0, x 1)
  have summand (z : Fin 2 → Fin n) :
      front (Fin.append (fun i => p (Fin.castAdd 2 i)) z) *
        back (Fin.append (fun i : Fin 2 => p (Fin.natAdd 2 i.rev)) z) =
        (F.scale * G.scale) *
          (stateW D t ((z 0, z 1), y 0) (x 0) * star (stateW D t ((z 0, z 1), y 1) (x 1))) := by
    change first (Fin.append (fun i => p (Fin.castAdd 2 i)) z ∘ (finAddFlip : Fin (3 + 1) ≃ Fin (1 + 3))) *
      second (Fin.append (fun i : Fin 2 => p (Fin.natAdd 2 i.rev)) z ∘
        (finAddFlip : Fin (3 + 1) ≃ Fin (1 + 3))) = _
    rw [state_frontPorts x y z, state_backPorts x y z]
    dsimp only [first, second]
    erw [ordinaryRectangularTensor_contour, ordinaryRectangularTensor_contour]
    have firstRead := congrArg (fun M : Matrix (Fin 3 → Fin n) (Fin 1 → Fin n) ℂ =>
      M ![z 0, z 1, y 0] ![x 0]) F.read
    have secondRead := congrArg (fun M : Matrix (Fin 3 → Fin n) (Fin 1 → Fin n) ℂ =>
      M ![z 0, z 1, y 1] ![x 1]) G.read
    change F.table _ _ = F.scale * stateW D t ((z 0, z 1), y 0) (x 0) at firstRead
    change G.table _ _ = G.scale * star (stateW D t ((z 0, z 1), y 1) (x 1)) at secondRead
    rw [firstRead, secondRead]
    ring
  change ∑ z : Fin 2 → Fin n, front (Fin.append (fun i => p (Fin.castAdd 2 i)) z) *
    back (Fin.append (fun i : Fin 2 => p (Fin.natAdd 2 i.rev)) z) = _
  simp_rw [summand]
  rw [← Finset.mul_sum, stateChannel_apply]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact Fintype.sum_equiv (finTwoArrowEquiv (Fin n)) _ _ (fun _ => rfl)

end Gluing

section Expectation

variable {Lib : OrderedTensorLibrary (Fin n) ℂ}

local notation "PR" => PlacedRectangular Lib (RingHom.id ℂ)
local notation "Ast" => (Word.letter () : Word Unit)

/-- **The channel of the passage of a state is an anchored expectation of the library**
(Lemma 17.3): placed, unital in both directions, fixing `η η*`, with the identity among its Kraus operators;
finite raw type at arity four makes it idempotent. -/
theorem stateChannel_mem [NeZero n]
    (hstar : ∀ m f, f ∈ Lib.values m → (fun y => star (f y)) ∈ Lib.values m)
    {t : Fin n × Fin n → ℂ} (ht : ∑ x, star (t x) * t x = 1) (hs : ∑ x, t x ≠ 0)
    (F : PR (rectOf n (X := Ast) (Y := .tensor (.tensor Ast Ast) Ast) (stateW D t)))
    (finite : (projectiveRay ℂ '' Lib.values 4).Finite) :
    stateChannel D t ∈ PlacedAnchoredChannel.expectationFamily Lib (RingHom.id ℂ) := by
  let e := finTwoArrowEquiv (Fin n)
  let A := stateChannel D t
  let P := stateChannelPlace D t F (conjPlace hstar F)
  let adjoint : PR (Aᴴ.submatrix e e) :=
    ((conjPlace hstar P).transpose).congr (by
      rw [← Matrix.conjTranspose_submatrix]
      ext i j
      rfl)
  let returnPlacement := (P.series adjoint).congr (Matrix.submatrix_mul_equiv Aᴴ A e e e)
  have rays := returnPlacement.finite_pairPowerRays (Aᴴ * A) finite
  have forward := stateChannel_forward D ht
  have backward := stateChannel_backward D ht
  have anchor := stateChannel_uniform D ht
  have anchorAdj := stateChannel_uniform_adj D ht
  have live : (fun _ : Fin n × Fin n => (1 : ℂ)) ≠ 0 := by
    intro zero
    exact one_ne_zero (congrFun zero (0, 0))
  have init := (channel_returns_of_finite_fixed_powerRays A _ _ live anchor anchorAdj rays).1
  have identity := stateKraus_identity D t hs
  have same : A = Aᴴ * A :=
    normalizedGramChannel_eq_return_of_identity_in_krausSpan (stateKraus D t) one_pos forward
      backward init identity
  have hermitian := Matrix.isHermitian_conjTranspose_mul_self A
  rw [← same] at hermitian init
  exact ⟨⟨PlacedRectangular.toPairPlacement_of_uniform A P anchor,
    ⟨Fin n × Fin n, inferInstance, stateKraus D t, 1, one_pos, rfl⟩, forward, backward, anchor⟩,
    hermitian, init⟩

end Expectation

section Lift

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **The Kraus operators of the passage of a state lie in the code** (Lemma 17.7, maximality
Theorem 17.5), when the state channel is an anchored expectation of the class library. -/
theorem stateKraus_mem_code (hdiag : ∀ a, L.core a a = 1)
    (S : PlacedUniformCodeModel (classLibrary L) (RingHom.id ℂ))
    {t : Fin L.order × Fin L.order → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (member : stateChannel (triangleDataOfLift L hdiag) t ∈
      PlacedAnchoredChannel.expectationFamily (classLibrary L) (RingHom.id ℂ))
    (a : Fin L.order × Fin L.order) :
    adjacentKraus (stateKraus (triangleDataOfLift L hdiag) t) a ∈ (codeAtomsOf S).code := by
  apply mem_code_of_fixed
  apply S.split.commutantChannel_fixes_of_commutes
  intro Y hY
  have fixF : stateChannel (triangleDataOfLift L hdiag) t *ᵥ ChannelProjection.entries Y =
      ChannelProjection.entries Y := by
    obtain ⟨_, h2⟩ := S.common _ member
    rw [← hY, Matrix.mulVec_mulVec, h2]
  exact ((normalizedGramChannel_fixed_iff_commutes_of_identities
    (stateKraus (triangleDataOfLift L hdiag) t) one_pos (stateChannel_forward _ ht)
    (stateChannel_backward _ ht) Y).mp fixF a).1

end Lift

end SymPlGH.Evaluation.Ordinary
