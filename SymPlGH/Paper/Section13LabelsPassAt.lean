module

public import SymPlGH.Paper.Section13PrintedBoundary
public import SymPlGH.Paper.Section13RigidityFull
public import SymPlGH.Paper.Section13LabelWireConjugationPasses
public import SymPlGH.Paper.Section13LabelsPassUniqueness

/-!
# Theorem 13.6, Corollary 13.8 and Lemma 13.12 with finitely many lines at the printed boundary

The statements of Section 13 that assume finitely many lines at the boundary of four legs of a
wire, two in and two out, with that finiteness read at the one printed boundary
(`MarkedRectangularOperator.FiniteLinesAt`: side and degree class of each terminal), and the proofs
that use it only through the powers of realisable maps at that boundary.

* `SupportedAnchoredExpectation.exists_common_at`: the least realisable expectation;
* `ResiduePalette.exists_supportedPsdProjection_at`: a positive realisable map is a multiple of a
  realisable projection (Lemma 13.1);
* `exists_supportedFineUniformCode_labels_of_conjugate_at`: Theorem 13.6 for a label wire closed under
  conjugation;
* `exists_labelCodePassage_of_conjugate_at`: Corollary 13.8(a);
* `UnitaryPlacementAt.eq_of_labelWireAnchors_cup_at`, `eq_of_root_passes_cup_at`: Lemma 13.12 for a
  label wire given by its cup, identity and `cp cp^*`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted

open SymPlGH Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Classical Matrix ComplexOrder Kronecker

section Common

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {word : Fin n → Bool}
  {current : Fin n → R.PortCurrent}

local notation "Colour" => (Fin l ⊕ Fin r)
local notation "embed" => P.field.complexEmbedding
local notation "Pair" => (I × I)

namespace SupportedAnchoredExpectation

variable {J : Matrix (Fin n → Fin l ⊕ Fin r) (I × I) ℂ}

/-- The serial product is again the native projection, on the
original occupied chart. -/
theorem product_at {A B : Matrix (I × I) (I × I) ℂ} (iso : Jᴴ * J = 1) (inhabited : Nonempty I)
    (finite : FiniteLinesAt R word word current current)
    (a : SupportedAnchoredExpectation (I := I) R word current J A)
    (b : SupportedAnchoredExpectation (I := I) R word current J B) :
    SupportedAnchoredExpectation (I := I) R word current J (A * B) := by
  have ab : A * B ∈ R.currentCodeMapBank word word current current J J :=
    R.currentCodeMapBank_series (B := J) (by convert iso) b.placed a.placed
  have sandwich : B * (A * B) ∈ R.currentCodeMapBank word word current current J J :=
    R.currentCodeMapBank_series (B := J) (by convert iso) ab b.placed
  obtain ⟨G,s,live,read⟩ := sandwich
  let u : Pair → ℂ := fun _ => 1
  have uLive : u ≠ 0 := by
    obtain ⟨i⟩ := inhabited
    intro zero
    exact one_ne_zero (congrFun zero (i,i))
  have fixed : (B * (A * B)) *ᵥ u = u := by
    change (B * (A * B)) *ᵥ (fun _ => 1) = fun _ => 1
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, b.uniform, a.uniform, b.uniform]
  have positive : (B * (A * B)).PosSemidef := by
    have eq : B * (A * B) = (A * B)ᴴ * (A * B) := by
      rw [Matrix.conjTranspose_mul, show Aᴴ = A from a.hermitian, show Bᴴ = B from b.hermitian,
        Matrix.mul_assoc B A, ← Matrix.mul_assoc A A, a.idempotent.eq]
    rw [eq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have powers := G.finite_serialPowerRays_of_supportedRead_at embed J iso (B * (A * B)) (embed s)
    ((map_ne_zero embed).mpr live) read finite
  have idem := psd_idempotent_of_finite_fixed_powerRays _ positive u uLive fixed powers
  have comm : Commute A B := commute_of_idempotentSandwich A B a.hermitian b.hermitian
    a.idempotent b.idempotent (by simpa only [Matrix.mul_assoc] using idem)
  refine ⟨ab,?_,?_,?_,?_,?_⟩
  · change (A * B)ᴴ = A * B
    rw [Matrix.conjTranspose_mul, show Aᴴ = A from a.hermitian, show Bᴴ = B from b.hermitian, comm.eq]
  · change (A * B) * (A * B) = A * B
    rw [← sq,comm.mul_pow,pow_two A,pow_two B,a.idempotent.eq,b.idempotent.eq]
  · obtain ⟨ZA,_,U,m,mp,aRead⟩ := a.kraus
    obtain ⟨ZB,_,V,k,kp,bRead⟩ := b.kraus
    exact ⟨ZA × ZB,inferInstance,composeKrausFactors U V,k*m,Nat.mul_pos kp mp,
      by rw [aRead,bRead,normalizedGramChannel_compose]⟩
  · rw [← Matrix.mulVec_mulVec,b.identity,a.identity]
  · rw [← Matrix.mulVec_mulVec,b.uniform,a.uniform]

/-- Select the common fixed algebra using one bank member. -/
theorem exists_common_at (iso : Jᴴ * J = 1) (inhabited : Nonempty I)
    (finite : FiniteLinesAt R word word current current)
    (seed : ∃ A, SupportedAnchoredExpectation (I := I) R word current J A) :
    ∃ E : Matrix Pair Pair ℂ, SupportedAnchoredExpectation (I := I) R word current J E ∧
      ∀ A : Matrix Pair Pair ℂ, SupportedAnchoredExpectation (I := I) R word current J A → E * A = E ∧ A * E = E := by
  let carrier : Set (Matrix Pair Pair ℂ) := {A | SupportedAnchoredExpectation (I := I) R word current J A}
  have chosen := exists_commonProjection_of_productClosed carrier seed
    (fun _ h => ⟨h.hermitian,h.idempotent⟩)
    (fun _ h _ k => h.product_at iso inhabited finite k)
  exact chosen

end SupportedAnchoredExpectation

end Common

end SymPlGH.TwoSorted

namespace SymPlGH.TwoSorted.ResiduePalette

open SymPlGH Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix ComplexOrder

variable {l r n : ℕ} {P : Presentation l r} (R : ResiduePalette P)
  {I : Type} [Fintype I] [DecidableEq I] {word : Fin n → Bool}
  {current : Fin n → R.PortCurrent}

local notation "embed" => P.field.complexEmbedding

/-- Normalize a positive full-bank member at any occupied marked
cut, keeping the original gadget and exact coefficient field. -/
theorem exists_supportedPsdProjection_at
    (J : Matrix (Fin n → Fin l ⊕ Fin r) I ℂ) (iso : Jᴴ * J = 1)
    (A : Matrix I I ℂ) (positive : A.PosSemidef) (live : A ≠ 0)
    (actual : A ∈ R.currentCodeMapBank word word current current J J)
    (finite : FiniteLinesAt R word word current current) :
    ∃ t : ℝ, 0 < t ∧ ∃ Q : Matrix I I ℂ,
      Q.IsHermitian ∧ IsIdempotentElem Q ∧ Q ≠ 0 ∧ A = (t : ℂ) • Q ∧
        Q ∈ R.currentCodeMapBank word word current current J J := by
  obtain ⟨G,k,kLive,read⟩ := actual
  have rays := G.finite_serialPowerRays_of_supportedRead_at embed J iso A (embed k) ((map_ne_zero _).mpr kLive)
    read finite
  obtain ⟨t,tPos,Q,herm,idem,qLive,norm⟩ := exists_projector_of_finite_psd_powerRays A positive live rays
  have paid : G.table.map embed = (embed k * (t : ℂ)) • (J * Q * Jᴴ) := by
    rw [read,norm,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  have rankLive : (Q.rank : ℂ) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    intro zero
    obtain ⟨X,Y,factors,_⟩ := Core.matrixIdempotent_rank_factorization Q idem.eq
    apply qLive
    rw [← factors]
    let _ : IsEmpty (Fin Q.rank) := ⟨fun j => by have := j.isLt; omega⟩
    ext i j
    simp [Matrix.mul_apply]
  have round : (J * Q * Jᴴ).trace = Q.trace := by
    rw [Matrix.trace_mul_comm (J * Q) Jᴴ, ← Matrix.mul_assoc Jᴴ, iso, Matrix.one_mul]
  have traceRead : embed G.table.trace = (embed k * (t : ℂ)) * (Q.rank : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, map_sum]
    change (G.table.map embed).trace = _
    rw [paid, Matrix.trace_smul, smul_eq_mul, round, Core.matrixIdempotent_trace_eq_rank Q idem.eq]
  let fee := G.table.trace / (Q.rank : P.field.K)
  have feeRead : embed fee = embed k * (t : ℂ) := by
    change embed (G.table.trace / (Q.rank : P.field.K)) = _
    rw [map_div₀,map_natCast,traceRead,mul_div_cancel_right₀ _ rankLive]
  have feeLive : fee ≠ 0 := (map_ne_zero embed).mp
    (feeRead.symm ▸ mul_ne_zero ((map_ne_zero embed).mpr kLive) (Complex.ofReal_ne_zero.mpr tPos.ne'))
  exact ⟨t,tPos,Q,herm,idem,qLive,norm,G,fee,feeLive,by rw [feeRead]; exact paid⟩

end SymPlGH.TwoSorted.ResiduePalette

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Classical Matrix Kronecker ComplexOrder

section Labels

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

local notation "Colour" => Fin l ⊕ Fin r
local notation "emb" => P.field.complexEmbedding

variable {I : Type} [Fintype I] [DecidableEq I] {side : Bool}

local notation "site" => (fun _ : Fin 1 => side)
local notation "word" => neutralChannelWord side
local notation "cupI" => (coordinateCupColumn : Matrix (I × I) Unit ℂ)

variable (J : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ)

local notation "pair" => (orderedProductChart J J)
local notation "bank" => R.currentCodeMapBank word word 0 0 (orderedProductChart J J)
  (orderedProductChart J J)

private theorem paidChoiExpectation_of_wireCup_at [Nonempty I] (iso : Jᴴ * J = 1)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank site site 0 0 J J)
    (cup : cupI ∈ R.currentCodeMapBank Fin.elim0 word 0 0 emptyPacketChart pair)
    (cap : cupIᴴ ∈ R.currentCodeMapBank word Fin.elim0 0 0 pair emptyPacketChart)
    (finite : FiniteLinesAt R word word 0 0)
    {E : Matrix (I × I) (I × I) ℂ} (placed : E ∈ bank)
    (kraus : ∃ (Z : Type) (_ : Fintype Z) (U : Matrix (I × I) Z ℂ) (mass : ℕ),
      E = normalizedGramChannel U mass) (live : E ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ∃ Q : Matrix (I × I) (I × I) ℂ,
      Q.IsHermitian ∧ IsIdempotentElem Q ∧ Q ≠ 0 ∧ adjacentChoiOperator E = (t : ℂ) • Q ∧
        Q ∈ bank := by
  have pairIso := orderedProductChart_isometry J J iso iso
  have positive : (adjacentChoiOperator E).PosSemidef := by
    obtain ⟨Z, _, V, m, read⟩ := kraus
    rw [read]
    exact adjacentChoiOperator_normalizedGramChannel_posSemidef V m
  have nz : adjacentChoiOperator E ≠ 0 := by
    intro zero
    exact live (adjacentChoiOperator_injective (zero.trans (show adjacentChoiOperator
      (0 : Matrix (I × I) (I × I) ℂ) = 0 from rfl).symm))
  exact R.exists_supportedPsdProjection_at pair (by convert pairIso) _ positive nz
    (adjacentChoi_mem_bank_of_wireCup J iso wire cup cap placed) finite

private theorem expectation_nonzero_at (inhabited : Nonempty I)
    {E : Matrix (I × I) (I × I) ℂ}
    (native : SupportedAnchoredExpectation (I := I) R word 0 pair E) : E ≠ 0 := by
  obtain ⟨i⟩ := inhabited
  intro zero
  have fixed := native.uniform
  rw [zero, Matrix.zero_mulVec] at fixed
  exact zero_ne_one (congrFun fixed (i, i))

private theorem expectation_kraus_at {E : Matrix (I × I) (I × I) ℂ}
    (native : SupportedAnchoredExpectation (I := I) R word 0 pair E) :
    ∃ (Z : Type) (_ : Fintype Z) (U : Matrix (I × I) Z ℂ) (mass : ℕ),
      E = normalizedGramChannel U mass := by
  obtain ⟨Z, _, U, m, _, read⟩ := native.kraus
  exact ⟨Z, inferInstance, U, m, read⟩

/-- The least realisable expectation of a label wire closed under conjugation, its split model with
multiplicity one and one block size, and the realisable projection onto the commutant. -/
theorem exists_supportedFineUniformCode_of_conjugate_at (iso : Jᴴ * J = 1)
    (inhabited : Nonempty I)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank site site 0 0 J J)
    (cup : cupI ∈ R.currentCodeMapBank Fin.elim0 word 0 0 emptyPacketChart pair)
    (cap : cupIᴴ ∈ R.currentCodeMapBank word Fin.elim0 0 0 pair emptyPacketChart)
    (conjugate : ∀ X, X ∈ bank → X.map (starRingEnd ℂ) ∈ bank)
    (finite : FiniteLinesAt R word word 0 0)
    (seed : ∃ A, SupportedAnchoredExpectation (I := I) R word 0 pair A) :
    ∃ E, SupportedAnchoredExpectation (I := I) R word 0 pair E ∧
      (∀ A, SupportedAnchoredExpectation (I := I) R word 0 pair A → E * A = E ∧ A * E = E) ∧
      ∃ D : SplitExpectationModel I E,
        (∀ a, D.multiplicity a = 1) ∧ (∀ a b, D.size a = D.size b) ∧ D.commutantChannel ∈ bank := by
  have := inhabited
  have pairIso := orderedProductChart_isometry J J iso iso
  obtain ⟨E, actual, common⟩ :=
    SupportedAnchoredExpectation.exists_common_at (by convert pairIso) inhabited finite seed
  obtain ⟨D⟩ : Nonempty (SplitExpectationModel I E) := by
    obtain ⟨Z, _, U, m, positive, read⟩ := actual.kraus
    have unit := actual.identity
    have adj := actual.hermitian
    have idem := actual.idempotent
    have trace : Eᴴ *ᵥ entries (1 : Matrix I I ℂ) = entries 1 :=
      (show Eᴴ = E from adj).symm ▸ unit
    rw [read] at unit adj idem trace ⊢
    exact exists_splitExpectationModel U positive unit trace adj idem
  obtain ⟨t, _, Q, _, qIdem, _, read, _⟩ := paidChoiExpectation_of_wireCup_at J iso wire cup cap finite
    actual.placed (expectation_kraus_at J actual) (expectation_nonzero_at J inhabited actual)
  have mate := transposeExpectation_of_conjugate J conjugate actual
  obtain ⟨u, uPos, Q', qAdj, qIdem', _, read', placed⟩ := paidChoiExpectation_of_wireCup_at J iso wire
    cup cap finite mate.placed (expectation_kraus_at J mate) (expectation_nonzero_at J inhabited mate)
  have code : Q' = D.commutantChannel :=
    D.commutantChannel_eq_of_transposedChoiProjection actual.hermitian Q' qAdj qIdem' (u : ℂ)
      (Complex.ofReal_ne_zero.mpr uPos.ne') read'
  rw [code] at placed
  have centre : D.centreChannel ∈ bank := by
    have paid := R.currentCodeMapBank_series (by convert pairIso) placed actual.placed
    rwa [D.mul_commutantChannel_eq_centreChannel] at paid
  have centreLive : D.centreChannel ≠ 0 := by
    intro zero
    have fixed := D.centreChannel_identity
    rw [zero, Matrix.zero_mulVec] at fixed
    obtain ⟨i⟩ := inhabited
    exact zero_ne_one (by
      simpa only [entries, Pi.zero_apply, Matrix.one_apply_eq] using congrFun fixed (i, i))
  have centreKraus : ∃ (Z : Type) (_ : Fintype Z) (U : Matrix (I × I) Z ℂ) (mass : ℕ),
      D.centreChannel = normalizedGramChannel U mass :=
    ⟨SplitBlockKrausLabels (fun a => D.size a * D.multiplicity a), inferInstance, _, 1, rfl⟩
  obtain ⟨v, _, Q'', _, centreIdem, _, centreRead, _⟩ :=
    paidChoiExpectation_of_wireCup_at J iso wire cup cap finite centre centreKraus centreLive
  have sizes (a b : Fin D.blockCount) :
      D.size a = D.size b ∧ D.multiplicity a = D.multiplicity b :=
    splitBlockSizeMultiplicity_equal D.size D.multiplicity D.size_pos D.multiplicity_pos
      ((D.size_div_multiplicity_eq_of_choiProjection Q qIdem (t : ℂ) read a).trans
        (D.size_div_multiplicity_eq_of_choiProjection Q qIdem (t : ℂ) read b).symm)
      ((D.size_mul_multiplicity_inv_of_centreChoi Q'' centreIdem (v : ℂ) centreRead a).trans
        (D.size_mul_multiplicity_inv_of_centreChoi Q'' centreIdem (v : ℂ) centreRead b).symm)
  obtain ⟨vacuum, one⟩ := D.exists_multiplicity_one_of_uniform inhabited actual.uniform
  exact ⟨E, actual, common, D, fun a => (sizes a vacuum).2.trans one, fun a b => (sizes a b).1,
    placed⟩

/-- **Theorem 13.6, the labels of a label wire closed under conjugation.** Let the label wire be
the range of a realisable projection on one leg of the degree class `0`, with an isometric chart
`J` given by its basis, whose cup `∑_a e_a ⊗ e_a` and the adjoint of the cup are realisable (as they
are for the equality structure of a label wire), and suppose the wire is closed under conjugation:
the entrywise conjugate of the matrix of every realisable map of `V ⊗ V` to itself is the matrix of
a realisable map. Suppose finitely many lines at the boundary of four legs of the wire, and that a
realisable expectation exists. Then there is a least realisable expectation `E`; it is equal to its
transpose; in split coordinates its range is a direct sum of full matrix algebras with multiplicity
one and one block size; the projection onto the commutant of its range is realisable; and exactly
one minimal projection of that commutant fixes the vector `1`, every other one killing it. -/
theorem exists_supportedFineUniformCode_labels_of_conjugate_at (iso : Jᴴ * J = 1)
    (inhabited : Nonempty I)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank site site 0 0 J J)
    (cup : cupI ∈ R.currentCodeMapBank Fin.elim0 word 0 0 emptyPacketChart pair)
    (cap : cupIᴴ ∈ R.currentCodeMapBank word Fin.elim0 0 0 pair emptyPacketChart)
    (conjugate : ∀ X, X ∈ bank → X.map (starRingEnd ℂ) ∈ bank)
    (finite : FiniteLinesAt R word word 0 0)
    (seed : ∃ A, SupportedAnchoredExpectation (I := I) R word 0 pair A) :
    ∃ E, SupportedAnchoredExpectation (I := I) R word 0 pair E ∧
      (∀ A, SupportedAnchoredExpectation (I := I) R word 0 pair A → E * A = E ∧ A * E = E) ∧
      Eᵀ = E ∧
      ∃ D : SplitExpectationModel I E,
        (∀ a, D.multiplicity a = 1) ∧ (∀ a b, D.size a = D.size b) ∧ D.commutantChannel ∈ bank ∧
        ∃! a₀ : Fin D.blockCount, ∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = a₀ then 1 else 0 := by
  obtain ⟨E, actual, common, D, one, size, placed⟩ :=
    exists_supportedFineUniformCode_of_conjugate_at J iso inhabited wire cup cap conjugate finite seed
  have realE := SupportedAnchoredExpectation.real_of_common_of_conjugate J conjugate actual
    (fun A hA => (common A hA).1)
  have transpose : Eᵀ = E := by
    ext i j
    calc Eᵀ i j = star (E i j) := by
          simpa only [Matrix.transpose_apply, Matrix.conjTranspose_apply] using
            (congrFun (congrFun actual.hermitian.eq j) i).symm
      _ = E i j := congrFun (congrFun realE i) j
  have := inhabited
  exact ⟨E, actual, common, transpose, D, one, size, placed,
    D.existsUnique_atom_fixing_ones actual.uniform⟩


end Labels

end SymPlGH.TwoSorted

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.Paper.LabelWirePasses SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.Paper.CableOfPassage SymPlGH.Evaluation.Frames
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker

section Passes

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {u : Fin b → Bool} {p : Fin b → R.PortCurrent}
  {A : NativePacketCut R P.field.complexEmbedding u p X} {side : Bool}
  {J : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ}

local notation "pair" => orderedProductChart J J
local notation "word" => neutralChannelWord side
local notation "site" => (fun _ : Fin 1 => side)
local notation "bank" => R.currentCodeMapBank word word 0 0 pair pair
local notation "cupI" => (coordinateCupColumn : Matrix (I × I) Unit ℂ)

/-- The transported projection of a realisable map has its powers on finitely many lines, when the
weighted matrix has finitely many lines at the boundary of four legs of the label wire. -/
theorem LabelPacketPassage.finitePowerRays_transportedProjection_at [Nonempty X]
    (W : LabelPacketPassage A side J) (Mi : BankAdjointData R) (iso : Jᴴ * J = 1)
    (finite : FiniteLinesAt R word word 0 0)
    {Q : Matrix (I × I) (I × I) ℂ} (placed : Q ∈ R.currentCodeMapBank word word 0 0 pair pair) :
    FinitePowerRays
      (transportedProjection ((successiveCablePassage W.operator W.operator).submatrix Prod.swap Prod.swap) Q) :=
  finitePowerRays_of_mem_currentCodeMapBank_at pair
    (by convert orderedProductChart_isometry J J iso iso) finite (W.transportedProjection_mem_bank Mi iso placed)

/-- **Corollary 13.8 for a label wire closed under conjugation.** Let the label wire `W` be the range
of a realisable projection on one leg of the degree class `0`, with an isometric chart `J` given by
its basis and a realisable cup, closed under conjugation, with finitely many lines at four legs, and
let `W` pass a packet `A` by a realisable passage `W.operator`. Then for the least expectation `E` of
Theorem 13.6, with its split model `D` and the atom `root` whose projection fixes `1`, the passage
applied to both factors of `W ⊗ W` restricts, through the atom chart, to a realisable passage `f` of
the label wire of `W` through the packet, and the basis vector of the label `root` passes unchanged.
The mirror data `Mi` make adjoints of realisable maps realisable. -/
theorem exists_labelCodePassage_of_conjugate_at [Nonempty X] (iso : Jᴴ * J = 1)
    (inhabited : Nonempty I)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank site site 0 0 J J)
    (cup : cupI ∈ R.currentCodeMapBank Fin.elim0 word 0 0 emptyPacketChart pair)
    (conjugate : ∀ Y, Y ∈ bank → Y.map (starRingEnd ℂ) ∈ bank)
    (finite : FiniteLinesAt R word word 0 0)
    (seed : ∃ A', SupportedAnchoredExpectation (I := I) R word 0 pair A')
    (Mi : BankAdjointData R) (W : LabelPacketPassage A side J) :
    ∃ E, SupportedAnchoredExpectation (I := I) R word 0 pair E ∧
      (∀ A', SupportedAnchoredExpectation (I := I) R word 0 pair A' → E * A' = E ∧ A' * E = E) ∧
      ∃ D : SplitExpectationModel I E, (∀ a, D.multiplicity a = 1) ∧
        (∀ a b, D.size a = D.size b) ∧ D.commutantChannel ∈ bank ∧
        ∃ root : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0) ∧
          let T := successiveCablePassage W.operator W.operator
          let f := restrictToAtoms D root T
          T * (D.uniformAtomChart root ⊗ₖ (1 : Matrix X X ℂ)) =
              ((1 : Matrix X X ℂ) ⊗ₖ D.uniformAtomChart root) * f ∧
            CheckerboardBlockProjections f ∧
            (∀ k, passageBlock f k root = if k = root then 1 else 0) ∧
            f ∈ R.currentCodeMapBank (Fin.append word u) (Fin.append u word) (Fin.append 0 p)
              (Fin.append p 0) (orderedProductChart (pair * D.uniformAtomChart root) A.chart)
              (orderedProductChart A.chart (pair * D.uniformAtomChart root)) := by
  have := inhabited
  have cap : cupIᴴ ∈ R.currentCodeMapBank word Fin.elim0 0 0 pair emptyPacketChart :=
    Mi.adjoint_mem cup
  obtain ⟨E, actual, common, transpose, D, one, size, placed, root, vac, _⟩ :=
    exists_supportedFineUniformCode_labels_of_conjugate_at J iso inhabited wire cup cap conjugate
      finite seed
  have uniform : ∀ a, D.size a = D.size root := fun a => size a root
  refine ⟨E, actual, common, D, one, size, placed, root, vac, ?_⟩
  intro T f
  set Q := D.commutantChannel
  have proj : IsOrthProjection Q := ⟨D.commutantChannel_idempotent.eq, D.commutantChannel_hermitian⟩
  have rays := W.finitePowerRays_transportedProjection_at Mi iso finite placed
  have hB := successiveCable_conj_projection (I := I) W.blocks proj (vector_identity_fixed D)
    (by exact rays)
  obtain ⟨conj, proj', _, traceEq⟩ := hB
  set Q' := transportedProjection (mirrorCable T) Q
  have bankQ' : Q' ∈ bank := W.transportedProjection_mem_bank Mi iso placed
  have choi := adjacentChoiOperator_four Q'
  obtain ⟨herm, idem, kraus, ident, unif⟩ :=
    SymPlGH.Paper.TransportedCommutant.transportedCommutant_expectation
      D one size W.blocks proj' conj actual.uniform _ choi
  have nI : Fintype.card I ≠ 0 := Fintype.card_ne_zero
  have nd : D.blockCount ≠ 0 := by
    intro z; exact (Fin.elim0 (z ▸ root))
  have turn : ∀ Y, Y ∈ bank → adjacentChoiOperator Y ∈ bank := fun Y hY =>
    adjacentChoi_mem_bank_of_wireCup J iso wire cup cap hY
  have member : adjacentChoiOperator (adjacentChoiOperator (adjacentChoiOperator Q')) ∈ bank :=
    turn _ (turn _ (turn _ bankQ'))
  have mem := ratio_smul_mem_bank member nI nd
  have anchored : SupportedAnchoredExpectation (I := I) R word 0 pair
      (((Fintype.card I : ℂ) / (D.blockCount : ℂ)) • adjacentChoiOperator
        (adjacentChoiOperator (adjacentChoiOperator Q'))) :=
    ⟨mem, herm, idem, kraus, ident, unif⟩
  have equal : Q' = Q := SymPlGH.Paper.TransportedCommutant.transportedCommutant_eq_of_absorbs
    D one size W.blocks proj' conj traceEq transpose _ choi (common _ anchored).1
  rw [equal] at conj
  obtain ⟨tB, blocks, rootRow⟩ :=
    labels_pass_of_transport D root one uniform W.operator W.blocks vac conj
  exact ⟨tB, blocks, rootRow, W.restrictToAtoms_mem_bank Mi iso D root one uniform placed⟩

end Passes

end SymPlGH.TwoSorted

namespace SymPlGH.TwoSorted.LabelWireRigidityCurrents.UnitaryPlacementAt

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.TwoSorted.LabelWireRigidity SymPlGH.TwoSorted.LabelWireRigidityCurrents
open scoped Matrix Classical Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool} {κA : Fin a → R.PortCurrent}
  {κ : Fin b → R.PortCurrent}
  {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ}

/-- **Lemma 13.12 (rigidity)**, with the label wire `A` given by its realisable cup, its realisable
identity and the realisable projection `cp cp^*` onto the span of the vectors `e_a ⊗ e_a`, and the
label wire `B` at any currents `κ` by its copying tensor and its vector `1`. If the weighted matrix
has finitely many lines at the boundary of four legs of `A`, two in and two out, two realisable passages of `A` through `B`
that carry both vectors `1` across and agree at one vector `e_{α(b)} ⊗ e_b` for each label `b` of
`B` are equal. -/
theorem eq_of_labelWireAnchors_cup_at [Nonempty A] [Nonempty B]
    (X Y : UnitaryPlacementAt R embed u v κA κ J K)
    (jIso : Jᴴ * J = 1) (kIso : Kᴴ * K = 1)
    (cupA : (coordinateCupColumn : Matrix (A × A) Unit ℂ) ∈
      PlacedAt R embed (Fin.elim0 : Fin 0 → Bool) (Fin.append u u) 0 (Fin.append κA κA)
        emptyPacketChart (orderedProductChart J J))
    (wireA : (1 : Matrix A A ℂ) ∈ PlacedAt R embed u u κA κA J J)
    (proj : coordinateCopy (C := A) * (coordinateCopy (C := A))ᴴ ∈
      PlacedAt R embed (Fin.append u u) (Fin.append u u) (Fin.append κA κA) (Fin.append κA κA)
        (orderedProductChart J J) (orderedProductChart J J))
    (copyB : MarkedRectangularOperator R v (Fin.append v v) κ (Fin.append κ κ))
    (cB : P.field.K) (cBLive : cB ≠ 0)
    (copyBRead : copyB.table.map embed = embed cB •
      (orderedProductChart K K * (coordinateCopy (C := B)) * Kᴴ))
    (onesB : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) v 0 κ)
    (oB : P.field.K) (oBLive : oB ≠ 0)
    (onesBRead : onesB.table.map embed = embed oB • (K * onesColumn B * emptyPacketChartᴴ))
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (M.period - 1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (M.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m x, embed (P.rightFields.get (M.rightLabel m) x) =
      star (embed (P.rightFields.get m x)))
    (finite : FiniteLinesAt R (Fin.append u u) (Fin.append u u) (Fin.append κA κA) (Fin.append κA κA))
    (anchor : B → A)
    (agree : ∀ b₀, X.exchange *ᵥ Pi.single (anchor b₀,b₀) 1 =
      Y.exchange *ᵥ Pi.single (anchor b₀,b₀) 1) :
    X.exchange = Y.exchange ∧ Y.scale • X.placement.table = X.scale • Y.placement.table := by
  let T := Y.exchangeᴴ * X.exchange
  let JK := orderedProductChart J K
  let KJ := orderedProductChart K J
  have adj := @placedAt_adjoint l r P R embed M conj compatible edge left right
  have jjIso := orderedProductChart_isometry J J jIso jIso
  have kkIso := orderedProductChart_isometry K K kIso kIso
  have jkIso : JKᴴ * JK = 1 := orderedProductChart_isometry J K jIso kIso
  have kjIso : KJᴴ * KJ = 1 := orderedProductChart_isometry K J kIso jIso
  have xMem : X.exchange ∈ PlacedAt R embed (Fin.append u v) (Fin.append v u) (Fin.append κA κ)
      (Fin.append κ κA) JK KJ := ⟨X.placement, X.scale, X.scaleLive, X.read⟩
  have yMem : Y.exchange ∈ PlacedAt R embed (Fin.append u v) (Fin.append v u) (Fin.append κA κ)
      (Fin.append κ κA) JK KJ := ⟨Y.placement, Y.scale, Y.scaleLive, Y.read⟩
  have tMem : T ∈ PlacedAt R embed (Fin.append u v) (Fin.append u v) (Fin.append κA κ)
      (Fin.append κA κ) JK JK := placedAt_series kjIso xMem (adj yMem)
  have copyB' : coordinateCopy (C := B) ∈ PlacedAt R embed v (Fin.append v v) κ (Fin.append κ κ) K
      (orderedProductChart K K) := ⟨copyB, cB, cBLive, copyBRead⟩
  have onesB' : onesColumn B ∈ PlacedAt R embed (Fin.elim0 : Fin 0 → Bool) v 0 κ emptyPacketChart K :=
    ⟨onesB, oB, oBLive, onesBRead⟩
  have cupB : (coordinateCupColumn : Matrix (B × B) Unit ℂ) ∈
      PlacedAt R embed (Fin.elim0 : Fin 0 → Bool) (Fin.append v v) 0 (Fin.append κ κ) emptyPacketChart
        (orderedProductChart K K) := by
    have h := placedAt_series kIso onesB' copyB'
    rwa [copy_mul_ones] at h
  have wireB : (1 : Matrix B B ℂ) ∈ PlacedAt R embed v v κ κ K K := by
    have h := placedAt_series kkIso copyB' (adj copyB')
    rwa [copy_adjoint_mul_copy] at h
  have capB := adj cupB
  have s1 := placedAt_recast (placedAt_parallel cupA wireB) (Nat.zero_add b).symm
    (Nat.add_assoc a a b).symm (append_nil_left _ v) (append_assoc_cast u u v)
    (append_nil_left _ κ) (append_assoc_cast κA κA κ)
    (Equiv.uniqueProd B Unit).symm (Equiv.prodAssoc A A B).symm (chart_append_emptyLeft K)
    (orderedProductChart_assocRight J J K)
  have s2 := placedAt_parallel s1 wireB
  have mid := placedAt_parallel (placedAt_parallel wireA tMem) wireB
  have s3 := placedAt_series (orderedProductChart_isometry _ K
    (orderedProductChart_isometry J _ jIso jkIso) kIso) s2 mid
  have s3' := placedAt_recast s3 rfl (Nat.add_assoc a (a + b) b).symm rfl
    (append_assoc_cast u (Fin.append u v) v) rfl (append_assoc_cast _ _ _)
    (Equiv.refl _) (Equiv.prodAssoc A (A × B) B).symm
    (by ext x i; rfl) (orderedProductChart_assocRight J JK K)
  have y1 := placedAt_recast (placedAt_parallel wireA capB) (Nat.add_assoc a b b) rfl
    (append_assoc_cast' u v v) (append_nil_right u _) (append_assoc_cast' _ _ _)
    (append_nil_right _ _) (Equiv.prodAssoc A B B)
    (Equiv.prodUnique A Unit).symm (orderedProductChart_assocLeft J K K) (chart_append_emptyRight J)
  have fin := placedAt_parallel wireA y1
  have vMem : cupSandwich T ∈ PlacedAt R embed (Fin.append v v) (Fin.append u u) (Fin.append κ κ)
      (Fin.append κA κA) (orderedProductChart K K) (orderedProductChart J J) :=
    placedAt_series (orderedProductChart_isometry J _ jIso
      (orderedProductChart_isometry JK K jkIso kIso)) s3' fin
  let V := cupSandwich T
  let δ := coordinateCopy (C := A)
  have gram : V * Vᴴ ∈ PlacedAt R embed (Fin.append u u) (Fin.append u u) (Fin.append κA κA)
      (Fin.append κA κA) (orderedProductChart J J) (orderedProductChart J J) :=
    placedAt_series kkIso (adj vMem) vMem
  have sandwich : V * Vᴴ * (δ * δᴴ) * (V * Vᴴ) ∈ PlacedAt R embed (Fin.append u u) (Fin.append u u)
      (Fin.append κA κA) (Fin.append κA κA) (orderedProductChart J J) (orderedProductChart J J) := by
    have h := placedAt_series jjIso (placedAt_series jjIso gram proj) gram
    rwa [← Matrix.mul_assoc] at h
  have finiteGram := placedAt_finite_at jjIso gram finite
  have finiteCopy := placedAt_finite_at jjIso sandwich finite
  have units := residual_units_of X.exchange Y.exchange X.units Y.units Y.iso
  have idSpan : ∃ w, V *ᵥ w = fun p => if p.1 = p.2 then 1 else 0 := by
    let b₀ := Classical.choice ‹Nonempty B›
    refine ⟨fun p => if p.2 = b₀ then 1 else 0, ?_⟩
    funext ⟨x,y⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, V,
      cupSandwich_apply]
    rw [Finset.sum_comm, Finset.sum_eq_single b₀]
    · simpa [eq_comm] using units.2 y b₀ x
    · intro j _ off
      simp [off]
    · simp
  have rows (k : B × B) (i j : A) : (∑ a, V (a,i) k) = ∑ a, V (a,j) k := by
    obtain ⟨k₁, k₂⟩ := k
    simp only [V, cupSandwich_apply]
    exact (units.1 i k₂ k₁).trans (units.1 j k₂ k₁).symm
  have diag := cofacialCoefficient_diagonal_constant V idSpan rows finiteGram finiteCopy
  have tIso : Tᴴ * T = 1 := by
    change (Y.exchangeᴴ * X.exchange)ᴴ * (Y.exchangeᴴ * X.exchange) = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc X.exchangeᴴ,
      ← Matrix.mul_assoc Y.exchange, Y.coiso, Matrix.one_mul, X.iso]
  have fixed (b₀ : B) : T (anchor b₀,b₀) (anchor b₀,b₀) = 1 := by
    have h : T *ᵥ Pi.single (anchor b₀,b₀) 1 = Pi.single (anchor b₀,b₀) 1 := by
      change (Y.exchangeᴴ * X.exchange) *ᵥ _ = _
      rw [← Matrix.mulVec_mulVec, agree b₀, Matrix.mulVec_mulVec, Y.iso, Matrix.one_mulVec]
    rw [Matrix.mulVec_single] at h
    simpa using congrFun h (anchor b₀,b₀)
  have one : T = 1 := eq_one_of_isometry_of_diagonal_one T tIso (fun p => by
    rcases p with ⟨a₀,b₀⟩
    have h := diag (b₀,b₀) a₀ (anchor b₀)
    simp only [V, cupSandwich_apply] at h
    exact h.trans (fixed b₀))
  have equal : X.exchange = Y.exchange := by
    have h := congrArg (Y.exchange * ·) one
    change Y.exchange * (Y.exchangeᴴ * X.exchange) = Y.exchange * 1 at h
    rwa [← Matrix.mul_assoc Y.exchange, Y.coiso, Matrix.one_mul, Matrix.mul_one] at h
  refine ⟨equal, ?_⟩
  ext o' i
  apply embed.injective
  have xRead := congrFun (congrFun X.read o') i
  have yRead := congrFun (congrFun Y.read o') i
  change embed (X.placement.table o' i) =
    embed X.scale * (KJ * X.exchange * JKᴴ) o' i at xRead
  change embed (Y.placement.table o' i) =
    embed Y.scale * (KJ * Y.exchange * JKᴴ) o' i at yRead
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul, xRead, yRead, equal]
  ring

/-- **The uniqueness clause of Corollary 13.8**, from Lemma 13.12 with the wire `A` given by its
cup, its identity and `cp cp^*`: two realisable passages of `A` through the label wire `B` for which
the basis vector `e_root` of one label of `A` passes unchanged are equal. -/
theorem eq_of_root_passes_cup_at [Nonempty A] [Nonempty B]
    (X Y : UnitaryPlacementAt R embed u v κA κ J K)
    (jIso : Jᴴ * J = 1) (kIso : Kᴴ * K = 1)
    (cupA : (coordinateCupColumn : Matrix (A × A) Unit ℂ) ∈
      PlacedAt R embed (Fin.elim0 : Fin 0 → Bool) (Fin.append u u) 0 (Fin.append κA κA)
        emptyPacketChart (orderedProductChart J J))
    (wireA : (1 : Matrix A A ℂ) ∈ PlacedAt R embed u u κA κA J J)
    (proj : coordinateCopy (C := A) * (coordinateCopy (C := A))ᴴ ∈
      PlacedAt R embed (Fin.append u u) (Fin.append u u) (Fin.append κA κA) (Fin.append κA κA)
        (orderedProductChart J J) (orderedProductChart J J))
    (copyB : MarkedRectangularOperator R v (Fin.append v v) κ (Fin.append κ κ))
    (cB : P.field.K) (cBLive : cB ≠ 0)
    (copyBRead : copyB.table.map embed = embed cB •
      (orderedProductChart K K * (coordinateCopy (C := B)) * Kᴴ))
    (onesB : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) v 0 κ)
    (oB : P.field.K) (oBLive : oB ≠ 0)
    (onesBRead : onesB.table.map embed = embed oB • (K * onesColumn B * emptyPacketChartᴴ))
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (M.period - 1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (M.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m x, embed (P.rightFields.get (M.rightLabel m) x) =
      star (embed (P.rightFields.get m x)))
    (finite : FiniteLinesAt R (Fin.append u u) (Fin.append u u) (Fin.append κA κA) (Fin.append κA κA))
    (root : A)
    (xRoot : ∀ b₀, X.exchange *ᵥ Pi.single (root, b₀) 1 = Pi.single (b₀, root) 1)
    (yRoot : ∀ b₀, Y.exchange *ᵥ Pi.single (root, b₀) 1 = Pi.single (b₀, root) 1) :
    X.exchange = Y.exchange ∧ Y.scale • X.placement.table = X.scale • Y.placement.table :=
  X.eq_of_labelWireAnchors_cup_at Y jIso kIso cupA wireA proj copyB cB cBLive copyBRead onesB oB oBLive
    onesBRead M conj compatible edge left right finite (fun _ => root)
    fun b₀ => (xRoot b₀).trans (yRoot b₀).symm

end SymPlGH.TwoSorted.LabelWireRigidityCurrents.UnitaryPlacementAt
