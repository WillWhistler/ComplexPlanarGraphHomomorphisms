module

public import SymPlGH.Paper.Section15PiecesT2_1572DualWordTransport
public import SymPlGH.Paper.Section15PiecesT2_1572DualCount
public import SymPlGH.Paper.Section15PiecesMirror

/-!
# Lemma 15.75 (T2b): the counting — the transport through every piece is onto

The atoms of `𝒞` (the cuts under `1`) and the pieces form a balanced graph: an edge `i → j` for the label `x` when
`iG_x = G_x j ≠ 0`; each label gives at most one edge out of and into an atom, and an atom has as many labels with an
edge out as with an edge in (Lemma 15.72, the two closures of Step 6, `mirror_degree`). The transport through a piece
at the lifts of words is injective along every edge, so by `bijective_of_balanced` it is onto.

* `atom_edge_back`, `atom_edge_fwd`: every nonzero right cut, and every nonzero left cut, of a piece at an atom is an edge;
* `atom_edge_unique_right`, `atom_edge_unique_left`: an edge is determined by its label and either end;
* `onePieceW_onto`: **the transport through a piece at the lifts of words is onto** at every edge.

Paper: Lemma 15.75 (T2b); Lemma 15.72 (the counting); Step 6.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)


set_option quotPrecheck false in
set_option hygiene false in
local notation "GX" => fun (x : Cs.X pieceSort) => pieceProj M xfer roots conj keep positive d lxfer hpc R x

set_option quotPrecheck false in
set_option hygiene false in
local notation "LCx" => leftCut M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "RCx" => rightCut M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "AtCx" => fun (O : OuterOpening (shoreFamily M)) =>
  IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O
    (frobRegAlg R).unit

section Edges

variable (O : OuterOpening (shoreFamily M))

/-- **Every nonzero right cut of a piece at an atom is an edge** (the counting, `mirror_of_equal_counts`). -/
theorem atom_edge_back
    (hlr : ∀ x, LeftRightAt M xfer roots conj keep positive d lxfer hpc R O x)
    (hr : ∀ x, InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O
      (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)))
    (hle : ∀ i, AtCx O i → ∀ x, LCx i (GX x) ≠ 0 →
      regAlgProd (frobRegAlg R) i (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = i)
    (hc : ∀ i, AtCx O i → Nat.card {x // LCx i (GX x) ≠ 0} = Nat.card {x // RCx i (GX x) ≠ 0})
    (x : Cs.X pieceSort) {j : Fin k → ℂ} (hj : AtCx O j) (hn : RCx j (GX x) ≠ 0) :
    ∃ i, AtCx O i ∧ LCx i (GX x) = RCx j (GX x) := by
  obtain ⟨T, hT, hs, ho⟩ := mirror_partition M xfer roots conj keep positive d lxfer hpc R O
  let A := fun (x : Cs.X pieceSort) (i : ↥T) => LCx i.val (GX x)
  let B := fun (x : Cs.X pieceSort) (i : ↥T) => RCx i.val (GX x)
  have atT (i : ↥T) : AtCx O i.val := (hT _).mp i.property
  have hi (x) (i : ↥T) : A x i * A x i = A x i := by
    have ha := atT i
    exact leftCut_pieceProj_idem M xfer roots conj keep positive d lxfer hpc R ⟨ha.1.1, ha.2.2.1, ha.2.1⟩ x
  have hab (x) (i j : ↥T) : A x i * B x j = 0 ∨ A x i * B x j = B x j :=
    mirror_left_block M xfer roots conj keep positive d lxfer hpc R O x (hlr x) (hr x) (atT i) (atT j) (hle _ (atT i) x)
  obtain ⟨i, hi'⟩ := mirror_of_equal_counts A B hi ho hs hab (fun i => hc _ (atT i)) x ⟨j, (hT j).mpr hj⟩ hn
  exact ⟨i.val, atT i, hi'⟩

/-- The atoms of `𝒞` are orthogonal. -/
theorem atom_orth {i j : Fin k → ℂ} (hi : AtCx O i) (hj : AtCx O j) (hij : i ≠ j) : regAlgProd (frobRegAlg R) i j = 0 := by
  have hu := (inNumberedC_algebra M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O).1
  have hp := isRegCentralProj_unit (frobRegAlg_mul_unit R)
  obtain ⟨S, hS, -, horth, -⟩ := numbered_cuts_under M xfer roots conj keep positive d lxfer
    (partCFamily M xfer roots conj keep positive d hpc) R O hu hp.2.2 hp.2.1
  exact horth i ((hS i).2 hi) j ((hS j).2 hj) hij

theorem leftCut_mul_leftCut_of_atoms (x : Cs.X pieceSort) {i j : Fin k → ℂ} (hi : AtCx O i) (hj : AtCx O j) (hij : i ≠ j) :
    LCx i (GX x) * LCx j (GX x) = 0 := by
  unfold leftCut
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (GX x), ← numLeft_pieceProj_comm, Matrix.mul_assoc, pieceProj_idem,
    ← Matrix.mul_assoc, ← numLeft_prod, atom_orth M xfer roots conj keep positive d lxfer hpc R O hi hj hij, numLeft_zero,
    Matrix.zero_mul]

theorem rightCut_mul_rightCut_of_atoms (x : Cs.X pieceSort) {i j : Fin k → ℂ} (hi : AtCx O i) (hj : AtCx O j) (hij : i ≠ j) :
    RCx i (GX x) * RCx j (GX x) = 0 := by
  unfold rightCut
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (GX x), ← pieceProj_numRight_comm, Matrix.mul_assoc, ← numRight_prod,
    atom_orth M xfer roots conj keep positive d lxfer hpc R O hj hi (Ne.symm hij), numRight_zero, Matrix.mul_zero,
    Matrix.mul_zero]

/-- An edge is determined by its label and its start. -/
theorem atom_edge_unique_right (x : Cs.X pieceSort) {i j j' : Fin k → ℂ} (hj : AtCx O j) (hj' : AtCx O j')
    (h1 : LCx i (GX x) = RCx j (GX x)) (h2 : LCx i (GX x) = RCx j' (GX x)) (hn : LCx i (GX x) ≠ 0) : j = j' := by
  by_contra hjj
  apply hn
  have hjc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R j := ⟨hj.1.1, hj.2.2.1, hj.2.1⟩
  have hidem : RCx j (GX x) * RCx j (GX x) = RCx j (GX x) := by
    unfold rightCut
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (GX x), ← pieceProj_numRight_comm, Matrix.mul_assoc, ← numRight_prod,
      hjc.2.1, ← Matrix.mul_assoc, pieceProj_idem]
  calc LCx i (GX x) = RCx j (GX x) := h1
    _ = RCx j (GX x) * RCx j (GX x) := hidem.symm
    _ = RCx j (GX x) * RCx j' (GX x) := congrArg (RCx j (GX x) * ·) (h1.symm.trans h2)
    _ = 0 := rightCut_mul_rightCut_of_atoms M xfer roots conj keep positive d lxfer hpc R O x hj hj' hjj

/-- An edge is determined by its label and its end. -/
theorem atom_edge_unique_left (x : Cs.X pieceSort) {i i' j : Fin k → ℂ} (hi : AtCx O i) (hi' : AtCx O i')
    (h1 : LCx i (GX x) = RCx j (GX x)) (h2 : LCx i' (GX x) = RCx j (GX x)) (hn : RCx j (GX x) ≠ 0) : i = i' := by
  by_contra hii
  apply hn
  have hic : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R i := ⟨hi.1.1, hi.2.2.1, hi.2.1⟩
  have hidem := leftCut_pieceProj_idem M xfer roots conj keep positive d lxfer hpc R hic x
  calc RCx j (GX x) = LCx i (GX x) := h1.symm
    _ = LCx i (GX x) * LCx i (GX x) := hidem.symm
    _ = LCx i (GX x) * LCx i' (GX x) := congrArg (LCx i (GX x) * ·) (h1.trans h2.symm)
    _ = 0 := leftCut_mul_leftCut_of_atoms M xfer roots conj keep positive d lxfer hpc R O x hi hi' hii

/-- **Every nonzero left cut of a piece at an atom is an edge**: the left block of the atom is one right block. -/
theorem atom_edge_fwd
    (hlr : ∀ x, LeftRightAt M xfer roots conj keep positive d lxfer hpc R O x)
    (hr : ∀ x, InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O
      (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)))
    (hle : ∀ i, AtCx O i → ∀ x, LCx i (GX x) ≠ 0 →
      regAlgProd (frobRegAlg R) i (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = i)
    (hc : ∀ i, AtCx O i → Nat.card {x // LCx i (GX x) ≠ 0} = Nat.card {x // RCx i (GX x) ≠ 0})
    (x : Cs.X pieceSort) {i : Fin k → ℂ} (hi : AtCx O i) (hn : LCx i (GX x) ≠ 0) :
    ∃ j, AtCx O j ∧ LCx i (GX x) = RCx j (GX x) := by
  have hu := (inNumberedC_algebra M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O).1
  have hp := isRegCentralProj_unit (frobRegAlg_mul_unit R)
  obtain ⟨S, hS, hsum, -, -⟩ := numbered_cuts_under M xfer roots conj keep positive d lxfer
    (partCFamily M xfer roots conj keep positive d hpc) R O hu hp.2.2 hp.2.1
  have hG : (GX x) = ∑ j ∈ S, RCx j (GX x) := by
    have e1 : ∑ j ∈ S, RCx j (GX x) = (GX x) * rightActLin M xfer roots conj keep positive d lxfer hpc R (∑ j ∈ S, j) := by
      rw [map_sum, Matrix.mul_sum]; rfl
    rw [e1, ← hsum]
    change _ = (GX x) * numRight M xfer roots conj keep positive d lxfer hpc R (frobRegAlg R).unit
    rw [numRight_unit, Matrix.mul_one]
  have hLG : LCx i (GX x) = LCx i (GX x) * (GX x) := by
    unfold leftCut; rw [Matrix.mul_assoc, pieceProj_idem]
  have hsplit : LCx i (GX x) = ∑ j ∈ S, LCx i (GX x) * RCx j (GX x) := by
    calc LCx i (GX x) = LCx i (GX x) * (GX x) := hLG
      _ = LCx i (GX x) * ∑ j ∈ S, RCx j (GX x) := congrArg (LCx i (GX x) * ·) hG
      _ = _ := Matrix.mul_sum _ _ _
  have hn' : (∑ j ∈ S, LCx i (GX x) * RCx j (GX x)) ≠ 0 := by rw [← hsplit]; exact hn
  obtain ⟨j, hjS, hj0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn'
  have hj := (hS j).1 hjS
  have hblock := (mirror_left_block M xfer roots conj keep positive d lxfer hpc R O x (hlr x) (hr x) hi hj
    (hle i hi x)).resolve_left hj0
  have hjn : RCx j (GX x) ≠ 0 := by rw [← hblock]; exact hj0
  obtain ⟨i', hi', he⟩ := atom_edge_back M xfer roots conj keep positive d lxfer hpc R O hlr hr hle hc x hj hjn
  refine ⟨j, hj, ?_⟩
  by_cases hii : i = i'
  · subst hii; exact he
  · exfalso
    apply hjn
    rw [← hblock, ← he, leftCut_mul_leftCut_of_atoms M xfer roots conj keep positive d lxfer hpc R O x hi hi' hii]

end Edges

/-! ### The counting at the lifts of words -/

section CountW

variable (O : OuterOpening (shoreFamily M)) (B B' : List (LiftObj M xfer roots conj keep positive d hpc))

/-- **The transport through a piece at the lifts of words is onto at every edge** (Lemma 15.75 (T2b), (v); the
counting): each piece gives an injective linear map of the calculus along each of its edges between the atoms of `𝒞`,
the graph of the edges is balanced, so every such map is a bijection. -/
theorem onePieceW_onto
    (hlr : ∀ x, LeftRightAt M xfer roots conj keep positive d lxfer hpc R O x)
    (hr : ∀ x, InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O
      (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)))
    (hle : ∀ i, AtCx O i → ∀ x, LCx i (GX x) ≠ 0 →
      regAlgProd (frobRegAlg R) i (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = i)
    (hsp : ∀ j, AtCx O j → ∀ x, RCx j (GX x) ≠ 0 →
      regAlgProd (frobRegAlg R) j (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = j)
    (hc : ∀ i, AtCx O i → Nat.card {x // LCx i (GX x) ≠ 0} = Nat.card {x // RCx i (GX x) ≠ 0})
    (hone : ∀ (x : Cs.X pieceSort) (i j : Fin k → ℂ), AtCx O i → AtCx O j → LCx i (GX x) = RCx j (GX x) →
      OnePieceWordTransport M xfer roots conj keep positive d lxfer hpc hper R x B B' i) :
    ∀ (x : Cs.X pieceSort) (e e' : Fin k → ℂ), AtCx O e → AtCx O e' →
      InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O e →
      regAlgProd (frobRegAlg R) e (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = e →
      regAlgProd (frobRegAlg R) e' (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = e' →
      LCx e (GX x) = RCx e' (GX x) →
      ∀ h₁ ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R B B' e',
        ∃ h ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R B B' e,
          OneRelW M xfer roots conj keep positive d lxfer hpc R x B B' e h h₁ := by
  classical
  intro x e e' hA hA' hC hle₀ hsp₀ hcut h₁ hh₁
  have hec : ∀ {z}, AtCx O z → IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R z :=
    fun hz => ⟨hz.1.1, hz.2.2.1, hz.2.1⟩
  by_cases hz : LCx e (GX x) = 0
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    unfold OneRelW
    have hP := wordPiecePass_mul_cut M xfer roots conj keep positive d lxfer hpc R x B hcut
    have h0 : (pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ
        (1 : Matrix (wordL M xfer roots conj keep positive d hpc B) (wordL M xfer roots conj keep positive d hpc B) ℂ)) *
        ((numRight M xfer roots conj keep positive d lxfer hpc R e' ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B)
          (wordL M xfer roots conj keep positive d hpc B) ℂ)) *
          datumPiecePass (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B) x) = 0 := by
      rw [← Matrix.mul_assoc, kronOne_mul_kronOne,
        show pieceProj M xfer roots conj keep positive d lxfer hpc R x * numRight M xfer roots conj keep positive d lxfer hpc R e' =
          RCx e' (GX x) from rfl, ← hcut, hz, Matrix.zero_kronecker, Matrix.zero_mul]
    rw [Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc, hP]
    simp only [Matrix.mul_assoc]
    rw [h0, Matrix.mul_zero]
  have hu := (inNumberedC_algebra M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O).1
  have hp := isRegCentralProj_unit (frobRegAlg_mul_unit R)
  obtain ⟨S, hS, -, -, -⟩ := numbered_cuts_under M xfer roots conj keep positive d lxfer
    (partCFamily M xfer roots conj keep positive d hpc) R O hu hp.2.2 hp.2.1
  let E : Cs.X pieceSort → ↥S → ↥S → Prop := fun y i j => LCx i.val (GX y) = RCx j.val (GX y) ∧ LCx i.val (GX y) ≠ 0
  have atS : ∀ (i : ↥S), AtCx O i.val := fun i => (hS _).1 i.property
  have hf : ∀ y i j j', E y i j → E y i j' → j = j' := fun y i j j' h1 h2 =>
    Subtype.ext (atom_edge_unique_right M xfer roots conj keep positive d lxfer hpc R O y (atS j) (atS j') h1.1 h2.1 h1.2)
  have hg : ∀ y i i' j, E y i j → E y i' j → i = i' := fun y i i' j h1 h2 =>
    Subtype.ext (atom_edge_unique_left M xfer roots conj keep positive d lxfer hpc R O y (atS i) (atS i') h1.1 h2.1
      (h1.1 ▸ h1.2))
  have hdeg : ∀ a, Nat.card {y // ∃ j, E y a j} = Nat.card {y // ∃ i, E y i a} := by
    intro a
    have e1 : Nat.card {y // ∃ j, E y a j} = Nat.card {y // LCx a.val (GX y) ≠ 0} := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun y => ⟨fun ⟨j, hj⟩ => hj.2, fun hn => ?_⟩)
      obtain ⟨j, hj, hjeq⟩ := atom_edge_fwd M xfer roots conj keep positive d lxfer hpc R O hlr hr hle hc y (atS a) hn
      exact ⟨⟨j, (hS j).2 hj⟩, hjeq, hn⟩
    have e2 : Nat.card {y // ∃ i, E y i a} = Nat.card {y // RCx a.val (GX y) ≠ 0} := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun y => ⟨fun ⟨i, hi⟩ => hi.1 ▸ hi.2, fun hn => ?_⟩)
      obtain ⟨i, hi, hieq⟩ := atom_edge_back M xfer roots conj keep positive d lxfer hpc R O hlr hr hle hc y (atS a) hn
      exact ⟨⟨i, (hS i).2 hi⟩, hieq, hieq ▸ hn⟩
    rw [e1, e2, hc _ (atS a)]
  have hdata : ∀ y (i j : ↥S), E y i j →
      Function.Injective (tpGraphWFst M xfer roots conj keep positive d lxfer hpc hper R y B B' i.val j.val) ∧
      Function.Surjective (tpGraphWFst M xfer roots conj keep positive d lxfer hpc hper R y B B' i.val j.val) ∧
      Function.Injective (tpGraphWSnd M xfer roots conj keep positive d lxfer hpc hper R y B B' i.val j.val) := by
    intro y i j hE
    have hjn : RCx j.val (GX y) ≠ 0 := hE.1 ▸ hE.2
    exact ⟨tpGraphWFst_injective M xfer roots conj keep positive d lxfer hpc hper R (hec (atS j))
        (hsp _ (atS j) y hjn) hE.1, tpGraphWFst_surjective M xfer roots conj keep positive d lxfer hpc hper R
        (hec (atS i)) (hec (atS j)) hE.1 (hone y _ _ (atS i) (atS j) hE.1),
      tpGraphWSnd_injective M xfer roots conj keep positive d lxfer hpc hper R (O := O) (hec (atS i)) (atS i).1
        (hle _ (atS i) y hE.2) (hec (atS j)) (hsp _ (atS j) y hjn) hE.1⟩
  let V : ↥S → Type := fun a => calcW M xfer roots conj keep positive d lxfer hpc hper R B B' a.val
  let t : ∀ y i j, E y i j → V i →ₗ[ℂ] V j := fun y i j hE =>
    (tpGraphWSnd M xfer roots conj keep positive d lxfer hpc hper R y B B' i.val j.val).comp
      (LinearEquiv.ofBijective _ ⟨(hdata y i j hE).1, (hdata y i j hE).2.1⟩).symm.toLinearMap
  have hinj : ∀ y i j hE, Function.Injective (t y i j hE) := fun y i j hE =>
    (hdata y i j hE).2.2.comp (LinearEquiv.injective _)
  have hbij := bijective_of_balanced E hf hg hdeg V t hinj
  have heS : e ∈ S := (hS e).2 hA
  have he'S : e' ∈ S := (hS e').2 hA'
  have hE : E x ⟨e, heS⟩ ⟨e', he'S⟩ := ⟨hcut, hz⟩
  obtain ⟨v, hv⟩ := (hbij x _ _ hE).2 ⟨h₁, hh₁⟩
  set γ := (LinearEquiv.ofBijective _ ⟨(hdata x _ _ hE).1, (hdata x _ _ hE).2.1⟩).symm v with hγ
  have hfst : (tpGraphWFst M xfer roots conj keep positive d lxfer hpc hper R x B B' e e') γ = v :=
    (LinearEquiv.ofBijective _ ⟨(hdata x _ _ hE).1, (hdata x _ _ hE).2.1⟩).apply_symm_apply v
  have hsnd : (tpGraphWSnd M xfer roots conj keep positive d lxfer hpc hper R x B B' e e') γ = ⟨h₁, hh₁⟩ := hv
  refine ⟨v.1, v.2, ?_⟩
  have hrel := γ.2
  have e1 : γ.1.1.1 = v.1 := congrArg Subtype.val hfst
  have e2 : γ.1.2.1 = h₁ := congrArg Subtype.val hsnd
  change OneRelW M xfer roots conj keep positive d lxfer hpc R x B B' e γ.1.1.1 γ.1.2.1 at hrel
  rw [e1, e2] at hrel
  exact hrel

/-- **The counting from the two closures of Step 6** (Lemma 15.75 (T2b)): from (15.leftright) at every piece and
the two closures of every piece with one constant `d ≠ 0`, the transport through every piece at the lifts of words is
onto at every edge between atoms of `𝒞`, given the transport through the piece (`hone`). -/
theorem onePieceW_onto_of_closures
    (hlr : ∀ x, LeftRightAt M xfer roots conj keep positive d lxfer hpc R O x)
    (dd : ℂ) (hdd : dd ≠ 0)
    (hR : ∀ x, SymPlGH.Evaluation.Odd.Codes.ptrR (GX x) =
      dd • leftMulR (frobRegAlg R) (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)))
    (hL : ∀ x, SymPlGH.Evaluation.Odd.Codes.ptrL (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) *
        GX x * (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ) =
      dd • leftMulR (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)))
    (hone : ∀ (x : Cs.X pieceSort) (i j : Fin k → ℂ), AtCx O i → AtCx O j → LCx i (GX x) = RCx j (GX x) →
      OnePieceWordTransport M xfer roots conj keep positive d lxfer hpc hper R x B B' i) :
    ∀ (x : Cs.X pieceSort) (e e' : Fin k → ℂ), AtCx O e → AtCx O e' →
      InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O e →
      regAlgProd (frobRegAlg R) e (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = e →
      regAlgProd (frobRegAlg R) e' (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = e' →
      LCx e (GX x) = RCx e' (GX x) →
      ∀ h₁ ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R B B' e',
        ∃ h ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R B B' e,
          OneRelW M xfer roots conj keep positive d lxfer hpc R x B B' e h h₁ := by
  have hreal : ∀ z, RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R z →
      InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O z :=
    fun z hz => realisableCentralProj_inNumberedC_of_nonempty M xfer roots conj keep positive d lxfer hpc hper
      ⟨Sum.inr (Sum.inl ()), partCFamily_bundle_nonempty M xfer roots conj keep positive d hpc _⟩ R O hz
  have hlc := fun x => hreal _ (leftEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x)
  have hrc := fun x => hreal _ (rightEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x)
  have hs := mirror_totals M xfer roots conj keep positive d lxfer hpc R dd hdd hR hL
  refine onePieceW_onto M xfer roots conj keep positive d lxfer hpc hper R O B B' hlr hrc ?_ ?_ ?_ hone
  · intro i hi x hn
    rw [mirror_atom_left M xfer roots conj keep positive d lxfer hpc R O hi x (hlc x), ite_eq_right hn]
  · intro j hj x hn
    rw [mirror_atom_right M xfer roots conj keep positive d lxfer hpc R O hj x (hrc x), ite_eq_right hn]
  · intro i hi
    exact mirror_degree M xfer roots conj keep positive d lxfer hpc R O hlc hrc hs hi

end CountW

end SymPlGH.Paper.Section15Steps
