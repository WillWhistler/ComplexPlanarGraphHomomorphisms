module

public import SymPlGH.Evaluation.Odd.Record.NeutralCornerRankAt
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerLevelsR
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerBoundsAt

/-!
# The coordinate bounds of the left multiplications by the corners on the neutral words

Lemma 15.24 (every ambient projector at a word of length at most `N` is an average over a subgroup of the
place permutations, and a common denominator for a projector divides a fixed power of `N!` times `a^{O(N^2+1)}`).

At a member `C`, on the neutral words:

* `PhaseAction.exists_length_nw_le`: the neutral word of `U` has at most `q |U|` letters;
* `PhaseAction.exists_projWord_geom`: **the neutral projection of a word has a coordinate bound geometric in its
  length**, the tensor product of the projections of its pieces;
* `PhaseComp.nAct_unitWord`: **the left multiplication by the unit word is the identity of the word at the member**
  (by `ω`, the left multiplication by the identity operator), hence the neutral projection cut by the member, of
  size `O((|U| + 1)²)` (`PhaseComp.exists_nAct_unitWord_bound`);
* `PhaseComp.exists_nAct_corner_bound`: **the left multiplication by the corner state of a word of read pieces has a
  coordinate bound of size `O((|U| + 1)²)`** when the left multiplications by its class three-cycles are keys of the
  level `|U| + 1`: with class three-cycles it is the average of the products of their left multiplications
  (`ElemRep.rep_corner_eq_sum`), without them the corner is the unit word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Equiv
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Statement
open RecordDatum
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

open _root_.SymPlGH.Evaluation.Odd.Record.Height (MatBound keyDen keyNum KeyBounded sDen sNum sDen_pos heightBase
  two_le_heightBase card_classPerms_le card_wordIdx_le keyDen_le_heightBase keyNum_le_heightBase dim_le_heightBase
  sNum_le_heightBase sDen_le_heightBase card_le_heightBase dmax_le_heightBase den_join_le num_join_le
  matBound_otensor exists_matBound_one matBound_kron_one geom_le_two_pow_sq pow_mul_le_two_pow_sq
  exists_matBound_sigma exists_bound_of_fintype matBound_ocast)

namespace PhaseAction

variable {V : VerShared R laws} (A : PhaseAction V)

/-- **The neutral word of a word of pieces has at most `q` letters per piece.** -/
theorem exists_length_nw_le : ∃ q : ℕ, ∀ U : List (Fin V.pieces), (A.nw U).length ≤ q * U.length := by
  obtain ⟨q, hq⟩ := exists_bound_of_fintype fun b : Fin V.pieces => (A.nw [b]).length
  refine ⟨q, fun U => ?_⟩
  induction U with
  | nil => rw [A.nw_nil]; simp
  | cons b U ih =>
    rw [show b :: U = [b] ++ U from rfl, A.nw_append, List.length_append, List.length_append,
      List.length_singleton]
    have := hq b
    nlinarith

/-- **The neutral projection of a word has a coordinate bound geometric in its length**: the projection of `b U` is
the tensor product of the projection of `b` with the projection of `U`. -/
theorem exists_projWord_geom (hA : A.Laws) :
    ∃ D₀ B₀ α β : ℕ, 0 < D₀ ∧ 0 < α ∧ ∀ U : List (Fin V.pieces),
      MatBound (recPres L) (D₀ * α ^ U.length) (B₀ * β ^ U.length) (atUnit (R.regAlgebra laws) (A.projWord U)) := by
  obtain ⟨D₀, B₀, hD₀, h₀⟩ := exists_matBound_one (L := L)
  obtain ⟨D₁, B₁, hD₁, h₁⟩ := exists_matBound_sigma (L := L) fun b : Fin V.pieces =>
    atUnit (R.regAlgebra laws) (A.projWord [b]) * (wordPassage (R.refPassage laws) (A.nw [b])).cinv
  obtain ⟨Dc, Bc, hDc, hc⟩ := exists_matBound_sigma (L := L) fun b : Fin V.pieces =>
    (wordPassage (R.refPassage laws) (A.nw [b])).c
  obtain ⟨Y₀, hY₀⟩ := exists_bound_of_fintype fun b : Fin V.pieces => Fintype.card (WordIdx R.letterDim (A.nw [b]))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, β = Y₀ * (Fintype.card R.Reg * (Fintype.card R.Reg * ((recPres L).dimension *
      (recPres L).dimension * ((recPres L).dimension * (recPres L).dimension * B₁ * sNum (recPres L)) * Bc *
        sNum (recPres L)))) := ⟨_, rfl⟩
  refine ⟨D₀, B₀, D₁ * sDen (recPres L) * Dc * sDen (recPres L), β, hD₀,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hD₁ (sDen_pos _)) hDc) (sDen_pos _), fun U => ?_⟩
  induction U with
  | nil =>
    rw [hA.projWord_nil]
    have h := matBound_ocast (laws := laws) A.nw_nil.symm A.nw_nil.symm (oid laws [])
      (by rw [atUnit_oid_one laws]; exact h₀ _)
    simpa only [List.length_nil, pow_zero, mul_one] using h
  | cons b U ih =>
    have hprod := matBound_otensor (laws := laws) (A.projWord [b]) (A.projWord U) (h₁ b) ih (hc b)
    rw [show A.projWord (b :: U) = _ from hA.projWord_append [b] U]
    refine (matBound_ocast (laws := laws) _ _ _ hprod).of_eq_le (by rw [List.length_cons]; ring) ?_
    calc _ ≤ Y₀ * (Fintype.card R.Reg * (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension *
          ((recPres L).dimension * (recPres L).dimension * B₁ * (B₀ * β ^ U.length) * sNum (recPres L)) * Bc *
            sNum (recPres L)))) := Nat.mul_le_mul_right _ (hY₀ b)
      _ = B₀ * β ^ (b :: U).length := by rw [List.length_cons, hβ]; ring

end PhaseAction

namespace PhaseComp

open VerificationData (classThreeCycles leftMulMat leftMulMat_mul_opCoordsOf siteMatrix_ext_opCoordsOf)
open VerShared (classAverageOp_eq_one)
open VerShared (opCoords classAverageOp permOp classPerms)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-- **Left multiplication by the identity operator is the identity** in site coordinates. -/
theorem leftMulMat_one (U : List (Fin V.pieces)) :
    leftMulMat (parity := V.parity) U (1 : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ) =
      (1 : SymPlGH.Evaluation.Odd.Overlap.SiteMatrix ℂ (pieceSites V.spin V.parity) U U) :=
  siteMatrix_ext_opCoordsOf U fun M => by rw [leftMulMat_mul_opCoordsOf, Matrix.one_mul, Matrix.one_mul]

/-- **The left multiplication by the unit word is the identity of the word at the member**, on a word of read pieces:
both have the fibre `1`. -/
theorem nAct_unitWord {U : List (Fin V.pieces)} (hU : C.LiveWord U) :
    nAct C U (NMor.unitWord C U).1 = (R.leftMul C.comp ⊗ₖ (1 : Matrix (WordIdx R.letterDim (A.nw U))
      (WordIdx R.letterDim (A.nw U)) L.K)) * atUnit (R.regAlgebra laws) (A.projWord U) := by
  have h : lmulMor C U (NMor.unitWord C U) = NMor.id C U := NMor.ω_injective (by
    rw [ω_lmulMor hU _ (NMor.ω_unitWord_eq U hU), NMor.ω_id U hU]
    exact leftMulMat_one U)
  rw [nAct_eq_lmulMor, h]
  exact atUnit_ocut _ _

/-- **The left multiplication by the unit word has a coordinate bound of size `O((|U| + 1)²)`**, on words of read
pieces. -/
theorem exists_nAct_unitWord_bound (hA : A.Laws) {dmax : ℕ} (hdmax : ∀ x, R.letterDim x ≤ dmax) :
    ∃ K : ℕ, ∀ U : List (Fin V.pieces), C.LiveWord U → ∃ D B : ℕ,
      MatBound (recPres L) D B (nAct C U (NMor.unitWord C U).1) ∧
        D ≤ 2 ^ (K * (U.length + 1) ^ 2) ∧ B ≤ 2 ^ (K * (U.length + 1) ^ 2) := by
  obtain ⟨D₀, B₀, α, β, -, -, h⟩ := A.exists_projWord_geom hA
  obtain ⟨De, Be, -, he⟩ := exists_matBound_sigma (L := L) fun _ : Unit => R.leftMul C.comp
  obtain ⟨q, hq⟩ := A.exists_length_nw_le
  refine ⟨Nat.size (De * D₀ * sDen (recPres L)) + Nat.size α + (Nat.size (Fintype.card R.Reg *
    ((recPres L).dimension * (recPres L).dimension * Be * B₀ * sNum (recPres L))) + Nat.size ((dmax + 1) ^ q * β)),
    fun U hU => ?_⟩
  have hk := (matBound_kron_one (Y := WordIdx R.letterDim (A.nw U)) (he ())).mul (h U)
  have hcard : Fintype.card (R.Reg × WordIdx R.letterDim (A.nw U)) ≤
      Fintype.card R.Reg * ((dmax + 1) ^ q) ^ U.length := by
    rw [Fintype.card_prod, ← pow_mul]
    refine Nat.mul_le_mul_left _ ((card_wordIdx_le R.letterDim hdmax (A.nw U)).trans ?_)
    exact (Nat.pow_le_pow_left (Nat.le_succ dmax) _).trans (Nat.pow_le_pow_right (Nat.succ_pos dmax) (hq U))
  rw [nAct_unitWord hU]
  refine ⟨_, _, hk, ?_, ?_⟩
  · calc De * (D₀ * α ^ U.length) * sDen (recPres L) = De * D₀ * sDen (recPres L) * α ^ U.length := by ring
      _ ≤ 2 ^ ((Nat.size (De * D₀ * sDen (recPres L)) + Nat.size α) * (U.length + 1) ^ 2) :=
          geom_le_two_pow_sq _ _ _
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  · calc Fintype.card (R.Reg × WordIdx R.letterDim (A.nw U)) * ((recPres L).dimension *
          (recPres L).dimension * Be * (B₀ * β ^ U.length) * sNum (recPres L))
        ≤ Fintype.card R.Reg * ((dmax + 1) ^ q) ^ U.length * ((recPres L).dimension * (recPres L).dimension *
          Be * (B₀ * β ^ U.length) * sNum (recPres L)) := Nat.mul_le_mul_right _ hcard
      _ = Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * Be * B₀ * sNum (recPres L)) *
          ((dmax + 1) ^ q * β) ^ U.length := by
          rw [mul_pow]
          ring
      _ ≤ 2 ^ ((Nat.size (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * Be * B₀ *
          sNum (recPres L))) + Nat.size ((dmax + 1) ^ q * β)) * (U.length + 1) ^ 2) := geom_le_two_pow_sq _ _ _
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))


/-- **The left multiplication by the corner state of a word of read pieces with class three-cycles**
(Theorem 15.20): with
the left multiplications by the class three-cycles keys of the level `|U| + 1`, `nAct D = nAct D · 1` has denominator
and numerator bounds `M'^(30 (|U| + 1)²)` times those of the identity, for `M' = M^(q + 1)` when the neutral words
have at most `q` letters per piece. -/
theorem nAct_corner_bound_of_cycle (hA : A.Laws) (hρ : (neutralRep C).Laws C fun _ => True) {q : ℕ}
    (hq : ∀ U : List (Fin V.pieces), (A.nw U).length ≤ q * U.length) (U : List (Fin V.pieces)) (hU : C.LiveWord U)
    {Cl : Type} [Fintype Cl] [DecidableEq Cl] (cls : Fin U.length → Cl)
    (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (D : C.NMor [] U)
    (hD : D.ω = opCoords U (V.classAverageOp U cls)) {c₀ : Perm (Fin U.length)} (hc₀ : c₀ ∈ classThreeCycles cls)
    {D₀ B₀ T dmax vD vB : ℕ} (hdmax : ∀ x, R.letterDim x ≤ dmax)
    (htest : ∀ g ∈ classThreeCycles cls,
      KeyBounded D₀ B₀ T (U.length + 1) (nAct C U (classCycleState C U cls hcls g).1))
    (hv : MatBound (recPres L) vD vB (1 : Matrix (R.Reg × WordIdx R.letterDim (A.nw U))
      (R.Reg × WordIdx R.letterDim (A.nw U)) L.K)) :
    ∃ D' B' : ℕ, MatBound (recPres L) D' B' (nAct C U D.1) ∧
      D' ≤ (heightBase L R D₀ B₀ T dmax ^ (q + 1)) ^ (30 * (U.length + 1) ^ 2) * vD ∧
      B' ≤ (heightBase L R D₀ B₀ T dmax ^ (q + 1)) ^ (30 * (U.length + 1) ^ 2) * vB := by
  classical
  set M := heightBase L R D₀ B₀ T dmax with hMdef
  set M' := M ^ (q + 1) with hM'def
  have hM2 : 2 ≤ M := two_le_heightBase
  have hMM' : M ≤ M' := Nat.le_self_pow (Nat.succ_ne_zero q) M
  have hM'2 : 2 ≤ M' := hM2.trans hMM'
  have h3 : 3 ≤ U.length := by
    have hle := Finset.card_le_univ c₀.supportFinset
    rw [hc₀.1.card_supportFinset, Fintype.card_fin] at hle
    exact hle
  have hσ : 1 ≤ U.length + 1 := Nat.succ_pos _
  have hkD0 : 0 < keyDen L D₀ (U.length + 1) := (htest c₀ hc₀).pos
  have hG0 : 0 < (V.classPerms U cls).card :=
    Finset.card_pos.mpr ⟨1, VerShared.one_mem_classPerms U cls⟩
  have hb := ElemRep.matBound_avg_mul (V.classPerms U cls) hG0
    (fun τ => (VerificationData.cycleList cls c₀ τ).map fun g => nAct C U (classCycleState C U cls hcls g).1) hkD0
    (σ := U.length + 1) (fun τ hτ => ⟨by
      rw [List.length_map]
      exact (VerificationData.cycleList_spec cls hc₀
        ((VerShared.mem_classPerms U cls τ).mp hτ)).2.1.trans (by omega), fun W hW => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hW
      exact htest g ((VerificationData.cycleList_spec cls hc₀
        ((VerShared.mem_classPerms U cls τ).mp hτ)).2.2.1 g hg)⟩) hv
  have hrep := ElemRep.rep_corner_eq_sum (ρ := neutralRep C) hA hρ U hU cls hcls D hD hc₀
  have hrep' : nAct C U D.1 = (((V.classPerms U cls).card : L.K))⁻¹ •
      ∑ τ ∈ V.classPerms U cls, ((VerificationData.cycleList cls c₀ τ).map
        fun g => nAct C U (classCycleState C U cls hcls g).1).prod := hrep
  rw [Matrix.mul_one, ← hrep'] at hb
  have hpow : ∀ {x y : ℕ}, x ≤ y → M' ^ x ≤ M' ^ y := fun h => Nat.pow_le_pow_right (by omega) h
  have hG : (V.classPerms U cls).card ≤ M' ^ ((U.length + 1) * (U.length + 1)) :=
    ((card_classPerms_le U cls hM2).trans (Nat.pow_le_pow_left hMM' _)).trans
      (hpow (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)))
  have hkD : keyDen L D₀ (U.length + 1) ≤ M' ^ (2 * (U.length + 1)) :=
    (keyDen_le_heightBase (R := R) (B₀ := B₀) (T := T) (dmax := dmax) _).trans (Nat.pow_le_pow_left hMM' _)
  have hs : sDen (recPres L) ≤ M' := sDen_le_heightBase.trans hMM'
  have hX : Fintype.card (R.Reg × WordIdx R.letterDim (A.nw U)) *
      ((recPres L).dimension * (recPres L).dimension * keyNum L B₀ T (U.length + 1) * sNum (recPres L)) ≤
      M' ^ (6 * (U.length + 1) + 4) := by
    have hcard : Fintype.card (R.Reg × WordIdx R.letterDim (A.nw U)) ≤ M' ^ (U.length + 1) := by
      rw [Fintype.card_prod]
      calc Fintype.card R.Reg * Fintype.card (WordIdx R.letterDim (A.nw U)) ≤ M * M ^ (q * U.length) :=
            Nat.mul_le_mul card_le_heightBase ((card_wordIdx_le R.letterDim hdmax (A.nw U)).trans
              ((Nat.pow_le_pow_left dmax_le_heightBase _).trans (Nat.pow_le_pow_right (by omega) (hq U))))
        _ = M ^ (q * U.length + 1) := by rw [pow_succ]; ring
        _ ≤ M ^ ((q + 1) * (U.length + 1)) := Nat.pow_le_pow_right (by omega) (by nlinarith)
        _ = M' ^ (U.length + 1) := by rw [hM'def, ← pow_mul]
    have hkB : keyNum L B₀ T (U.length + 1) ≤ M' ^ (5 * (U.length + 1)) :=
      (keyNum_le_heightBase (R := R) (D₀ := D₀) (dmax := dmax) _).trans (Nat.pow_le_pow_left hMM' _)
    calc Fintype.card (R.Reg × WordIdx R.letterDim (A.nw U)) *
          ((recPres L).dimension * (recPres L).dimension * keyNum L B₀ T (U.length + 1) * sNum (recPres L))
        ≤ M' ^ (U.length + 1) * (M' * M' * M' ^ (5 * (U.length + 1)) * M') :=
          Nat.mul_le_mul hcard (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (dim_le_heightBase.trans hMM')
            (dim_le_heightBase.trans hMM')) hkB) (sNum_le_heightBase.trans hMM'))
      _ = M' ^ (6 * (U.length + 1) + 3) := by ring
      _ ≤ M' ^ (6 * (U.length + 1) + 4) := hpow (by omega)
  refine ⟨_, _, hb, ?_, ?_⟩
  · exact den_join_le hM'2 hkD hs (Nat.le_mul_of_pos_left _ (by omega)) hG hσ
  · exact num_join_le hM'2 hX hkD hs (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))) hG (by omega)

/-- **The left multiplication by the corner state of every word of read pieces has a coordinate bound of size
`O((|U| + 1)²)`** (Section 15), when the left multiplications by its class three-cycles are keys of the
level `|U| + 1`: with class three-cycles by `nAct_corner_bound_of_cycle`, without them the corner is the unit word
(`exists_nAct_unitWord_bound`). -/
theorem exists_nAct_corner_bound (hA : A.Laws) (hρ : (neutralRep C).Laws C fun _ => True) (Cl : Type) [Fintype Cl]
    [DecidableEq Cl] {D₀ B₀ T dmax : ℕ} (hdmax : ∀ x, R.letterDim x ≤ dmax) :
    ∃ Kq : ℕ, ∀ (U : List (Fin V.pieces)) (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
      (D : C.NMor [] U), C.LiveWord U → D.ω = opCoords U (V.classAverageOp U cls) →
      (∀ g ∈ classThreeCycles cls,
        KeyBounded D₀ B₀ T (U.length + 1) (nAct C U (classCycleState C U cls hcls g).1)) →
      ∃ D' B' : ℕ, MatBound (recPres L) D' B' (nAct C U D.1) ∧ D' ≤ 2 ^ (Kq * (U.length + 1) ^ 2) ∧
        B' ≤ 2 ^ (Kq * (U.length + 1) ^ 2) := by
  obtain ⟨vD, vB, -, hv⟩ := exists_matBound_one (L := L)
  obtain ⟨Ku, hKu⟩ := exists_nAct_unitWord_bound (C := C) hA hdmax
  obtain ⟨q, hq⟩ := A.exists_length_nw_le
  refine ⟨Ku + (30 * Nat.size (heightBase L R D₀ B₀ T dmax ^ (q + 1)) + Nat.size vD + Nat.size vB),
    fun U cls hcls D hU hD htest => ?_⟩
  have hσ : 1 ≤ U.length + 1 := Nat.succ_pos _
  by_cases h3 : ∃ c₀, c₀ ∈ classThreeCycles cls
  · obtain ⟨c₀, hc₀⟩ := h3
    obtain ⟨D', B', hb, hD', hB'⟩ := nAct_corner_bound_of_cycle hA hρ hq U hU cls hcls D hD hc₀ hdmax htest (hv _)
    exact ⟨D', B', hb, hD'.trans (pow_mul_le_two_pow_sq hσ (by omega)),
      hB'.trans (pow_mul_le_two_pow_sq hσ (by omega))⟩
  · push Not at h3
    have hDu : D = NMor.unitWord C U := NMor.ω_injective (by
      rw [hD, classAverageOp_eq_one (V := V) U cls h3, NMor.ω_unitWord_eq U hU])
    subst hDu
    obtain ⟨D', B', hb, hD', hB'⟩ := hKu U hU
    have hle : 2 ^ (Ku * (U.length + 1) ^ 2) ≤ 2 ^ ((Ku + (30 * Nat.size (heightBase L R D₀ B₀ T dmax ^ (q + 1)) +
        Nat.size vD + Nat.size vB)) * (U.length + 1) ^ 2) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    exact ⟨D', B', hb, hD'.trans hle, hB'.trans hle⟩

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
