module

public import SymPlGH.Evaluation.Odd.Record.CombCornerBounds
public import SymPlGH.Evaluation.Odd.Record.CombFoldProgram
public import SymPlGH.Evaluation.Odd.Record.Cap.CapU

/-!
# The bounds of the comb of the static data

Theorem 15.20 and Lemma 15.24 with its proof (all resulting bit lengths are polynomial).

The static data of the combs over words (`combStatic`) has the bounds `CombBounds` of the cap of the fold of the comb
with constants independent of the word, the class function, the label list of at most one label and the length
(`exists_combBounds`). The keys of the comb of a word `A` are keys of the level `|A| + 1`, the number of leaves of the
comb of `A` (`keyBounded_combKeys`, `allKeysOf_bounded`), polynomially many (`codeCount_le`); so are the actions of the
class three-cycles of `A` (`keyBounded_tests`), which bound the corners (`exists_corner_bound`) and the families of the
comb (`famBounded_combTreeK`). The vectors of the comb are the vectors of the track of the comb of the word
(`exists_trackBounded_combTT`), boundedly many operators of the cubic budget (`exists_opBounded_combVops`,
`length_combVops_le`). The passage coefficients are keys of the level of the word (`exists_combPi_opBounded`). The
values of the letters, their labels and their records range over finite sets, up to the vector tables of the first
letter, which are those of one bounded family at boundedly many bounded vectors (`exists_combFval_size`,
`exists_combRval_size`). With the cap of the comb (`exists_combTreeK_cap`) the fold of the comb as a program returns the
value of its root for one cap `K` (`exists_combFoldP_run_of_laws`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum JoinCore JoinProg
open scoped BigOperators
open CombExt (pfx clsPfx length_pfx clsPfx_refines)

namespace ITree

variable {p : ℕ}

/-- Folding a comb over `A` onto `t` adds `A.length` leaves to `t`. -/
theorem leaves_length_foldl_comb : ∀ (A : List (Fin p)) (t : ITree p),
    (A.foldl (fun t y => .node t (.leaf [y])) t).leaves.length = t.leaves.length + A.length
  | [], _ => rfl
  | y :: A, t => by
    rw [List.foldl_cons, leaves_length_foldl_comb A, List.length_cons]
    simp only [leaves, List.length_append, List.length_singleton]
    omega

/-- **The comb of a word of `n` letters has `n + 1` leaves.** -/
theorem leaves_length_combTree (A : List (Fin p)) : (combTree A).leaves.length = A.length + 1 := by
  rw [combTree, leaves_length_foldl_comb]
  simp only [leaves, List.length_singleton]
  omega

end ITree

namespace VerificationData
open VerShared (opCoords permOp)

open SymPlGH.Evaluation.Odd.Record.Height

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- The size of a value of a fold with its extra component, from the sizes of its components. -/
theorem valXBits_size_eq (X : FoldExt (recPres L)) (x : NodeVal L.K × X.E) :
    (valXBits (recPres L) X).size x =
      4 * (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding
        (recPres L).bitEncoding))))).size x.1.1 +
      4 * (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding
        (recPres L).bitEncoding)))).size x.1.2.1 + 2 * labelsBits.size x.1.2.2 + 5 + X.bits.size x.2 := by
  simp only [valXBits, nodeValBits, prodBitEncoding_size]
  ring

/-! ## The keys of the comb -/

section Keys

variable {V : VerificationData R laws}

end Keys
end VerificationData

namespace VerShared

open SymPlGH.Evaluation.Odd.Record.Height
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
section Keys
variable {V : VerShared R laws}

/-- Key bounds are invariant under casting the operations. -/
theorem keyBounded_castOps {w w' : List (Fin V.pieces)} (h : w = w')
    (l : List (Matrix (R.Reg × WordIdx R.letterDim (w.map V.base)) (R.Reg × WordIdx R.letterDim (w.map V.base)) L.K))
    {D₀ B₀ T σ : ℕ} (hl : ∀ X ∈ l, KeyBounded D₀ B₀ T σ X) : ∀ Y ∈ V.castOps h l, KeyBounded D₀ B₀ T σ Y := by
  subst h
  exact hl

end Keys
end VerShared

namespace VerificationData
open VerShared (keyBounded_castOps letters_inv_of_moved)

open VerShared (opCoords permOp)
open SymPlGH.Evaluation.Odd.Record.Height
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
section Keys
variable {V : VerificationData R laws}

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)

end Keys

/-! ## The vectors of the comb -/

section Vectors

variable {V : VerificationData R laws}

end Vectors
end VerificationData

namespace VerShared

open SymPlGH.Evaluation.Odd.Record.Height
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
section Vectors
variable {V : VerShared R laws}

/-- The ambient leaf coefficients lie in the coefficient set. -/
theorem ambLeafCoeff_mem : ∀ (U : List (Fin V.pieces)) (ℓ : List (ℕ × ℕ)) (q : ℕ),
    V.ambLeafCoeff U ℓ q ∈ R.coeffVals laws
  | [], _, q => R.regAt_unit_mem laws q
  | [P], (r, i) :: _, q => by
    simp only [ambLeafCoeff]
    split_ifs
    · exact R.one_mem_coeffVals laws
    · exact R.zero_mem_coeffVals laws
    · exact R.zero_mem_coeffVals laws
  | [_], [], _ => R.zero_mem_coeffVals laws
  | _ :: _ :: _, _, _ => R.zero_mem_coeffVals laws

/-- The comb coefficients lie in the coefficient set. -/
theorem combCoeff_mem (labs : List (List (ℕ × ℕ))) (b : Fin V.pieces) (n i c₁ c₂ : ℕ) :
    V.combCoeff labs b n i c₁ c₂ ∈ R.coeffVals laws := by
  unfold combCoeff
  split_ifs
  · exact ambLeafCoeff_mem _ _ _
  · exact R.zero_mem_coeffVals laws

/-- The vectors of a track of a level are operators of the cubic budget when `2 · size E ≤ Kv`. -/
theorem opBounded_of_trackBounded {E σ Kv : ℕ} (hK : 2 * Nat.size E ≤ Kv) {t : ITree V.pieces} {S : V.VTrack t}
    (hS : V.TrackBounded E σ S) : ∀ b < S.dim, OpBounded Kv σ (S.vec b) := by
  obtain ⟨D, B, hm, -, hD, hB⟩ := hS
  have hE : E ^ (2 * σ - 1) ≤ 2 ^ (Kv * (σ + 1) ^ 3) := by
    have h2 : 2 * σ - 1 ≤ 2 * (σ + 1) ^ 3 := by
      have := Nat.le_self_pow (by norm_num : 3 ≠ 0) (σ + 1)
      omega
    calc E ^ (2 * σ - 1) ≤ (2 ^ Nat.size E) ^ (2 * σ - 1) := Nat.pow_le_pow_left (Nat.lt_size_self E).le _
      _ = 2 ^ (Nat.size E * (2 * σ - 1)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (Kv * (σ + 1) ^ 3) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        calc Nat.size E * (2 * σ - 1) ≤ Nat.size E * (2 * (σ + 1) ^ 3) := Nat.mul_le_mul_left _ h2
          _ = 2 * Nat.size E * (σ + 1) ^ 3 := by ring
          _ ≤ Kv * (σ + 1) ^ 3 := Nat.mul_le_mul_right _ hK
  exact fun b hb => ⟨D, B, hm b hb, hD.trans hE, hB.trans hE⟩

/-- Operator bounds are invariant under casting the vectors. -/
theorem opBounded_castVecs {w w' : List (Fin V.pieces)} (h : w = w')
    (l : List (Matrix (R.Reg × WordIdx R.letterDim (w.map V.base)) (R.Reg × Unit) L.K)) {Kv σ : ℕ}
    (hl : ∀ v ∈ l, OpBounded Kv σ v) : ∀ u ∈ V.castVecs h l, OpBounded Kv σ u := by
  subst h
  exact hl

/-- Casting the vectors keeps their number. -/
theorem length_castVecs {w w' : List (Fin V.pieces)} (h : w = w')
    (l : List (Matrix (R.Reg × WordIdx R.letterDim (w.map V.base)) (R.Reg × Unit) L.K)) :
    (V.castVecs h l).length = l.length := by
  subst h
  rfl

end Vectors
end VerShared

namespace VerificationData

open VerShared (opCoords permOp)
open SymPlGH.Evaluation.Odd.Record.Height
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
section Vectors
variable {V : VerificationData R laws}

variable (V)

end Vectors
end VerificationData

namespace VerShared

open SymPlGH.Evaluation.Odd.Record.Height
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
section Vectors
variable {V : VerShared R laws}
variable (V)

/-- **The track of the comb of a word is of the level of its number of leaves** (Theorem 15.20): its first leaf and its
letters are leaves with coefficients in `coeffVals`, its joins have the coefficients of the labels, of at most one
label (`trackBounded_leaf`, `trackBounded_node`). -/
theorem exists_trackBounded_combTT {dmax : ℕ} (hdmax : ∀ x, R.letterDim x ≤ dmax) :
    ∃ E : ℕ, ∀ labs : List (List (ℕ × ℕ)), labs.length ≤ 1 → ∀ A : List (Fin V.pieces),
      V.TrackBounded E (V.combTT labs A).1.leaves.length (V.combTT labs A).2 := by
  obtain ⟨Dκ, Bκ, hκ0, hκ⟩ := R.exists_coeffVals_bound laws
  obtain ⟨Dv, Bv, hv0, hv⟩ := exists_posVec_bound (V := V)
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = Dκ * Dκ * sDen (recPres L) * Dv * sDen (recPres L) + R.dimMax dmax *
      ((recPres L).dimension * (recPres L).dimension * ((recPres L).dimension * (recPres L).dimension *
        Bκ * Bκ * sNum (recPres L)) * Bv * sNum (recPres L)) + Dκ * sDen (recPres L) * sDen (recPres L) +
      (R.dimMax dmax + 1) * (R.dimMax dmax + 1) * ((recPres L).dimension * (recPres L).dimension *
        (recPres L).dimension * (recPres L).dimension * Bκ * Fintype.card R.Reg * sNum (recPres L) *
          sNum (recPres L)) := ⟨_, rfl⟩
  have hEl : Dκ * Dκ * sDen (recPres L) * Dv * sDen (recPres L) ≤ E := by omega
  have hEl' : R.dimMax dmax * ((recPres L).dimension * (recPres L).dimension * ((recPres L).dimension *
      (recPres L).dimension * Bκ * Bκ * sNum (recPres L)) * Bv * sNum (recPres L)) ≤ E := by omega
  have hEn : Dκ * sDen (recPres L) * sDen (recPres L) ≤ E := by omega
  have hEn' : (R.dimMax dmax + 1) * (R.dimMax dmax + 1) * ((recPres L).dimension * (recPres L).dimension *
      (recPres L).dimension * (recPres L).dimension * Bκ * Fintype.card R.Reg * sNum (recPres L) *
        sNum (recPres L)) ≤ E := by omega
  refine ⟨E, fun labs hl A => ?_⟩
  have hleaf0 : V.TrackBounded E (ITree.leaf ([] : List (Fin V.pieces))).leaves.length
      (VTrack.leaf [] labs.length fun _ q => R.regAt R.unit q) :=
    trackBounded_leaf hκ hκ0 hv hv0 (posDimU_le hdmax) hEl hEl' [] labs.length _ fun _ q =>
      ⟨1, R.one_mem_coeffVals laws, _, R.regAt_unit_mem laws q, (one_mul _).symm⟩
  have hletter : ∀ y : Fin V.pieces, V.TrackBounded E (ITree.leaf [y]).leaves.length (V.letterTrack y) :=
    fun y => trackBounded_leaf hκ hκ0 hv hv0 (posDimU_le hdmax) hEl hEl' [y] (V.posDimU [y]) _ fun e q => by
      split_ifs
      · exact ⟨1, R.one_mem_coeffVals laws, 1, R.one_mem_coeffVals laws, (mul_one 1).symm⟩
      · exact ⟨0, R.zero_mem_coeffVals laws, 0, R.zero_mem_coeffVals laws, (mul_zero 0).symm⟩
  have hstep : ∀ (B : List (Fin V.pieces)) (x : Σ t : ITree V.pieces, V.VTrack t),
      V.TrackBounded E x.1.leaves.length x.2 → x.2.dim ≤ R.dimMax dmax + 1 →
      V.TrackBounded E (B.foldl (V.combStep labs) x).1.leaves.length (B.foldl (V.combStep labs) x).2 := by
    intro B
    induction B with
    | nil => exact fun x hx _ => hx
    | cons y B ih =>
      intro x hx hd
      refine ih _ ?_ ?_
      · exact trackBounded_node hκ0 hEn hEn' x.2 (V.letterTrack y) labs.length _
          (fun i b₁ b₂ => hκ _ (combCoeff_mem labs y _ i b₁ b₂)) hx (hletter y) hd
          ((posDimU_le hdmax [y]).trans (Nat.le_succ _))
      · exact hl.trans (Nat.le_add_left 1 _)
  unfold combTT
  exact hstep A _ hleaf0 (hl.trans (Nat.le_add_left 1 _))

/-- **The vectors of the comb of a word `A` are operators of the cubic budget at the level
`|A| + 1`** (Theorem 15.20): the
carried vectors of the track below the length of the fold (`vops_opBounded`), the ambient vectors of the labels, which
are the vectors of the track (`combVecs_combTT`), at it. -/
theorem exists_opBounded_combVops {dmax : ℕ} (hdmax : ∀ x, R.letterDim x ≤ dmax) :
    ∃ Kv : ℕ, ∀ labs : List (List (ℕ × ℕ)), labs.length ≤ 1 → ∀ (N : ℕ) (A : List (Fin V.pieces)),
      ∀ u ∈ V.combVops labs N A, OpBounded Kv (A.length + 1) u := by
  obtain ⟨E, hE⟩ := V.exists_trackBounded_combTT hdmax
  obtain ⟨D1, B1, hD1, h1⟩ := exists_coordinateBound_fintype (P := recPres L) fun _ : Unit => (1 : L.K)
  have hΓ : ∀ G ∈ ([1] ++ lineUnits R : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)),
      MatBound (recPres L) D1 B1 G := by
    intro G hG
    refine ⟨hD1, fun p q => ?_⟩
    rcases List.mem_append.mp hG with hG | hG
    · rw [List.mem_singleton] at hG
      subst hG
      rw [Matrix.one_apply]
      split_ifs
      · exact h1 ()
      · exact (recPres L).coordinateBound_zero D1 B1 hD1
    · obtain ⟨s, -, hs⟩ := List.mem_flatMap.mp hG
      obtain ⟨s', rfl⟩ := List.mem_ofFn.mp hs
      unfold lineUnit
      rw [Matrix.single_apply]
      split_ifs
      · exact h1 ()
      · exact (recPres L).coordinateBound_zero D1 B1 hD1
  refine ⟨7 * Nat.size (E + D1 + B1 + sDen (recPres L) + sNum (recPres L) + (recPres L).dimension +
    Fintype.card R.Reg + dmax + 2) + 2 * Nat.size E, fun labs hl N A u hu => ?_⟩
  have hS := hE labs hl A
  have hσ : (V.combTT labs A).1.leaves.length = A.length + 1 := by
    rw [V.fst_combTT labs A, ITree.leaves_length_combTree]
  rw [hσ] at hS
  unfold combVops at hu
  split_ifs at hu with h₁ h₂
  · obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hu
    obtain ⟨i, hi, hiℓ⟩ := List.getElem_of_mem hℓ
    have hvec := (V.combVecs_combTT labs A).2 i hi
    have hb := opBounded_of_trackBounded (Kv := 7 * Nat.size (E + D1 + B1 + sDen (recPres L) + sNum (recPres L) +
      (recPres L).dimension + Fintype.card R.Reg + dmax + 2) + 2 * Nat.size E) (Nat.le_add_left _ _) hS i
      (by rw [(V.combVecs_combTT labs A).1]; exact hi)
    rw [hvec, V.word_combTT labs A, List.getD_eq_getElem _ _ hi, hiℓ] at hb
    exact hb
  · refine opBounded_castVecs (V.word_combTT labs A) _ ?_ u hu
    exact vops_opBounded hdmax _ hΓ (Nat.le_add_right _ _) (V.combTT labs A).2 hS (Nat.succ_pos _)
      (by rw [V.word_combTT labs A]; exact Nat.le_succ _)
  · simp at hu

/-- **The comb of a word carries at most `1 + |R|²` vectors** for a label list of at most one label. -/
theorem length_combVops_le (labs : List (List (ℕ × ℕ))) (hl : labs.length ≤ 1) (N : ℕ) (A : List (Fin V.pieces)) :
    (V.combVops labs N A).length ≤ 1 + Fintype.card R.Reg * Fintype.card R.Reg := by
  unfold combVops
  split_ifs with h₁ h₂
  · rw [List.length_map]
    omega
  · rw [length_castVecs, VTrack.length_vops, (V.combVecs_combTT labs A).1, List.length_append, List.length_singleton,
      length_lineUnits]
    calc (1 + Fintype.card R.Reg * Fintype.card R.Reg) * labs.length
        ≤ (1 + Fintype.card R.Reg * Fintype.card R.Reg) * 1 := Nat.mul_le_mul_left _ hl
      _ = 1 + Fintype.card R.Reg * Fintype.card R.Reg := mul_one _
  · simp

end Vectors
end VerShared

namespace VerificationData
open VerShared (leafAllLabels_entries)

open VerShared (opCoords permOp)
open SymPlGH.Evaluation.Odd.Record.Height
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
section Vectors
variable {V : VerificationData R laws}
variable (V)

end Vectors

/-! ## The values of the letters -/

section Letters

variable (V : VerificationData R laws) {d : ℕ} (xs : (b : Fin V.pieces) → ℕ → V.St laws [b])
  (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M) (i₀ : Fam.ι)

end Letters

/-! ## The bounds of the comb -/

section Comb

variable {V : VerificationData R laws} {Fam : VerFamily V.toLetters} {i₀ : Fam.ι} {C : Type} [Fintype C]
  [DecidableEq C] {d : ℕ}

/-- **The comb is within the static bounds** when its first letter, its right letters and its schemes are. -/
theorem staticOK_combTreeK (St : V.ElemStatic Fam i₀ C d) (a : ℕ → Fin V.pieces) (cl : ℕ → C) {BS BL : ℕ}
    (hf : (CombExt.combEBits (recPres L)).size (St.fval (a 0) (cl 0)).2 ≤ BL)
    (hr : ∀ j, (CombExt.combEBits (recPres L)).size (St.rval (St.jOf (pfx a (j + 1))) (a (j + 1)) (cl (j + 1))).2 ≤ BL)
    (n : ℕ) (hs : ∀ j < n, (St.sch (pfx a (j + 1)) (a (j + 1)) (clsPfx cl a (j + 2))).length ≤ BS) :
    ∀ k ≤ n, CombExt.StaticOK (recPres L) R.conj (Fintype.card R.Reg) d V.pieces BS BL (combTreeK St a cl (k + 1))
  | 0, _ => hf
  | k + 1, hk => ⟨hs k (by omega), staticOK_combTreeK St a cl hf hr n hs k (by omega), hr k⟩

end Comb

section Static

variable (V : VerificationData R laws) {d : ℕ} (xs : (b : Fin V.pieces) → ℕ → V.St laws [b])
  (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M) (i₀ : Fam.ι)

end Static

end VerificationData

end SymPlGH.Evaluation.Odd.Record
