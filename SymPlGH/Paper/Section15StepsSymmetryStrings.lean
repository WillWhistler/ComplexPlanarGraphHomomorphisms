module

public import SymPlGH.Paper.Section15StepsSymmetryWays
public import SymPlGH.Paper.Section15GradeZeroNeutralBank
public import SymPlGH.Paper.Section15StepsComponentsBuilt
public import SymPlGH.Evaluation.Odd.Fine.WordCodeCarrier

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.44(ii): a string of fine classes as a wire that the fine classes pass, in two ways

The proof of Lemma 15.44(ii) applies part (i) to a string `𝒯` of copies of `F_L`, `F_R` and their duals. The fine
classes pass it in two ways: by the passages of Step 1 (Lemma 15.25) through its letters, and by the inverses of the
passages of its letters through them. Both ways are realisable passages with magic arrays, both satisfy the
Yang–Baxter relation with the passage of the fine classes of one side through those of the other (those of the second
way being the relations of Step 1 read for the inverse passages), and the vector that is `𝟙` on every letter is
transparent in both ways. The basis of a fine wire is real, so that a dual letter is the letter itself as a wire: the
passage of a fine class through it, the mate of the passage through the letter, is that passage
(`mate_finePass`).

* `FinePassedWire.ofBlocks`: a wire with realisable passages of the fine classes whose entries form magic arrays,
  the passages through the dual wire being their mates.
* `letterWireA`, `letterWireB`: one fine wire, passed by the passages of Step 1 and by the inverses of the passages
  of the wire through the fine classes.
* `carrierString`: the passage of a strand through a string, letter by letter; `carrierString_eq`: it is the inverse
  of the passage of the string through the strand, letter by letter.
* `stringWireA`, `stringWireB`: **a string of fine classes as a wire that the fine classes pass, in the two ways**;
  `stringWireA_bothSides`, `stringWireB_bothSides`: both in the sense of (7h), with the vector `𝟙`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### The trivial passage through the empty string, and conjugate passages -/

section Trivial

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The passage of a strand `D` through the empty wire. -/
def emptyStrandPass (D : Type) [DecidableEq D] : Matrix (Unit × D) (D × Unit) ℂ :=
  Matrix.of fun p r => if p.2 = r.1 then 1 else 0

theorem passageBlock_emptyStrandPass (a b : D) :
    passageBlock (emptyStrandPass D) a b = if a = b then 1 else 0 := by
  ext ⟨⟩ ⟨⟩
  by_cases h : a = b <;> simp [passageBlock, emptyStrandPass, h]

theorem emptyStrandPass_blocks : CheckerboardBlockProjections (emptyStrandPass D) where
  hermitian a x := by
    rw [passageBlock_emptyStrandPass]
    split_ifs
    · exact Matrix.isHermitian_one
    · exact Matrix.isHermitian_zero
  rowProduct a x z := by
    simp only [passageBlock_emptyStrandPass]
    by_cases h1 : a = x <;> by_cases h2 : a = z <;> by_cases h3 : x = z <;> subst_vars <;> simp_all
  columnProduct x a c := by
    simp only [passageBlock_emptyStrandPass]
    by_cases h1 : a = x <;> by_cases h2 : c = x <;> by_cases h3 : a = c <;> subst_vars <;> simp_all
  rowSum a := by simp only [passageBlock_emptyStrandPass, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  columnSum x := by simp only [passageBlock_emptyStrandPass, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem emptyStrandPass_transparent : Transparent (emptyStrandPass D) (fun _ => 1) := by
  intro a b
  rw [passageBlock_emptyStrandPass]
  split_ifs <;> simp

theorem emptyStrandPass_yb {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (C : Matrix (Q × P) (P × Q) ℂ) : ProbeHalfBraid C (emptyStrandPass P) (emptyStrandPass Q) := by
  intro p u q v
  simp only [passageBlock_emptyStrandPass, Fintype.sum_prod_type]
  simp only [mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero, smul_ite, smul_zero, Matrix.smul_one_eq_diagonal]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The entries of a conjugated passage are the conjugated entries; magic arrays are kept. -/
theorem symmetry_blocks_map_star {c : Matrix (Y × D) (D × Y) ℂ} (hc : CheckerboardBlockProjections c) :
    CheckerboardBlockProjections (c.map star) := by
  have hb : ∀ a x, passageBlock (c.map star) a x = (passageBlock c a x).map star := fun _ _ => rfl
  have hm : ∀ A B : Matrix Y Y ℂ, A.map star * B.map star = (A * B).map star := by
    intro A B; ext i j; simp [Matrix.mul_apply, star_sum]
  refine ⟨fun a x => ?_, fun a x z => ?_, fun x a c' => ?_, fun a => ?_, fun x => ?_⟩
  · rw [hb]
    have ht : (passageBlock c a x).map star = (passageBlock c a x)ᵀ := by
      ext i j
      have e := congrFun (congrFun (hc.hermitian a x).eq j) i
      simpa [Matrix.conjTranspose_apply] using e
    rw [ht]
    exact (hc.hermitian a x).transpose
  · rw [hb, hb, hm, hc.rowProduct a x z]
    split_ifs
    · first | rfl | rw [hb]
    · ext; simp
  · rw [hb, hb, hm, hc.columnProduct x a c']
    split_ifs
    · first | rfl | rw [hb]
    · ext; simp
  · simp only [hb]
    ext i j
    have e := congrFun (congrFun (hc.rowSum a) i) j
    simp only [Matrix.sum_apply, Matrix.map_apply] at e ⊢
    rw [← star_sum, e]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · simp only [hb]
    ext i j
    have e := congrFun (congrFun (hc.columnSum x) i) j
    simp only [Matrix.sum_apply, Matrix.map_apply] at e ⊢
    rw [← star_sum, e]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]

end Trivial

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL)

/-! ### The passages of Step 1 and their inverses -/

/-- The passage of Step 1 of `F_i` through `F_j` is unitary, natural for both products, carries both units, and its
four ports are reflected. -/
theorem finePass_reflect (i j : Bool) :
    ∀ (p : fineWire d j × fineWire d i) (r : fineWire d i × fineWire d j), finePass d i j p r = finePass d i j r.swap p.swap := by
  obtain ⟨-, iso, coiso, cA, cB, -⟩ := (fine_passages d).1 i j
  exact probeExchange_reflection _ iso coiso cA cB

/-- **The passage of a fine class through a dual letter is the passage through the letter**: the mate of a passage
of Step 1 is the passage itself. -/
theorem mate_finePass (i j : Bool) : SymPlGH.Paper.StepsDualYB.mate (finePass d i j) = finePass d i j := by
  ext ⟨x, a'⟩ ⟨a, x'⟩
  have h := congrFun (congrFun ((finePass_checkerboard d i j).hermitian a a').eq x') x
  simp only [Matrix.conjTranspose_apply, passageBlock] at h
  simp only [SymPlGH.Paper.StepsDualYB.mate, Matrix.of_apply, Matrix.conjTranspose_apply]
  rw [h, finePass_reflect d i j]
  rfl

/-- For two different sides the inverse of the passage of `F_i` through `F_j` is the passage of `F_j` through `F_i`. -/
theorem finePass_adjoint_of_ne {i j : Bool} (h : i ≠ j) : (finePass d i j)ᴴ = finePass d j i := by
  have back : finePass d true false = (finePass d false true)ᴴ := d.back
  cases i <;> cases j
  · exact absurd rfl h
  · exact back.symm
  · rw [back, Matrix.conjTranspose_conjTranspose]
  · exact absurd rfl h

/-- **The inverse of a passage of Step 1, as a passage of the other wire, has a magic array of entries.** -/
theorem finePass_adjoint_blocks (j b : Bool) : CheckerboardBlockProjections (finePass d j b)ᴴ := by
  obtain ⟨-, iso, coiso, cA, cB, un⟩ := (fine_passages d).1 j b
  set F := finePass d j b
  have hs : CheckerboardBlockProjections (secondProbeExchange F) := by
    have u := reindexPassage_unitary (Equiv.prodComm (fineWire d j) (fineWire d b))
      (Equiv.prodComm (fineWire d b) (fineWire d j)) F iso coiso
    refine checkerboardBlockProjections_of_copyNatural _ u.1 u.2 cB fun a => ?_
    ext y y'
    simp only [Matrix.sum_apply, passageBlock, secondProbeExchange, Matrix.submatrix_apply, Equiv.prodComm_apply,
      Prod.swap_prod_mk, Matrix.one_apply]
    exact un.second a y y'
  have he : Fᴴ = (secondProbeExchange F).map star := by
    ext ⟨y, o⟩ ⟨i, y'⟩
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, secondProbeExchange, Matrix.submatrix_apply,
      Equiv.prodComm_apply, Prod.swap_prod_mk]
    exact congrArg star (finePass_reflect d j b (i, y') (y, o))
  rw [he]
  exact symmetry_blocks_map_star hs

/-! ### A wire with magic passages -/

namespace FinePassedWire

/-- **A wire that the fine classes pass, from realisable passages with magic arrays of entries**: the passages
through the dual wire are the mates. -/
abbrev ofBlocks (len : ℕ) (word : Fin len → Bool) (Tw : Type) [Fintype Tw] [DecidableEq Tw]
    (chart : Matrix (Fin len → (Fin q ⊕ Fin q)) Tw ℂ) (iso : chartᴴ * chart = 1)
    (wire : (1 : Matrix Tw Tw ℂ) ∈ X.palette.currentCodeMapBank word word 0 0 chart chart)
    (pass : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ)
    (actual : ∀ b, pass b ∈ X.palette.currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => d.F.shore b) word) (Fin.append word (fun _ : Fin 1 => d.F.shore b)) 0 0
      (orderedProductChart (d.F.chart b) chart) (orderedProductChart chart (d.F.chart b)))
    (blocks : ∀ b, CheckerboardBlockProjections (pass b)) : FinePassedWire d where
  len := len
  word := word
  Tw := Tw
  chart := chart
  iso := iso
  wire := wire
  pass := pass
  pass_actual := actual
  pass_unitary b := (blocks b).unitary
  pass_unit b t := by
    funext ⟨y, a⟩
    have hr : ∀ y', ∑ x', pass b (y, a) (x', y') = if y = y' then 1 else 0 := by
      intro y'
      have := congrFun (congrFun ((blocks b).rowSum a) y) y'
      simpa [Matrix.sum_apply, passageBlock, Matrix.one_apply] using this
    show ∑ p, pass b (y, a) p * t p.2 = t y
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc _ = ∑ y', (∑ x', pass b (y, a) (x', y')) * t y' :=
          Finset.sum_congr rfl fun y' _ => (Finset.sum_mul _ _ _).symm
      _ = t y := by simp only [hr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  pass_mul b := ((SymPlGH.Paper.MagicUnitary.passage_iff_magicEntries _).2
    ⟨(blocks b).hermitian, (blocks b).idempotent, (blocks b).rowSum, (blocks b).columnSum⟩).2.2.1
  mate b := SymPlGH.Paper.StepsDualYB.mate (pass b)
  mate_actual b := by
    have h := actual b
    rw [← append_zero_zero (a := 1) (b := len), ← append_zero_zero (a := len) (b := 1)] at h
    have real : (d.F.chart b).map star = d.F.chart b := by
      ext x j; exact d.real b x j
    have k := X.palette.currentCodeMapBank_oppositeProbe real h
    rw [neg_rev_zero, append_zero_zero, append_zero_zero] at k
    rw [mate_eq_opposite (blocks b)]
    exact k
  mate_cup b x := by
    have h := cup_transparent_mate_right (blocks b)
    funext ⟨w, a⟩
    have hc : ∀ b', ∑ s : Tw × Tw,
        successiveCarrierPassage (pass b) (SymPlGH.Paper.StepsDualYB.mate (pass b)) (w, a) (b', s) *
          (if s.1 = s.2 then 1 else 0) = if a = b' then (if w.1 = w.2 then 1 else 0) else 0 := by
      intro b'
      have := congrFun (h a b') w
      simp only [Matrix.mulVec, dotProduct, passageBlock, Matrix.of_apply,
        SymPlGH.Paper.StepsDualYB.mateCup] at this
      rw [this]
      split_ifs <;> simp [SymPlGH.Paper.StepsDualYB.mateCup, *]
    show ∑ r, successiveCarrierPassage (pass b) (SymPlGH.Paper.StepsDualYB.mate (pass b)) (w, a) r *
        (x r.1 * (if r.2.1 = r.2.2 then 1 else 0)) = (if w.1 = w.2 then 1 else 0) * x a
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun b' _ => ?_).trans (show ∑ b', x b' * (if a = b' then
      (if w.1 = w.2 then (1 : ℂ) else 0) else 0) = _ from ?_)
    · rw [← hc b', Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    · simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      split_ifs <;> simp

end FinePassedWire

/-! ### One fine wire, in two ways -/

/-- **One fine wire `F_j`, passed by the fine classes by the passages of Step 1.** -/
abbrev letterWireA (j : Bool) : FinePassedWire d :=
  FinePassedWire.ofBlocks d 1 (fun _ => d.F.shore j) (fineWire d j) (d.F.chart j) (d.F.isometry j) (d.F.wire j)
    (fun b => finePass d b j) (fun b => ((fine_passages d).1 b j).1) (fun b => finePass_checkerboard d b j)

/-- **One fine wire `F_j`, passed by the fine classes by the inverses of the passages of `F_j` through them.** -/
abbrev letterWireB (j : Bool) : FinePassedWire d :=
  FinePassedWire.ofBlocks d 1 (fun _ => d.F.shore j) (fineWire d j) (d.F.chart j) (d.F.isometry j) (d.F.wire j)
    (fun b => (finePass d j b)ᴴ)
    (fun b => X.palette.currentCodeMapBank_adjoint X.mirror X.edge X.left X.right X.conj X.keep
      ((fine_passages d).1 j b).1)
    (fun b => finePass_adjoint_blocks d j b)

theorem letterWireA_pass (j b : Bool) : (letterWireA d j).pass b = finePass d b j := rfl

theorem letterWireB_pass (j b : Bool) : (letterWireB d j).pass b = (finePass d j b)ᴴ := rfl

/-! ### The passage of a strand through a string, letter by letter -/

/-- **The passage of a strand `D` through a string of fine classes**, letter by letter, the strand passing the letter
of the side `j` by `f j`. -/
def carrierString {D : Type} [Fintype D] [DecidableEq D]
    (f : ∀ j : Bool, Matrix (fineWire d j × D) (D × fineWire d j) ℂ) :
    (L : List FineLetter) → Matrix (stringWire d L × D) (D × stringWire d L) ℂ
  | [] => emptyStrandPass D
  | l :: L => successiveCarrierPassage (f l.1) (carrierString f L)

variable {d}

theorem carrierString_blocks {D : Type} [Fintype D] [DecidableEq D]
    {f : ∀ j : Bool, Matrix (fineWire d j × D) (D × fineWire d j) ℂ}
    (hf : ∀ j, CheckerboardBlockProjections (f j)) :
    ∀ L : List FineLetter, CheckerboardBlockProjections (carrierString d f L)
  | [] => emptyStrandPass_blocks
  | l :: L => (hf l.1).successiveCarrier (carrierString_blocks hf L)

theorem carrierString_yb {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (C : Matrix (Q × P) (P × Q) ℂ)
    {f : ∀ j : Bool, Matrix (fineWire d j × P) (P × fineWire d j) ℂ}
    {g : ∀ j : Bool, Matrix (fineWire d j × Q) (Q × fineWire d j) ℂ}
    (h : ∀ j, ProbeHalfBraid C (f j) (g j)) :
    ∀ L : List FineLetter, ProbeHalfBraid C (carrierString d f L) (carrierString d g L)
  | [] => emptyStrandPass_yb C
  | l :: L => (h l.1).successiveCarrier (carrierString_yb C h L)

theorem carrierString_transparent {D : Type} [Fintype D] [DecidableEq D]
    {f : ∀ j : Bool, Matrix (fineWire d j × D) (D × fineWire d j) ℂ}
    (hf : ∀ j, Transparent (f j) (fun _ => 1)) :
    ∀ L : List FineLetter, Transparent (carrierString d f L) (fun _ => 1)
  | [] => emptyStrandPass_transparent
  | l :: L => by
      have h := transparent_successive_pair (hf l.1) (carrierString_transparent hf L)
      simp only [mul_one] at h
      exact h

/-- A letter of a string passes a wire with Hermitian entries as its side does. -/
theorem letterPass_of_herm {Tw : Type} [Fintype Tw] [DecidableEq Tw]
    {c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ}
    (herm : ∀ b a a', (passageBlock (c b) a a').IsHermitian) (l : FineLetter) : letterPass d c l = c l.1 := by
  unfold letterPass
  split_ifs
  · exact letterPassDual_eq_self (herm l.1)
  · rfl

/-- **The passage of a strand through a string is the inverse of the passage of the string through the strand**,
letter by letter: for a wire `W` that the fine classes pass, `carrierString (W.pass)ᴴ = (c_X)ᴴ`. -/
theorem carrierString_eq (W : FinePassedWire d) :
    ∀ L : List FineLetter, carrierString d (fun j => (W.pass j)ᴴ) L = (stringPass d W.pass L)ᴴ
  | [] => by
      ext ⟨⟨⟩, a⟩ ⟨b, ⟨⟩⟩
      by_cases h : a = b
      · subst h; simp [carrierString, emptyStrandPass, stringPass, Matrix.conjTranspose_apply, Matrix.of_apply]
        exact if_pos rfl
      · have h' : b ≠ a := fun e => h e.symm
        simp [carrierString, emptyStrandPass, stringPass, Matrix.conjTranspose_apply, Matrix.of_apply, h']
        exact if_neg h
  | l :: L => by
      show successiveCarrierPassage ((W.pass l.1)ᴴ) (carrierString d (fun j => (W.pass j)ᴴ) L) =
        (successiveCablePassage (letterPass d W.pass l) (stringPass d W.pass L))ᴴ
      rw [W.letterPass_pass, carrierString_eq W L]
      simp only [successiveCarrierPassage, Matrix.conjTranspose_conjTranspose]

variable (d)

/-! ### A string of fine classes as a wire, in two ways -/

/-- **A string of fine classes passed by the fine classes by the passages of Step 1 through its letters.** -/
abbrev stringWireA (L : List FineLetter) : FinePassedWire d :=
  FinePassedWire.ofBlocks d (stringLen L) (stringWord d L) (stringWire d L) (stringChart d L)
    (stringChart_isometry d L) (stringWire_one_mem d L) (fun b => carrierString d (fun j => finePass d b j) L)
    (fun b => by
      have e0 : carrierString d (fun j => ((finePass d b j)ᴴ)ᴴ) L =
          (stringPass d (letterWireB d b).pass L)ᴴ := carrierString_eq (letterWireB d b) L
      have e1 : (fun j => ((finePass d b j)ᴴ)ᴴ) = fun j => finePass d b j := by
        funext j; exact Matrix.conjTranspose_conjTranspose _
      rw [e1] at e0
      rw [e0]
      exact X.palette.currentCodeMapBank_adjoint X.mirror X.edge X.left X.right X.conj X.keep
        ((letterWireB d b).stringPass_mem L))
    (fun b => carrierString_blocks (fun j => finePass_checkerboard d b j) L)

/-- **A string of fine classes passed by the fine classes by the inverses of the passages of its letters through
them.** -/
abbrev stringWireB (L : List FineLetter) : FinePassedWire d :=
  FinePassedWire.ofBlocks d (stringLen L) (stringWord d L) (stringWire d L) (stringChart d L)
    (stringChart_isometry d L) (stringWire_one_mem d L) (fun b => carrierString d (fun j => (finePass d j b)ᴴ) L)
    (fun b => by
      have e0 : carrierString d (fun j => (finePass d j b)ᴴ) L =
          (stringPass d (letterWireA d b).pass L)ᴴ := carrierString_eq (letterWireA d b) L
      rw [e0]
      exact X.palette.currentCodeMapBank_adjoint X.mirror X.edge X.left X.right X.conj X.keep
        ((letterWireA d b).stringPass_mem L))
    (fun b => carrierString_blocks (fun j => finePass_adjoint_blocks d j b) L)

theorem stringWireA_pass (L : List FineLetter) (b : Bool) :
    (stringWireA d L).pass b = carrierString d (fun j => finePass d b j) L := rfl

theorem stringWireB_pass (L : List FineLetter) (b : Bool) :
    (stringWireB d L).pass b = carrierString d (fun j => (finePass d j b)ᴴ) L := rfl

/-- The vector `𝟙` of a string is not zero. -/
theorem stringOnes_ne (L : List FineLetter) : (fun _ : stringWire d L => (1 : ℂ)) ≠ 0 := by
  intro h
  have := congrFun h (stringWire_nonempty d L).some
  simp at this

/-- The vector `𝟙` of a string is transparent for the passages of Step 1 through its letters. -/
theorem stringWireA_ones (L : List FineLetter) (b : Bool) :
    Transparent ((stringWireA d L).pass b) (fun _ => 1) := by
    show Transparent (carrierString d (fun j => finePass d b j) L) (fun _ => 1)
    refine carrierString_transparent (f := fun j => finePass d b j) (fun j => ?_) L
    intro a a'
    obtain ⟨-, -, -, -, -, un⟩ := (fine_passages d).1 b j
    funext y
    simp only [Matrix.mulVec, dotProduct, passageBlock, mul_one]
    rw [un.second y a a']
    split_ifs <;> rfl

/-- **A string passed by the passages of Step 1 is a wire that the fine classes pass in the sense of (7h)**: the
Yang–Baxter relation of Step 1, and the transparent vector `𝟙`. -/
theorem stringWireA_bothSides (L : List FineLetter) : (stringWireA d L).BothSides d := by
  have ht := stringWireA_ones d L
  refine ⟨fun i i' _ => ?_, fun _ => 1, stringOnes_ne d L, ht false, ht true⟩
  show ProbeHalfBraid (finePass d i i') (carrierString d (fun j => finePass d i j) L)
    (carrierString d (fun j => finePass d i' j) L)
  exact carrierString_yb (f := fun j => finePass d i j) (g := fun j => finePass d i' j) _
    (fun j => (fine_passages d).2.1 i i' j) L

/-- The vector `𝟙` of a string is transparent for the inverses of the passages of its letters. -/
theorem stringWireB_ones (L : List FineLetter) (b : Bool) :
    Transparent ((stringWireB d L).pass b) (fun _ => 1) := by
    show Transparent (carrierString d (fun j => (finePass d j b)ᴴ) L) (fun _ => 1)
    refine carrierString_transparent (f := fun j => (finePass d j b)ᴴ) (fun j => ?_) L
    intro a a'
    obtain ⟨-, iso, coiso, cA, cB, un⟩ := (fine_passages d).1 j b
    have reflect := probeExchange_reflection _ iso coiso cA cB
    funext y
    simp only [Matrix.mulVec, dotProduct, passageBlock, mul_one, Matrix.conjTranspose_apply]
    rw [← star_sum, un.counit_second reflect a' y a]
    by_cases h1 : a = a' <;> by_cases h2 : a' = a <;> simp_all

/-- **A string passed by the inverses of the passages of its letters is a wire that the fine classes pass in the
sense of (7h)**: the relations of Step 1 read for the inverse passages, and the transparent vector `𝟙`. -/
theorem stringWireB_bothSides (L : List FineLetter) : (stringWireB d L).BothSides d := by
  have ht := stringWireB_ones d L
  refine ⟨fun i i' hii' => ?_, fun _ => 1, stringOnes_ne d L, ht false, ht true⟩
  show ProbeHalfBraid (finePass d i i') (carrierString d (fun j => (finePass d j i)ᴴ) L)
    (carrierString d (fun j => (finePass d j i')ᴴ) L)
  refine carrierString_yb (f := fun j => (finePass d j i)ᴴ) (g := fun j => (finePass d j i')ᴴ) _ (fun j => ?_) L
  have h := ((fine_passages d).2.1 j i' i).adjoint_all
  rwa [finePass_adjoint_of_ne d (Ne.symm hii')] at h

end SymPlGH.Paper.Section15Steps
