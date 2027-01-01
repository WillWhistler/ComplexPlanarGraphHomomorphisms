module

public import SymPlGH.Paper.Section15StepsSymmetryStrings

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.44(ii): symmetry of the passages of the objects of grade zero

For two strings `L`, `L'` of fine classes, the passage `c_{L,L'}` of `L` through `L'` (`stringCross`) is made of the
passages of the letters of `L` through the wire `L'`, which the fine classes pass by the passages of Step 1 through
its letters. The fine classes pass `L'` also by the inverses of the passages of its letters through them; letter by
letter, the passage of `L` through `L'` in this second way is the inverse of the passage of `L'` through `L`
(`stringPass_wireB`). Both ways satisfy the Yang–Baxter relation and have the transparent vector `𝟙`, so by part (i)
the two passages of the part of grade zero `X` of `L` through `L'` agree (`stringCross_twoWays`). With (15.keeps) and
the projection rule (15.projrule) this gives Lemma 15.44(ii):

* `stringCross_symm`: for the parts of grade zero `X`, `X'` of two strings, `c_{X,X'} c_{X',X} = 1` on `X' ⊗ X`;
* `crossObj_symm`: the same for every two objects of grade zero, ranges of realisable projections below the parts of
  grade zero, the passages compressed to the ranges;
* `GradeZeroRange.cross`, `GradeZeroRange.cross_symm`: **Lemma 15.44(ii)** for the objects of grade zero with the lists
  adjoined: the passage of `X` through `X'` is the inverse of the passage of `X'` through `X`.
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

/-! ### Linear algebra of the symmetry -/

section Algebra

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

private theorem kk {I J K I' J' K' : Type} [Fintype J] [Fintype J'] (a : Matrix I J ℂ) (a' : Matrix J K ℂ)
    (b : Matrix I' J' ℂ) (b' : Matrix J' K' ℂ) : (a ⊗ₖ b) * (a' ⊗ₖ b') = (a * a') ⊗ₖ (b * b') :=
  (Matrix.mul_kronecker_mul a a' b b').symm

/-- **The symmetry on the ranges**: if `C'` inverts `C` on the parts `P' ⊗ P` and `P ⊗ P'`, both intertwine these
parts, and both commute with projections `e ≤ P`, `e' ≤ P'` of the wire they pass, then `C` carries `e' ⊗ e` to
`e ⊗ e'`. -/
theorem symm_ranges (C : Matrix (A × B) (B × A) ℂ) (C' : Matrix (B × A) (A × B) ℂ) (P e : Matrix A A ℂ)
    (P' e' : Matrix B B ℂ) (h1 : C' * C * (P' ⊗ₖ P) = P' ⊗ₖ P) (h2 : C * C' * (P ⊗ₖ P') = P ⊗ₖ P')
    (h3 : C * (P' ⊗ₖ P) = (P ⊗ₖ P') * C) (h4 : C' * (P ⊗ₖ P') = (P' ⊗ₖ P) * C')
    (h5 : C * (P' ⊗ₖ e) = (e ⊗ₖ P') * C) (h6 : C' * (P ⊗ₖ e') = (e' ⊗ₖ P) * C')
    (hPe : P * e = e) (heP : e * P = e) (hPe' : P' * e' = e') (heP' : e' * P' = e') :
    C * (e' ⊗ₖ e) = (e ⊗ₖ e') * C := by
  have s1 : (e' ⊗ₖ (1 : Matrix A A ℂ)) * C' * (P ⊗ₖ P') = C' * (P ⊗ₖ e') := by
    rw [Matrix.mul_assoc, h4, ← Matrix.mul_assoc, kk, heP', Matrix.one_mul, h6]
  have s2 : e' ⊗ₖ P = C' * (P ⊗ₖ e') * C := by
    calc e' ⊗ₖ P = (e' ⊗ₖ (1 : Matrix A A ℂ)) * (P' ⊗ₖ P) := by rw [kk, heP', Matrix.one_mul]
      _ = (e' ⊗ₖ (1 : Matrix A A ℂ)) * (C' * C * (P' ⊗ₖ P)) := by rw [h1]
      _ = (e' ⊗ₖ (1 : Matrix A A ℂ)) * C' * (C * (P' ⊗ₖ P)) := by simp only [Matrix.mul_assoc]
      _ = (e' ⊗ₖ (1 : Matrix A A ℂ)) * C' * (P ⊗ₖ P') * C := by rw [h3]; simp only [Matrix.mul_assoc]
      _ = C' * (P ⊗ₖ e') * C := by rw [s1]
  have s3 : C * (e' ⊗ₖ P) = (P ⊗ₖ e') * C := by
    calc C * (e' ⊗ₖ P) = C * C' * (P ⊗ₖ e') * C := by rw [s2]; simp only [Matrix.mul_assoc]
      _ = C * C' * (P ⊗ₖ P') * ((1 : Matrix A A ℂ) ⊗ₖ e') * C := by
          rw [Matrix.mul_assoc (C * C') (P ⊗ₖ P'), kk, Matrix.mul_one, hPe']
      _ = (P ⊗ₖ P') * ((1 : Matrix A A ℂ) ⊗ₖ e') * C := by rw [h2]
      _ = (P ⊗ₖ e') * C := by rw [kk, Matrix.mul_one, hPe']
  calc C * (e' ⊗ₖ e) = C * (e' ⊗ₖ P) * (P' ⊗ₖ e) := by rw [Matrix.mul_assoc, kk, heP', hPe]
    _ = (P ⊗ₖ e') * (C * (P' ⊗ₖ e)) := by rw [s3, Matrix.mul_assoc]
    _ = (e ⊗ₖ e') * C := by rw [h5, ← Matrix.mul_assoc, kk, hPe, heP']

/-- **The compressed passages are inverse**: if `C' C = 1` on `P' ⊗ P` and `C` carries `e' ⊗ e` to `e ⊗ e'`, with
`e = i i^*`, `e' = i' i'^*` for isometries `i`, `i'` into the ranges of `P`, `P'`, then the compressions of `C'` and
`C` to the ranges are inverse. -/
theorem compress_inverse {Xo Xo' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo']
    (C : Matrix (A × B) (B × A) ℂ) (C' : Matrix (B × A) (A × B) ℂ) (P : Matrix A A ℂ) (P' : Matrix B B ℂ)
    (i : Matrix A Xo ℂ) (i' : Matrix B Xo' ℂ) (hi : iᴴ * i = 1) (hi' : i'ᴴ * i' = 1) (hPi : P * i = i)
    (hPi' : P' * i' = i') (h1 : C' * C * (P' ⊗ₖ P) = P' ⊗ₖ P)
    (hC : C * ((i' * i'ᴴ) ⊗ₖ (i * iᴴ)) = ((i * iᴴ) ⊗ₖ (i' * i'ᴴ)) * C) :
    ((i'ᴴ ⊗ₖ iᴴ) * C' * (i ⊗ₖ i')) * ((iᴴ ⊗ₖ i'ᴴ) * C * (i' ⊗ₖ i)) = 1 := by
  have hei : i * iᴴ * i = i := by rw [Matrix.mul_assoc, hi, Matrix.mul_one]
  have hei' : i' * i'ᴴ * i' = i' := by rw [Matrix.mul_assoc, hi', Matrix.mul_one]
  calc ((i'ᴴ ⊗ₖ iᴴ) * C' * (i ⊗ₖ i')) * ((iᴴ ⊗ₖ i'ᴴ) * C * (i' ⊗ₖ i))
      = (i'ᴴ ⊗ₖ iᴴ) * C' * (((i * iᴴ) ⊗ₖ (i' * i'ᴴ)) * C) * (i' ⊗ₖ i) := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (i ⊗ₖ i'), kk]
    _ = (i'ᴴ ⊗ₖ iᴴ) * (C' * C) * (((i' * i'ᴴ) ⊗ₖ (i * iᴴ)) * (i' ⊗ₖ i)) := by
        rw [← hC]; simp only [Matrix.mul_assoc]
    _ = (i'ᴴ ⊗ₖ iᴴ) * (C' * C * (P' ⊗ₖ P)) * (i' ⊗ₖ i) := by
        rw [kk, hei, hei']; simp only [Matrix.mul_assoc]; rw [kk, hPi, hPi']
    _ = 1 := by rw [h1, Matrix.mul_assoc, kk, hPi, hPi', kk, hi, hi', Matrix.one_kronecker_one]

end Algebra

section Wires

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  {d : FineCodeData X CR CL}

/-! ### A string passes the empty string and a product of wires letter by letter -/

/-- A string passes the empty wire trivially. -/
theorem stringPass_emptyPass : ∀ L : List FineLetter,
    stringPass d (fun b => emptyStrandPass (fineWire d b)) L = emptyStrandPass (stringWire d L)
  | [] => by
      ext ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
      simp [stringPass, emptyStrandPass] <;> rfl
  | l :: L => by
      refine passage_ext fun ⟨u, s⟩ ⟨u', s'⟩ => ?_
      show passageBlock (successiveCablePassage (letterPass d (fun b => emptyStrandPass (fineWire d b)) l)
        (stringPass d (fun b => emptyStrandPass (fineWire d b)) L)) (u, s) (u', s') = _
      rw [letterPass_of_herm (fun b a a' => emptyStrandPass_blocks.hermitian a a'), stringPass_emptyPass L,
        passageBlock_successiveCablePassage, passageBlock_emptyStrandPass, passageBlock_emptyStrandPass]
      have e : passageBlock (emptyStrandPass (stringWire d (l :: L))) (u, s) (u', s') =
          if ((u, s) : stringWire d (l :: L)) = (u', s') then 1 else 0 := passageBlock_emptyStrandPass _ _
      rw [e]
      by_cases h1 : u = u' <;> by_cases h2 : s = s' <;> simp [h1, h2]

/-- **A string passes a product of two wires letter by letter**: through the first, then through the second. -/
theorem stringPass_carrier {T₁ T₂ : Type} [Fintype T₁] [DecidableEq T₁] [Fintype T₂] [DecidableEq T₂]
    {p : ∀ b : Bool, Matrix (T₁ × fineWire d b) (fineWire d b × T₁) ℂ}
    {r : ∀ b : Bool, Matrix (T₂ × fineWire d b) (fineWire d b × T₂) ℂ}
    (hp : ∀ b, CheckerboardBlockProjections (p b)) (hr : ∀ b, CheckerboardBlockProjections (r b)) :
    ∀ L : List FineLetter, stringPass d (fun b => successiveCarrierPassage (p b) (r b)) L =
      successiveCarrierPassage (stringPass d p L) (stringPass d r L)
  | [] => by
      refine passage_ext (T := T₁ × T₂) (D := stringWire d []) fun a a' => ?_
      have h1 := FinePassedWire.stringPass_nil_block (d := d) (Tw := T₁ × T₂)
        (fun b => successiveCarrierPassage (p b) (r b)) a a'
      have h2 := passageBlock_successiveCarrierPassage (stringPass d p []) (stringPass d r []) a a'
      rw [Fintype.sum_unique, FinePassedWire.stringPass_nil_block, FinePassedWire.stringPass_nil_block,
        one_kronecker_one] at h2
      exact h1.trans h2.symm
  | l :: L => by
      show successiveCablePassage (letterPass d (fun b => successiveCarrierPassage (p b) (r b)) l)
          (stringPass d (fun b => successiveCarrierPassage (p b) (r b)) L) =
        successiveCarrierPassage (successiveCablePassage (letterPass d p l) (stringPass d p L))
          (successiveCablePassage (letterPass d r l) (stringPass d r L))
      rw [letterPass_of_herm (fun b => ((hp b).successiveCarrier (hr b)).hermitian),
        letterPass_of_herm (fun b => (hp b).hermitian), letterPass_of_herm (fun b => (hr b).hermitian),
        stringPass_carrier hp hr L]
      exact cable_successive_interchange _ _ _ _

variable (d)

/-- **The passage `c_{L,L'}` of a string `L` through a string `L'`**: the letters of `L` pass the wire `L'`, which the
fine classes pass by the passages of Step 1 through its letters. -/
def stringCross (L L' : List FineLetter) : Matrix (stringWire d L' × stringWire d L) (stringWire d L × stringWire d L') ℂ :=
  stringPass d (stringWireA d L').pass L

variable {d}

/-- **The second way is the inverse of the reverse passage**, letter by letter: the passage of `L` through `L'` by the
inverses of the passages of the letters of `L'` through the fine classes is the inverse of the passage of `L'`
through `L`. -/
theorem stringPass_wireB : ∀ L L' : List FineLetter,
    stringPass d (stringWireB d L').pass L = (stringPass d (stringWireA d L).pass L')ᴴ
  | [], L' => by
      have e : stringPass d (stringWireA d []).pass L' = emptyStrandPass (stringWire d L') :=
        stringPass_emptyPass L'
      rw [e]
      ext ⟨t, ⟨⟩⟩ ⟨⟨⟩, t'⟩
      change (stringPass d (stringWireB d L').pass [] : Matrix _ _ ℂ) (t, ()) ((), t') =
        star (emptyStrandPass (stringWire d L') ((), t') (t, ()))
      simp only [stringPass, emptyStrandPass, Matrix.of_apply]
      by_cases h : t = t'
      · subst h; simp <;> rfl
      · have h' : t' ≠ t := fun e => h e.symm
        simp [h, h'] <;> exact h'
  | l :: L, L' => by
      show successiveCablePassage (letterPass d (stringWireB d L').pass l)
        (stringPass d (stringWireB d L').pass L) = _
      rw [(stringWireB d L').letterPass_pass, stringPass_wireB L L']
      have e1 : (stringWireB d L').pass l.1 = (stringPass d (letterWireA d l.1).pass L')ᴴ :=
        carrierString_eq (letterWireA d l.1) L'
      have e2 : stringPass d (stringWireA d (l :: L)).pass L' =
          successiveCarrierPassage (stringPass d (letterWireA d l.1).pass L')
            (stringPass d (stringWireA d L).pass L') :=
        stringPass_carrier (fun b => (letterWireA d l.1).pass_blocks b) (fun b => (stringWireA d L).pass_blocks b) L'
      rw [e1, e2]
      exact (successiveCarrierPassage_adjoint _ _).symm

/-! ### The projection rule for a wire that the fine classes pass -/

/-- **The projection rule (15.projrule)** for a wire that the fine classes pass in the sense of (7h): the passage of
the part of grade zero of every string commutes with every realisable idempotent of the wire. -/
theorem projRule_wire (W : FinePassedWire d) (hW : W.BothSides d) {E : Matrix W.Tw W.Tw ℂ}
    (hE : E ∈ X.palette.currentCodeMapBank W.word W.word 0 0 W.chart W.chart) (hEE : E * E = E)
    (L : List FineLetter) (Pz : GradeZeroString d L) :
    stringPass d W.pass L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ E) *
        (Pz.P ⊗ₖ (1 : Matrix W.Tw W.Tw ℂ)) =
      (E ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) * stringPass d W.pass L *
        (Pz.P ⊗ₖ (1 : Matrix W.Tw W.Tw ℂ)) := by
  by_cases hE0 : E = 0
  · subst hE0
    simp only [Matrix.kronecker_zero, Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]
  have hboth := FinePassedWire.pair_bothSides W W hW hW
  obtain ⟨yb, t, ht, htL, htR⟩ := hboth
  have hv : bentVec E ≠ 0 := by
    intro h
    apply hE0
    ext i j
    exact congrFun h (i, j)
  have neutral := ((fineNeutralPrinted (FinePassedWire.pair W W) (bentVec E))
    (FinePassedWire.pair_bentVec_mem W W hE0 hE) hv).2 yb ⟨t, ht, htL, htR⟩ L Pz
  obtain ⟨-, U, hUP, hUU, hU⟩ := neutral
  rw [FinePassedWire.pair_stringPass, ← objectPassPair_eq] at hU
  exact string_projection_rule W L Pz hEE hE0 ⟨U, hUP, hUU, hU⟩

/-! ### Lemma 15.44(ii) for the parts of grade zero -/

/-- **The two ways agree on the part of grade zero** (Lemma 15.44(i) at the wire `L'`): on `X ⊗ L'`, `X` the part of
grade zero of `L`, the passage of `L` through `L'` is the inverse of the passage of `L'` through `L`. -/
theorem stringCross_twoWays (L L' : List FineLetter) (Pz : GradeZeroString d L) :
    (stringCross d L' L)ᴴ * (Pz.P ⊗ₖ (1 : Matrix (stringWire d L') (stringWire d L') ℂ)) =
      stringCross d L L' * (Pz.P ⊗ₖ (1 : Matrix (stringWire d L') (stringWire d L') ℂ)) := by
  have h := passage_twoWays (stringWireA d L') (stringWireB d L')
    (1 : Matrix (stringWire d L') (stringWire d L') ℂ) (stringWire_one_mem d L')
    (stringWireA_bothSides d L') (stringWireB_bothSides d L') (fun _ => 1) (stringWireA_ones d L')
    (fun b => by rw [Matrix.one_mulVec]; exact stringWireB_ones d L' b)
    (by rw [Matrix.one_mulVec]; exact stringOnes_ne d L') L Pz
  simp only [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul] at h
  have e : (stringCross d L' L)ᴴ = stringPass d (stringWireB d L').pass L := (stringPass_wireB L L').symm
  rw [e]
  exact h

/-- **The passage of `L'` through `L` intertwines the parts of grade zero**, by (15.keeps) and the projection rule. -/
theorem stringCross_intertwine (L L' : List FineLetter) (Pz : GradeZeroString d L) (Pz' : GradeZeroString d L') :
    stringCross d L' L * (Pz'.P ⊗ₖ Pz.P) = (Pz.P ⊗ₖ Pz'.P) * stringCross d L' L := by
  have hK : stringCross d L' L * (Pz'.P ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) =
      ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Pz'.P) * stringCross d L' L :=
    keeps_gradeZero (stringWireA d L) L' Pz' (stringOnes_ne d L) (fun l _ => stringWireA_ones d L l.1)
  have hR := projRule_wire (stringWireA d L) (stringWireA_bothSides d L) Pz.actual Pz.idem L' Pz'
  change stringCross d L' L * ((1 : Matrix (stringWire d L') (stringWire d L') ℂ) ⊗ₖ Pz.P) *
      (Pz'.P ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) =
    (Pz.P ⊗ₖ (1 : Matrix (stringWire d L') (stringWire d L') ℂ)) * stringCross d L' L *
      (Pz'.P ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) at hR
  calc stringCross d L' L * (Pz'.P ⊗ₖ Pz.P)
      = stringCross d L' L * ((1 : Matrix (stringWire d L') (stringWire d L') ℂ) ⊗ₖ Pz.P) *
          (Pz'.P ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    _ = (Pz.P ⊗ₖ (1 : Matrix (stringWire d L') (stringWire d L') ℂ)) *
          (((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Pz'.P) * stringCross d L' L) := by
        rw [hR, Matrix.mul_assoc, hK]
    _ = (Pz.P ⊗ₖ Pz'.P) * stringCross d L' L := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- **Lemma 15.44(ii) for the parts of grade zero**: for the parts of grade zero `X`, `X'` of two strings `L`, `L'`,
the passage of `X` through `X'` is the inverse of the passage of `X'` through `X`: `c_{X,X'} c_{X',X} = 1` on
`X' ⊗ X`. -/
theorem stringCross_symm (L L' : List FineLetter) (Pz : GradeZeroString d L) (Pz' : GradeZeroString d L') :
    stringCross d L L' * stringCross d L' L * (Pz'.P ⊗ₖ Pz.P) = Pz'.P ⊗ₖ Pz.P := by
  have hU := ((stringWireA d L).string_unitary L').1
  change (stringCross d L' L)ᴴ * stringCross d L' L = 1 at hU
  have hW := stringCross_twoWays L L' Pz
  have hI := stringCross_intertwine L L' Pz Pz'
  calc stringCross d L L' * stringCross d L' L * (Pz'.P ⊗ₖ Pz.P)
      = stringCross d L L' * (Pz.P ⊗ₖ (1 : Matrix (stringWire d L') (stringWire d L') ℂ)) *
          (((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Pz'.P) * stringCross d L' L) := by
        rw [Matrix.mul_assoc (stringCross d L L') (stringCross d L' L), hI,
          Matrix.mul_assoc (stringCross d L L') (Pz.P ⊗ₖ (1 : Matrix (stringWire d L') (stringWire d L') ℂ)),
          ← Matrix.mul_assoc (Pz.P ⊗ₖ (1 : Matrix (stringWire d L') (stringWire d L') ℂ)),
          ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    _ = (stringCross d L' L)ᴴ * (Pz.P ⊗ₖ (1 : Matrix (stringWire d L') (stringWire d L') ℂ)) *
          (((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Pz'.P) * stringCross d L' L) := by rw [hW]
    _ = (stringCross d L' L)ᴴ * (stringCross d L' L * (Pz'.P ⊗ₖ Pz.P)) := by
        rw [hI, Matrix.mul_assoc (stringCross d L' L)ᴴ (Pz.P ⊗ₖ (1 : Matrix (stringWire d L') (stringWire d L') ℂ)),
          ← Matrix.mul_assoc (Pz.P ⊗ₖ (1 : Matrix (stringWire d L') (stringWire d L') ℂ)),
          ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    _ = Pz'.P ⊗ₖ Pz.P := by rw [← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- **The passage of `L'` through `L` commutes with a realisable projection `e` of the wire below `P`**:
`c (P' ⊗ e) = (e ⊗ P') c`. -/
theorem stringCross_wireProj (L L' : List FineLetter) (Pz : GradeZeroString d L) (Pz' : GradeZeroString d L')
    {e : Matrix (stringWire d L) (stringWire d L) ℂ}
    (he : e ∈ X.palette.currentCodeMapBank (stringWord d L) (stringWord d L) 0 0 (stringChart d L) (stringChart d L))
    (hee : e * e = e) :
    stringCross d L' L * (Pz'.P ⊗ₖ e) = (e ⊗ₖ Pz'.P) * stringCross d L' L := by
  have hK : stringCross d L' L * (Pz'.P ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) =
      ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Pz'.P) * stringCross d L' L :=
    keeps_gradeZero (stringWireA d L) L' Pz' (stringOnes_ne d L) (fun l _ => stringWireA_ones d L l.1)
  have hR := projRule_wire (stringWireA d L) (stringWireA_bothSides d L) he hee L' Pz'
  change stringCross d L' L * ((1 : Matrix (stringWire d L') (stringWire d L') ℂ) ⊗ₖ e) *
      (Pz'.P ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) =
    (e ⊗ₖ (1 : Matrix (stringWire d L') (stringWire d L') ℂ)) * stringCross d L' L *
      (Pz'.P ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) at hR
  calc stringCross d L' L * (Pz'.P ⊗ₖ e)
      = stringCross d L' L * ((1 : Matrix (stringWire d L') (stringWire d L') ℂ) ⊗ₖ e) *
          (Pz'.P ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    _ = (e ⊗ₖ (1 : Matrix (stringWire d L') (stringWire d L') ℂ)) *
          (((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Pz'.P) * stringCross d L' L) := by
        rw [hR, Matrix.mul_assoc, hK]
    _ = (e ⊗ₖ Pz'.P) * stringCross d L' L := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- **Lemma 15.44(ii) for objects of grade zero**: let `i`, `i'` be isometries onto the ranges of realisable
projections `e = i i^*`, `e' = i' i'^*` below the parts of grade zero of two strings `L`, `L'`. The passage of the
range of `e` through that of `e'`, the passage of `L` through `L'` compressed to the ranges, is the inverse of the
passage of the range of `e'` through that of `e`. -/
theorem crossObj_symm (L L' : List FineLetter) (Pz : GradeZeroString d L) (Pz' : GradeZeroString d L')
    {Xo Xo' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo']
    (i : Matrix (stringWire d L) Xo ℂ) (i' : Matrix (stringWire d L') Xo' ℂ) (hi : iᴴ * i = 1) (hi' : i'ᴴ * i' = 1)
    (hPi : Pz.P * i = i) (hPi' : Pz'.P * i' = i')
    (he : i * iᴴ ∈ X.palette.currentCodeMapBank (stringWord d L) (stringWord d L) 0 0 (stringChart d L)
      (stringChart d L))
    (he' : i' * i'ᴴ ∈ X.palette.currentCodeMapBank (stringWord d L') (stringWord d L') 0 0 (stringChart d L')
      (stringChart d L')) :
    ((i'ᴴ ⊗ₖ iᴴ) * stringCross d L L' * (i ⊗ₖ i')) * ((iᴴ ⊗ₖ i'ᴴ) * stringCross d L' L * (i' ⊗ₖ i)) = 1 := by
  have idem : ∀ {Z W : Type} [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W] (j : Matrix Z W ℂ), jᴴ * j = 1 →
      j * jᴴ * (j * jᴴ) = j * jᴴ := fun j hj => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc jᴴ, hj, Matrix.one_mul]
  have hPe : Pz.P * (i * iᴴ) = i * iᴴ := by rw [← Matrix.mul_assoc, hPi]
  have hPe' : Pz'.P * (i' * i'ᴴ) = i' * i'ᴴ := by rw [← Matrix.mul_assoc, hPi']
  have heP : i * iᴴ * Pz.P = i * iᴴ := by
    have h := congrArg Matrix.conjTranspose hPe
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Pz.herm, Matrix.mul_assoc] using h
  have heP' : i' * i'ᴴ * Pz'.P = i' * i'ᴴ := by
    have h := congrArg Matrix.conjTranspose hPe'
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Pz'.herm, Matrix.mul_assoc] using h
  refine compress_inverse (stringCross d L' L) (stringCross d L L') Pz.P Pz'.P i i' hi hi' hPi hPi'
    (stringCross_symm L L' Pz Pz') ?_
  exact symm_ranges (stringCross d L' L) (stringCross d L L') Pz.P (i * iᴴ) Pz'.P (i' * i'ᴴ)
    (stringCross_symm L L' Pz Pz') (stringCross_symm L' L Pz' Pz) (stringCross_intertwine L L' Pz Pz')
    (stringCross_intertwine L' L Pz' Pz) (stringCross_wireProj L L' Pz Pz' he (idem i hi))
    (stringCross_wireProj L' L Pz' Pz he' (idem i' hi')) hPe heP hPe' heP'

end Wires

/-! ### Lemma 15.44(ii) for the objects of grade zero with the lists adjoined -/

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

/-- **The passage of an object of grade zero `X` through an object of grade zero `X'`**: the passage of the string of
`X` through that of `X'`, letter by letter by the passages of Step 1, compressed to the ranges. -/
def GradeZeroRange.cross (X X' : GradeZeroRange M d sort pc FP) : Matrix (X'.Xo × X.Xo) (X.Xo × X'.Xo) ℂ :=
  (X'.inclᴴ ⊗ₖ X.inclᴴ) * stringCross d X.word X'.word * (X.incl ⊗ₖ X'.incl)

/-- The projection onto an object of grade zero is realisable on its string. -/
theorem GradeZeroRange.proj_mem (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr)
    (X : GradeZeroRange M d sort pc FP) :
    X.incl * X.inclᴴ ∈ M.X.palette.currentCodeMapBank (stringWord d X.word) (stringWord d X.word) 0 0
      (stringChart d X.word) (stringChart d X.word) := by
  rcases X.admitted with h | h
  · rw [h]; exact X.part.actual
  · have k := lxfer.mem_lift h.2.1
    simp only [SymPlGH.Evaluation.Odd.Record.liftCurrent_zero_fun] at k
    exact k

/-- **Lemma 15.44(ii)**, with the lists adjoined: for two objects `X`, `X'` of grade zero, the passage of `X` through
`X'` is the inverse of the passage of `X'` through `X`. -/
theorem GradeZeroRange.cross_symm (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr)
    (X X' : GradeZeroRange M d sort pc FP) : X.cross X' * X'.cross X = 1 :=
  crossObj_symm X.word X'.word X.part X'.part X.incl X'.incl X.iso X'.iso X.part_mul_incl X'.part_mul_incl
    (X.proj_mem lxfer) (X'.proj_mem lxfer)

end Shores

end SymPlGH.Paper.Section15Steps
