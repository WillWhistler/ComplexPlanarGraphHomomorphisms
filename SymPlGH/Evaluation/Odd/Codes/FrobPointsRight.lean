module

public import SymPlGH.Evaluation.Odd.Codes.FrobCopyPoints
public import SymPlGH.Even.Record.ResolvedRight

@[expose] public section

attribute [local simp] Function.swap

/-!
# The opened readers at the points of a COPY code are right linear

Lemma 13.23 (the opening of a natural action at a copy of the code is a bimodule
projection), Lemma 13.19 (opened points; the passage of a line through the frame).

The images of the points of a COPY code at a slot pass the regular frame through the line of the code: the passage of
the line through the frame is the crossing `X` of the line over the frame word (`Coords.lineCableMat`), and in the
coordinates of a resolution `m (γ ⊗ 1) = m (1 ⊗ γ) c_Dᴴ` (`FrameResolution.copyPoints_imagesPass`, from the passage
of a slot embedding through the frame word, `Coords.m_mul_gmat_kronecker_one`), with `c_D = (1 ⊗ ιᴴ) Xᴴ (ι ⊗ 1)` the
compressed adjoint crossing (`FrameResolution.lineCompress`).

A reader of a carrier by the points of a COPY code `s`, natural for the passage of every code `t` through the carrier
and through the line of `s` (`F.T t s`), is natural for the passages of the frame:

* the adjoint crossing of the line over a word is the successive passage of the adjoint crossings of the line with the
  letters (`FrobCodeFamily.lineCrossOver_cons_conjTranspose`), each of which is, on the code of its letter, the
  passage of the letter through the line (the opposite law of the crossings, `cross_conjTranspose_eq`);
* so the reader is natural for the cable of the carrier over every word cut to the codes and the adjoint crossing
  (`FrobCodeFamily.cable_readerNatural_lineCrossOver`, by `successiveCablePassage_readerNatural` and
  `passReaderNatural_restrict`), and in the coordinates of a resolution for the passage of the regular frame through the
  carrier and `c_D` (`FrameResolution.carrierPass_readerNatural`, by `compressed_passReaderNatural`).

Hence the opened readers of the points are right linear (`FrameResolution.copyPointsRight`, from
`pointReadersRight_of_lines`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
open SymPlGH.Evaluation.Frames (ResolvedReader SortPoints frameColOf)
open scoped Matrix Kronecker

section Passages

variable {Y Z U S : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype U] [DecidableEq U]
  [Fintype S] [DecidableEq S]

/-- The blocks of a passage cut on its input. -/
theorem passageBlock_mul_kronecker_one (M : Matrix (Y × U) (U × Y) ℂ) (R : Matrix U U ℂ) (a c : U) :
    passageBlock (M * (R ⊗ₖ (1 : Matrix Y Y ℂ))) a c = ∑ b, R b c • passageBlock M a b := by
  ext y z
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Two passages with the same blocks are equal. -/
theorem passage_ext_block {M N : Matrix (Y × U) (U × Y) ℂ} (h : ∀ a c, passageBlock M a c = passageBlock N a c) :
    M = N := by
  ext ⟨y, a⟩ ⟨c, z⟩
  exact congrFun (congrFun (h a c) y) z

/-- **A successive passage cut on its input** by a Kronecker product is the successive passage of the cut passages. -/
theorem successiveCablePassage_mul_kronecker (A : Matrix (Y × U) (U × Y) ℂ) (B : Matrix (Y × S) (S × Y) ℂ)
    (P : Matrix U U ℂ) (Q : Matrix S S ℂ) :
    successiveCablePassage A B * ((P ⊗ₖ Q) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      successiveCablePassage (A * (P ⊗ₖ (1 : Matrix Y Y ℂ))) (B * (Q ⊗ₖ (1 : Matrix Y Y ℂ))) := by
  refine passage_ext_block fun a c => ?_
  obtain ⟨u, s⟩ := a
  obtain ⟨v, t⟩ := c
  rw [passageBlock_mul_kronecker_one, passageBlock_successiveCablePassage, passageBlock_mul_kronecker_one,
    passageBlock_mul_kronecker_one, Fintype.sum_prod_type]
  simp only [passageBlock_successiveCablePassage, kroneckerMap_apply, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun v' _ => ?_
  rw [smul_smul, mul_comm]

/-- **A reader natural for two passages is natural for the successive passage** (the step of
`cablePass_readerNatural`). -/
theorem successiveCablePassage_readerNatural {A : Matrix (Y × U) (U × Y) ℂ} {B : Matrix (Y × S) (S × Y) ℂ}
    {L : Matrix (Z × U) (U × Z) ℂ} {L' : Matrix (Z × S) (S × Z) ℂ} {ρ : Z → Matrix Y Y ℂ}
    (hA : PassReaderNatural A L ρ) (hB : PassReaderNatural B L' ρ) :
    PassReaderNatural (successiveCablePassage A B) (successiveCablePassage L L') ρ := by
  rintro ⟨u, s⟩ ⟨v, t⟩ x
  rw [passageBlock_successiveCablePassage, Matrix.mul_assoc, hB s t x, Fintype.sum_prod_type]
  simp only [Matrix.mul_sum, Matrix.mul_smul, ← Matrix.mul_assoc, hA u v]
  simp only [Matrix.sum_mul, Matrix.smul_mul, Finset.smul_sum, smul_smul, passageBlock_successiveCablePassage,
    Matrix.mul_apply, Finset.sum_smul, Matrix.mul_assoc]
  refine (Finset.sum_congr rfl fun t' _ => Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun v' _ => Finset.sum_congr rfl fun t' _ => ?_
  refine Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl fun x'' _ => Finset.sum_congr rfl fun x' _ => by rw [mul_comm]

omit [DecidableEq S] in
/-- The slice of a line passage cut on its input. -/
theorem lineSlice_mul_kronecker_one (M : Matrix (Z × U) (U × Z) ℂ) (P : Matrix U U ℂ) (x' x : Z) :
    lineSlice (M * (P ⊗ₖ (1 : Matrix Z Z ℂ))) x' x = lineSlice M x' x * P := by
  ext b c
  simp only [lineSlice, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [DecidableEq S] in
/-- The slice of a line passage cut on its output. -/
theorem lineSlice_one_kronecker_mul (M : Matrix (Z × U) (U × Z) ℂ) (P : Matrix U U ℂ) (x' x : Z) :
    lineSlice (((1 : Matrix Z Z ℂ) ⊗ₖ P) * M) x' x = P * lineSlice M x' x := by
  ext b c
  simp only [lineSlice, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [DecidableEq S] in
/-- **Naturality for passages cut to the support of the passed code**: for a projection `P` of the passed code
which the line passage keeps, a reader natural for a passage is natural for the passage and the line passage cut on
their inputs by `P`. -/
theorem passReaderNatural_restrict {pass : Matrix (Y × U) (U × Y) ℂ} {line : Matrix (Z × U) (U × Z) ℂ}
    {ρ : Z → Matrix Y Y ℂ} (P : Matrix U U ℂ) (hP : P * P = P)
    (hline : line * (P ⊗ₖ (1 : Matrix Z Z ℂ)) = ((1 : Matrix Z Z ℂ) ⊗ₖ P) * line)
    (nat : PassReaderNatural pass line ρ) :
    PassReaderNatural (pass * (P ⊗ₖ (1 : Matrix Y Y ℂ))) (line * (P ⊗ₖ (1 : Matrix Z Z ℂ))) ρ := by
  rw [passReaderNatural_iff] at nat ⊢
  intro x
  have hcomm : ∀ x' x : Z, lineSlice line x' x * P = P * lineSlice line x' x := fun x' x => by
    rw [← lineSlice_mul_kronecker_one, ← lineSlice_one_kronecker_mul, hline]
  have hswap : (P ⊗ₖ (1 : Matrix Y Y ℂ)) * ((1 : Matrix U U ℂ) ⊗ₖ ρ x) =
      ((1 : Matrix U U ℂ) ⊗ₖ ρ x) * (P ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
  simp only [lineSlice_mul_kronecker_one]
  calc pass * (P ⊗ₖ (1 : Matrix Y Y ℂ)) * ((1 : Matrix U U ℂ) ⊗ₖ ρ x)
      = pass * ((1 : Matrix U U ℂ) ⊗ₖ ρ x) * (P ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [Matrix.mul_assoc, hswap, ← Matrix.mul_assoc]
    _ = ∑ x', (ρ x' ⊗ₖ (1 : Matrix U U ℂ)) * pass * (lineSlice line x' x ⊗ₖ (1 : Matrix Y Y ℂ)) *
          (P ⊗ₖ (1 : Matrix Y Y ℂ)) := by rw [nat x, Matrix.sum_mul]
    _ = _ := by
        refine Finset.sum_congr rfl fun x' _ => ?_
        have h3 : P * (lineSlice line x' x * P) = lineSlice line x' x * P := by
          rw [← Matrix.mul_assoc, ← hcomm, Matrix.mul_assoc, hP]
        have key : (P ⊗ₖ (1 : Matrix Y Y ℂ)) * ((lineSlice line x' x * P) ⊗ₖ (1 : Matrix Y Y ℂ)) =
            (lineSlice line x' x ⊗ₖ (1 : Matrix Y Y ℂ)) * (P ⊗ₖ (1 : Matrix Y Y ℂ)) := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h3]
        simp only [Matrix.mul_assoc]
        rw [key]

end Passages

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-- **The crossing of the line of a code over a word** (Lemma 13.19), on the coordinates of the word
and of the line: the
line in front crosses the letters of the word one by one to the back. -/
def lineCrossOver (s : σ) (w : List σ) : Matrix (F.word w × (F.code s).H) ((F.code s).H × F.word w) ℂ :=
  (mat (F.crossOver s w)).submatrix (wordSnoc (fun t => (F.code t).H) w s).symm
    (wordCons (fun t => (F.code t).H) s w).symm

variable {F} {s : σ}

/-- For a COPY code, crossing a line over the empty word is the identity. -/
theorem lineCrossOver_nil_apply (hs : (F.code s).IsCopy) (x y : (F.code s).H) :
    F.lineCrossOver s [] ((), x) (y, ()) = if x = y then 1 else 0 := by
  show F.wordProj [s] (x, ()) (y, ()) = _
  rw [F.wordProj_single]
  show (F.code s).P x y = _
  rw [hs.1, Matrix.one_apply]

/-- Crossing a line over `a :: w` expands through the crossing over `w` and the self-crossing with
    `a`. -/
theorem lineCrossOver_cons_apply (a : σ) (w : List σ) (c : (F.code a).H) (t : F.word w) (x y : (F.code s).H)
    (b : (F.code a).H) (t' : F.word w) :
    F.lineCrossOver s (a :: w) ((c, t), x) (y, (b, t')) =
      ∑ a₃, ∑ s₃, ∑ t₃, (F.code a).P c a₃ * F.lineCrossOver s w (t, x) (s₃, t₃) *
        ((F.T s a * ((F.code s).P ⊗ₖ (F.code a).P)) (a₃, s₃) (y, b) * F.wordProj w t₃ t') := by
  have h1 : ∀ (a₃ : (F.code a).H) (s₃ : (F.code s).H) (t₃ : F.word w),
      mat (F.onRest a (F.crossOver s w)) (c, (wordSnoc (fun t => (F.code t).H) w s).symm (t, x)) (a₃, (s₃, t₃)) =
        (F.code a).P c a₃ * F.lineCrossOver s w (t, x) (s₃, t₃) := by
    intro a₃ s₃ t₃
    show F.wordProj [a] (c, ()) (a₃, ()) * mat (F.crossOver s w) _ (s₃, t₃) = _
    rw [F.wordProj_single]
    rfl
  have h2 : ∀ (a₃ : (F.code a).H) (s₃ : (F.code s).H) (t₃ : F.word w),
      mat (F.onFirstTwo w (F.sym s a)) (a₃, (s₃, t₃)) (y, (b, t')) =
        (F.T s a * ((F.code s).P ⊗ₖ (F.code a).P)) (a₃, s₃) (y, b) * F.wordProj w t₃ t' := fun _ _ _ => rfl
  show ∑ j : (F.code a).H × ((F.code s).H × F.word w),
      mat (F.onRest a (F.crossOver s w)) (c, (wordSnoc (fun t => (F.code t).H) w s).symm (t, x)) j *
        mat (F.onFirstTwo w (F.sym s a)) j (y, (b, t')) = _
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a₃ _ => Finset.sum_congr rfl fun s₃ _ => Finset.sum_congr rfl fun t₃ _ =>
    congrArg₂ (· * ·) (h1 a₃ s₃ t₃) (h2 a₃ s₃ t₃)

/-- For a COPY code, the line crossing absorbs the word projection. -/
theorem lineCrossOver_mul_wordProj_copy (hs : (F.code s).IsCopy) (w : List σ) (t : F.word w) (x s₃ : (F.code s).H)
    (t' : F.word w) :
    ∑ t₃, F.lineCrossOver s w (t, x) (s₃, t₃) * F.wordProj w t₃ t' = F.lineCrossOver s w (t, x) (s₃, t') := by
  have e : ∑ j : (F.code s).H × F.word w,
      F.lineCrossOver s w (t, x) j * F.wordProj (s :: w) j (s₃, t') = F.lineCrossOver s w (t, x) (s₃, t') :=
    congrFun (congrFun (F.mul_wordProj (mat_isDiagram (F.crossOver s w)))
      ((wordSnoc (fun t => (F.code t).H) w s).symm (t, x))) (s₃, t')
  have hw : ∀ (s₄ : (F.code s).H) (t₃ : F.word w),
      F.wordProj (s :: w) (s₄, t₃) (s₃, t') = (if s₄ = s₃ then 1 else 0) * F.wordProj w t₃ t' := by
    intro s₄ t₃
    show (F.code s).P s₄ s₃ * F.wordProj w t₃ t' = _
    rw [hs.1, Matrix.one_apply]
  rw [Fintype.sum_prod_type] at e
  simp only [hw, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  exact e

/-- For a COPY code, the cut crossing absorbs the projection of the other code. -/
theorem cross_mul_proj_copy (hs : (F.code s).IsCopy) (a : σ) (c : (F.code a).H) (s₃ y : (F.code s).H)
    (b : (F.code a).H) :
    ∑ a₃, (F.code a).P c a₃ * (F.T s a * ((F.code s).P ⊗ₖ (F.code a).P)) (a₃, s₃) (y, b) =
      (F.T s a * ((F.code s).P ⊗ₖ (F.code a).P)) (c, s₃) (y, b) := by
  have hG : ((F.code a).P ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)) *
      (F.T s a * ((F.code s).P ⊗ₖ (F.code a).P)) = F.T s a * ((F.code s).P ⊗ₖ (F.code a).P) := by
    rw [F.T_support, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, (F.code a).idem, hs.1, Matrix.mul_one]
  have e := congrFun (congrFun hG (c, s₃)) (y, b)
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
  simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at e
  exact e

/-- For a COPY code, the entry of the line crossing over `a :: w` is the sum over `s₃` of the line
    crossing over `w` times the cut self-crossing of `s` and `a`. -/
theorem lineCrossOver_cons_apply_copy (hs : (F.code s).IsCopy) (a : σ) (w : List σ) (c : (F.code a).H) (t : F.word w)
    (x y : (F.code s).H) (b : (F.code a).H) (t' : F.word w) :
    F.lineCrossOver s (a :: w) ((c, t), x) (y, (b, t')) =
      ∑ s₃, F.lineCrossOver s w (t, x) (s₃, t') * (F.T s a * ((F.code s).P ⊗ₖ (F.code a).P)) (c, s₃) (y, b) := by
  rw [lineCrossOver_cons_apply]
  calc ∑ a₃, ∑ s₃, ∑ t₃, (F.code a).P c a₃ * F.lineCrossOver s w (t, x) (s₃, t₃) *
        ((F.T s a * ((F.code s).P ⊗ₖ (F.code a).P)) (a₃, s₃) (y, b) * F.wordProj w t₃ t')
      = ∑ s₃, (∑ t₃, F.lineCrossOver s w (t, x) (s₃, t₃) * F.wordProj w t₃ t') *
          ∑ a₃, (F.code a).P c a₃ * (F.T s a * ((F.code s).P ⊗ₖ (F.code a).P)) (a₃, s₃) (y, b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s₃ _ => ?_
        rw [Finset.sum_mul_sum, Finset.sum_comm]
        exact Finset.sum_congr rfl fun a₃ _ => Finset.sum_congr rfl fun t₃ _ => by ring
    _ = _ := Finset.sum_congr rfl fun s₃ _ => by
        rw [lineCrossOver_mul_wordProj_copy hs, cross_mul_proj_copy hs]

/-- **The adjoint crossing of a line over a word is the successive passage of its adjoint crossings with the
letters** (for the line of a COPY code). -/
theorem lineCrossOver_cons_conjTranspose (hs : (F.code s).IsCopy) (a : σ) (w : List σ) :
    (F.lineCrossOver s (a :: w))ᴴ =
      successiveCablePassage (F.T s a * ((F.code s).P ⊗ₖ (F.code a).P))ᴴ (F.lineCrossOver s w)ᴴ := by
  ext ⟨y, b, t'⟩ ⟨⟨c, t⟩, x⟩
  rw [conjTranspose_apply, lineCrossOver_cons_apply_copy hs]
  show star (∑ s₃, F.lineCrossOver s w (t, x) (s₃, t') * (F.T s a * ((F.code s).P ⊗ₖ (F.code a).P)) (c, s₃) (y, b)) =
    (passageBlock (F.T s a * ((F.code s).P ⊗ₖ (F.code a).P))ᴴ b c * passageBlock (F.lineCrossOver s w)ᴴ t' t) y x
  simp only [passageBlock, Matrix.mul_apply, conjTranspose_apply, star_sum, star_mul']
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The adjoint crossing of the line of a COPY code with a letter is the passage of the letter through the line, cut to
the code of the letter. -/
theorem cross_conjTranspose_eq (hs : (F.code s).IsCopy) (a : σ) :
    (F.T s a * ((F.code s).P ⊗ₖ (F.code a).P))ᴴ =
      F.T a s * ((F.code a).P ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)) := by
  rw [F.opposite a s, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker, (F.code s).adj,
    (F.code a).adj, hs.1, (F.laws a s).support]

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **A reader of a carrier by a COPY code is natural for the cable over every word cut to the codes and the adjoint
crossing of the line over the word**, when it is natural for the passage of every code through the carrier and through
the line of the code. -/
theorem cable_readerNatural_lineCrossOver (hs : (F.code s).IsCopy) (V : F.Carrier Y) (ρ : (F.code s).H → Matrix Y Y ℂ)
    (nat : ∀ t, PassReaderNatural (V.pass t) (F.T t s) ρ) :
    ∀ w : List σ, PassReaderNatural (V.cable w * (F.wordProj w ⊗ₖ (1 : Matrix Y Y ℂ))) (F.lineCrossOver s w)ᴴ ρ
  | [] => by
    intro a c x
    have hb : ∀ a c, passageBlock (V.cable [] * (F.wordProj [] ⊗ₖ (1 : Matrix Y Y ℂ))) a c = 1 := by
      intro a c
      ext y z
      show (V.cable [] * ((1 : Matrix (F.word []) (F.word []) ℂ) ⊗ₖ (1 : Matrix Y Y ℂ))) (y, a) (c, z) = _
      rw [Matrix.one_kronecker_one, Matrix.mul_one, V.cable_nil]
      rfl
    have hl : ∀ b x', passageBlock (F.lineCrossOver s [])ᴴ b c x' x = if x' = x then 1 else 0 := by
      intro b x'
      show star (F.lineCrossOver s [] ((), x) (x', ())) = _
      rw [lineCrossOver_nil_apply hs]
      by_cases h : x' = x
      · subst h
        simp
      · simp [h, Ne.symm h]
    simp only [hb, hl, Matrix.one_mul, Matrix.mul_one, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    simp [show Fintype.card (F.word []) = 1 from rfl]
  | a :: w => by
    have e1 : V.cable (a :: w) * (F.wordProj (a :: w) ⊗ₖ (1 : Matrix Y Y ℂ)) =
        successiveCablePassage (V.pass a * ((F.code a).P ⊗ₖ (1 : Matrix Y Y ℂ)))
          (V.cable w * (F.wordProj w ⊗ₖ (1 : Matrix Y Y ℂ))) :=
      successiveCablePassage_mul_kronecker (V.pass a) (V.cable w) (F.code a).P (F.wordProj w)
    have e2 : (F.lineCrossOver s (a :: w))ᴴ =
        successiveCablePassage (F.T a s * ((F.code a).P ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)))
          (F.lineCrossOver s w)ᴴ := by
      rw [lineCrossOver_cons_conjTranspose hs, cross_conjTranspose_eq hs]
    rw [e1, e2]
    exact successiveCablePassage_readerNatural
      (passReaderNatural_restrict (F.code a).P (F.code a).idem (F.laws a s).support (nat a))
      (cable_readerNatural_lineCrossOver hs V ρ nat w)

namespace Coords

variable (C : F.Coords) in
/-- The slot embeddings of the points lie in the regular frame. -/
theorem P_mul_gmat (s : σ) (x : C.X s) : C.frameCode.P * C.gmat s x = C.gmat s x := by
  set E : Matrix C.frameCode.H (F.word [s]) ℂ := mat (C.frameEmb s x) with hE
  set I : Matrix C.frameCode.H (F.word [s]) ℂ :=
    mat (F.insertAt C.frameWord (C.framePos ⟨s, x⟩) s (C.frameWord_get ⟨s, x⟩)) with hI
  have hEI : E = C.frameCode.P * I := rfl
  have hPE : C.frameCode.P * E = E := by rw [hEI, ← Matrix.mul_assoc, C.frameCode.idem]
  ext a h
  exact congrFun (congrFun hPE a) _

namespace FrameResolution

variable {C : F.Coords} {k : ℕ} (R : C.FrameResolution k)

/-- **The passage of the regular frame through the line of a code** (Lemma 13.19), in the coordinates of the
resolution: the compressed adjoint of the crossing of the line over the frame word. -/
def lineCompress (s : σ) : Matrix ((F.code s).H × Fin k) (Fin k × (F.code s).H) ℂ :=
  passCompress R.ι (C.lineCableMat s)ᴴ

/-- **A natural reader by a COPY code is natural for the passages of the regular frame** through the carrier and
through the line of the code, in the coordinates of a resolution. -/
theorem carrierPass_readerNatural (hs : (F.code s).IsCopy) (V : F.Carrier Y) (ρ : (F.code s).H → Matrix Y Y ℂ)
    (nat : ∀ t, PassReaderNatural (V.pass t) (F.T t s) ρ) :
    PassReaderNatural (R.carrierPass V) (R.lineCompress s) ρ := by
  set Pw : Matrix C.frameCode.H C.frameCode.H ℂ := F.wordProj C.frameWord with hPwdef
  have hPw : Pw * C.frameCode.P = C.frameCode.P := F.wordProj_mul (mat_isDiagram (F.injProj C.frameWord))
  have hwP : C.frameCode.P * Pw = C.frameCode.P := F.mul_wordProj (mat_isDiagram (F.injProj C.frameWord))
  have hι : Pw * R.ι = R.ι := by
    rw [← R.P_mul_ι, ← Matrix.mul_assoc, hPw]
  have hcomm : C.framePass V * (Pw ⊗ₖ (1 : Matrix Y Y ℂ)) * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (R.ι * R.ιᴴ)) * (C.framePass V * (Pw ⊗ₖ (1 : Matrix Y Y ℂ))) := by
    rw [R.range, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hPw, Matrix.one_mul, ← Matrix.mul_assoc,
      ← C.framePass_regular V, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hwP, Matrix.one_mul]
  have hpass : R.carrierPass V = ((1 : Matrix Y Y ℂ) ⊗ₖ R.ιᴴ) * (C.framePass V * (Pw ⊗ₖ (1 : Matrix Y Y ℂ))) *
      (R.ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    show passCompress R.ι (C.framePass V) = _
    rw [passCompress, ← Matrix.mul_assoc ((1 : Matrix Y Y ℂ) ⊗ₖ R.ιᴴ) (C.framePass V),
      Matrix.mul_assoc (((1 : Matrix Y Y ℂ) ⊗ₖ R.ιᴴ) * C.framePass V), ← Matrix.mul_kronecker_mul, hι,
      Matrix.one_mul]
  rw [hpass]
  exact compressed_passReaderNatural _ _ R.ι ρ R.iso hcomm
    (cable_readerNatural_lineCrossOver hs V ρ nat C.frameWord)

/-- The images of the points of a code at a slot, as the columns of a matrix: the compressed slot embedding. -/
theorem copyImage_matrix (s : σ) (i : Fin (Fintype.card (C.X s))) :
    Matrix.of (fun t (x : (F.code s).H) => R.copyImage s i x t) =
      R.ιᴴ * C.gmat s ((Fintype.equivFin (C.X s)).symm i) := by
  ext t x
  show R.image ⟨s, x⟩ ⟨s, (Fintype.equivFin (C.X s)).symm i⟩ t () = _
  rw [R.image_mk, mul_colAt]
  rfl

/-- **The images of the points of a COPY code pass the regular frame through the line of the code**
(Section 13): `m (γ_i ⊗ 1) = m (1 ⊗ γ_i) c_Dᴴ`, from the passage of a slot embedding through the frame word
(`m_mul_gmat_kronecker_one`). -/
theorem copyPoints_imagesPass (hs : (F.code s).IsCopy) (i : Fin (Fintype.card (C.X s))) :
    ImagesPass R.toSlotFrame.mul ((R.copyPoints s hs).h i) (R.lineCompress s) := by
  set G := C.gmat s ((Fintype.equivFin (C.X s)).symm i) with hGdef
  have hPG : C.frameCode.P * G = G := C.P_mul_gmat s _
  have hm : R.toSlotFrame.mul = R.ιᴴ * C.frameCode.m * (R.ι ⊗ₖ R.ι) := rfl
  have hl : (R.lineCompress s)ᴴ = (R.ιᴴ ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)) * C.lineCableMat s *
      ((1 : Matrix (F.code s).H (F.code s).H ℂ) ⊗ₖ R.ι) := by
    simp only [lineCompress, passCompress, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
  have e1 : (R.ι ⊗ₖ R.ι) * ((R.ιᴴ * G) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) =
      (G ⊗ₖ (1 : Matrix C.frameCode.H C.frameCode.H ℂ)) * ((1 : Matrix (F.code s).H (F.code s).H ℂ) ⊗ₖ R.ι) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, R.range, hPG, Matrix.mul_one,
      Matrix.mul_one, Matrix.one_mul]
  have e2 : (R.ι ⊗ₖ R.ι) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (R.ιᴴ * G)) *
      (R.ιᴴ ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)) = C.frameCode.P ⊗ₖ G := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc R.ι, R.range, hPG,
      Matrix.mul_one]
  have e3 : C.frameCode.m * (C.frameCode.P ⊗ₖ G) =
      C.frameCode.m * ((1 : Matrix C.frameCode.H C.frameCode.H ℂ) ⊗ₖ G) := by
    rw [show C.frameCode.P ⊗ₖ G = (C.frameCode.P ⊗ₖ C.frameCode.P) *
        ((1 : Matrix C.frameCode.H C.frameCode.H ℂ) ⊗ₖ G) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hPG], ← Matrix.mul_assoc, C.frameCode.mul_input]
  have hX := C.m_mul_gmat_kronecker_one s ((Fintype.equivFin (C.X s)).symm i)
  show R.toSlotFrame.mul * (Matrix.of (fun t (x : (F.code s).H) => R.copyImage s i x t) ⊗ₖ
      (1 : Matrix (Fin k) (Fin k) ℂ)) = R.toSlotFrame.mul * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
      Matrix.of (fun t (x : (F.code s).H) => R.copyImage s i x t)) * (R.lineCompress s)ᴴ
  rw [R.copyImage_matrix, hm, hl]
  calc R.ιᴴ * C.frameCode.m * (R.ι ⊗ₖ R.ι) * ((R.ιᴴ * G) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))
      = R.ιᴴ * (C.frameCode.m * (G ⊗ₖ (1 : Matrix C.frameCode.H C.frameCode.H ℂ))) *
          ((1 : Matrix (F.code s).H (F.code s).H ℂ) ⊗ₖ R.ι) := by
        rw [Matrix.mul_assoc (R.ιᴴ * C.frameCode.m), e1]
        simp only [Matrix.mul_assoc]
    _ = R.ιᴴ * (C.frameCode.m * ((1 : Matrix C.frameCode.H C.frameCode.H ℂ) ⊗ₖ G) * C.lineCableMat s) *
          ((1 : Matrix (F.code s).H (F.code s).H ℂ) ⊗ₖ R.ι) := by rw [hX]
    _ = R.ιᴴ * (C.frameCode.m * ((R.ι ⊗ₖ R.ι) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (R.ιᴴ * G)) *
          (R.ιᴴ ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)))) * C.lineCableMat s *
          ((1 : Matrix (F.code s).H (F.code s).H ℂ) ⊗ₖ R.ι) := by
        rw [e2, e3]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← hGdef]
        simp only [Matrix.mul_assoc]

end FrameResolution

end Coords

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
