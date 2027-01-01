module

public import SymPlGH.Paper.GivenTensors
public import SymPlGH.Decision.Compile.Bal.EncUnitor
public import SymPlGH.Decision.Compile.Bal.RowsUnit

/-!
# Lemma 43.3 with `J` of the empty string the unit of the numbering algebra

Lemma 43.3 of the paper in the setting of the three lemmas of Section 43.2: a model of a shape whose
numbering algebra `𝒜` (of dimension `s.kdim`, with its basis and its actions on the reference and on
the letters) passes the action checks. Each wire is a letter of the model, with one letter code, and
is given with a linear map `J_X : X₀ → X` (a flat matrix boxed to `n X` columns and fixed by the
projection of `X`). `J` is extended to strings by juxtaposition, and on the empty string, which
stands for `𝒜` itself, `J` is `1 ↦ 1_𝒜`: the column `unitVec s A` of the coordinates of the unit of
`𝒜` in its basis, the traces `τ(L_i)` of the left regular matrices (the unit check
`Σ_i τ(L_i) L_i = 1`).

From this definition the encoding identities of the empty string follow (`wordEnc_model`): the
column lies in the reference, and juxtaposing with the empty string and removing it by a unitor
gives `J` back (`lu_letter`, `ru_letter`, from `Shape.lu_value`, `Shape.ru_value`). Hence
`given_tensors_model`: the two equations hold for every pair obtained from the given pairs and the
pairs of identities by one expression, applied to the maps and to the matrices.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.GivenTensorsModel

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Diagram
open SymPlGH.Paper.GivenTensors

local notation "ucol" => SymPlGH.Decision.Even.unitCol

variable {s : Shape} {A : ℕ → FM}

variable (s A) in
/-- **The unit of the numbering algebra** in its basis: the column of the traces `τ(L_i)` of the
left regular matrices. This is `J` of the empty string, `1 ↦ 1_𝒜`. -/
def unitVec : FM := fun i j => if i < s.kdim ∧ j = 0 then s.trL A i else 0

theorem boxed_unitVec : Boxed s.kdim 1 (unitVec s A) := fun i j h => by
  simp only [unitVec]
  rw [ite_eq_right_iff.2 (fun h' => absurd ⟨h'.1, by omega⟩ h)]

theorem unitVec_col (l : ℕ) (hl : l < s.kdim) : unitVec s A l 0 = s.trL A l := by
  simp [unitVec, hl]

variable (M : Model s A)

theorem szL_single (c : ℕ) : szL M.r.dim [c] = M.r.dim c := by simp [szL]

/-- **The left unitor identity of a letter**: `λ (1_𝒜 ⋆ J) = J` for `J` with the rows of a letter
with one letter code. -/
theorem lu_letter (hA : s.ActionChecks A) {X : M.C} {c : ℕ} (hX : M.r.ol X = [c])
    (hc : c ≤ s.dims.length) {n : ℕ} {J : FM} (hJ : Boxed (M.r.osz X) n J) :
    fmul (M.r.osz X) (M.r.osz (𝟙_ M.C ⊗ X)) (1 * n) (M.r.read (λ_ X).hom)
      (tensorEnc M.r (𝟙_ M.C) X 1 n (unitVec s A) J) = J := by
  have hd0 : M.r.dim 0 = s.kdim := M.dim_zero
  have hdc : M.r.dim c = s.cdim c := M.dim_eq c (Shape.le_ncode hc)
  have hol : M.r.ol (𝟙_ M.C ⊗ X) = 0 :: [c] := by
    rw [M.r.ol_tensor, M.r.ol_unit, M.u_eq, hX]; rfl
  have hol0 : M.r.ol (𝟙_ M.C) = [0] := by rw [M.r.ol_unit, M.u_eq]
  unfold tensorEnc
  rw [read_mul_fP, M.r.read_leftUnitor X]
  simp only [mL, FlatCat.osz, hol, hol0, hX, M.u_eq]
  rw [M.fProgram_cons 0 [c] (List.cons_ne_nil _ _), RowsEnc.fActL_eq_sum, Nat.one_mul]
  have e1 : szL M.r.dim (0 :: [c]) = s.kdim * s.cdim c := by simp [szL, hd0, hdc]
  rw [e1, szL_single, hdc, szL_single, hd0]
  simp only [FlatCat.osz, hX, szL_single, hdc] at hJ
  have hR : ∀ i < s.kdim, fmul s.kdim s.kdim 1
      (fmul s.kdim s.kdim s.kdim (M.r.ract [0] i) (fid s.kdim)) (unitVec s A) = ucol s.kdim i := by
    intro i hi
    have hb := M.ract_one 0 (Nat.zero_le _) i hi
    rw [Shape.cdim_zero] at hb
    rw [hb, fmul_fid_right (boxed_fbox _ _ _), fmul_fbox_left_b rfl rfl]
    exact Shape.regR_eta hA (fun l hl => unitVec_col l hl) hi
  have hL : ∀ i ∈ Finset.range s.kdim, fmul (s.cdim c) (s.cdim c) (s.cdim c)
      (fmul (s.cdim c) (s.cdim c) (s.cdim c) (M.r.lact [c] i) (M.r.fP [c]))
      (fmul (s.cdim c) (s.cdim c) (s.cdim c) (M.r.lact [c] i) (M.r.fP [c])) =
        fmul (s.cdim c) (s.cdim c) (s.cdim c) (s.mat A (s.actLIdx c i)) (s.mat A (s.actLIdx c i)) := by
    intro i hi
    rw [M.lact_one c (Shape.le_ncode hc) i (Finset.mem_range.1 hi), M.fProgram_single, hdc,
      fmul_fid_right (boxed_fbox _ _ _), fmul_fbox_left_b rfl rfl, fmul_fbox_right_b rfl rfl]
  have hsq : ∑ i ∈ Finset.range s.kdim, fmul (s.cdim c) (s.cdim c) (s.cdim c)
      (fmul (s.cdim c) (s.cdim c) (s.cdim c) (M.r.lact [c] i) (M.r.fP [c]))
      (fmul (s.cdim c) (s.cdim c) (s.cdim c) (M.r.lact [c] i) (M.r.fP [c])) = fid (s.cdim c) := by
    rw [Finset.sum_congr rfl hL]
    exact Shape.sqLaw_actL hA hc
  exact Shape.lu_value _ _ _ _ hR hsq hJ

/-- **The right unitor identity of a letter**: `ρ (J ⋆ 1_𝒜) = J`. -/
theorem ru_letter (hA : s.ActionChecks A) {X : M.C} {c : ℕ} (hX : M.r.ol X = [c])
    (hc : c ≤ s.dims.length) {n : ℕ} {J : FM} (hJ : Boxed (M.r.osz X) n J) :
    fmul (M.r.osz X) (M.r.osz (X ⊗ 𝟙_ M.C)) (n * 1) (M.r.read (ρ_ X).hom)
      (tensorEnc M.r X (𝟙_ M.C) n 1 J (unitVec s A)) = J := by
  have hd0 : M.r.dim 0 = s.kdim := M.dim_zero
  have hdc : M.r.dim c = s.cdim c := M.dim_eq c (Shape.le_ncode hc)
  have hol : M.r.ol (X ⊗ 𝟙_ M.C) = c :: [0] := by
    rw [M.r.ol_tensor, M.r.ol_unit, M.u_eq, hX]; rfl
  have hol0 : M.r.ol (𝟙_ M.C) = [0] := by rw [M.r.ol_unit, M.u_eq]
  unfold tensorEnc
  rw [read_mul_fP, M.r.read_rightUnitor X]
  simp only [mL, FlatCat.osz, hol, hol0, hX, M.u_eq]
  rw [show [c] ++ [0] = c :: [0] from rfl, M.fProgram_cons c [0] (List.cons_ne_nil _ _),
    RowsEnc.fActR_eq_sum, Nat.mul_one]
  have e1 : szL M.r.dim (c :: [0]) = s.cdim c * s.kdim := by simp [szL, hd0, hdc]
  rw [e1, szL_single, hdc, szL_single, hd0]
  simp only [FlatCat.osz, hX, szL_single, hdc] at hJ
  have hLe : ∀ i < s.kdim, fmul s.kdim s.kdim 1
      (fmul s.kdim s.kdim s.kdim (M.r.lact [0] i) (fid s.kdim)) (unitVec s A) = ucol s.kdim i := by
    intro i hi
    have hb := M.lact_one 0 (Nat.zero_le _) i hi
    rw [Shape.cdim_zero] at hb
    rw [hb, fmul_fid_right (boxed_fbox _ _ _), fmul_fbox_left_b rfl rfl]
    exact Shape.regL_eta hA (fun l hl => unitVec_col l hl) hi
  have hR : ∀ i ∈ Finset.range s.kdim, fmul (s.cdim c) (s.cdim c) (s.cdim c)
      (fmul (s.cdim c) (s.cdim c) (s.cdim c) (M.r.ract [c] i) (fid (s.cdim c)))
      (fmul (s.cdim c) (s.cdim c) (s.cdim c) (M.r.ract [c] i) (fid (s.cdim c))) =
        fmul (s.cdim c) (s.cdim c) (s.cdim c) (s.mat A (s.actRIdx c i)) (s.mat A (s.actRIdx c i)) := by
    intro i hi
    rw [M.ract_one c (Shape.le_ncode hc) i (Finset.mem_range.1 hi),
      fmul_fid_right (boxed_fbox _ _ _), fmul_fbox_left_b rfl rfl, fmul_fbox_right_b rfl rfl]
  have hsq : ∑ i ∈ Finset.range s.kdim, fmul (s.cdim c) (s.cdim c) (s.cdim c)
      (fmul (s.cdim c) (s.cdim c) (s.cdim c) (M.r.ract [c] i) (fid (s.cdim c)))
      (fmul (s.cdim c) (s.cdim c) (s.cdim c) (M.r.ract [c] i) (fid (s.cdim c))) = fid (s.cdim c) := by
    rw [Finset.sum_congr rfl hR]
    exact Shape.sqLaw_actR hA hc
  simp only [hd0, hdc, M.fProgram_single]
  exact Shape.ru_value _ _ _ _ hLe hsq hJ

variable {L : Type} {Dl : L → M.C} {nL : L → ℕ} {jL : L → FM}

/-- **The encodings of strings with `J` of the empty string `1 ↦ 1_𝒜`**: from the printed datum
`J_X : X₀ → X` of every wire (boxed to `n X` columns, fixed by the projection of `X`), the
identities of the empty string hold. -/
theorem wordEnc_model (hA : s.ActionChecks A) (code : L → ℕ) (hol : ∀ a, M.r.ol (Dl a) = [code a])
    (hcode : ∀ a, code a ≤ s.dims.length)
    (boxed_letter : ∀ a, Boxed (M.r.osz (Dl a)) (nL a) (jL a))
    (fix_letter : ∀ a, fmul (M.r.osz (Dl a)) (M.r.osz (Dl a)) (nL a) (M.r.fP (M.r.ol (Dl a))) (jL a) = jL a) :
    WordEnc M.r Dl nL jL (unitVec s A) := by
  have hol0 : M.r.ol (𝟙_ M.C) = [0] := by rw [M.r.ol_unit, M.u_eq]
  have hosz0 : M.r.osz (𝟙_ M.C) = s.kdim := by
    simp only [FlatCat.osz, hol0, szL_single, M.dim_zero]
  have hb0 : Boxed (M.r.osz (𝟙_ M.C)) 1 (unitVec s A) := by rw [hosz0]; exact boxed_unitVec
  refine ⟨hb0, ?_, boxed_letter, fix_letter, ?_, ?_⟩
  · rw [hol0, M.fProgram_single, show M.r.dim 0 = M.r.osz (𝟙_ M.C) by
      simp only [FlatCat.osz, hol0, szL_single]]
    exact fmul_fid_left hb0
  · rintro X (rfl | ⟨a, rfl⟩)
    · exact lu_letter M hA hol0 (Nat.zero_le _) hb0
    · exact lu_letter M hA (hol a) (hcode a) (boxed_letter a)
  · rintro X (rfl | ⟨a, rfl⟩)
    · exact ru_letter M hA hol0 (Nat.zero_le _) hb0
    · exact ru_letter M hA (hol a) (hcode a) (boxed_letter a)

variable {ι : Type} {src tgt : ι → Word L}

/-- **Lemma 43.3 (given tensors)** in the setting of the three lemmas: each wire `X` is given with
a linear map `J_X : X₀ → X`, `J` is extended to strings by juxtaposition with `J` of the empty string
`1 ↦ 1_𝒜`. If the given pairs `(f i, t i)` satisfy `f J_X = J_Y t` and `f* J_Y = J_X t*`, then so
does every pair obtained from them and the pairs of identities by one expression in compositions,
juxtapositions, adjoints and linear combinations, applied to the maps and to the matrices. -/
theorem given_tensors_model (hA : s.ActionChecks A) (code : L → ℕ)
    (hol : ∀ a, M.r.ol (Dl a) = [code a]) (hcode : ∀ a, code a ≤ s.dims.length)
    (boxed_letter : ∀ a, Boxed (M.r.osz (Dl a)) (nL a) (jL a))
    (fix_letter : ∀ a, fmul (M.r.osz (Dl a)) (M.r.osz (Dl a)) (nL a) (M.r.fP (M.r.ol (Dl a))) (jL a) = jL a)
    (f : ∀ i, real Dl (src i) ⟶ real Dl (tgt i)) (t : ι → FM)
    (hft : ∀ i, TwoEquations (nL := nL) (jL := jL) (η := unitVec s A) M.r (src i) (tgt i) (f i) (t i))
    {X Y : Word L} (e : Expr src tgt X Y) :
    TwoEquations (nL := nL) (jL := jL) (η := unitVec s A) M.r X Y (e.map (d := M.d) Dl f) (e.mat nL t) :=
  given_tensors (wordEnc_model M hA code hol hcode boxed_letter fix_letter) f t hft e

end SymPlGH.Paper.GivenTensorsModel
