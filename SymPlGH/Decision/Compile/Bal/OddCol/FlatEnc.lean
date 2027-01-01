module

public import SymPlGH.Decision.Compile.Bal.OddCol.FlatVec

/-!
# The encodings of carrier words in flat columns

Section 43 with Section 44 (Theorem 44.2). For carriers
among the letters of balanced data (`CarrierLetters`) and encodings `enc b x` of the literal coordinates of the
carriers, the flat column of the encoded literal vector `encVec T σ` of a carrier word `T` is the encoding `J_T σ` of
the column form (`encL`) at the flat encodings `encF` of the carriers (`flat_encVec`): the balanced Kronecker product
of the encodings of the letters, the flat unit `η̂` on the empty word.

* `ecol`, `fblk`: the unit columns and the blocks of rows of flat matrices;
* `fmul_fkron_split`, `starOn_mul`: a column is split row-major along a Kronecker product.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Diagram SymPlGH.Decision.Spaces
open SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Compile.Bal.OddPal

/-! ### Columns and blocks of flat matrices -/

section Split

/-- The unit column `e_i`. -/
def ecol (i : ℕ) : FM := fun a c => if a = i ∧ c = 0 then 1 else 0

/-- The block of rows `i n', …, i n' + n' - 1` of a flat matrix. -/
def fblk (n' : ℕ) (σ : FM) (i : ℕ) : FM := fun a c => σ (i * n' + a) c

/-- Multiplying a flat matrix by the unit column `i` gives its `i`-th column. -/
theorem fmul_ecol_apply {r n i : ℕ} {J : FM} (hi : i < n) {a : ℕ} (ha : a < r) :
    fmul r n 1 J (ecol i) a 0 = J a i := by
  unfold fmul ecol
  rw [ite_eq_left ⟨ha, Nat.one_pos⟩, Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_range.2 hi) h

/-- **A column is the combination of the columns of a matrix** with its entries as coefficients. -/
theorem fmul_eq_sum_ecol (r n : ℕ) (J σ : FM) :
    fmul r n 1 J σ = ∑ i : Fin n, σ i 0 • fmul r n 1 J (ecol i) := by
  funext a c
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : a < r ∧ c < 1
  · obtain rfl : c = 0 := by omega
    rw [Fin.sum_univ_eq_sum_range (fun i => σ i 0 * fmul r n 1 J (ecol i) a 0)]
    unfold fmul
    rw [ite_eq_left h]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ite_eq_left h, Finset.sum_eq_single i]
    · simp [ecol, mul_comm]
    · intro k _ hk; simp [ecol, hk]
    · intro h'; exact absurd hi h'
  · unfold fmul
    simp only [ite_eq_right h, mul_zero, Finset.sum_const_zero]

/-- **Splitting a column along a Kronecker product** (row-major): `(J ⊗ J') σ = Σ_i J e_i ⊗ J' σ_i` with `σ_i` the
`i`-th block of `n'` rows of `σ`. -/
theorem fmul_fkron_split (r n r' n' : ℕ) (J J' σ : FM) :
    fmul (r * r') (n * n') 1 (fkron r n r' n' J J') σ =
      ∑ i : Fin n, fkron r 1 r' 1 (fmul r n 1 J (ecol i)) (fmul r' n' 1 J' (fblk n' σ i)) := by
  funext x c
  simp only [Finset.sum_apply]
  by_cases h : x < r * r' ∧ c < 1
  · obtain rfl : c = 0 := by omega
    have hr' : 0 < r' := pos_of_lt_mul_right h.1
    have hx1 : x / r' < r := div_lt_of_lt_mul' h.1
    have hx2 : x % r' < r' := Nat.mod_lt _ hr'
    have e : ∀ i : Fin n, fkron r 1 r' 1 (fmul r n 1 J (ecol i)) (fmul r' n' 1 J' (fblk n' σ i)) x 0 =
        ∑ j ∈ Finset.range n', J (x / r') i * J' (x % r') j * σ (i * n' + j) 0 := by
      intro i
      unfold fkron
      rw [ite_eq_left ⟨h.1, by norm_num⟩, Nat.zero_div, Nat.zero_mod, fmul_ecol_apply i.isLt hx1, fmul,
        ite_eq_left ⟨hx2, Nat.one_pos⟩, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [fblk]
      ring
    rw [Finset.sum_congr rfl fun i _ => e i,
      Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range n', J (x / r') i * J' (x % r') j * σ (i * n' + j) 0)]
    unfold fmul
    rw [ite_eq_left h, sum_range_mul]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hi' := Finset.mem_range.1 hi
    have hj' := Finset.mem_range.1 hj
    have hk : i * n' + j < n * n' := by nlinarith
    have hd : (i * n' + j) / n' = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj', Nat.zero_add]
    have hm : (i * n' + j) % n' = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj']
    rw [fkron, ite_eq_left ⟨h.1, hk⟩, hd, hm]
  · unfold fmul
    rw [ite_eq_right h]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    unfold fkron
    rw [ite_eq_right (fun h' => h ⟨h'.1, by simpa using h'.2⟩)]

end Split

section StarSplit

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : MonoidalDagger C} (r : FlatCat d)

/-- **Splitting a column along a balanced product** (row-major). -/
theorem starOn_mul (l l' : List ℕ) (n n' : ℕ) (J J' σ : FM) :
    fmul (szL r.dim (l ++ l')) (n * n') 1 (starOn r l l' n n' J J') σ =
      ∑ i : Fin n, starOn r l l' 1 1 (fmul (szL r.dim l) n 1 J (ecol i))
        (fmul (szL r.dim l') n' 1 J' (fblk n' σ i)) := by
  unfold starOn
  rw [fmul_assoc]
  have h := fmul_fkron_split (szL r.dim l) n (szL r.dim l') n' J J' σ
  rw [← szL_append] at h
  rw [h, SymPlGH.Decision.Diagram.fmul_sum_right]

end StarSplit

/-! ### Balanced classes are bilinear -/

section Bilinear

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {M N : BimCat F}

/-- The balanced vector is linear in its right argument under scalars. -/
theorem balancedVec_smul_right (v : M.bim.ι → ℂ) (a : ℂ) (w : N.bim.ι → ℂ) :
    balancedVec v (a • w) = a • balancedVec v w := by
  unfold balancedVec
  rw [← Matrix.mulVec_smul]
  congr 1
  funext p
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The balanced vector is linear in its first argument under scalars. -/
theorem balancedVec_smul_left (a : ℂ) (v : M.bim.ι → ℂ) (w : N.bim.ι → ℂ) :
    balancedVec (a • v) w = a • balancedVec v w := by
  unfold balancedVec
  rw [← Matrix.mulVec_smul]
  congr 1
  funext p
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The balanced vector is additive in its first argument over finite sums. -/
theorem balancedVec_sum_left {ι' : Type*} (s : Finset ι') (v : ι' → M.bim.ι → ℂ) (w : N.bim.ι → ℂ) :
    balancedVec (∑ t ∈ s, v t) w = ∑ t ∈ s, balancedVec (v t) w := by
  unfold balancedVec
  rw [← Matrix.mulVec_sum]
  congr 1
  funext p
  simp only [Finset.sum_apply, Finset.sum_mul]

end Bilinear

/-! ### The encodings of carrier words -/

section Enc

universe u v

variable {Db : BalData} {Cw : Type u} [Category.{v} Cw] [MonoidalCategory Cw] [Preadditive Cw] [Linear ℂ Cw]
  [MonoidalPreadditive Cw] [MonoidalLinear ℂ Cw] {dw : MonoidalDagger Cw} {act : ActualClass dw}
  {D : ChainData dw act} {Gw : BimFunctor dw Db.F} (L : CarrierLetters Db D Gw) {q : ℕ}
  (enc : ∀ b, Fin q → (Gw.obj (D.letter b)).bim.ι → ℂ)

/-- The encoding vector of the empty word is the scalar entry of `σ` times the word unit. -/
theorem encVec_nil (σ : FM) : encVec Gw D enc [] σ = σ 0 0 • wordUnit Db D Gw := rfl

/-- The encoding vector of `b :: T` is the tensor structure map applied to the sum of the balanced
    vectors of the encodings of `b` and of `T`. -/
theorem encVec_cons (b : Bool) (T : List Bool) (σ : FM) : encVec Gw D enc (b :: T) σ =
    mat (Gw.μ (D.letter b) (D.wordObj T)).hom *ᵥ ∑ i : Fin q,
      balancedVec (enc b i) (encVec Gw D enc T (fblk (q ^ T.length) σ i)) := rfl

namespace CarrierLetters

/-- The code of a carrier. -/
def cL (b : Bool) : ℕ := L.gC b + 1

/-- The code list of a Boolean word is the list of codes of its letters. -/
theorem codes_eq (T : List Bool) : L.codes T = T.map L.cL := rfl

/-- The flat column of a letter vector is boxed to the dimension of the letter. -/
theorem boxed_letterFlat (b : Bool) (v : (Gw.obj (D.letter b)).bim.ι → ℂ) :
    Boxed (Db.dimU (L.cL b)) 1 (L.letterFlat b v) := by
  exact (boxed_flatX Db ⟨.letter (L.gC b)⟩ (mat (L.ι b).inv *ᵥ v)).mono (Db.szL_single _) rfl

/-- **The flat encoding of a carrier**: the flat columns of the encoded literal basis vectors. -/
def encF (b : Bool) : FM := fun a i =>
  if h : i < q then L.letterFlat b (enc b ⟨i, h⟩) a 0 else 0

/-- The flat encoding of the letter `b` is boxed at the letter dimension by the literal count. -/
theorem boxed_encF (b : Bool) : Boxed (Db.dimU (L.cL b)) q (L.encF enc b) := by
  intro a i h
  unfold encF
  by_cases hi : i < q
  · rw [dite_eq_left hi]
    exact L.boxed_letterFlat b _ a 0 fun h' => h ⟨h'.1, hi⟩
  · rw [dite_eq_right hi]

/-- The columns of the flat encoding of a carrier. -/
theorem encF_ecol (b : Bool) (i : Fin q) :
    fmul (szL Db.flatCat.dim [L.cL b]) q 1 (L.encF enc b) (ecol i) =
      L.letterFlat b (enc b i) := by
  show fmul (szL Db.dimU [L.cL b]) q 1 _ _ = _
  rw [Db.szL_single]
  refine Boxed.ext (boxed_fmul _ _ _ _ _) (L.boxed_letterFlat b _) fun a ha j hj => ?_
  obtain rfl : j = 0 := by omega
  rw [fmul_ecol_apply i.isLt ha, encF, dite_eq_left i.isLt]

/-- The flat vector on `b :: S`, for nonempty `S`, of a tensor-structure image of a balanced vector
    is the corresponding product of flat vectors. -/
theorem flat_cons' (b : Bool) {S : List Bool} (hS : S ≠ []) (u : (Gw.obj (D.letter b)).bim.ι → ℂ)
    (w : (Gw.obj (D.wordObj S)).bim.ι → ℂ) :
    L.flat (b :: S) (mat (Gw.μ (D.letter b) (D.wordObj S)).hom *ᵥ balancedVec u w) =
      starOn Db.flatCat [L.cL b] (L.codes S) 1 1 (L.letterFlat b u) (L.flat S w) := by
  cases S with
  | nil => exact absurd rfl hS
  | cons b' T => exact L.flat_cons b b' T u w

/-- **The flat column of an encoded literal vector is the encoding of the column form** (Section 43): on a carrier
word `T`, `J_T σ` at the flat encodings of the carriers and the flat unit. -/
theorem flat_encVec : ∀ (T : List Bool) (σ : FM), L.flat T (encVec Gw D enc T σ) =
    fmul (szL Db.flatCat.dim (olc (L.codes T))) (q ^ T.length) 1
      (encL Db.flatCat L.cL (L.encF enc) q (etaV Db.F) T) σ
  | [], σ => by
    rw [encVec_nil, L.flat_smul, L.flat_nil_unit]
    show σ 0 0 • etaV Db.F = fmul (szL Db.flatCat.dim [0]) 1 1 (etaV Db.F) σ
    have hk : szL Db.flatCat.dim [0] = Db.F.k := by
      show szL Db.dimU [0] = Db.F.k
      simp [szL]
    have hb : Boxed (szL Db.flatCat.dim [0]) 1 (etaV Db.F) := by
      intro a c h
      unfold etaV
      split_ifs with h'
      · exact absurd ⟨hk ▸ h'.1, by omega⟩ h
      · rfl
    refine Boxed.ext (Boxed.smul _ hb) (boxed_fmul _ _ _ _ _) fun a ha c hc => ?_
    obtain rfl : c = 0 := by omega
    simp only [Pi.smul_apply, smul_eq_mul, fmul, ite_eq_left (And.intro ha hc), Finset.sum_range_one]
    ring
  | [b], σ => by
    rw [encVec_cons, Matrix.mulVec_sum]
    erw [L.flat_sum]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (b := ∑ i : Fin q, fblk (q ^ ([] : List Bool).length) σ i 0 0 •
      L.letterFlat b (enc b i)) ?_
    · rw [encVec_nil, balancedVec_smul_right, Matrix.mulVec_smul]
      erw [L.flat_smul, L.flat_single]
    show _ = fmul (szL Db.flatCat.dim (olc [L.cL b])) (q ^ 1) 1 (L.encF enc b) σ
    rw [pow_one, fmul_eq_sum_ecol]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← L.encF_ecol enc b i]
    simp only [fblk, List.length_nil, pow_zero, mul_one, add_zero]
    rfl
  | b :: b' :: T, σ => by
    rw [encVec_cons, Matrix.mulVec_sum]
    erw [L.flat_sum]
    have hl : olc (L.codes (b :: b' :: T)) = [L.cL b] ++ L.codes (b' :: T) := by
      rw [olc, ite_eq_right (by simp [codes])]
      rfl
    have hl' : olc (L.codes (b' :: T)) = L.codes (b' :: T) := by
      rw [olc, ite_eq_right (by simp [codes])]
    have hq : q ^ (b :: b' :: T).length = q * q ^ (T.length + 1) := by
      simp only [List.length_cons]; ring
    show _ = fmul (szL Db.flatCat.dim (olc (L.codes (b :: b' :: T)))) (q ^ (b :: b' :: T).length) 1
      (starOn Db.flatCat [L.cL b] (L.codes (b' :: T)) q (q ^ (T.length + 1)) (L.encF enc b)
        (encL Db.flatCat L.cL (L.encF enc) q (etaV Db.F) (b' :: T))) σ
    rw [hl, hq, starOn_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [L.flat_cons, flat_encVec (b' :: T)]
    rw [hl']
    congr 1
    exact (L.encF_ecol enc b i).symm

end CarrierLetters

end Enc

end SymPlGH.Decision.Compile.Bal.OddCol
