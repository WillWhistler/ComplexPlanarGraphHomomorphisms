module

public import SymPlGH.Decision.Even.Exist.SiteStrips
public import SymPlGH.Decision.Even.Exist.NClassDiag
public import SymPlGH.Decision.Even.Exist.ReaderDecoders
public import SymPlGH.Decision.Even.CertPieces
public import SymPlGH.Decision.Even.Exist.Interval

/-!
# The decoders of the unit and of the readers are members of the native class

Section 42 (the field, current and constant decoders) and Theorem 42.2 (actualness of the pieces),
Theorem 42.1, tests 3–4 (the reader decoder of a current sits on the dual letter with the rows
`c⁻¹ h^M_{xx} ω`), and Lemma 14.20.

* `RemData.mem_nc_unitDec`: the constant decoder of the unit, on the empty word with the column of ones, is the
  counit of the site of its shore.
* `RemData.mem_nc_readerDec`: the decoder of the reader of a current `M` on the shore `s` is the member
  `D(x, a) = c⁻¹ Σ_b p_{s,M}(a, x; x, b) ω(b)`: the passage of `M` applied to the vacuum `ω` of the current
  (`NClass.mem_applyState`), its colour input joined to its colour output through COPY and the uniform vector
  (`NClass.mem_diagIn`), and the letter `M` bent to the input `M^∨` through the coordinate cup (`NClass.mem_bendR`).
* `pcOK_decSize`: the slot of every decoder is an old slot of size `P × |Z|`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.TwoSorted SymPlGH.Record.Direct Matrix
open SymPlGH.NativeOwner SymPlGH.TwoSorted.FieldReaderCycle
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert Finset
open scoped Matrix Kronecker BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable {E : EvenTableLetters D DL DR C} {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {R : EvenRoles}
  {wl : ℕ → Word} {nN : ℕ}

/-- The coordinate COPY of `q` colours as a flat matrix. -/
def copyFM (q : ℕ) : FM := fun i j => if i < q * q ∧ j < q ∧ i / q = j ∧ i % q = j then 1 else 0

/-- The uniform vector of `q` colours as a flat matrix. -/
def onesFM (q : ℕ) : FM := fun i j => if i < q ∧ j = 0 then 1 else 0

/-- The coordinate cup of a letter of dimension `d` as a flat matrix. -/
def cupFM (d : ℕ) : FM := fun i j => if j = 0 ∧ i < d * d ∧ i / d = i % d then 1 else 0

/-- A passage applied to a state on its letter input, flat: `(y, x) ↦ Σ_b P(y, x·d + b) ω(b)`. -/
def applyFM (P ω : FM) (d q : ℕ) : FM := fun y x =>
  if y < d * q ∧ x < q then ∑ b ∈ range d, P y (x * d + b) * ω b 0 else 0

/-- The colour input of a map from a colour to a letter and a colour joined to the colour output, flat. -/
def diagFM (W : FM) (d q : ℕ) : FM := fun i j => if i < d * q ∧ j = 0 then W i (i % q) else 0

/-- The flat cup `cupFM d` is boxed at `d² × 1`. -/
theorem boxed_cupFM {d : ℕ} : Boxed (d * d) 1 (cupFM d) := fun _ _ h =>
  ite_eq_right fun hc => h ⟨hc.2.1, by rw [hc.1]; exact Nat.one_pos⟩

/-- The flat cup has entry `1` at `a d + a` and `0` at the other pairs. -/
theorem cupFM_apply {d a a' : ℕ} (ha : a < d) (ha' : a' < d) :
    cupFM d (a * d + a') 0 = if a = a' then 1 else 0 := by
  simp only [cupFM, rm_lt ha ha', LetterFamily.rowmajor_div ha', LetterFamily.rowmajor_mod ha', true_and]

/-- The copy matrix has entry one exactly when both colours equal the output colour. -/
theorem copyFM_apply {c₁ c₂ p : ℕ} (h₁ : c₁ < q) (h₂ : c₂ < q) (hp : p < q) :
    copyFM q (c₁ * q + c₂) p = if c₁ = p ∧ c₂ = p then 1 else 0 := by
  simp only [copyFM, rm_lt h₁ h₂, hp, true_and, LetterFamily.rowmajor_div h₂, LetterFamily.rowmajor_mod h₂]

/-- The copy matrix is boxed to size `q² × q`. -/
theorem boxed_copyFM : Boxed (q * q) q (copyFM q) := fun _ _ h =>
  ite_eq_right fun hc => h ⟨hc.1, hc.2.1⟩

/-- The all-ones column is boxed to size `q × 1`. -/
theorem boxed_onesFM : Boxed q 1 (onesFM q) := fun i j h =>
  ite_eq_right fun hc => h ⟨hc.1, by rw [hc.2]; exact Nat.one_pos⟩

namespace RemData

variable (Q : RemData E) (Mi : MirrorData D.residuePalette)

/-- The copy matrix lies in the native class of the kind of each shore. -/
theorem mem_nc_copyFM (sh : Bool) :
    copyFM q ∈ ((Q.family (siteKinds DL DR)).nc Mi).N [.kind (shoreKind sh)]
      [.kind (shoreKind sh), .kind (shoreKind sh)] := by
  refine (Q.family (siteKinds DL DR)).mem_nc_copy2 Mi _ (siteKinds_copy sh) ?_ ?_
  · rw [show (Q.family (siteKinds DL DR)).kindSz (shoreKind sh) = q from siteSz_shoreKind sh]
    exact boxed_copyFM
  · intro c₁ hc₁ c₂ hc₂ p hp
    rw [show (Q.family (siteKinds DL DR)).kindSz (shoreKind sh) = q from siteSz_shoreKind sh] at hc₁ hc₂ hp ⊢
    exact copyFM_apply hc₁ hc₂ hp

/-- The all-ones column lies in the native class of the kind of each shore. -/
theorem mem_nc_onesFM (sh : Bool) :
    onesFM q ∈ ((Q.family (siteKinds DL DR)).nc Mi).N [] [.kind (shoreKind sh)] := by
  refine (Q.family (siteKinds DL DR)).mem_nc_counit Mi _ (siteKinds_ones Mi sh) ?_ ?_
  · rw [show (Q.family (siteKinds DL DR)).kindSz (shoreKind sh) = q from siteSz_shoreKind sh]
    exact boxed_onesFM
  · intro p hp
    rw [show (Q.family (siteKinds DL DR)).kindSz (shoreKind sh) = q from siteSz_shoreKind sh] at hp
    simp only [onesFM, hp, and_self, ite_true]

/-- **The constant decoder of the unit is a member of the native class** (Lemma 14.20 and Section 42): on the empty word
with the column of ones, it is the counit of the site of its shore. -/
theorem mem_nc_unitDec {Dd : RoleDecoder} (g : Letter → ELtr) (hw : Dd.2.2.1 = []) (hold : Dd.2.2.2 < s.mats.length)
    (hrows : s.rows Dd.2.2.2 = q) (hcols : s.cols Dd.2.2.2 = 1)
    (hc : ∀ x < q, (evenAug s lay).mat A Dd.2.2.2 x 0 = 1) :
    s.mat A Dd.2.2.2 ∈ ((Q.family (siteKinds DL DR)).nc Mi).N (Dd.2.2.1.map g) [.kind (shoreKind Dd.2.1)] := by
  rw [hw, List.map_nil]
  refine (Q.family (siteKinds DL DR)).mem_nc_counit Mi _ (siteKinds_ones Mi _) ?_ ?_
  · rw [show (Q.family (siteKinds DL DR)).kindSz (shoreKind Dd.2.1) = q from siteSz_shoreKind _, ← hrows, ← hcols]
    exact boxed_fbox _ _ _
  · intro p hp
    rw [show (Q.family (siteKinds DL DR)).kindSz (shoreKind Dd.2.1) = q from siteSz_shoreKind _] at hp
    rw [← evenAug_mat_old s lay A hold]
    exact hc p hp

variable {BD : BankDuals E} {B : BankRoles}

/-- **The decoder of the reader of a current is a member of the native class** (Theorem 42.1, tests 3–4,
Lemma 14.20 and Section 42): its rows `c⁻¹ h^M_{xx} ω` on the dual letter `M^∨` are the passage of `M` applied to the
vacuum
of the current, with the colour input joined to the colour output and the letter bent to its dual. -/
theorem mem_nc_readerDec (hQ : Q.Letters wl nN R.letters.length) (W : WholeFill E wl s lay R A)
    (F : BankFill E BD wl s lay R B A) {r : BankReader} (hr : r ∈ B.readers) (hr1 : r.1 < B.curs.length)
    (hvold : (B.cur r.1).2.2.1 < s.mats.length) (hvrows : s.rows (B.cur r.1).2.2.1 = wdim R (curWord (B.cur r.1)))
    (hvcols : s.cols (B.cur r.1).2.2.1 = 1)
    (hdold : (R.decoders.getD r.2 default).2.2.2 < s.mats.length)
    (hdrows : s.rows (R.decoders.getD r.2 default).2.2.2 = q)
    (hdcols : s.cols (R.decoders.getD r.2 default).2.2.2 = R.dim (B.cur r.1).2.1.1) :
    s.mat A (R.decoders.getD r.2 default).2.2.2 ∈ ((Q.family (siteKinds DL DR)).nc Mi).N
      [.rem (pieceRem nN ((B.cur r.1).2.1.1, !(B.cur r.1).2.1.2) + 1)] [.kind (shoreKind (B.cur r.1).1)] := by
  have hm : B.cur r.1 ∈ B.curs := getD_mem_of_lt hr1 default
  obtain ⟨hx, -, -, -⟩ := F.cur _ hm
  obtain ⟨-, -, hrow⟩ := F.reader r hr
  have hP : lay.P = q := W.P
  have hc1 : (evenAug s lay).mat A (B.cslot (B.cur r.1).1) 0 0 = 1 := (F.consts _).1
  -- the vacuum
  have hω : s.mat A (B.cur r.1).2.2.1 ∈ ((Q.family (siteKinds DL DR)).nc Mi).N []
      [.rem (pieceRem nN ((B.cur r.1).2.1.1, (B.cur r.1).2.1.2) + 1)] :=
    Q.mem_nc_vac (siteKinds DL DR) Mi hQ W F hm hvold hvrows hvcols
  -- the passage of the letter of the current
  have hpass := Q.mem_nc_pass Mi hQ W (B.cur r.1).1 hx (B.cur r.1).2.1.2
    (M := fbox (R.dim (B.cur r.1).2.1.1 * q) (q * R.dim (B.cur r.1).2.1.1)
      ((evenAug s lay).mat A (R.slot (B.cur r.1).1 ((B.cur r.1).2.1.1, (B.cur r.1).2.1.2)))) (boxed_fbox _ _ _)
    (fun a ha j hj i hi c hc => by
      simp only [fbox, rm_lt ha hj, rm_lt hi hc, and_self, ite_true]
      exact W.pass _ _ _ hx j i a c hj hi ha hc)
  have hdℓ : (Q.family (siteKinds DL DR)).sz (.rem (pieceRem nN ((B.cur r.1).2.1.1, (B.cur r.1).2.1.2) + 1)) =
      R.dim (B.cur r.1).2.1.1 := (hQ.sz _ hx _).trans (W.dim _ hx).symm
  have hdℓ' : (Q.family (siteKinds DL DR)).sz (.rem (pieceRem nN ((B.cur r.1).2.1.1, !(B.cur r.1).2.1.2) + 1)) =
      R.dim (B.cur r.1).2.1.1 := (hQ.sz _ hx _).trans (W.dim _ hx).symm
  have hk : (Q.family (siteKinds DL DR)).sz (.kind (shoreKind (B.cur r.1).1)) = q := siteSz_shoreKind _
  have hk1 : eszL (Q.family (siteKinds DL DR)).sz [.kind (shoreKind (B.cur r.1).1)] = q := by
    rw [LetterFamily.eszL_one, hk]
  have hlk : eszL (Q.family (siteKinds DL DR)).sz
      [.rem (pieceRem nN ((B.cur r.1).2.1.1, (B.cur r.1).2.1.2) + 1), .kind (shoreKind (B.cur r.1).1)] =
      R.dim (B.cur r.1).2.1.1 * q := by rw [LetterFamily.eszL_two, hdℓ, hk]
  -- the passage applied to the vacuum
  have hW1 := ((Q.family (siteKinds DL DR)).nc Mi).mem_applyState (X := [.kind (shoreKind (B.cur r.1).1)])
    (M := applyFM (fbox (R.dim (B.cur r.1).2.1.1 * q) (q * R.dim (B.cur r.1).2.1.1)
      ((evenAug s lay).mat A (R.slot (B.cur r.1).1 ((B.cur r.1).2.1.1, (B.cur r.1).2.1.2))))
      (s.mat A (B.cur r.1).2.2.1) (R.dim (B.cur r.1).2.1.1) q) hpass hω
    (by rw [hlk, hk1]; exact fun i j h => ite_eq_right h)
    (fun y hy x' hx' => by
      rw [hlk] at hy
      rw [hk1] at hx'
      rw [hdℓ]
      simp only [applyFM, hy, hx', and_self, ite_true])
  -- the colour input joined to the colour output
  have hV1 := ((Q.family (siteKinds DL DR)).nc Mi).mem_diagIn (V := diagFM (applyFM (fbox (R.dim (B.cur r.1).2.1.1 * q)
      (q * R.dim (B.cur r.1).2.1.1)
      ((evenAug s lay).mat A (R.slot (B.cur r.1).1 ((B.cur r.1).2.1.1, (B.cur r.1).2.1.2))))
      (s.mat A (B.cur r.1).2.2.1) (R.dim (B.cur r.1).2.1.1) q) (R.dim (B.cur r.1).2.1.1) q) hW1
    (Q.mem_nc_copyFM Mi _) (fun c₁ hc₁ c₂ hc₂ p hp => by
      rw [hk] at hc₁ hc₂ hp ⊢
      exact copyFM_apply hc₁ hc₂ hp)
    (Q.mem_nc_onesFM Mi _) (fun p hp => by
      rw [hk] at hp
      simp only [onesFM, hp, and_self, ite_true])
    (by rw [hdℓ, hk]; exact fun i j h => ite_eq_right fun hc => h ⟨hc.1, by rw [hc.2]; exact Nat.one_pos⟩)
    (fun a ha x' hx' => by
      rw [hdℓ] at ha
      rw [hk] at hx' ⊢
      simp only [diagFM, rm_lt ha hx', and_self, ite_true, LetterFamily.rowmajor_mod hx'])
  -- the coordinate cup of the letter
  have hC := Q.mem_nc_cupFM Mi hQ W hx (!(B.cur r.1).2.1.2) (M := cupFM (R.dim (B.cur r.1).2.1.1)) boxed_cupFM
    (fun a ha a' ha' => cupFM_apply ha ha')
  rw [Bool.not_not] at hC
  refine ((Q.family (siteKinds DL DR)).nc Mi).mem_bendR (X := []) hV1 hC (hdℓ'.trans hdℓ.symm)
    (fun a ha a' ha' => by rw [hdℓ] at ha ha' ⊢; exact cupFM_apply ha ha') ?_ ?_
  · rw [hk1, eszL_nil, mul_one, hdℓ, ← hdrows, ← hdcols]
    exact boxed_fbox _ _ _
  · intro a ha y hy x' hx'
    rw [eszL_nil] at hx'
    obtain rfl : x' = 0 := Nat.lt_one_iff.1 hx'
    rw [hdℓ] at ha
    rw [hk1] at hy ⊢
    rw [eszL_nil, mul_one, add_zero, ← evenAug_mat_old s lay A hdold, hrow y (by rw [hP]; exact hy) a ha, readerRow,
      hc1, inv_one, one_mul]
    simp only [diagFM, rm_lt ha hy, and_self, ite_true, LetterFamily.rowmajor_mod hy, applyFM, hy]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [passR, hbOf, passBlock, hP, hy, b.isLt, ha, and_self, ite_true, fbox, rm_lt ha hy, rm_lt hy b.isLt]
    rw [evenAug_mat_old s lay A hvold]

end RemData

end SymPlGH.Decision.Even.Exist
