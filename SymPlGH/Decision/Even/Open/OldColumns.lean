module

public import SymPlGH.Decision.Even.Open.OldRead
public import SymPlGH.Decision.Even.CertCompl
public import SymPlGH.Decision.Even.CertDecLink
public import SymPlGH.Decision.Even.GenPlane

/-!
# The name-zero columns of old words are in normal form

Theorem 42.1: an allowed state `t` is written as `∑_w w(w^*t)` over the inverse
columns of its word. By the block test only paths ending at zero survive, and all intermediate
`v_i^*v_i` cancel, leaving the
successive `e^*`'s; then the expansions of the generators are applied, unbent; the blocks after decomposition are zero
between different names, and for separate regions each `b^*` uses only name zero; all this in the form in which the
slot model decomposes words, left to right, one letter at a time (the completions of the
certificate: the column `v_n` of a path of block entries, the generators `Γ_e = (v_n ⊗ 1_y) e^† v_k^†` bent to
coupons on `Z_n y Z_k^∨`).

* `chainState`: the state on `Z_n Y` of an encoding block of `Y` read from the name `n` and ending at the unit name,
  `Σ_a v_n(z, a) conj(p(a, y))`. By induction on `Y` it is the cap over `Z_k` of the coupon of the first generator
  juxtaposed with the state of the rest (`chainState_step`), since `v_k^† v_k = 1`; so it has the normal form
  (`chainState_isNF`), every coupon having the normal form.
* `genState_isNF`: a generated state on an old word is the sum over the encoding blocks of name `R₀` of its
  coefficient times the column of the block (the encoding is an isometry and the block test at the unit kills the
  blocks of the other names), so it has the normal form.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Record.Direct SymPlGH.NativeOwner Finset
open SymPlGH.Decision.Even.Cert (EvenLayout evenAug evenAug_eblk evenAug_nsym evenAug_nrem)

/-! ### Flat matrices at decomposed indices -/

/-- Inside the box, the entry of a flat product is the sum of the products of entries. -/
theorem nfFmul_apply {r n c : ℕ} (A B : FM) {i j : ℕ} (hi : i < r) (hj : j < c) :
    fmul r n c A B i j = ∑ k ∈ range n, A i k * B k j := by
  simp [fmul, hi, hj]

/-- An entry of the flat adjoint is the conjugate of the transposed entry. -/
theorem nfFadj_apply {r c : ℕ} (A : FM) {i j : ℕ} (hi : i < c) (hj : j < r) : fadj r c A i j = star (A j i) := by
  simp [fadj, hi, hj]

/-- The flat index of an assignment is its word number. -/
theorem nfFlatOf_eq_wordNum (dim : ℕ → ℕ) :
    ∀ (W : Word) (y : List ℕ), Cert.flatOf (Cert.dimsOf dim W) y = Even.wordNum dim W y
  | [], _ => by simp [Cert.flatOf, Cert.dimsOf, Even.wordNum]
  | _ :: _, [] => by simp [Cert.flatOf, Cert.dimsOf, Even.wordNum]
  | a :: W, i :: y => by
    simp only [Cert.dimsOf, List.map_cons, Cert.flatOf, Even.wordNum, Even.wordSize]
    rw [show Cert.flatOf (List.map (fun x => dim x.1) W) y = Even.wordNum dim W y from nfFlatOf_eq_wordNum dim W y]

/-- The product of the dimensions of a word is its size. -/
theorem nfProd_dimsOf (dim : ℕ → ℕ) (W : Word) : (Cert.dimsOf dim W).prod = Even.wordSize dim W := rfl

/-- The word number of a valid assignment is below the word size. -/
theorem nfWordNum_lt {dim : ℕ → ℕ} {W : Word} {y : List ℕ} (h : Valid dim W y) :
    Even.wordNum dim W y < Even.wordSize dim W := Even.wordNum_lt h

/-- An assignment of a word with one more letter. -/
theorem nfWordNum_cons (dim : ℕ → ℕ) (a : Letter) (W : Word) (i : ℕ) (y : List ℕ) :
    Even.wordNum dim (a :: W) (i :: y) = i * Even.wordSize dim W + Even.wordNum dim W y := rfl

/-- The flat index of an index list with one more letter is the old flat index times the new
    dimension plus the new index. -/
theorem nfFlatOf_append_single (dim : ℕ → ℕ) {W : Word} {b : List ℕ} (hb : Valid dim W b) (y : Letter) (i : ℕ) :
    Cert.flatOf (Cert.dimsOf dim (W ++ [y])) (b ++ [i]) = Cert.flatOf (Cert.dimsOf dim W) b * dim y.1 + i := by
  rw [nfFlatOf_eq_wordNum, nfFlatOf_eq_wordNum, Even.wordNum_append hb]
  simp [Even.wordNum, Even.wordSize]

/-! ### The column state of an encoding block -/

/-- **The column state of a block** read from a name with column `v` on the word `Z`, of `dn` colours, along the
word `Y`, at the row `row` of the block (the unit name has one colour): `Σ_a v(z, a) conj(row(a |Y| + y))` on
`Z Y`. -/
def chainState (dim : ℕ → ℕ) (v : List ℕ → ℕ → ℂ) (Z : Word) (dn : ℕ) (Y : Word) (row : ℕ → ℂ) : List ℕ → ℂ :=
  fun w => ∑ a ∈ range dn, v (w.take Z.length) a *
    star (row (a * Even.wordSize dim Y + Even.wordNum dim Y (w.drop Z.length)))

section Slot

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {M : Model (evenAug s lay) A} {Dt : M.WData}
  (R : Cert.EvenRoles) (Q : Cert.PRoles) (B : Cert.BankRoles) (Nr : Cert.NRoles)

/-- The word `Z_n` of the path of a name code. -/
abbrev zWord (Nr : Cert.NRoles) (n : ℕ) : Word := Cert.pathWord (Nr.path n)

/-- **The column `v_n`** of a name code at an assignment of `Z_n` and a colour of the name. -/
def vCol (A : ℕ → FM) (n : ℕ) (z : List ℕ) (a : ℕ) : ℂ :=
  (Cert.vMat s R Q ((evenAug s lay).mat A) (Nr.path n)).2.2 (Cert.flatOf (Cert.dimsOf R.dim (zWord Nr n)) z) a

/-- **The coupon state of a generator**: its column on its port word `Z_n y Z_k^∨`. -/
def gammaState (A : ℕ → FM) (g : (ℕ × Letter × ℕ) × Cert.NFCoupon) : List ℕ → ℂ :=
  fun w => (evenAug s lay).mat A g.2.2.1 (Cert.flatOf (Cert.dimsOf R.dim g.2.1) w) 0

variable {R Q B Nr}

/-- The matrix walk along the path of a name has the size of its old word. -/
theorem vMat_dim' (n : ℕ) :
    (Cert.vMat s R Q ((evenAug s lay).mat A) (Nr.path n)).2.1 = Even.wordSize R.dim (zWord Nr n) :=
  Cert.vMat_dim (lay := lay) (A := A) (Nr.path n)

/-- **`v_k^† v_k = 1`** at the assignments of `Z_k`. -/
theorem vCol_iso (hcl : Cert.ComplLaws s R Q lay B Nr A) {k : ℕ} (hk : k ≤ lay.nN) {c c' : ℕ}
    (hc : c < Cert.dimC s k) (hc' : c' < Cert.dimC s k) :
    sumOver R.dim (zWord Nr k) (fun z => star (vCol (s := s) (lay := lay) R Q Nr A k z c) *
      vCol (s := s) (lay := lay) R Q Nr A k z c') = if c = c' then 1 else 0 := by
  have h := hcl.iso k hk c hc c' hc'
  rw [nfFmul_apply _ _ hc hc'] at h
  rw [← h, vMat_dim']
  simp only [vCol]
  rw [Cert.sumOver_eq_flat R.dim (fun z => star ((Cert.vMat s R Q ((evenAug s lay).mat A) (Nr.path k)).2.2 z c) *
      (Cert.vMat s R Q ((evenAug s lay).mat A) (Nr.path k)).2.2 z c') (zWord Nr k), nfProd_dimsOf]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [nfFadj_apply _ hc (mem_range.1 hm)]

/-- **The value of a generator** at `b₁ y₀ z^∨`: `Σ_c (Σ_a v_n(b₁, a) conj e(c, a y₀)) conj v_k(z, c)`. -/
theorem gammaMat_apply {g : (ℕ × Letter × ℕ) × Cert.NFCoupon}
    {b₁ : List ℕ} (hb₁ : Valid R.dim (zWord Nr g.1.1) b₁) {y₀ : ℕ} (hy₀ : y₀ < R.dim g.1.2.1.1)
    {z : List ℕ} (hz : Valid R.dim (zWord Nr (Cert.genEntry s Q g).1) z) :
    Cert.gammaMat s R Q lay Nr A g (Cert.flatOf (Cert.dimsOf R.dim (Cert.genOut Nr g)) (b₁ ++ [y₀]))
        (Cert.flatOf (Cert.dimsOf R.dim (Cert.genIn s Q Nr g)) z) =
      ∑ c ∈ range (Cert.dimC s (Cert.genEntry s Q g).1),
        (∑ a ∈ range (Cert.dimC s g.1.1), vCol (s := s) (lay := lay) R Q Nr A g.1.1 b₁ a *
          star ((evenAug s lay).mat A (Cert.genEntry s Q g).2.2 c (a * R.dim g.1.2.1.1 + y₀))) *
        star (vCol (s := s) (lay := lay) R Q Nr A (Cert.genEntry s Q g).1 z c) := by
  have hVn : (Cert.vMat s R Q ((evenAug s lay).mat A) (Nr.path g.1.1)).2.1 = wordSize R.dim (zWord Nr g.1.1) :=
    vMat_dim' g.1.1
  have hVk : (Cert.vMat s R Q ((evenAug s lay).mat A) (Nr.path (Cert.genEntry s Q g).1)).2.1 =
      wordSize R.dim (zWord Nr (Cert.genEntry s Q g).1) := vMat_dim' _
  have fb₁ : Cert.flatOf (Cert.dimsOf R.dim (zWord Nr g.1.1)) b₁ <
      (Cert.vMat s R Q ((evenAug s lay).mat A) (Nr.path g.1.1)).2.1 := by
    rw [hVn, nfFlatOf_eq_wordNum]; exact nfWordNum_lt hb₁
  have fz : Cert.flatOf (Cert.dimsOf R.dim (zWord Nr (Cert.genEntry s Q g).1)) z <
      (Cert.vMat s R Q ((evenAug s lay).mat A) (Nr.path (Cert.genEntry s Q g).1)).2.1 := by
    rw [hVk, nfFlatOf_eq_wordNum]; exact nfWordNum_lt hz
  have hout : Cert.flatOf (Cert.dimsOf R.dim (Cert.genOut Nr g)) (b₁ ++ [y₀]) =
      Cert.flatOf (Cert.dimsOf R.dim (zWord Nr g.1.1)) b₁ * R.dim g.1.2.1.1 + y₀ :=
    nfFlatOf_append_single R.dim hb₁ g.1.2.1 y₀
  have hin : Cert.genIn s Q Nr g = zWord Nr (Cert.genEntry s Q g).1 := rfl
  have fb : Cert.flatOf (Cert.dimsOf R.dim (zWord Nr g.1.1)) b₁ * R.dim g.1.2.1.1 + y₀ <
      (Cert.vMat s R Q ((evenAug s lay).mat A) (Nr.path g.1.1)).2.1 * R.dim g.1.2.1.1 := by nlinarith
  rw [hout, hin]
  unfold Cert.gammaMat
  rw [nfFmul_apply _ _ fb fz]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' := mem_range.1 hc
  rw [nfFadj_apply _ hc' fz, nfFmul_apply _ _ fb hc', SymPlGH.Decision.Compile.sum_range_mul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' := mem_range.1 ha
  rw [Finset.sum_eq_single y₀]
  · rw [nfFkron_apply _ _ fb₁ hy₀ ha' hy₀, nfFadj_apply _ (by nlinarith) hc']
    have hf : fid (R.dim g.1.2.1.1) y₀ y₀ = 1 := by simp [fid, hy₀]
    rw [hf, mul_one]
    rfl
  · intro t ht hne
    rw [nfFkron_apply _ _ fb₁ hy₀ ha' (mem_range.1 ht)]
    simp [fid, Ne.symm hne]
  · intro h; exact absurd (mem_range.2 hy₀) h

end Slot

/-! ### One step of an encoding -/

section Step

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {r : FlatCat d}
  {κ Λ : Type} [IsEmpty Λ] {R : κ → C} {D : Λ → C}

/-- **One step of an encoding, read**: the block of `R_i U ⊗ l X` reading the letter `l` by the block `x` of
`e_{i,l}` and then `X` by `q'` has, at the colour `0` of the unit name, the entry
`Σ_c q'(0; c, t) x(c; a, y₀)`. -/
theorem read_step_apply (ht : Cert.TrivFlat r) (P : Spaces.Words.LetterPassages κ Λ R D) {X : Spaces.Word (Λ ⊕ κ)}
    {i : Option κ} {U : Spaces.Word Λ} {l : κ}
    (x : Spaces.Words.Block R D (Spaces.Words.rem R i ⊗ Spaces.Words.gl R D (.inr l)))
    (q' : Spaces.Words.Block R D (Spaces.Words.normal R D x.1 (.tensor x.2.1 U) ⊗ Spaces.Words.real (Spaces.Words.gl R D) X))
    (h1 : Cert.dsz r R q'.1 = 1) {a y₀ t : ℕ} (ha : a < Cert.dsz r R i) (hy : y₀ < r.osz (Spaces.Words.gl R D (.inr l)))
    (htx : t < r.osz (Spaces.Words.real (Spaces.Words.gl R D) X)) :
    r.read ((α_ _ _ _).inv ≫ ((α_ _ _ _).hom ≫ Spaces.Words.rem R i ◁ P.passLetter U (.inr l) ≫ (α_ _ _ _).inv ≫
        x.2.2 ▷ Spaces.Words.real D U ≫ (α_ _ _ _).hom) ▷ Spaces.Words.real (Spaces.Words.gl R D) X ≫ q'.2.2) 0
      ((a * r.osz (Spaces.Words.gl R D (.inr l)) + y₀) * r.osz (Spaces.Words.real (Spaces.Words.gl R D) X) + t) =
      ∑ c ∈ range (Cert.dsz r R x.1), r.read q'.2.2 0 (c * r.osz (Spaces.Words.real (Spaces.Words.gl R D) X) + t) *
        r.read x.2.2 c (a * r.osz (Spaces.Words.gl R D (.inr l)) + y₀) := by
  have hU := Cert.osz_real ht (D := D) U
  have hread : r.read ((α_ _ _ _).inv ≫ ((α_ _ _ _).hom ≫ Spaces.Words.rem R i ◁ P.passLetter U (.inr l) ≫
      (α_ _ _ _).inv ≫ x.2.2 ▷ Spaces.Words.real D U ≫ (α_ _ _ _).hom) ▷
        Spaces.Words.real (Spaces.Words.gl R D) X ≫ q'.2.2) =
      fmul 1 (Cert.dsz r R x.1 * r.osz (Spaces.Words.real (Spaces.Words.gl R D) X))
        (Cert.dsz r R i * r.osz (Spaces.Words.gl R D (.inr l)) * r.osz (Spaces.Words.real (Spaces.Words.gl R D) X))
        (r.read q'.2.2)
        (fkron (Cert.dsz r R x.1) (Cert.dsz r R i * r.osz (Spaces.Words.gl R D (.inr l)))
          (r.osz (Spaces.Words.real (Spaces.Words.gl R D) X)) (r.osz (Spaces.Words.real (Spaces.Words.gl R D) X))
          (r.read x.2.2) (fid (r.osz (Spaces.Words.real (Spaces.Words.gl R D) X)))) := by
    rw [Cert.read_comp_fid_right ht _ _ (Cert.read_assoc_inv ht _ _ _)
      (by simp only [Cert.osz_tensor' ht]; ring), Cert.read_comp' ht, Cert.read_whiskerRight' ht,
      Cert.read_enc_letter ht P i U l x]
    congr 1
    all_goals first
      | (simp only [Cert.osz_tensor' ht, Cert.osz_real ht, mul_one]; done)
      | (simp only [Cert.osz_tensor' ht, Cert.osz_real ht, mul_one]; exact h1)
  rw [hread]
  have hJ : (a * r.osz (Spaces.Words.gl R D (.inr l)) + y₀) * r.osz (Spaces.Words.real (Spaces.Words.gl R D) X) + t <
      Cert.dsz r R i * r.osz (Spaces.Words.gl R D (.inr l)) * r.osz (Spaces.Words.real (Spaces.Words.gl R D) X) := by
    have : a * r.osz (Spaces.Words.gl R D (.inr l)) + y₀ < Cert.dsz r R i * r.osz (Spaces.Words.gl R D (.inr l)) := by
      nlinarith
    nlinarith
  rw [nfFmul_apply _ _ Nat.one_pos hJ, SymPlGH.Decision.Compile.sum_range_mul]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' := mem_range.1 hc
  rw [Finset.sum_eq_single t]
  · rw [nfFkron_apply _ _ hc' htx (by nlinarith) htx]
    simp [fid, htx]
  · intro t' ht' hne
    rw [nfFkron_apply _ _ hc' (mem_range.1 ht') (by nlinarith) htx]
    simp [fid, hne]
  · intro h; exact absurd (mem_range.2 htx) h

end Step

/-- The bent word is the dual word. -/
theorem bentW_eq_dualWord (W : Word) : Cert.bentW W = WordNode.dualWord W := by
  simp only [Cert.bentW, WordNode.dualWord]

/-- **One step of the chain, on values** (`v_k^† v_k = 1`): the cap over `Z_k` of the coupon of `Γ_e` on
`Z_n y Z_k^∨` juxtaposed with the column state of the rest is the column state of the whole word. -/
theorem chain_step_value {dim : ℕ → ℕ} {Zn Zk Y' : Word} {y : Letter} {dn dk : ℕ}
    (vn vk : List ℕ → ℕ → ℂ) (E : ℕ → ℕ → ℂ) (G : List ℕ → ℂ) (rowq rowq' : ℕ → ℂ)
    (hG : ∀ b₁ y₀ z, Valid dim Zn b₁ → y₀ < dim y.1 → Valid dim Zk z →
      G (b₁ ++ [y₀] ++ z.reverse) = ∑ c ∈ range dk,
        (∑ a ∈ range dn, vn b₁ a * star (E c (a * dim y.1 + y₀))) * star (vk z c))
    (hiso : ∀ c < dk, ∀ c' < dk, sumOver dim Zk (fun z => star (vk z c) * vk z c') = if c = c' then 1 else 0)
    (hrow : ∀ a < dn, ∀ y₀ < dim y.1, ∀ y', Valid dim Y' y' →
      rowq (a * wordSize dim (y :: Y') + wordNum dim (y :: Y') (y₀ :: y')) =
        ∑ c ∈ range dk, rowq' (c * wordSize dim Y' + wordNum dim Y' y') * E c (a * dim y.1 + y₀))
    {w : List ℕ} (hw : Valid dim (Zn ++ y :: Y') w) :
    capState dim (Zn ++ [y]) Zk (fun l => G (l.take (Zn ++ [y] ++ WordNode.dualWord Zk).length) *
        chainState dim vk Zk dk Y' rowq' (l.drop (Zn ++ [y] ++ WordNode.dualWord Zk).length)) w =
      chainState dim vn Zn dn (y :: Y') rowq w := by
  have hb₁ : Valid dim Zn (w.take Zn.length) := Valid.take_append hw
  have hrest : Valid dim (y :: Y') (w.drop Zn.length) := Valid.drop_append hw
  obtain ⟨y₀, y', hrest_eq⟩ : ∃ y₀ y', w.drop Zn.length = y₀ :: y' := by
    cases h : w.drop Zn.length with
    | nil => rw [h] at hrest; cases hrest
    | cons y₀ y' => exact ⟨y₀, y', rfl⟩
  rw [hrest_eq] at hrest
  obtain ⟨hy₀, hy'⟩ : y₀ < dim y.1 ∧ Valid dim Y' y' := by
    cases hrest with
    | cons h1 h2 => exact ⟨h1, h2⟩
  have hw' : w = w.take Zn.length ++ y₀ :: y' := by rw [← hrest_eq, List.take_append_drop]
  generalize w.take Zn.length = b₁ at hb₁ hw'
  subst hw'
  have lb₁ : b₁.length = Zn.length := nfValid_length hb₁
  -- the left side
  have hl : ∀ z, Valid dim Zk z →
      G (((b₁ ++ y₀ :: y').take (Zn ++ [y]).length ++ (z.reverse ++ z ++ (b₁ ++ y₀ :: y').drop
          (Zn ++ [y]).length)).take (Zn ++ [y] ++ WordNode.dualWord Zk).length) *
        chainState dim vk Zk dk Y' rowq' (((b₁ ++ y₀ :: y').take (Zn ++ [y]).length ++ (z.reverse ++ z ++
          (b₁ ++ y₀ :: y').drop (Zn ++ [y]).length)).drop (Zn ++ [y] ++ WordNode.dualWord Zk).length) =
      ∑ c ∈ range dk, ∑ c' ∈ range dk,
        ((∑ a ∈ range dn, vn b₁ a * star (E c (a * dim y.1 + y₀))) *
          star (rowq' (c' * wordSize dim Y' + wordNum dim Y' y'))) * (star (vk z c) * vk z c') := by
    intro z hz
    have lz : z.length = Zk.length := nfValid_length hz
    have l1 : (Zn ++ [y]).length = b₁.length + 1 := by simp [lb₁]
    have e1 : (b₁ ++ y₀ :: y').take (Zn ++ [y]).length = b₁ ++ [y₀] := by
      rw [l1, List.take_append, List.take_of_length_le (by omega), show b₁.length + 1 - b₁.length = 1 by omega]
      rfl
    have e2 : (b₁ ++ y₀ :: y').drop (Zn ++ [y]).length = y' := by
      rw [l1, List.drop_append, List.drop_of_length_le (by omega), show b₁.length + 1 - b₁.length = 1 by omega]
      rfl
    have lt : (Zn ++ [y] ++ WordNode.dualWord Zk).length = (b₁ ++ [y₀] ++ z.reverse).length := by
      simp [lb₁, lz, nfLength_dualWord]
    rw [e1, e2, lt, show b₁ ++ [y₀] ++ (z.reverse ++ z ++ y') = (b₁ ++ [y₀] ++ z.reverse) ++ (z ++ y') by simp,
      List.take_left' rfl, List.drop_left' rfl, hG _ y₀ z hb₁ hy₀ hz]
    simp only [chainState]
    rw [List.take_left' lz, List.drop_left' lz, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
    ring
  unfold capState
  rw [sumOver_congr dim Zk hl]
  simp_rw [sumOver_finset_sum, sumOver_mul_left]
  have hcol : ∀ c ∈ range dk, ∑ c' ∈ range dk,
      ((∑ a ∈ range dn, vn b₁ a * star (E c (a * dim y.1 + y₀))) *
        star (rowq' (c' * wordSize dim Y' + wordNum dim Y' y'))) *
        sumOver dim Zk (fun z => star (vk z c) * vk z c') =
      (∑ a ∈ range dn, vn b₁ a * star (E c (a * dim y.1 + y₀))) *
        star (rowq' (c * wordSize dim Y' + wordNum dim Y' y')) := by
    intro c hc
    rw [Finset.sum_eq_single c]
    · rw [hiso c (mem_range.1 hc) c (mem_range.1 hc)]; simp
    · intro c' hc' hne
      rw [hiso c (mem_range.1 hc) c' (mem_range.1 hc')]
      simp [Ne.symm hne]
    · intro h; exact absurd hc h
  rw [Finset.sum_congr rfl hcol]
  -- the right side
  simp only [chainState]
  rw [List.take_left' lb₁, List.drop_left' lb₁]
  conv_rhs => rw [Finset.sum_congr rfl fun a ha => by rw [hrow a (mem_range.1 ha) y₀ hy₀ y' hy']]
  simp_rw [star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  ring

/-! ### The encodings of a word with a first letter -/

section EncCons

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {κ Λ : Type} {R : κ → C} {D : Λ → C}

/-- A block of the encoding of `l X` from `R_i U` reads `l` by a block `x` of `e_{i,l}` and then `X` by a block `q'`
from the target of `x`. -/
theorem mem_enc_cons (P : Spaces.Words.LetterPassages κ Λ R D) (E : Spaces.Words.Decompositions κ Λ R D)
    {l : κ} {X : Spaces.Word (Λ ⊕ κ)} {i : Option κ} {U : Spaces.Word Λ}
    {q : Spaces.Words.Block R D (Spaces.Words.normal R D i U ⊗
      Spaces.Words.real (Spaces.Words.gl R D) (.tensor (.letter (.inr l)) X))}
    (hq : q ∈ Spaces.Words.enc P E (.tensor (.letter (.inr l)) X) i U) :
    ∃ x ∈ E.blocks i l, ∃ q' ∈ Spaces.Words.enc P E X x.1 (.tensor x.2.1 U),
      q = ⟨q'.1, q'.2.1, (α_ _ _ _).inv ≫ ((α_ _ _ _).hom ≫ Spaces.Words.rem R i ◁ P.passLetter U (.inr l) ≫
        (α_ _ _ _).inv ≫ x.2.2 ▷ Spaces.Words.real D U ≫ (α_ _ _ _).hom) ▷
          Spaces.Words.real (Spaces.Words.gl R D) X ≫ q'.2.2⟩ := by
  simp only [Spaces.Words.enc] at hq
  obtain ⟨p, hp, hq2⟩ := List.mem_flatMap.1 hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq2
  exact ⟨x, hx, q', hq', rfl⟩

end EncCons

/-! ### The chain induction in the slot model -/

section Chain

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {M : Model (evenAug s lay) A} {Dt : M.WData}
  {R : Cert.EvenRoles} {Q : Cert.PRoles} {B : Cert.BankRoles} {Nr : Cert.NRoles}
  {q₀ : ℕ} {pass : Bool → Blocks ℂ} {bank : Bool → Letter → Prop} {vac : Letter → ℕ → ℂ}
  {GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop} {letters : List ℕ}

/-- A shape without symmetric letters has an even augmentation without symmetric letters. -/
theorem isEmpty_sym (hn : s.nsym = 0) : IsEmpty (evenAug s lay).Sym := by
  unfold Shape.Sym; rw [evenAug_nsym, hn]; infer_instance

/-- The size of a remainder letter is the dimension of its table letter. -/
theorem osz_remLetter (hn : s.nsym = 0) (hk : s.kdim = 1) (l : (evenAug s lay).Rem) :
    M.r.osz (Spaces.Words.gl M.R M.D (.inr l)) = s.dim l.val := by
  have := Cert.osz_rem s lay M hn hk (some l)
  simp only [Spaces.Words.rem, Shape.ocode, Cert.dimC, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at this
  exact this

/-- **The size of an old word** read through the remainders of its letters. -/
theorem osz_balWord (hn : s.nsym = 0) (hk : s.kdim = 1) (ht : Cert.TrivFlat M.r) (remF : Letter → (evenAug s lay).Rem)
    (hrem : ∀ a : Letter, a.1 < R.letters.length → (remF a).val = Q.rem a)
    (hdim : ∀ a : Letter, a.1 < R.letters.length → s.dim (Q.rem a) = R.dim a.1) :
    ∀ Y : Word, (∀ a ∈ Y, a.1 < R.letters.length) →
      M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (balWord (fun a => .inr (remF a)) Y)) = wordSize R.dim Y
  | [], _ => Cert.osz_unit' ht
  | y :: Y, hY => by
    show M.r.osz (Spaces.Words.gl M.R M.D (.inr (remF y)) ⊗
      Spaces.Words.real (Spaces.Words.gl M.R M.D) (balWord (fun a => .inr (remF a)) Y)) = _
    rw [Cert.osz_tensor' ht, osz_remLetter hn hk, osz_balWord hn hk ht remF hrem hdim Y
      fun a ha => hY a (List.mem_cons_of_mem y ha), wordSize_cons, hrem y (hY y List.mem_cons_self),
      hdim y (hY y List.mem_cons_self)]

variable (L : NFLaws ⟨R.dim, q₀, pass, bank, vac, GenMap⟩ letters)
  (remF : Letter → (evenAug s lay).Rem)
  (hrem : ∀ a : Letter, a.1 < R.letters.length → (remF a).val = Q.rem a)
  (hdim : ∀ a : Letter, a.1 < R.letters.length → s.dim (Q.rem a) = R.dim a.1)
  (hcl : Cert.ComplLaws s R Q lay B Nr A) (hD : Dt.Matches) (ht : Cert.TrivFlat M.r)
  (hn : s.nsym = 0) (hk : s.kdim = 1)
  (htgt : ∀ c l, ∀ x ∈ s.eblk c l, x.1 ≤ lay.nN) (hnN : lay.nN ≤ s.nrem)
  (hcpn : ∀ g ∈ Nr.2, NFData.IsNF ⟨R.dim, q₀, pass, bank, vac, GenMap⟩ g.2.1 (gammaState (s := s) (lay := lay) R A g))
include L hrem hdim hcl hD ht hn hk htgt hnN hcpn

/-- **The column state of every encoding block ending at the unit name has the normal form** (Theorem 42.1): by
induction on the word, the first letter is read by a block `e` of `e_{n,ℓ(y)}`, and the
state is the cap over `Z_k` of the coupon of `Γ_e` juxtaposed with the column state of the rest, because
`v_k^† v_k = 1`. -/
theorem chainState_isNF : ∀ (Y : Word), (∀ a ∈ Y, a.1 < R.letters.length) →
    ∀ (i : Option (evenAug s lay).Rem) (U : Spaces.Word (evenAug s lay).Sym), (evenAug s lay).ocode i ≤ lay.nN →
    ∀ q ∈ Spaces.Words.enc Dt.P Dt.E (balWord (fun a => .inr (remF a)) Y) i U, q.1 = none →
      NFData.IsNF ⟨R.dim, q₀, pass, bank, vac, GenMap⟩ (zWord Nr ((evenAug s lay).ocode i) ++ Y)
        (chainState R.dim (vCol (s := s) (lay := lay) R Q Nr A ((evenAug s lay).ocode i))
          (zWord Nr ((evenAug s lay).ocode i)) (Cert.dimC s ((evenAug s lay).ocode i)) Y
          (fun j => M.r.read q.2.2 0 j))
  | [], _, i, U, _, q, hq, h0 => by
    have := isEmpty_sym (lay := lay) hn
    have hq' := List.mem_singleton.1 hq
    subst hq'
    simp only at h0
    subst h0
    have hz : zWord Nr ((evenAug s lay).ocode none) = [] := by
      simp [Shape.ocode, zWord, hcl.pathZero, Cert.pathWord]
    refine (L.isNF_one.cast (by rw [hz]; rfl)).congr fun w hw => ?_
    rw [hz] at hw
    cases hw
    have hv : vCol (s := s) (lay := lay) R Q Nr A 0 [] 0 = 1 := by
      simp [vCol, hcl.pathZero, Cert.vMat, Cert.flatOf, fid]
    have h1 : M.r.osz (Spaces.Words.normal M.R M.D none U) = 1 := by
      rw [Cert.osz_normal' ht]; exact Cert.osz_unit' ht
    simp only [chainState, Shape.ocode, Cert.dimC, ↓reduceIte, Finset.range_one, Finset.sum_singleton,
      List.take_nil, wordSize_nil, wordNum, zero_mul, add_zero]
    rw [hv]
    erw [Cert.read_rightUnitor_hom ht]
    simp [fid, h1]
  | y :: Y', hY, i, U, hi, q, hq, h0 => by
    have := isEmpty_sym (lay := lay) hn
    have hy : y.1 < R.letters.length := hY y List.mem_cons_self
    have hY' : ∀ a ∈ Y', a.1 < R.letters.length := fun a ha => hY a (List.mem_cons_of_mem y ha)
    obtain ⟨x, hx, q', hq', rfl⟩ := mem_enc_cons Dt.P Dt.E (l := remF y)
      (X := balWord (fun a => .inr (remF a)) Y') hq
    simp only at h0
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hFa := hD.blocks i (remF y)
    have hlen := hFa.length_eq
    have hj' : j < (s.eblk ((evenAug s lay).ocode i) (remF y).val).length := by
      rw [← evenAug_eblk (lay := lay), ← hlen]; exact hj
    set e := (s.eblk ((evenAug s lay).ocode i) (remF y).val)[j]'hj' with he
    have hrel : (Dt.E.blocks i (remF y))[j].1 = (evenAug s lay).odec e.1 ∧
        M.r.read (Dt.E.blocks i (remF y))[j].2.2 = (evenAug s lay).mat A e.2.2 := by
      have := hFa.get hj (by rw [← hlen]; exact hj)
      simp only [List.get_eq_getElem, evenAug_eblk] at this
      exact ⟨this.1, this.2.2⟩
    have he_mem : e ∈ s.eblk ((evenAug s lay).ocode i) (remF y).val := List.getElem_mem hj'
    have he1 : e.1 ≤ lay.nN := htgt _ _ e he_mem
    have hk1 : (evenAug s lay).ocode (Dt.E.blocks i (remF y))[j].1 = e.1 := by
      rw [hrel.1]; exact Cert.ocode_odec s lay (he1.trans hnN)
    -- the generator of the block
    have hyr : (remF y).val = Q.rem (y.1, y.2) := hrem y hy
    obtain ⟨g, hg, hg1⟩ := hcl.cover _ hi y.1 hy y.2 j (by rw [← hyr]; exact hj')
    have hgn : g.1.1 = (evenAug s lay).ocode i := by rw [hg1]
    have hgy : g.1.2.1 = y := by rw [hg1]
    have hge : Cert.genEntry s Q g = e := by
      simp only [Cert.genEntry, hg1, ← hyr]
      rw [List.getD_eq_getElem _ _ hj']
    have hgw : g.2.1 = (zWord Nr ((evenAug s lay).ocode i) ++ [y]) ++ WordNode.dualWord (zWord Nr e.1) := by
      rw [(hcl.gen g hg).2.2.2.2]
      simp only [Cert.genOut, Cert.genIn, hgn, hgy, hge, bentW_eq_dualWord, zWord]
    -- the rest of the word
    have ih := chainState_isNF Y' hY' _ (.tensor (Dt.E.blocks i (remF y))[j].2.1 U) (by rw [hk1]; exact he1) q' hq' h0
    rw [hk1] at ih
    have hΓ := (hcpn g hg).cast hgw
    have hJ := L.isNF_juxt hΓ ih
    have hJ' := hJ.cast (show zWord Nr ((evenAug s lay).ocode i) ++ [y] ++ WordNode.dualWord (zWord Nr e.1) ++
        (zWord Nr e.1 ++ Y') = (zWord Nr ((evenAug s lay).ocode i) ++ [y]) ++
        (WordNode.dualWord (zWord Nr e.1) ++ zWord Nr e.1 ++ Y') by simp)
    have hC := L.isNF_cap hJ'
    refine (hC.cast (show (zWord Nr ((evenAug s lay).ocode i) ++ [y]) ++ Y' =
      zWord Nr ((evenAug s lay).ocode i) ++ y :: Y' by simp)).congr fun w hw => ?_
    -- the values
    have hnl : M.r.osz (Spaces.Words.gl M.R M.D (.inr (remF y))) = R.dim y.1 := by
      rw [osz_remLetter hn hk, hrem y hy, hdim y hy]
    have hnX : M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (balWord (fun a => .inr (remF a)) Y')) =
        wordSize R.dim Y' := osz_balWord hn hk ht remF hrem hdim Y' hY'
    have hq'1 : Cert.dsz M.r M.R q'.1 = 1 := by rw [h0]; exact Cert.osz_unit' ht
    have hdi : Cert.dsz M.r M.R i = Cert.dimC s ((evenAug s lay).ocode i) := Cert.osz_rem s lay M hn hk i
    have hdx : Cert.dsz M.r M.R (Dt.E.blocks i (remF y))[j].1 = Cert.dimC s e.1 := by
      exact (Cert.osz_rem s lay M hn hk _).trans (congrArg (Cert.dimC s) hk1)
    refine chain_step_value _ _ ((evenAug s lay).mat A e.2.2) _ _ _ (fun b₁ y₀ z hb₁ hy₀ hz => ?_)
      (fun c hc c' hc' => vCol_iso (lay := lay) (A := A) (B := B) hcl (k := e.1) he1 hc hc')
      (fun a ha y₀ hy₀ y' hy' => ?_) hw
    · have hbv : Valid R.dim (Cert.genOut Nr g) (b₁ ++ [y₀]) := by
        simp only [Cert.genOut, hgn, hgy]
        exact nfValid_append hb₁ (List.Forall₂.cons hy₀ List.Forall₂.nil)
      have hzv : Valid R.dim (Cert.genIn s Q Nr g) z := by
        simp only [Cert.genIn, hge]; exact hz
      unfold gammaState
      rw [hcl.value g hg _ _ hbv hzv]
      have := gammaMat_apply (lay := lay) (A := A) (g := g) (b₁ := b₁) (by rw [hgn]; exact hb₁) (y₀ := y₀)
        (by rw [hgy]; exact hy₀) (z := z) (by rw [hge]; exact hz)
      rw [this, hge, hgn, hgy]
    · have := read_step_apply ht Dt.P (Dt.E.blocks i (remF y))[j] q' hq'1 (a := a) (y₀ := y₀)
        (t := wordNum R.dim Y' y') (by rw [hdi]; exact ha) (by rw [hnl]; exact hy₀) (by rw [hnX]; exact nfWordNum_lt hy')
      rw [hnl, hnX, hdx, hrel.2] at this
      rw [show a * wordSize R.dim (y :: Y') + wordNum R.dim (y :: Y') (y₀ :: y') =
        (a * R.dim y.1 + y₀) * wordSize R.dim Y' + wordNum R.dim Y' y' by
          simp only [wordSize_cons, nfWordNum_cons]; ring]
      exact this

/-- **A generated state on an old word has the normal form** (Theorem 42.1; Lemma 14.20). It is the
sum over the encoding
blocks of name `R₀` of its coefficient times the column of the block: the encoding is an isometry, and by the block
test at the unit (Theorem 42.1) a generated state has no component on a block of another name. -/
theorem genState_isNF (hl : M.ListedChecksAt Dt) (hP : Dt.P.Unitary M.d) (hE : Dt.E.Isometric M.d)
    (hb : ∀ k, IsEmpty (Dt.bs.idx (some k) none)) {Y : Word} (hY : ∀ a ∈ Y, a.1 < R.letters.length)
    {t : List ℕ → ℂ} (hgs : GenState M.R M.D M.r (fun a => .inr (remF a)) R.dim Dt.G Y t) :
    NFData.IsNF ⟨R.dim, q₀, pass, bank, vac, GenMap⟩ Y t := by
  have := isEmpty_sym (lay := lay) hn
  obtain ⟨g, hg, hv⟩ := hgs
  set X := balWord (fun a => (Sum.inr (remF a) : (evenAug s lay).Sym ⊕ (evenAug s lay).Rem)) Y with hXdef
  have hX : M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) X) = wordSize R.dim Y :=
    osz_balWord hn hk ht remF hrem hdim Y hY
  have hzero : ∀ p ∈ Spaces.Words.encodings Dt.P Dt.E X, p.1 ≠ none → g ≫ p.2.2 = 0 := by
    intro p hp hne
    obtain ⟨k, hk'⟩ := Option.ne_none_iff_exists'.mp hne
    have hf := Model.generated_mem_Hfam_of_listed hD hl (Spaces.Words.Generated.adjoint hg)
    have h := Hfam_unit_block_zero Dt.sym Dt.bs Dt.P Dt.E hP hE hf hp hne (by rw [hk']; exact hb k)
    have h' := congrArg M.d.adjoint h
    rw [map_zero] at h'
    erw [M.d.adjoint_comp, M.d.adjoint_adjoint, M.d.adjoint_adjoint] at h'
    exact h'
  have h0w : zWord Nr ((evenAug s lay).ocode none) = [] := by
    simp [Shape.ocode, zWord, hcl.pathZero, Cert.pathWord]
  have hv0 : vCol (s := s) (lay := lay) R Q Nr A 0 [] 0 = 1 := by
    simp [vCol, hcl.pathZero, Cert.vMat, Cert.flatOf, fid]
  let coef : Spaces.Words.Block M.R M.D (Spaces.Words.normal M.R M.D none .empty ⊗
      Spaces.Words.real (Spaces.Words.gl M.R M.D) X) → ℂ :=
    fun q => M.r.read (g ≫ Spaces.Words.start X ≫ q.2.2) 0 0
  have key := NFData.IsNF.listSum (Spaces.Words.enc Dt.P Dt.E X none .empty)
    (fun q y => if q.1 = none then coef q * star (M.r.read q.2.2 0 (wordNum R.dim Y y)) else 0)
    (fun q hq => by
      by_cases h0 : q.1 = none
      · simp only [h0, ↓reduceIte]
        have hc := chainState_isNF L remF hrem hdim hcl hD ht hn hk htgt hnN hcpn Y hY none .empty
          (by simp [Shape.ocode]) q hq h0
        rw [h0w] at hc
        refine (NFData.IsNF.smul (fun c h => L.gen_smul c h) (hc.cast (List.nil_append Y)) (coef q)).congr
          fun y _ => ?_
        simp only [chainState, Shape.ocode, Cert.dimC, ↓reduceIte, Finset.range_one, Finset.sum_singleton,
          List.length_nil, List.take_zero, List.drop_zero, zero_mul, zero_add]
        rw [hv0, one_mul]
      · simp only [h0, ↓reduceIte]
        exact NFData.IsNF.zero Y)
  refine key.congr fun y hy => ?_
  rw [hv y hy]
  unfold rv
  have hiso := Spaces.Words.encodings_isometry hP hE X
  unfold Spaces.Words.IsIsometryList at hiso
  have hg' : g = ((Spaces.Words.encodings Dt.P Dt.E X).map fun p => g ≫ p.2.2 ≫ M.d.adjoint p.2.2).sum := by
    rw [← Spaces.Words.comp_list_sum, hiso, Category.comp_id]
  have hN : wordNum R.dim Y y < M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) X) := by
    rw [hX]; exact nfWordNum_lt hy
  conv_rhs => rw [hg', map_list_sum, List.map_map, Cert.list_sum_apply]
  simp only [wordNum, Spaces.Words.encodings, List.map_map]
  congr 1
  refine List.map_congr_left fun q hq => ?_
  simp only [Function.comp_apply]
  by_cases h0 : q.1 = none
  · simp only [h0, ↓reduceIte]
    have h1 : M.r.osz (Spaces.Words.normal M.R M.D q.1 q.2.1) = 1 := by
      rw [Cert.osz_normal' ht, h0]; exact Cert.osz_unit' ht
    have hst : M.r.read (Spaces.Words.start X ≫ q.2.2) = M.r.read q.2.2 :=
      Cert.read_comp_fid_right ht _ _ (Cert.read_start ht X)
        (by simp only [Cert.osz_tensor' ht, Spaces.Words.rem, Cert.osz_unit' ht, one_mul])
    have hN' : wordNum R.dim Y y < M.r.osz (wobj M.R M.D (fun a => .inr (remF a)) Y) := hN
    have hc1 : M.r.osz (wobj M.R M.D (fun a => .inr (remF a)) []) = 1 := Cert.osz_unit' ht
    rw [← Category.assoc, Cert.read_comp' ht, nfFmul_apply _ _ hN' (by rw [hc1]; exact Nat.one_pos), h1,
      Finset.sum_range_one,
      read_adjoint_apply (r := M.r) _ hN (by rw [h1]; exact Nat.one_pos), hst]
    ring
  · simp only [h0, ↓reduceIte]
    have hp : (⟨q.1, q.2.1, Spaces.Words.start X ≫ q.2.2⟩ : Spaces.Words.Block M.R M.D
        (Spaces.Words.real (Spaces.Words.gl M.R M.D) X)) ∈ Spaces.Words.encodings Dt.P Dt.E X :=
      List.mem_map.2 ⟨q, hq, rfl⟩
    rw [← Category.assoc, hzero _ hp h0, Limits.zero_comp, map_zero]
    rfl

end Chain

end SymPlGH.Decision.Even.Open
