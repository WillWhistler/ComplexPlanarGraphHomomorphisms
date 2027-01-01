module

public import SymPlGH.Decision.Even.Exist.BankOps
public import SymPlGH.Decision.Even.Exist.WholeTable
public import SymPlGH.Decision.Even.Exist.ReaderDecoders
public import SymPlGH.Even.Direct.Table.TableProducts
public import SymPlGH.Even.Direct.CompletedCoupons
public import SymPlGH.Even.Direct.DualWordPath

@[expose] public section

attribute [local simp] Function.swap

/-!
# The laws of the banks of an even certificate from the replay table

Theorem 42.1, test 4, which uses Lemma 14.20 and Section 14 with `L = 1_N`, at the actual data of
Theorem 42.2. The certificate letters are whole letters
(`WholeLetters`); a current of the certificate is a whole letter of one letter of a bank current of the replay table
in one of its orientations. When the slots of the banks hold

* the vacua `vacN` of the oriented currents (`BankCurrents`),
* for every ordered pair of currents of one shore the product `prodN` of the oriented currents and its adjoint, with
  the canonical current of the product as output,
* for every oriented certificate letter and current the transport `transN` through the word of the letter and its
  adjoint, with the canonical transported current as output,
* the diagonal reader rows `h_xx ω` with the reader constants one,

the certificate has the laws of the banks (`bankLaws_of_fill`). The naturality squares come from the naturality of
the table maps on the expanded words (`isNaturalMap_whole`, `isNaturalState_whole`); the vacuum identities from
`prodN_vac`, `prodN_adjVac`, `transN_vac`; the inverse of a transport is its adjoint: it is an isometry
(`transN_iso`) and square, since the transported current has the dimension of the current (`dim_transOutN`), so it is
unitary (`flat_coiso`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert
open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.NativeOwner
open scoped BigOperators Matrix

/-! ### Changing the dimensions -/

section Generic

variable {K : Type} [CommRing K] {n : ℕ} {h : Blocks K}

/-- Validity of an assignment depends only on the dimensions of the letters of the word. -/
theorem valid_dim_congr {dim dim' : ℕ → ℕ} : ∀ {W : Word} {l : List ℕ}, (∀ a ∈ W, dim a.1 = dim' a.1) →
    Valid dim W l → Valid dim' W l
  | [], [], _, _ => List.Forall₂.nil
  | a :: W, i :: l, agree, .cons hi hl => by
    refine List.Forall₂.cons ?_ (valid_dim_congr (fun b hb => agree b (List.mem_cons_of_mem a hb)) hl)
    rw [← agree a List.mem_cons_self]
    exact hi

/-- The sum over valid assignments depends only on the dimensions of the letters of the word. -/
theorem sumOver_dim_congr {M : Type} [AddCommMonoid M] {dim dim' : ℕ → ℕ} :
    ∀ (W : Word), (∀ a ∈ W, dim a.1 = dim' a.1) → ∀ f : List ℕ → M, sumOver dim W f = sumOver dim' W f
  | [], _, _ => rfl
  | a :: W, agree, f => by
    simp only [sumOver]
    rw [sum_fin_congr_dim (agree a List.mem_cons_self) (fun i => sumOver dim W (fun l => f (i :: l)))]
    exact Finset.sum_congr rfl fun i _ =>
      sumOver_dim_congr W (fun b hb => agree b (List.mem_cons_of_mem a hb)) _

/-- Naturality of a map depends only on the dimensions of the letters of its words. -/
theorem IsNaturalMap.dim_congr {dim dim' : ℕ → ℕ} {X Y : Word} {f : List ℕ → List ℕ → K}
    (agree : ∀ a ∈ X ++ Y, dim a.1 = dim' a.1) (nat : IsNaturalMap dim n h X Y f) : IsNaturalMap dim' n h X Y f := by
  intro i j hi hj y' x vy' vx
  have aX : ∀ a ∈ X, dim a.1 = dim' a.1 := fun a ha => agree a (List.mem_append_left _ ha)
  have aY : ∀ a ∈ Y, dim a.1 = dim' a.1 := fun a ha => agree a (List.mem_append_right _ ha)
  rw [← sumOver_dim_congr Y aY, ← sumOver_dim_congr X aX]
  exact nat i j hi hj y' x (valid_dim_congr (fun a ha => (aY a ha).symm) vy')
    (valid_dim_congr (fun a ha => (aX a ha).symm) vx)

/-- Naturality of a state depends only on the dimensions of the letters of its word. -/
theorem IsNaturalState.dim_congr {dim dim' : ℕ → ℕ} {W : Word} {t : List ℕ → K}
    (agree : ∀ a ∈ W, dim a.1 = dim' a.1) (nat : IsNaturalState dim n h W t) : IsNaturalState dim' n h W t := by
  intro i j hi hj y' vy'
  rw [← sumOver_dim_congr W agree]
  exact nat i j hi hj y' (valid_dim_congr (fun a ha => (agree a ha).symm) vy')

end Generic

/-! ### Flat indices of words of one and two letters -/

section Flat

/-- A valid assignment of a two-letter word is a pair of entries below the two dimensions. -/
theorem valid_two_letters {dim : ℕ → ℕ} {a b : Letter} {l : List ℕ} (v : Valid dim [a, b] l) :
    ∃ u w, l = [u, w] ∧ u < dim a.1 ∧ w < dim b.1 := by
  rcases v with _ | ⟨hu, _ | ⟨hw, rest⟩⟩
  cases rest
  exact ⟨_, _, rfl, hu, hw⟩

/-- The flat index of `[u, w]` on a two-letter word is `u · dim b + w`. -/
theorem flatOf_two (dim : ℕ → ℕ) (a b : Letter) (u w : ℕ) :
    flatOf (dimsOf dim [a, b]) [u, w] = u * dim b.1 + w := by
  simp [flatOf, dimsOf]

/-- For `w < d`, division and remainder of `u d + w` by `d` give `u` and `w`. -/
theorem div_mod_two {u w d : ℕ} (hw : w < d) : (u * d + w) / d = u ∧ (u * d + w) % d = w := by
  have hd : 0 < d := by omega
  constructor
  · rw [show u * d + w = d * u + w by ring, Nat.mul_add_div hd, Nat.div_eq_of_lt hw, add_zero]
  · rw [show u * d + w = d * u + w by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt hw]

/-- **A square matrix with orthonormal columns has orthonormal rows.** -/
theorem flat_coiso {n : ℕ} (T : ℕ → ℕ → ℂ)
    (iso : ∀ i < n, ∀ j < n, ∑ l ∈ Finset.range n, star (T l i) * T l j = if i = j then 1 else 0) :
    ∀ i < n, ∀ j < n, ∑ l ∈ Finset.range n, T i l * star (T j l) = if i = j then 1 else 0 := by
  let Am : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => T i.val j.val
  have hA : Amᴴ * Am = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, Am, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun l => star (T l i.val) * T l j.val), iso i.val i.isLt j.val j.isLt]
    simp [Fin.val_inj]
  have hA' : Am * Amᴴ = 1 := mul_eq_one_comm.1 hA
  intro i hi j hj
  have e := congrFun (congrFun hA' ⟨i, hi⟩) ⟨j, hj⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at e
  simp only [Matrix.conjTranspose_apply, Am, Matrix.of_apply, Fin.mk.injEq] at e
  rw [← Fin.sum_univ_eq_sum_range (fun l => T i l * star (T j l))]
  exact e

end Flat

/-! ### Whole letters of one table letter -/

section One

variable {dimE : ℕ → ℕ} {wl : ℕ → Word}

/-- The letter of the replay table of a whole letter of one table letter. -/
def labOf (wl : ℕ → Word) (x : ℕ) : ℕ := ((wl x).headD (0, false)).1

/-- A letter whose word is one letter has, in each orientation, the one-letter whole word. -/
theorem wholeWord_one {x n : ℕ} (hw : wl x = [(n, false)]) (o : Bool) : wholeWord wl (x, o) = [(n, o)] := by
  cases o <;> simp [wholeWord, hw, WordNode.dualWord]

/-- A letter whose word is one letter has the one-entry whole index. -/
theorem wholeIdx_one {x n : ℕ} (hw : wl x = [(n, false)]) (o : Bool) (a : ℕ) : wholeIdx dimE wl (x, o) a = [a] := by
  cases o <;> simp [wholeIdx, hw, dimsOf, unflat]

/-- A letter whose whole word is a single unbarred letter has that letter's dimension. -/
theorem wholeDim_one {x n : ℕ} (hw : wl x = [(n, false)]) : wholeDim dimE wl x = dimE n := by
  simp [wholeDim, hw, dimsOf]

/-- The whole index of every `i` below the whole dimension is a valid assignment of the whole word. -/
theorem valid_wholeIdx (a : Letter) {i : ℕ} (hi : i < wholeDim dimE wl a.1) :
    Valid dimE (wholeWord wl a) (wholeIdx dimE wl a i) := by
  have hv := valid_unflat (dim := dimE) (W := wl a.1) hi
  obtain ⟨c, _ | _⟩ := a
  · exact hv
  · exact valid_dualWord_reverse hv

/-- The whole index is injective below the whole dimension. -/
theorem wholeIdx_inj (a : Letter) {i i' : ℕ} (hi : i < wholeDim dimE wl a.1) (hi' : i' < wholeDim dimE wl a.1)
    (e : wholeIdx dimE wl a i = wholeIdx dimE wl a i') : i = i' := by
  obtain ⟨c, _ | _⟩ := a
  · exact unflat_inj hi hi' e
  · exact unflat_inj hi hi' (List.reverse_injective e)

end One

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {R : EvenRoles} {B : BankRoles}

/-! ### Naturality of the certificate from naturality on the expanded words -/

section Transfer

variable (E : EvenTableLetters D DL DR C) (wl : ℕ → Word)

/-- **The passage slots of the certificate hold the whole blocks.** -/
theorem passR_whole (W : WholeFill E wl s lay R A) (sh : Bool) (x : Letter) (hx : x.1 < R.letters.length)
    (j i a b : ℕ) (hj : j < lay.P) (hi : i < lay.P) (ha : a < R.dim x.1) (hb : b < R.dim x.1) :
    passR s lay A R sh x j i a b = wholeBlocks E.dim wl q (tableBlocksC E sh) x j i a b := by
  simp only [passR, hbOf, passBlock]
  rw [ite_eq_left ⟨hj, hi, ha, hb⟩, W.P]
  rw [W.P] at hj hi
  exact W.pass sh x.2 x.1 hx j i a b hj hi ha hb

/-- **A natural map of the table on the expanded words is natural on the words of the certificate.** -/
theorem certNat_of_table (W : WholeFill E wl s lay R A) (sh : Bool) {X Y : Word}
    (hX : ∀ a ∈ X, a.1 < R.letters.length) (hY : ∀ a ∈ Y, a.1 < R.letters.length)
    {f : List ℕ → List ℕ → ℂ} (nat : IsNaturalMap E.dim q (tableBlocksC E sh) (expandW wl X) (expandW wl Y) f)
    {F : List ℕ → List ℕ → ℂ}
    (hF : ∀ y x, Valid R.dim Y y → Valid R.dim X x → F y x = f (expandI E.dim wl Y y) (expandI E.dim wl X x)) :
    IsNaturalMap R.dim lay.P (passR s lay A R sh) X Y F := by
  have mate : ∀ c, ∀ x ∈ wl c, ∀ j i u v, tableBlocksC E sh (x.1, !x.2) j i u v = tableBlocksC E sh x i j v u :=
    fun c x hx => mate_C E sh x (W.old c x hx)
  have n1 := isNaturalMap_whole (dimE := E.dim) (wl := wl) (n := q) (tableBlocksC E sh) mate X Y f nat
  have hXY : ∀ a ∈ X ++ Y, a.1 < R.letters.length := fun a ha => (List.mem_append.1 ha).elim (hX a) (hY a)
  have n2 : IsNaturalMap R.dim q (wholeBlocks E.dim wl q (tableBlocksC E sh)) X Y
      (fun B A => f (expandI E.dim wl Y B) (expandI E.dim wl X A)) :=
    IsNaturalMap.dim_congr (fun a ha => (W.dim a.1 (hXY a ha)).symm) n1
  have n3 : IsNaturalMap R.dim q (passR s lay A R sh) X Y
      (fun B A => f (expandI E.dim wl Y B) (expandI E.dim wl X A)) :=
    IsNaturalMap.congr_blocks (fun a ha j i hj hi u v hu hv =>
      (passR_whole E wl W sh a (hXY a ha) j i u v (by rw [W.P]; exact hj) (by rw [W.P]; exact hi) hu hv).symm) n2
  rw [W.P]
  exact IsNaturalMap.congr_valid (fun y x vy vx => (hF y x vy vx).symm) n3

/-- **A natural state of the table on the expanded word is natural on the word of the certificate.** -/
theorem certState_of_table (W : WholeFill E wl s lay R A) (sh : Bool) {V : Word}
    (hV : ∀ a ∈ V, a.1 < R.letters.length) {t : List ℕ → ℂ}
    (nat : IsNaturalState E.dim q (tableBlocksC E sh) (expandW wl V) t) {F : List ℕ → ℂ}
    (hF : ∀ y, Valid R.dim V y → F y = t (expandI E.dim wl V y)) :
    IsNaturalState R.dim lay.P (passR s lay A R sh) V F := by
  have mate : ∀ c, ∀ x ∈ wl c, ∀ j i u v, tableBlocksC E sh (x.1, !x.2) j i u v = tableBlocksC E sh x i j v u :=
    fun c x hx => mate_C E sh x (W.old c x hx)
  have n1 := isNaturalState_whole (dimE := E.dim) (wl := wl) (n := q) (tableBlocksC E sh) mate V t nat
  have n2 : IsNaturalState R.dim q (wholeBlocks E.dim wl q (tableBlocksC E sh)) V
      (fun A => t (expandI E.dim wl V A)) :=
    IsNaturalState.dim_congr (fun a ha => (W.dim a.1 (hV a ha)).symm) n1
  have n3 : IsNaturalState R.dim q (passR s lay A R sh) V (fun A => t (expandI E.dim wl V A)) :=
    IsNaturalState.congr_blocks_range (fun a ha j i hj hi u v hu hv =>
      (passR_whole E wl W sh a (hV a ha) j i u v (by rw [W.P]; exact hj) (by rw [W.P]; exact hi) hu hv).symm) n2
  rw [W.P]
  exact IsNaturalState.congr_valid (fun y vy => (hF y vy).symm) n3

end Transfer

/-! ### The fill of the banks -/

/-- **The fill of the banks of an even certificate from the replay table** (Theorem 42.1, test 4): every current is
an oriented whole letter of one letter of a bank current, with its vacuum `vacN` and its dual current; every ordered
pair of currents of one shore has a product holding `prodN` and its adjoint, with the canonical product current as
output; every oriented certificate letter and current has a transport holding `transN` through the word of the letter
and its adjoint, with the canonical transported current as output; every current has a diagonal reader holding the
row `h_xx ω` of the reader constant; the reader constants and their inverses are one. -/
structure BankFill (E : EvenTableLetters D DL DR C) (BD : BankDuals E) (wl : ℕ → Word) (s : Shape) (lay : EvenLayout)
    (R : EvenRoles) (B : BankRoles) (A : ℕ → FM) : Prop where
  cur : ∀ m ∈ B.curs, m.2.1.1 < R.letters.length ∧ wl m.2.1.1 = [(labOf wl m.2.1.1, false)] ∧
    labOf wl m.2.1.1 ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod)
      (DL := DL) (DR := DR) m.1 ∧
    ∀ a < R.dim m.2.1.1, (evenAug s lay).mat A m.2.2.1 a 0 = vacN E m.1 (labOf wl m.2.1.1) m.2.1.2 a
  dual : ∀ m ∈ B.curs, B.cur m.2.2.2 ∈ B.curs ∧ (B.cur m.2.2.2).1 = m.1 ∧ (B.cur m.2.2.2).2.1 = (m.2.1.1, !m.2.1.2)
  prodCover : ∀ i < B.curs.length, ∀ j < B.curs.length, (B.cur i).1 = (B.cur j).1 →
    ∃ p ∈ B.prods, p.1 = i ∧ p.2.1 = j
  prod : ∀ p ∈ B.prods, B.cur p.1 ∈ B.curs ∧ B.cur p.2.1 ∈ B.curs ∧ B.cur p.2.2.1 ∈ B.curs ∧
    (B.cur p.2.1).1 = (B.cur p.1).1 ∧ (B.cur p.2.2.1).1 = (B.cur p.1).1 ∧ (B.cur p.2.2.1).2.1.2 = false ∧
    labOf wl (B.cur p.2.2.1).2.1.1 = prodOutN BD (B.cur p.1).1 (labOf wl (B.cur p.1).2.1.1) (B.cur p.1).2.1.2
      (labOf wl (B.cur p.2.1).2.1.1) (B.cur p.2.1).2.1.2 ∧
    (∀ c < R.dim (B.cur p.2.2.1).2.1.1, ∀ a < R.dim (B.cur p.1).2.1.1 * R.dim (B.cur p.2.1).2.1.1,
      (evenAug s lay).mat A p.2.2.2.1 c a = prodN BD (B.cur p.1).1 (labOf wl (B.cur p.1).2.1.1) (B.cur p.1).2.1.2
        (labOf wl (B.cur p.2.1).2.1.1) (B.cur p.2.1).2.1.2 [c]
          [a / R.dim (B.cur p.2.1).2.1.1, a % R.dim (B.cur p.2.1).2.1.1]) ∧
    (∀ a < R.dim (B.cur p.1).2.1.1 * R.dim (B.cur p.2.1).2.1.1, ∀ c < R.dim (B.cur p.2.2.1).2.1.1,
      (evenAug s lay).mat A p.2.2.2.2 a c = star ((evenAug s lay).mat A p.2.2.2.1 c a))
  transCover : ∀ x < R.letters.length, ∀ b : Bool, ∀ i < B.curs.length, ∃ t ∈ B.trans, t.1 = (x, b) ∧ t.2.1 = i
  trans : ∀ t ∈ B.trans, t.1.1 < R.letters.length ∧ B.cur t.2.1 ∈ B.curs ∧ B.cur t.2.2.1 ∈ B.curs ∧
    (B.cur t.2.2.1).1 = (B.cur t.2.1).1 ∧ (B.cur t.2.2.1).2.1.2 = false ∧
    labOf wl (B.cur t.2.2.1).2.1.1 = transOutN BD (wholeWord wl t.1) (B.cur t.2.1).1 (labOf wl (B.cur t.2.1).2.1.1)
      (B.cur t.2.1).2.1.2 ∧
    (∀ r < R.dim (B.cur t.2.2.1).2.1.1 * R.dim t.1.1, ∀ c < R.dim t.1.1 * R.dim (B.cur t.2.1).2.1.1,
      (evenAug s lay).mat A t.2.2.2.1 r c = transN BD (wholeWord wl t.1) (B.cur t.2.1).1
        (labOf wl (B.cur t.2.1).2.1.1) (B.cur t.2.1).2.1.2 (r / R.dim t.1.1 :: wholeIdx E.dim wl t.1 (r % R.dim t.1.1))
        (wholeIdx E.dim wl t.1 (c / R.dim (B.cur t.2.1).2.1.1) ++ [c % R.dim (B.cur t.2.1).2.1.1])) ∧
    (∀ c < R.dim t.1.1 * R.dim (B.cur t.2.1).2.1.1, ∀ r < R.dim (B.cur t.2.2.1).2.1.1 * R.dim t.1.1,
      (evenAug s lay).mat A t.2.2.2.2 c r = star ((evenAug s lay).mat A t.2.2.2.1 r c))
  readerCover : ∀ i < B.curs.length, ∃ r ∈ B.readers, r.1 = i
  reader : ∀ r ∈ B.readers, (R.decoders.getD r.2 default).2.2.1 = curDualWord (B.cur r.1) ∧
    (R.decoders.getD r.2 default).2.1 = (B.cur r.1).1 ∧
    ∀ x < lay.P, ∀ a < R.dim (B.cur r.1).2.1.1, (evenAug s lay).mat A (R.decoders.getD r.2 default).2.2.2 x a =
      readerRow (R.dim (B.cur r.1).2.1.1) (passR s lay A R (B.cur r.1).1 (B.cur r.1).2.1)
        (fun b => (evenAug s lay).mat A (B.cur r.1).2.2.1 b 0) ((evenAug s lay).mat A (B.cslot (B.cur r.1).1) 0 0) x a
  consts : ∀ sh, (evenAug s lay).mat A (B.cslot sh) 0 0 = 1 ∧ (evenAug s lay).mat A (B.cinv sh) 0 0 = 1

/-! ### The laws of the banks -/

section Laws

variable {E : EvenTableLetters D DL DR C} {BD : BankDuals E} {wl : ℕ → Word}

/-- Expanding a one-letter word whose letter has a single unbarred whole letter gives that letter
    with the bar of the original. -/
theorem expandW_one' {c : Letter} {n : ℕ} (hw : wl c.1 = [(n, false)]) : expandW wl [c] = [(n, c.2)] := by
  obtain ⟨x, o⟩ := c
  simp only at hw
  simp [expandW, wholeWord_one hw]

/-- Expanding the index of such a one-letter word keeps it. -/
theorem expandI_one' {dimE : ℕ → ℕ} {c : Letter} {n : ℕ} (hw : wl c.1 = [(n, false)]) (a : ℕ) :
    expandI dimE wl [c] [a] = [a] := by
  obtain ⟨x, o⟩ := c
  simp only at hw
  simp [expandI, wholeIdx_one hw]

/-- Expanding a two-letter word whose letters have single unbarred whole letters gives those
    letters with the original bars. -/
theorem expandW_two {c₁ c₂ : Letter} {n₁ n₂ : ℕ} (hw₁ : wl c₁.1 = [(n₁, false)]) (hw₂ : wl c₂.1 = [(n₂, false)]) :
    expandW wl [c₁, c₂] = [(n₁, c₁.2), (n₂, c₂.2)] := by
  obtain ⟨x₁, o₁⟩ := c₁
  obtain ⟨x₂, o₂⟩ := c₂
  simp only at hw₁ hw₂
  simp [expandW, wholeWord_one hw₁, wholeWord_one hw₂]

/-- Expanding the index of such a two-letter word keeps it. -/
theorem expandI_two {dimE : ℕ → ℕ} {c₁ c₂ : Letter} {n₁ n₂ : ℕ} (hw₁ : wl c₁.1 = [(n₁, false)])
    (hw₂ : wl c₂.1 = [(n₂, false)]) (a₁ a₂ : ℕ) : expandI dimE wl [c₁, c₂] [a₁, a₂] = [a₁, a₂] := by
  obtain ⟨x₁, o₁⟩ := c₁
  obtain ⟨x₂, o₂⟩ := c₂
  simp only at hw₁ hw₂
  simp [expandI, wholeIdx_one hw₁, wholeIdx_one hw₂]

/-- Expanding `[y, c]`, with `c` a single unbarred whole letter, gives the whole word of `y`
    followed by that letter. -/
theorem expandW_transIn {y c : Letter} {n : ℕ} (hw : wl c.1 = [(n, false)]) :
    expandW wl [y, c] = wholeWord wl y ++ [(n, c.2)] := by
  obtain ⟨x, o⟩ := c
  simp only at hw
  simp [expandW, wholeWord_one hw]

/-- Expanding the index `[e, a]` of `[y, c]` gives the whole index of `e` followed by `a`. -/
theorem expandI_transIn {dimE : ℕ → ℕ} {y c : Letter} {n : ℕ} (hw : wl c.1 = [(n, false)]) (e a : ℕ) :
    expandI dimE wl [y, c] [e, a] = wholeIdx dimE wl y e ++ [a] := by
  obtain ⟨x, o⟩ := c
  simp only at hw
  simp [expandI, wholeIdx_one hw]

/-- Expanding `[c, y]`, with `c` an unbarred single whole letter, gives that letter followed by the
    whole word of `y`. -/
theorem expandW_transOut {c y : Letter} {n : ℕ} (hw : wl c.1 = [(n, false)]) (hc : c.2 = false) :
    expandW wl [c, y] = (n, false) :: wholeWord wl y := by
  obtain ⟨x, o⟩ := c
  simp only at hw hc
  subst hc
  simp [expandW, wholeWord_one hw]

/-- Expanding the index `[a, e]` of `[c, y]` gives `a` followed by the whole index of `e`. -/
theorem expandI_transOut {dimE : ℕ → ℕ} {c y : Letter} {n : ℕ} (hw : wl c.1 = [(n, false)]) (a e : ℕ) :
    expandI dimE wl [c, y] [a, e] = a :: wholeIdx dimE wl y e := by
  obtain ⟨x, o⟩ := c
  simp only at hw
  simp [expandI, wholeIdx_one hw]

/-- The vacuum of the opposite orientation is the conjugate vacuum. -/
theorem vacN_not (s : Bool) (x : ℕ) (o : Bool) (a : ℕ) : vacN E s x (!o) a = star (vacN E s x o a) := by
  cases o <;> simp [vacN]

/-- If `u < d'` and `w < d`, then `u d + w < d' d`. -/
theorem two_lt {u w d d' : ℕ} (hu : u < d') (hw : w < d) : u * d + w < d' * d := by nlinarith

/-- Every letter of a whole word is an old letter. -/
theorem wholeWord_old (W : WholeFill E wl s lay R A) (y : Letter) : ∀ a ∈ wholeWord wl y, a.1 ∈ E.oldLetters := by
  intro a ha
  obtain ⟨x, o⟩ := y
  cases o
  · exact W.old x a ha
  · simp only [wholeWord, ite_true, WordNode.dualWord, List.mem_reverse, List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact W.old x b hb

/-- The whole word of every role letter is a path chain. -/
theorem wholeWord_chain (W : WholeFill E wl s lay R A) (y : Letter) (hy : y.1 < R.letters.length) :
    PathChain E.letterPath 1 (wholeWord wl y) := by
  obtain ⟨x, o⟩ := y
  cases o
  · exact W.chain x hy
  · exact pathChain_dualWord E.letterPath (wl x) (W.chain x hy)

/-- The facts of one current of the certificate. -/
theorem bank_cur (W : WholeFill E wl s lay R A) (F : BankFill E BD wl s lay R B A) {m : BankCur} (hm : m ∈ B.curs) :
    m.2.1.1 < R.letters.length ∧ wl m.2.1.1 = [(labOf wl m.2.1.1, false)] ∧
    labOf wl m.2.1.1 ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod)
      (DL := DL) (DR := DR) m.1 ∧
    R.dim m.2.1.1 = E.dim (labOf wl m.2.1.1) := by
  obtain ⟨hx, hw, hn, -⟩ := F.cur m hm
  exact ⟨hx, hw, hn, (W.dim _ hx).trans (wholeDim_one hw)⟩

/-- **The vacua are transparent for the opposite strand** (Section 14). -/
theorem bankLaws_oppVac (W : WholeFill E wl s lay R A) (F : BankFill E BD wl s lay R B A) :
    ∀ m ∈ B.curs, IsNaturalState R.dim lay.P (passR s lay A R (!m.1)) (curWord m)
      (fun y => (evenAug s lay).mat A m.2.2.1 (flatOf (dimsOf R.dim (curWord m)) y) 0) := by
  intro m hm
  obtain ⟨hx, hw, hn, hd⟩ := bank_cur W F hm
  have hv := (F.cur m hm).2.2.2
  have nat := vacN_natural E m.1 _ hn m.2.1.2
  rw [← expandW_one' (c := m.2.1) hw] at nat
  refine certState_of_table E wl W (!m.1) (V := curWord m)
    (fun a ha => by simp only [curWord, List.mem_singleton] at ha; subst ha; exact hx) nat ?_
  intro y vy
  obtain ⟨a, rfl, ha⟩ := valid_one_letter (M := m.2.1) vy
  simp only [curWord, flatOf_dims_single]
  rw [hv a ha, expandI_one' hw]
  rfl

/-- **The dual current carries the conjugate vacuum** (Section 14, the coordinate pairing). -/
theorem bankLaws_dual (F : BankFill E BD wl s lay R B A) :
    ∀ m ∈ B.curs, B.cur m.2.2.2 ∈ B.curs ∧ (B.cur m.2.2.2).1 = m.1 ∧ (B.cur m.2.2.2).2.1 = (m.2.1.1, !m.2.1.2) ∧
      ∀ a < R.dim m.2.1.1, (evenAug s lay).mat A (B.cur m.2.2.2).2.2.1 a 0 = star ((evenAug s lay).mat A m.2.2.1 a 0) := by
  intro m hm
  obtain ⟨hm', h1, h2⟩ := F.dual m hm
  refine ⟨hm', h1, h2, fun a ha => ?_⟩
  have e' := (F.cur _ hm').2.2.2
  rw [h1, h2] at e'
  simp only at e'
  rw [e' a ha, (F.cur m hm).2.2.2 a ha, vacN_not]

/-- **The products and their adjoints are natural for both strands** (Section 14). -/
theorem bankLaws_prodNat (W : WholeFill E wl s lay R A) (F : BankFill E BD wl s lay R B A) :
    ∀ p ∈ B.prods, ∀ sh,
      IsNaturalMap R.dim lay.P (passR s lay A R sh) (curWord (B.cur p.1) ++ curWord (B.cur p.2.1))
        (curWord (B.cur p.2.2.1))
        (fun y x => (evenAug s lay).mat A p.2.2.2.1 (flatOf (dimsOf R.dim (curWord (B.cur p.2.2.1))) y)
          (flatOf (dimsOf R.dim (curWord (B.cur p.1) ++ curWord (B.cur p.2.1))) x)) ∧
      IsNaturalMap R.dim lay.P (passR s lay A R sh) (curWord (B.cur p.2.2.1))
        (curWord (B.cur p.1) ++ curWord (B.cur p.2.1))
        (fun y x => (evenAug s lay).mat A p.2.2.2.2 (flatOf (dimsOf R.dim (curWord (B.cur p.1) ++ curWord (B.cur p.2.1))) y)
          (flatOf (dimsOf R.dim (curWord (B.cur p.2.2.1))) x)) := by
  intro p hp sh
  obtain ⟨hi, hj, hk, hji, hki, hko, hkl, hR, hR'⟩ := F.prod p hp
  obtain ⟨hxi, hwi, hni, hdi⟩ := bank_cur W F hi
  obtain ⟨hxj, hwj, hnj, hdj⟩ := bank_cur W F hj
  obtain ⟨hxk, hwk, hnk, hdk⟩ := bank_cur W F hk
  rw [hji] at hnj
  have nat := prodN_natural BD (B.cur p.1).1 sh _ (B.cur p.1).2.1.2 _ (B.cur p.2.1).2.1.2 hni hnj
  have hout := prodOutN_mem BD (B.cur p.1).1 _ (B.cur p.1).2.1.2 _ (B.cur p.2.1).2.1.2 hni hnj
  have oX : MagicBlocks.OnWord E.oldLetters [(labOf wl (B.cur p.1).2.1.1, (B.cur p.1).2.1.2),
      (labOf wl (B.cur p.2.1).2.1.1, (B.cur p.2.1).2.1.2)] := by
    intro a ha
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl
    · exact strandBank_old _ _ hni
    · exact strandBank_old _ _ hnj
  have oY : MagicBlocks.OnWord E.oldLetters [(prodOutN BD (B.cur p.1).1 (labOf wl (B.cur p.1).2.1.1)
      (B.cur p.1).2.1.2 (labOf wl (B.cur p.2.1).2.1.1) (B.cur p.2.1).2.1.2, false)] := by
    intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    exact strandBank_old _ _ hout
  have adj := isNaturalMap_adjoint (magicBlocks_C E sh) oX oY nat
  have eX : expandW wl (curWord (B.cur p.1) ++ curWord (B.cur p.2.1)) =
      [(labOf wl (B.cur p.1).2.1.1, (B.cur p.1).2.1.2), (labOf wl (B.cur p.2.1).2.1.1, (B.cur p.2.1).2.1.2)] :=
    expandW_two hwi hwj
  have eY : expandW wl (curWord (B.cur p.2.2.1)) = [(prodOutN BD (B.cur p.1).1 (labOf wl (B.cur p.1).2.1.1)
      (B.cur p.1).2.1.2 (labOf wl (B.cur p.2.1).2.1.1) (B.cur p.2.1).2.1.2, false)] := by
    rw [show curWord (B.cur p.2.2.1) = [(B.cur p.2.2.1).2.1] from rfl, expandW_one' hwk, hko, hkl]
  rw [← eX, ← eY] at nat adj
  have hX : ∀ a ∈ curWord (B.cur p.1) ++ curWord (B.cur p.2.1), a.1 < R.letters.length := by
    intro a ha
    simp only [curWord, List.singleton_append, List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl
    · exact hxi
    · exact hxj
  have hY : ∀ a ∈ curWord (B.cur p.2.2.1), a.1 < R.letters.length := by
    intro a ha
    simp only [curWord, List.mem_singleton] at ha
    subst ha
    exact hxk
  have dj0 : ∀ {a₂ : ℕ}, a₂ < R.dim (B.cur p.2.1).2.1.1 → ∀ a₁, (a₁ * R.dim (B.cur p.2.1).2.1.1 + a₂) /
      R.dim (B.cur p.2.1).2.1.1 = a₁ ∧ (a₁ * R.dim (B.cur p.2.1).2.1.1 + a₂) % R.dim (B.cur p.2.1).2.1.1 = a₂ :=
    fun ha₂ a₁ => div_mod_two ha₂
  refine ⟨certNat_of_table E wl W sh hX hY nat ?_, certNat_of_table E wl W sh hY hX adj ?_⟩
  · intro y x vy vx
    obtain ⟨c, rfl, hc⟩ := valid_one_letter (M := (B.cur p.2.2.1).2.1) vy
    obtain ⟨a₁, a₂, rfl, ha₁, ha₂⟩ := valid_two_letters (a := (B.cur p.1).2.1) (b := (B.cur p.2.1).2.1) vx
    simp only [curWord, List.singleton_append, flatOf_dims_single, flatOf_two]
    rw [hR c hc _ (two_lt ha₁ ha₂), (dj0 ha₂ a₁).1, (dj0 ha₂ a₁).2, expandI_one' hwk, expandI_two hwi hwj]
  · intro y x vy vx
    obtain ⟨c, rfl, hc⟩ := valid_one_letter (M := (B.cur p.2.2.1).2.1) vx
    obtain ⟨a₁, a₂, rfl, ha₁, ha₂⟩ := valid_two_letters (a := (B.cur p.1).2.1) (b := (B.cur p.2.1).2.1) vy
    simp only [curWord, List.singleton_append, flatOf_dims_single, flatOf_two]
    rw [hR' _ (two_lt ha₁ ha₂) c hc, hR c hc _ (two_lt ha₁ ha₂), (dj0 ha₂ a₁).1, (dj0 ha₂ a₁).2, expandI_one' hwk,
      expandI_two hwi hwj]

/-- The column of a flat product is the sum of the products of entries. -/
theorem fmul_col (r n : ℕ) (X Y : FM) {i : ℕ} (hi : i < r) :
    fmul r n 1 X Y i 0 = ∑ k ∈ Finset.range n, X i k * Y k 0 := by
  simp [fmul, hi]

/-- The column of a Kronecker product of columns is the product of the entries at quotient and
    remainder. -/
theorem fkron_col (d₁ d₂ : ℕ) (X Y : FM) {a : ℕ} (ha : a < d₁ * d₂) :
    fkron d₁ 1 d₂ 1 X Y a 0 = X (a / d₂) 0 * Y (a % d₂) 0 := by
  simp [fkron, ha]

/-- For `u < d₁ d₂`, the quotient by `d₂` is below `d₁` and the remainder below `d₂`. -/
theorem lt_of_mul_lt {u d₁ d₂ : ℕ} (h : u < d₁ * d₂) : u / d₂ < d₁ ∧ u % d₂ < d₂ := by
  have h₂ : 0 < d₂ := Nat.pos_of_ne_zero fun e => by simp [e] at h
  exact ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm] at h), Nat.mod_lt _ h₂⟩

/-- **The products carry the vacua** (Lemma 14.20: `R(ω_1 ⊗ ω_2) = ω_12`, `R^* ω_12 = ω_1 ⊗ ω_2`). -/
theorem bankLaws_prodVac (W : WholeFill E wl s lay R A) (F : BankFill E BD wl s lay R B A) :
    ∀ p ∈ B.prods,
      (∀ a < R.dim (B.cur p.1).2.1.1 * R.dim (B.cur p.2.1).2.1.1,
        fmul (R.dim (B.cur p.1).2.1.1 * R.dim (B.cur p.2.1).2.1.1) (R.dim (B.cur p.2.2.1).2.1.1) 1
          ((evenAug s lay).mat A p.2.2.2.2) ((evenAug s lay).mat A (B.cur p.2.2.1).2.2.1) a 0 =
        fkron (R.dim (B.cur p.1).2.1.1) 1 (R.dim (B.cur p.2.1).2.1.1) 1 ((evenAug s lay).mat A (B.cur p.1).2.2.1)
          ((evenAug s lay).mat A (B.cur p.2.1).2.2.1) a 0) ∧
      ∀ c < R.dim (B.cur p.2.2.1).2.1.1,
        fmul (R.dim (B.cur p.2.2.1).2.1.1) (R.dim (B.cur p.1).2.1.1 * R.dim (B.cur p.2.1).2.1.1) 1
          ((evenAug s lay).mat A p.2.2.2.1)
          (fkron (R.dim (B.cur p.1).2.1.1) 1 (R.dim (B.cur p.2.1).2.1.1) 1 ((evenAug s lay).mat A (B.cur p.1).2.2.1)
            ((evenAug s lay).mat A (B.cur p.2.1).2.2.1)) c 0 = (evenAug s lay).mat A (B.cur p.2.2.1).2.2.1 c 0 := by
  intro p hp
  obtain ⟨hi, hj, hk, hji, hki, hko, hkl, hR, hR'⟩ := F.prod p hp
  obtain ⟨-, -, hni, hdi⟩ := bank_cur W F hi
  obtain ⟨-, -, hnj, hdj⟩ := bank_cur W F hj
  obtain ⟨-, -, -, hdk⟩ := bank_cur W F hk
  have hvi := (F.cur _ hi).2.2.2
  have hvj := (F.cur _ hj).2.2.2
  have hvk := (F.cur _ hk).2.2.2
  rw [hji] at hnj hvj
  rw [hki, hko, hkl] at hvk
  rw [hkl] at hdk
  constructor
  · intro a ha
    obtain ⟨ha₁, ha₂⟩ := lt_of_mul_lt ha
    rw [fmul_col _ _ _ _ ha, fkron_col _ _ _ _ ha, hvi _ ha₁, hvj _ ha₂]
    have e : ∀ c ∈ Finset.range (R.dim (B.cur p.2.2.1).2.1.1),
        (evenAug s lay).mat A p.2.2.2.2 a c * (evenAug s lay).mat A (B.cur p.2.2.1).2.2.1 c 0 =
        star (prodN BD (B.cur p.1).1 (labOf wl (B.cur p.1).2.1.1) (B.cur p.1).2.1.2 (labOf wl (B.cur p.2.1).2.1.1)
          (B.cur p.2.1).2.1.2 [c] [a / R.dim (B.cur p.2.1).2.1.1, a % R.dim (B.cur p.2.1).2.1.1]) *
        cvacN E (B.cur p.1).1 (prodOutN BD (B.cur p.1).1 (labOf wl (B.cur p.1).2.1.1) (B.cur p.1).2.1.2
          (labOf wl (B.cur p.2.1).2.1.1) (B.cur p.2.1).2.1.2) c := by
      intro c hc
      have hc' := Finset.mem_range.1 hc
      rw [hR' a ha c hc', hR c hc' a ha, hvk c hc']
      rfl
    rw [Finset.sum_congr rfl e, hdk, Finset.sum_range]
    exact prodN_adjVac BD _ _ _ _ _ hni hnj _ _ (hdi ▸ ha₁) (hdj ▸ ha₂)
  · intro c hc
    rw [fmul_col _ _ _ _ hc, sum_range_mul', hvk c hc]
    have e : ∀ a₁ ∈ Finset.range (R.dim (B.cur p.1).2.1.1), ∀ a₂ ∈ Finset.range (R.dim (B.cur p.2.1).2.1.1),
        (evenAug s lay).mat A p.2.2.2.1 c (a₁ * R.dim (B.cur p.2.1).2.1.1 + a₂) *
          fkron (R.dim (B.cur p.1).2.1.1) 1 (R.dim (B.cur p.2.1).2.1.1) 1 ((evenAug s lay).mat A (B.cur p.1).2.2.1)
            ((evenAug s lay).mat A (B.cur p.2.1).2.2.1) (a₁ * R.dim (B.cur p.2.1).2.1.1 + a₂) 0 =
        prodN BD (B.cur p.1).1 (labOf wl (B.cur p.1).2.1.1) (B.cur p.1).2.1.2 (labOf wl (B.cur p.2.1).2.1.1)
          (B.cur p.2.1).2.1.2 [c] [a₁, a₂] *
          (vacN E (B.cur p.1).1 (labOf wl (B.cur p.1).2.1.1) (B.cur p.1).2.1.2 a₁ *
            vacN E (B.cur p.1).1 (labOf wl (B.cur p.2.1).2.1.1) (B.cur p.2.1).2.1.2 a₂) := by
      intro a₁ h₁ a₂ h₂
      have h₁' := Finset.mem_range.1 h₁
      have h₂' := Finset.mem_range.1 h₂
      have hl := two_lt h₁' h₂'
      rw [hR c hc _ hl, fkron_col _ _ _ _ hl, (div_mod_two h₂').1, (div_mod_two h₂').2, hvi _ h₁', hvj _ h₂']
    rw [Finset.sum_congr rfl fun a₁ h₁ => Finset.sum_congr rfl fun a₂ h₂ => e a₁ h₁ a₂ h₂, hdi, hdj]
    simp only [Finset.sum_range]
    rw [prodN_vac BD _ _ _ _ _ hni hnj c (hdk ▸ hc)]
    rfl

/-- **The transports and their adjoints are natural for both strands** (Section 14). -/
theorem bankLaws_transNat (W : WholeFill E wl s lay R A) (F : BankFill E BD wl s lay R B A) :
    ∀ t ∈ B.trans, ∀ sh,
      IsNaturalMap R.dim lay.P (passR s lay A R sh) ([t.1] ++ curWord (B.cur t.2.1)) (curWord (B.cur t.2.2.1) ++ [t.1])
        (fun y x => (evenAug s lay).mat A t.2.2.2.1 (flatOf (dimsOf R.dim (curWord (B.cur t.2.2.1) ++ [t.1])) y)
          (flatOf (dimsOf R.dim ([t.1] ++ curWord (B.cur t.2.1))) x)) ∧
      IsNaturalMap R.dim lay.P (passR s lay A R sh) (curWord (B.cur t.2.2.1) ++ [t.1]) ([t.1] ++ curWord (B.cur t.2.1))
        (fun y x => (evenAug s lay).mat A t.2.2.2.2 (flatOf (dimsOf R.dim ([t.1] ++ curWord (B.cur t.2.1))) y)
          (flatOf (dimsOf R.dim (curWord (B.cur t.2.2.1) ++ [t.1])) x)) := by
  intro t ht sh
  obtain ⟨hy, hi, hk, -, hko, hkl, hT, hT'⟩ := F.trans t ht
  obtain ⟨hxi, hwi, hni, -⟩ := bank_cur W F hi
  obtain ⟨hxk, hwk, -, -⟩ := bank_cur W F hk
  have hXo := wholeWord_old W t.1
  have nat := transN_natural BD sh (wholeWord wl t.1) hXo (wholeWord_chain W t.1 hy) (B.cur t.2.1).1 _ hni
    (B.cur t.2.1).2.1.2
  have hout := transOutN_mem BD (wholeWord wl t.1) (B.cur t.2.1).1 _ hni (B.cur t.2.1).2.1.2
  have oX : MagicBlocks.OnWord E.oldLetters
      (wholeWord wl t.1 ++ [(labOf wl (B.cur t.2.1).2.1.1, (B.cur t.2.1).2.1.2)]) := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact hXo a ha
    · simp only [List.mem_singleton] at ha
      subst ha
      exact strandBank_old _ _ hni
  have oY : MagicBlocks.OnWord E.oldLetters
      ((transOutN BD (wholeWord wl t.1) (B.cur t.2.1).1 (labOf wl (B.cur t.2.1).2.1.1) (B.cur t.2.1).2.1.2, false) ::
        wholeWord wl t.1) := by
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact strandBank_old _ _ hout
    · exact hXo a ha
  have adj := isNaturalMap_adjoint (magicBlocks_C E sh) oX oY nat
  have eX : expandW wl ([t.1] ++ curWord (B.cur t.2.1)) =
      wholeWord wl t.1 ++ [(labOf wl (B.cur t.2.1).2.1.1, (B.cur t.2.1).2.1.2)] := expandW_transIn hwi
  have eY : expandW wl (curWord (B.cur t.2.2.1) ++ [t.1]) =
      (transOutN BD (wholeWord wl t.1) (B.cur t.2.1).1 (labOf wl (B.cur t.2.1).2.1.1) (B.cur t.2.1).2.1.2, false) ::
        wholeWord wl t.1 := by
    rw [show curWord (B.cur t.2.2.1) ++ [t.1] = [(B.cur t.2.2.1).2.1, t.1] from rfl, expandW_transOut hwk hko, hkl]
  rw [← eX, ← eY] at nat adj
  have hX : ∀ a ∈ [t.1] ++ curWord (B.cur t.2.1), a.1 < R.letters.length := by
    intro a ha
    simp only [curWord, List.singleton_append, List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl
    · exact hy
    · exact hxi
  have hY : ∀ a ∈ curWord (B.cur t.2.2.1) ++ [t.1], a.1 < R.letters.length := by
    intro a ha
    simp only [curWord, List.singleton_append, List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl
    · exact hxk
    · exact hy
  refine ⟨certNat_of_table E wl W sh hX hY nat ?_, certNat_of_table E wl W sh hY hX adj ?_⟩
  · intro y x vy vx
    obtain ⟨c, e, rfl, hc, he⟩ := valid_two_letters (a := (B.cur t.2.2.1).2.1) (b := t.1) vy
    obtain ⟨e', a, rfl, he', ha⟩ := valid_two_letters (a := t.1) (b := (B.cur t.2.1).2.1) vx
    simp only [curWord, List.singleton_append, flatOf_two]
    rw [hT _ (two_lt hc he) _ (two_lt he' ha), (div_mod_two he).1, (div_mod_two he).2, (div_mod_two ha).1,
      (div_mod_two ha).2, expandI_transOut hwk, expandI_transIn hwi]
  · intro y x vy vx
    obtain ⟨c, e, rfl, hc, he⟩ := valid_two_letters (a := (B.cur t.2.2.1).2.1) (b := t.1) vx
    obtain ⟨e', a, rfl, he', ha⟩ := valid_two_letters (a := t.1) (b := (B.cur t.2.1).2.1) vy
    simp only [curWord, List.singleton_append, flatOf_two]
    rw [hT' _ (two_lt he' ha) _ (two_lt hc he), hT _ (two_lt hc he) _ (two_lt he' ha), (div_mod_two he).1,
      (div_mod_two he).2, (div_mod_two ha).1, (div_mod_two ha).2, expandI_transOut hwk, expandI_transIn hwi]

/-- **A flat matrix read through the assignments of a word is an isometry when its entries are.** -/
theorem flat_iso_of_word {dN dX dM : ℕ} {dimE : ℕ → ℕ} {X : Word} (T1 : FM) (G : List ℕ → List ℕ → ℂ)
    (idx : ℕ → List ℕ)
    (hT : ∀ r < dN * dX, ∀ c < dX * dM, T1 r c = G (r / dX :: idx (r % dX)) (idx (c / dM) ++ [c % dM]))
    (hsum : ∀ f : List ℕ → ℂ, ∑ e ∈ Finset.range dX, f (idx e) = sumOver dimE X f)
    (valid : ∀ e < dX, Valid dimE X (idx e)) (inj : ∀ e e', e < dX → e' < dX → idx e = idx e' → e = e')
    (iso : ∀ z z', Valid dimE X z → Valid dimE X z' → ∀ a a', a < dM → a' < dM →
      ∑ n : Fin dN, sumOver dimE X (fun o => star (G (n.val :: o) (z' ++ [a'])) * G (n.val :: o) (z ++ [a])) =
        if z' = z ∧ a' = a then 1 else 0) :
    ∀ i < dX * dM, ∀ j < dX * dM, ∑ l ∈ Finset.range (dN * dX), star (T1 l i) * T1 l j = if i = j then 1 else 0 := by
  intro i hi j hj
  obtain ⟨hi₁, hi₂⟩ := lt_of_mul_lt hi
  obtain ⟨hj₁, hj₂⟩ := lt_of_mul_lt hj
  rw [sum_range_mul']
  have e1 : ∀ c ∈ Finset.range dN, ∑ e ∈ Finset.range dX, star (T1 (c * dX + e) i) * T1 (c * dX + e) j =
      sumOver dimE X (fun o => star (G (c :: o) (idx (i / dM) ++ [i % dM])) * G (c :: o) (idx (j / dM) ++ [j % dM])) := by
    intro c hc
    rw [← hsum (fun o => star (G (c :: o) (idx (i / dM) ++ [i % dM])) * G (c :: o) (idx (j / dM) ++ [j % dM]))]
    refine Finset.sum_congr rfl fun e he => ?_
    have he' := Finset.mem_range.1 he
    have hl := two_lt (Finset.mem_range.1 hc) he'
    rw [hT _ hl i hi, hT _ hl j hj, (div_mod_two he').1, (div_mod_two he').2]
  rw [Finset.sum_congr rfl e1, Finset.sum_range]
  rw [iso _ _ (valid _ hj₁) (valid _ hi₁) _ _ hj₂ hi₂]
  by_cases h : i = j
  · subst h
    simp
  · have h' : ¬ (idx (i / dM) = idx (j / dM) ∧ i % dM = j % dM) := by
      rintro ⟨h1, h2⟩
      apply h
      rw [← Nat.div_add_mod i dM, ← Nat.div_add_mod j dM, inj _ _ hi₁ hj₁ h1, h2]
    simp only [h, h', ite_false]

/-- **A flat matrix read through the assignments of a word carries `x ⊗ ω_M` to `ω_N ⊗ x` when its entries do.** -/
theorem flat_vac_of_word {dN dX dM : ℕ} {dimE : ℕ → ℕ} {X : Word} (T1 VM VN : FM) (G : List ℕ → List ℕ → ℂ)
    (idx : ℕ → List ℕ) (vM vN : ℕ → ℂ)
    (hT : ∀ r < dN * dX, ∀ c < dX * dM, T1 r c = G (r / dX :: idx (r % dX)) (idx (c / dM) ++ [c % dM]))
    (hVM : ∀ a < dM, VM a 0 = vM a) (hVN : ∀ n < dN, VN n 0 = vN n)
    (valid : ∀ e < dX, Valid dimE X (idx e)) (inj : ∀ e e', e < dX → e' < dX → idx e = idx e' → e = e')
    (vac : ∀ z z', Valid dimE X z → Valid dimE X z' → ∀ n < dN,
      ∑ a : Fin dM, G (n :: z') (z ++ [a.val]) * vM a.val = (if z' = z then 1 else 0) * vN n) :
    ∀ y < dN * dX, ∀ x < dX, fmul (dN * dX) (dX * dM) dX T1 (fkron dX dX dM 1 (fid dX) VM) y x =
      fkron dN 1 dX dX VN (fid dX) y x := by
  intro y hy x hx
  obtain ⟨hy₁, hy₂⟩ := lt_of_mul_lt hy
  have hx1 : x < dX * 1 := by omega
  have hx2 : x < 1 * dX := by omega
  simp only [fmul, fkron, hy, hx, hx2, and_self, ite_true]
  rw [sum_range_mul']
  have e1 : ∀ e ∈ Finset.range dX, ∀ a ∈ Finset.range dM,
      T1 y (e * dM + a) * (if e * dM + a < dX * dM ∧ x < dX * 1 then
        fid dX ((e * dM + a) / dM) (x / 1) * VM ((e * dM + a) % dM) (x % 1) else 0) =
      if e = x then G (y / dX :: idx (y % dX)) (idx x ++ [a]) * vM a else 0 := by
    intro e he a ha
    have he' := Finset.mem_range.1 he
    have ha' := Finset.mem_range.1 ha
    have hl := two_lt he' ha'
    rw [ite_eq_left ⟨hl, hx1⟩, (div_mod_two ha').1, (div_mod_two ha').2, Nat.div_one, Nat.mod_one, hVM a ha',
      hT y hy _ hl, (div_mod_two ha').1, (div_mod_two ha').2]
    by_cases h : e = x
    · subst h
      simp [fid, he']
    · simp [fid, h]
  rw [Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun a ha => e1 e he a ha, Finset.sum_comm]
  have e2 : ∀ a ∈ Finset.range dM, ∑ e ∈ Finset.range dX,
      (if e = x then G (y / dX :: idx (y % dX)) (idx x ++ [a]) * vM a else 0) =
      G (y / dX :: idx (y % dX)) (idx x ++ [a]) * vM a := by
    intro a _
    rw [Finset.sum_ite_eq' (Finset.range dX) x, ite_eq_left (Finset.mem_range.2 hx)]
  rw [Finset.sum_congr rfl e2, Finset.sum_range, vac _ _ (valid _ hx) (valid _ hy₂) _ hy₁, Nat.div_eq_of_lt hx,
    Nat.mod_eq_of_lt hx, hVN _ hy₁]
  by_cases h : y % dX = x
  · rw [h]
    simp [fid, hx]
  · have h' : ¬ idx (y % dX) = idx x := fun e => h (inj _ _ hy₂ hx e)
    simp [fid, h, h']

/-- The common data of a transport of the certificate in table terms. -/
theorem bank_trans (W : WholeFill E wl s lay R A) (F : BankFill E BD wl s lay R B A) {t : BankTrans}
    (ht : t ∈ B.trans) :
    (∀ f : List ℕ → ℂ, ∑ e ∈ Finset.range (R.dim t.1.1), f (wholeIdx E.dim wl t.1 e) =
      sumOver E.dim (wholeWord wl t.1) f) ∧
    (∀ e < R.dim t.1.1, Valid E.dim (wholeWord wl t.1) (wholeIdx E.dim wl t.1 e)) ∧
    (∀ e e', e < R.dim t.1.1 → e' < R.dim t.1.1 → wholeIdx E.dim wl t.1 e = wholeIdx E.dim wl t.1 e' → e = e') := by
  obtain ⟨hy, -⟩ := F.trans t ht
  have hd := W.dim _ hy
  refine ⟨fun f => ?_, fun e he => valid_wholeIdx t.1 (hd ▸ he), fun e e' he he' h =>
    wholeIdx_inj t.1 (hd ▸ he) (hd ▸ he') h⟩
  rw [hd, Finset.sum_range]
  exact sum_whole_letter t.1 f

/-- **The inverse of a transport is its adjoint** (Lemma 14.20: the transport is unitary). -/
theorem bankLaws_transInv (W : WholeFill E wl s lay R A) (F : BankFill E BD wl s lay R B A) :
    ∀ t ∈ B.trans,
      (∀ i < R.dim (B.cur t.2.2.1).2.1.1 * R.dim t.1.1, ∀ j < R.dim (B.cur t.2.2.1).2.1.1 * R.dim t.1.1,
        fmul (R.dim (B.cur t.2.2.1).2.1.1 * R.dim t.1.1) (R.dim t.1.1 * R.dim (B.cur t.2.1).2.1.1)
          (R.dim (B.cur t.2.2.1).2.1.1 * R.dim t.1.1) ((evenAug s lay).mat A t.2.2.2.1)
          ((evenAug s lay).mat A t.2.2.2.2) i j =
        fid (R.dim (B.cur t.2.2.1).2.1.1 * R.dim t.1.1) i j) ∧
      (∀ i < R.dim t.1.1 * R.dim (B.cur t.2.1).2.1.1, ∀ j < R.dim t.1.1 * R.dim (B.cur t.2.1).2.1.1,
        fmul (R.dim t.1.1 * R.dim (B.cur t.2.1).2.1.1) (R.dim (B.cur t.2.2.1).2.1.1 * R.dim t.1.1)
          (R.dim t.1.1 * R.dim (B.cur t.2.1).2.1.1) ((evenAug s lay).mat A t.2.2.2.2)
          ((evenAug s lay).mat A t.2.2.2.1) i j =
        fid (R.dim t.1.1 * R.dim (B.cur t.2.1).2.1.1) i j) := by
  intro t ht
  obtain ⟨hy, hi, hk, -, hko, hkl, hT, hT'⟩ := F.trans t ht
  obtain ⟨-, hwi, hni, hdi⟩ := bank_cur W F hi
  obtain ⟨-, -, -, hdk⟩ := bank_cur W F hk
  obtain ⟨hsum, hval, hinj⟩ := bank_trans W F ht
  rw [hkl] at hdk
  have hNM : R.dim (B.cur t.2.2.1).2.1.1 = R.dim (B.cur t.2.1).2.1.1 := by
    rw [hdk, dim_transOutN BD _ _ _ hni, hdi]
  have iso := flat_iso_of_word (dN := R.dim (B.cur t.2.2.1).2.1.1) (dX := R.dim t.1.1)
    (dM := R.dim (B.cur t.2.1).2.1.1) ((evenAug s lay).mat A t.2.2.2.1)
    (transN BD (wholeWord wl t.1) (B.cur t.2.1).1 (labOf wl (B.cur t.2.1).2.1.1) (B.cur t.2.1).2.1.2)
    (wholeIdx E.dim wl t.1) hT hsum hval hinj (fun z z' vz vz' a a' ha ha' => by
      rw [sum_fin_congr_dim hdk (fun n => sumOver E.dim (wholeWord wl t.1) (fun o =>
        star (transN BD (wholeWord wl t.1) (B.cur t.2.1).1 (labOf wl (B.cur t.2.1).2.1.1) (B.cur t.2.1).2.1.2
          (n :: o) (z' ++ [a'])) *
        transN BD (wholeWord wl t.1) (B.cur t.2.1).1 (labOf wl (B.cur t.2.1).2.1.1) (B.cur t.2.1).2.1.2
          (n :: o) (z ++ [a])))]
      exact transN_iso BD (wholeWord wl t.1) (wholeWord_old W t.1) _ _ hni _ z z' vz vz' a a' (hdi ▸ ha) (hdi ▸ ha'))
  have hsq : R.dim t.1.1 * R.dim (B.cur t.2.1).2.1.1 = R.dim (B.cur t.2.2.1).2.1.1 * R.dim t.1.1 := by
    rw [hNM, mul_comm]
  constructor
  · intro i hi' j hj'
    have co := flat_coiso (n := R.dim (B.cur t.2.2.1).2.1.1 * R.dim t.1.1) ((evenAug s lay).mat A t.2.2.2.1)
      (fun i hi j hj => by rw [← hsq] at hi hj; exact iso i hi j hj) i hi' j hj'
    simp only [fmul, hi', hj', and_self, ite_true, fid]
    rw [hsq]
    rw [Finset.sum_congr rfl fun l hl => by rw [hT' l (hsq ▸ Finset.mem_range.1 hl) j hj'], co]
    by_cases h : i = j
    · simp [h]
    · simp [h]
  · intro i hi' j hj'
    simp only [fmul, hi', hj', and_self, ite_true, fid]
    rw [Finset.sum_congr rfl fun l hl => by rw [hT' i hi' l (Finset.mem_range.1 hl)], iso i hi' j hj']
    by_cases h : i = j
    · simp [h]
    · simp [h]

/-- **The transports carry `x ⊗ ω_M` to `ω_N ⊗ x`** (Section 14). -/
theorem bankLaws_transVac (W : WholeFill E wl s lay R A) (F : BankFill E BD wl s lay R B A) :
    ∀ t ∈ B.trans, ∀ y < R.dim (B.cur t.2.2.1).2.1.1 * R.dim t.1.1, ∀ x < R.dim t.1.1,
      fmul (R.dim (B.cur t.2.2.1).2.1.1 * R.dim t.1.1) (R.dim t.1.1 * R.dim (B.cur t.2.1).2.1.1) (R.dim t.1.1)
        ((evenAug s lay).mat A t.2.2.2.1)
        (fkron (R.dim t.1.1) (R.dim t.1.1) (R.dim (B.cur t.2.1).2.1.1) 1 (fid (R.dim t.1.1))
          ((evenAug s lay).mat A (B.cur t.2.1).2.2.1)) y x =
      fkron (R.dim (B.cur t.2.2.1).2.1.1) 1 (R.dim t.1.1) (R.dim t.1.1) ((evenAug s lay).mat A (B.cur t.2.2.1).2.2.1)
        (fid (R.dim t.1.1)) y x := by
  intro t ht
  obtain ⟨hy, hi, hk, hki, hko, hkl, hT, -⟩ := F.trans t ht
  obtain ⟨-, hwi, hni, hdi⟩ := bank_cur W F hi
  obtain ⟨-, -, -, hdk⟩ := bank_cur W F hk
  obtain ⟨-, hval, hinj⟩ := bank_trans W F ht
  have hvi := (F.cur _ hi).2.2.2
  have hvk := (F.cur _ hk).2.2.2
  rw [hki, hko, hkl] at hvk
  rw [hkl] at hdk
  exact flat_vac_of_word ((evenAug s lay).mat A t.2.2.2.1) ((evenAug s lay).mat A (B.cur t.2.1).2.2.1)
    ((evenAug s lay).mat A (B.cur t.2.2.1).2.2.1)
    (transN BD (wholeWord wl t.1) (B.cur t.2.1).1 (labOf wl (B.cur t.2.1).2.1.1) (B.cur t.2.1).2.1.2)
    (wholeIdx E.dim wl t.1) (vacN E (B.cur t.2.1).1 (labOf wl (B.cur t.2.1).2.1.1) (B.cur t.2.1).2.1.2)
    (cvacN E (B.cur t.2.1).1 (transOutN BD (wholeWord wl t.1) (B.cur t.2.1).1 (labOf wl (B.cur t.2.1).2.1.1)
      (B.cur t.2.1).2.1.2)) hT hvi (fun n hn => hvk n hn) hval hinj (fun z z' vz vz' n hn => by
        rw [sum_fin_congr_dim hdi (fun a => transN BD (wholeWord wl t.1) (B.cur t.2.1).1 (labOf wl (B.cur t.2.1).2.1.1)
          (B.cur t.2.1).2.1.2 (n :: z') (z ++ [a]) * vacN E (B.cur t.2.1).1 (labOf wl (B.cur t.2.1).2.1.1)
            (B.cur t.2.1).2.1.2 a)]
        exact transN_vac BD (wholeWord wl t.1) (wholeWord_old W t.1) _ _ hni _ z z' vz vz' n (hdk ▸ hn))

/-- **The laws of the banks of an even certificate from the replay table** (Theorem 42.1): with the
certificate letters the whole letters of the table (`WholeFill`) and the slots of the banks filled from the
vacua, products and transports of the oriented currents (`BankFill`), the certificate has the laws of the
banks. -/
theorem bankLaws_of_fill (W : WholeFill E wl s lay R A) (F : BankFill E BD wl s lay R B A) : BankLaws s lay R B A where
  oppVac := bankLaws_oppVac W F
  dual := bankLaws_dual F
  prodCover := F.prodCover
  prodShore := fun p hp => (F.prod p hp).2.2.2.2.1
  prodNat := bankLaws_prodNat W F
  prodAdj := fun p hp => (F.prod p hp).2.2.2.2.2.2.2.2
  prodVac := bankLaws_prodVac W F
  transCover := F.transCover
  transShore := fun t ht => (F.trans t ht).2.2.2.1
  transNat := bankLaws_transNat W F
  transInv := bankLaws_transInv W F
  transAdj := fun t ht => (F.trans t ht).2.2.2.2.2.2.2
  transVac := bankLaws_transVac W F
  constInv := fun sh => by rw [(F.consts sh).1, (F.consts sh).2, one_mul]
  readerCover := F.readerCover
  reader := fun r hr => ⟨(F.reader r hr).1, (F.reader r hr).2.1,
    readerLaw_of_rows (by rw [(F.consts _).1]; exact one_ne_zero) (F.reader r hr).2.2⟩

end Laws

end SymPlGH.Decision.Even.Exist
