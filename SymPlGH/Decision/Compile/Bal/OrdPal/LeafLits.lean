module

public import SymPlGH.Decision.Compile.Bal.OrdPal.LineRows
public import SymPlGH.Decision.Compile.Bal.OrdPal.Prog
public import SymPlGH.Decision.Compile.Bal.OrdPal.CertMoreComp
public import SymPlGH.Decision.Bounded.NormPrimrec
public import SymPlGH.Decision.Lists

@[expose] public section

attribute [local simp] Function.swap

/-!
# The literal table of the ordinary line

Section 43 (a list of words `T_a` and one arbitrary column `r_a` per entry; all row expressions are
actual states on `A` words up to scale).

The leaves of the literal table (`OrdLitTable`) are literal columns: their entries are fractions of polynomials in
the described numbers `Lv`. The encoding `J` of `X` in `A A` is literal at `Lv` up to one nonzero scalar,
`J = s · Jl`. The leaf of a row expression is the literal of the expression with `Jl` in place of `J`, whose value is
the value of the expression divided by `s` to its number of letters `X` and by `s̄` to its number of conjugated
letters `X`, those of the encoded cup of `X` in the self-pairing of `X`.

* **Literal matrices** (`litOfFn`, `numSum`, `litProd`, `litKron`, `litId`, `litAdj`, `nestLit`, `litLegJ`): products,
  Kronecker products, identities, adjoints, nested cups and `J` on the letters `X`, entry by entry with the operations
  of `NumC`; at good entries their values are the products, Kronecker products, identities, adjoints, nested cups
  (`nestFM`) and `legJ` of the values (`litVal_litProd`, `litVal_litKron`, `litVal_litId`, `litVal_litAdj`,
  `nestLit_spec`, `litVal_litLegJ`).
* **The literal of a leaf expression** (`leafLit`, `leafLit_spec`): good at `Lv`, with value the literal value
  `ordLeafVal` at the value of `Jl`; the palette leaf `k < np c` is the literal of the encoded primitive state
  (`encValLit`), the palette leaf `np c` the literal of the self-pairing of `X` (`capXLit`, of value `capXRow`). Scaling
  `J` by `s` scales the literal value of a plain expression by `s` to its number of letters `X` and by `s̄` to its
  number of conjugated letters `X` (`ordLeafVal_smulJ`, from `legJ_smul` and `fadj_smul`).
* **Sizes** (`numNorm_mul`, `numNorm_add`, `numNorm_conj`, `leafEntryB`, `leafLit_litNorm`, `tyNorm_leafLit`): the size
  of a product or a sum of fractions is at most the product of the sizes, so the entries of the literal of an
  expression of depth `d` are bounded by `leafEntryB d`, whose base bounds the palette leaves (with `capXB` for the
  self-pairing of `X`), and the literal by `leafLitLT c (size of Jl) D w` at depth at most `D` and palette lengths at
  most `w`. This bound is computable in the code (`leafLitLT_computable`).
* **The literal table** (`exists_ordLitTable`): the row table of the line (`exists_ordRowTable`) with these leaves and
  rescaled coefficients (`rowVal_inv_smul`), with the bounds on the number of leaves, their lengths and literal sizes;
  each leaf is a nonzero multiple of the literal value of a leaf expression, and every coefficient a multiple of the
  flat matrix of a map natural for the aggregate detector.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open SymPlGH.Decision.Run SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.RealTest
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Fibres
open Finset

/-! ### Literal matrices -/

section Lit

variable (L : List ℝ)

/-- The literal matrix of `r` rows and `c` columns with entries `f`. -/
def litOfFn (r c : ℕ) (f : ℕ → ℕ → NumC) : List (List NumC) :=
  (List.range r).map fun i => (List.range c).map (f i)

/-- The literal entry at `(i, j)` of `litOfFn r c f` is `f i j` inside the box. -/
theorem lnum_litOfFn {r c : ℕ} (f : ℕ → ℕ → NumC) {i j : ℕ} (hi : i < r) (hj : j < c) :
    Shape.lnum (litOfFn r c f) i j = f i j := by
  simp [Shape.lnum, litOfFn, List.getD_eq_getElem?_getD, hi, hj]

/-- The entries of a literal matrix in its box have nonvanishing denominators at `L`. -/
def LitGood (r c : ℕ) (A : List (List NumC)) : Prop :=
  ∀ i < r, ∀ j < c, NumC.Good (envOf L) (Shape.lnum A i j)

/-- The sum of the first `n` numbers of a sequence. -/
def numSum : ℕ → (ℕ → NumC) → NumC
  | 0, _ => zeroN
  | n + 1, f => NumC.add (numSum n f) (f n)

variable {L}

/-- A sum of well-defined described numbers over `k < n` is well defined. -/
theorem good_numSum {f : ℕ → NumC} : ∀ {n : ℕ}, (∀ k < n, NumC.Good (envOf L) (f k)) →
    NumC.Good (envOf L) (numSum n f)
  | 0, _ => NumC.good_ofInt _ 0
  | n + 1, h => NumC.good_add _ (good_numSum fun k hk => h k (by omega)) (h n (by omega))

/-- The value of a sum of well-defined described numbers over `k < n` is the sum of the values. -/
theorem val_numSum {f : ℕ → NumC} : ∀ {n : ℕ}, (∀ k < n, NumC.Good (envOf L) (f k)) →
    NumC.val (envOf L) (numSum n f) = ∑ k ∈ range n, NumC.val (envOf L) (f k)
  | 0, _ => by simp [numSum, zeroN]
  | n + 1, h => by
    rw [numSum, NumC.val_add _ (good_numSum fun k hk => h k (by omega)) (h n (by omega)),
      val_numSum fun k hk => h k (by omega), Finset.sum_range_succ]

/-- **The literal product** of an `r × n` and an `n × c` literal matrix. -/
def litProd (r n c : ℕ) (A B : List (List NumC)) : List (List NumC) :=
  litOfFn r c fun i j => numSum n fun k => NumC.mul (Shape.lnum A i k) (Shape.lnum B k j)

/-- **The literal Kronecker product** of an `r₁ × c₁` and an `r₂ × c₂` literal matrix. -/
def litKron (r₁ c₁ r₂ c₂ : ℕ) (A B : List (List NumC)) : List (List NumC) :=
  litOfFn (r₁ * r₂) (c₁ * c₂) fun i j =>
    NumC.mul (Shape.lnum A (i / r₂) (j / c₂)) (Shape.lnum B (i % r₂) (j % c₂))

/-- **The literal identity** of size `n`. -/
def litId (n : ℕ) : List (List NumC) := litOfFn n n fun i j => if i = j then oneN else zeroN

/-- **The literal adjoint** of an `r × c` literal matrix: its conjugate transpose, entry by entry. -/
def litAdj (r c : ℕ) (A : List (List NumC)) : List (List NumC) :=
  litOfFn c r fun i j => NumC.conj (Shape.lnum A j i)

/-- **The nested literal cup** of `n` letters of size `q` from the literal cup `cu` of one letter, in the shape of
`nestFM`. -/
def nestLit (q : ℕ) (cu : List (List NumC)) : ℕ → List (List NumC)
  | 0 => litId (q ^ 0)
  | m + 1 => litProd (q ^ (1 + (m + m) + 1)) (q ^ (1 + 0 + 1)) (q ^ 0)
      (litKron (q ^ (1 + (m + m))) (q ^ (1 + 0)) (q ^ 1) (q ^ 1)
        (litKron (q ^ 1) (q ^ 1) (q ^ (m + m)) (q ^ 0) (litId (q ^ 1)) (nestLit q cu m)) (litId (q ^ 1))) cu

variable {r n c r₁ c₁ r₂ c₂ : ℕ} {A B : List (List NumC)}

/-- The literal product of defined literals is defined. -/
theorem litGood_litProd (hA : LitGood L r n A) (hB : LitGood L n c B) : LitGood L r c (litProd r n c A B) := by
  intro i hi j hj
  rw [litProd, lnum_litOfFn _ hi hj]
  exact good_numSum fun k hk => NumC.good_mul _ (hA i hi k hk) (hB k hk j hj)

/-- The value of a literal product is the product of the values. -/
theorem litVal_litProd (hA : LitGood L r n A) (hB : LitGood L n c B) :
    litVal L r c (litProd r n c A B) = fmul r n c (litVal L r n A) (litVal L n c B) := by
  funext i j
  simp only [litVal, fmul]
  by_cases h : i < r ∧ j < c
  · rw [ite_eq_left h, ite_eq_left h, litProd, lnum_litOfFn _ h.1 h.2,
      val_numSum fun k hk => NumC.good_mul _ (hA i h.1 k hk) (hB k hk j h.2)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [NumC.val_mul, ite_eq_left ⟨h.1, hk'⟩, ite_eq_left ⟨hk', h.2⟩]
  · rw [ite_eq_right h, ite_eq_right h]

/-- The literal Kronecker product of defined literals is defined. -/
theorem litGood_litKron (hA : LitGood L r₁ c₁ A) (hB : LitGood L r₂ c₂ B) :
    LitGood L (r₁ * r₂) (c₁ * c₂) (litKron r₁ c₁ r₂ c₂ A B) := by
  intro i hi j hj
  have hr₂ : 0 < r₂ := Nat.pos_of_ne_zero fun h => by simp [h] at hi
  have hc₂ : 0 < c₂ := Nat.pos_of_ne_zero fun h => by simp [h] at hj
  rw [litKron, lnum_litOfFn _ hi hj]
  exact NumC.good_mul _ (hA _ (Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hi)) _
    (Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hj))) (hB _ (Nat.mod_lt _ hr₂) _ (Nat.mod_lt _ hc₂))

/-- The value of a literal Kronecker product is the Kronecker product of the values. -/
theorem litVal_litKron : litVal L (r₁ * r₂) (c₁ * c₂) (litKron r₁ c₁ r₂ c₂ A B) =
    fkron r₁ c₁ r₂ c₂ (litVal L r₁ c₁ A) (litVal L r₂ c₂ B) := by
  funext i j
  simp only [litVal, fkron]
  by_cases h : i < r₁ * r₂ ∧ j < c₁ * c₂
  · have hr₂ : 0 < r₂ := Nat.pos_of_ne_zero fun h' => by simp [h'] at h
    have hc₂ : 0 < c₂ := Nat.pos_of_ne_zero fun h' => by simp [h'] at h
    rw [ite_eq_left h, ite_eq_left h, litKron, lnum_litOfFn _ h.1 h.2, NumC.val_mul,
      ite_eq_left ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h.1),
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h.2)⟩, ite_eq_left ⟨Nat.mod_lt _ hr₂, Nat.mod_lt _ hc₂⟩]
  · rw [ite_eq_right h, ite_eq_right h]

/-- The literal identity is defined. -/
theorem litGood_litId : LitGood L n n (litId n) := by
  intro i hi j hj
  rw [litId, lnum_litOfFn _ hi hj]
  split_ifs
  · exact NumC.good_ofInt _ 1
  · exact NumC.good_ofInt _ 0

/-- The value of the literal identity is the identity. -/
theorem litVal_litId : litVal L n n (litId n) = fid n := by
  funext i j
  simp only [litVal, fid]
  by_cases h : i < n ∧ j < n
  · rw [ite_eq_left h, litId, lnum_litOfFn _ h.1 h.2]
    by_cases hij : i = j
    · subst hij
      simp [oneN, h.1]
    · simp [zeroN, hij]
  · rw [ite_eq_right h]
    by_cases hij : i = j
    · subst hij
      simp only [true_and]
      rw [ite_eq_right (fun h' => h ⟨h', h'⟩)]
    · simp [hij]

/-- The value of a literal Kronecker product at equal sizes is the Kronecker product of the values. -/
theorem litVal_litKron' {r c : ℕ} (hr : r = r₁ * r₂) (hc : c = c₁ * c₂) :
    litVal L r c (litKron r₁ c₁ r₂ c₂ A B) = fkron r₁ c₁ r₂ c₂ (litVal L r₁ c₁ A) (litVal L r₂ c₂ B) := by
  subst hr hc
  exact litVal_litKron

/-- The literal Kronecker product of defined literals is defined at equal sizes. -/
theorem litGood_litKron' {r c : ℕ} (hr : r = r₁ * r₂) (hc : c = c₁ * c₂) (hA : LitGood L r₁ c₁ A)
    (hB : LitGood L r₂ c₂ B) : LitGood L r c (litKron r₁ c₁ r₂ c₂ A B) := by
  subst hr hc
  exact litGood_litKron hA hB

/-- The value of the empty literal is zero. -/
theorem litVal_nil : litVal L r c [] = 0 := by
  funext i j
  simp [litVal, Shape.lnum, NumC.val, CP.eval_int]

/-- The empty literal is defined. -/
theorem litGood_nil : LitGood L r c [] := fun _ _ _ _ => NumC.good_ofInt _ 0

/-- The literal adjoint of a defined literal is defined. -/
theorem litGood_litAdj (hA : LitGood L r c A) : LitGood L c r (litAdj r c A) := by
  intro i hi j hj
  rw [litAdj, lnum_litOfFn _ hi hj]
  exact NumC.good_conj _ (hA j hj i hi)

/-- The value of the literal adjoint is the adjoint of the value. -/
theorem litVal_litAdj : litVal L c r (litAdj r c A) = fadj r c (litVal L r c A) := by
  funext i j
  simp only [litVal, fadj]
  by_cases h : i < c ∧ j < r
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩, litAdj, lnum_litOfFn _ h.1 h.2, NumC.val_conj]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]

/-- **The nested literal cup is good and has the value `nestFM`** of the value of the literal cup. -/
theorem nestLit_spec {q : ℕ} {cu : List (List NumC)} (hcu : LitGood L (q ^ (1 + 0 + 1)) (q ^ 0) cu) :
    ∀ m, LitGood L (q ^ (m + m)) (q ^ 0) (nestLit q cu m) ∧
      litVal L (q ^ (m + m)) (q ^ 0) (nestLit q cu m) = nestFM q (litVal L (q ^ (1 + 0 + 1)) (q ^ 0) cu) m
  | 0 => by
    show LitGood L (q ^ 0) (q ^ 0) (litId (q ^ 0)) ∧ litVal L (q ^ 0) (q ^ 0) (litId (q ^ 0)) = fid (q ^ 0)
    exact ⟨litGood_litId, litVal_litId⟩
  | m + 1 => by
    obtain ⟨g, v⟩ := nestLit_spec hcu m
    have g1 := litGood_litKron' (pow_add q 1 (m + m)) (pow_add q 1 0) (litGood_litId (L := L) (n := q ^ 1)) g
    have g2 := litGood_litKron' (pow_add q (1 + (m + m)) 1) (pow_add q (1 + 0) 1) g1
      (litGood_litId (L := L) (n := q ^ 1))
    rw [show m + 1 + (m + 1) = 1 + (m + m) + 1 by omega, nestLit]
    refine ⟨litGood_litProd g2 hcu, ?_⟩
    rw [litVal_litProd g2 hcu, litVal_litKron' (pow_add q (1 + (m + m)) 1) (pow_add q (1 + 0) 1),
      litVal_litKron' (pow_add q 1 (m + m)) (pow_add q 1 0), litVal_litId, v]
    rfl

end Lit

/-! ### The literal of `J` on the letters `X` -/

section Leg

variable (q : ℕ) (Jl : List (List NumC))

local notation "ws1" => SymPlGH.Decision.Diagram.wsize (sz1 q)
local notation "ws2" => SymPlGH.Decision.Diagram.wsize (sz2 q)

/-- **The literal of `J` on every letter `X`**, the identity on every letter `A` (`legJ`). -/
def litLegJ : Word (Bool ⊕ Empty) → List (List NumC)
  | .empty => litId 1
  | .letter (.inl false) => litId q
  | .letter (.inl true) => Jl
  | .letter (.inr e) => e.elim
  | .tensor U V => litKron (ws1 (carW U)) (ws2 U) (ws1 (carW V)) (ws2 V) (litLegJ U) (litLegJ V)

variable {q Jl} {L : List ℝ}

/-- The literal leg isometry of every word is defined. -/
theorem litGood_litLegJ (hJ : LitGood L (q * q) q Jl) : ∀ W, LitGood L (ws1 (carW W)) (ws2 W) (litLegJ q Jl W)
  | .empty => litGood_litId
  | .letter (.inl false) => litGood_litId
  | .letter (.inl true) => hJ
  | .letter (.inr e) => e.elim
  | .tensor U V => litGood_litKron (litGood_litLegJ hJ U) (litGood_litLegJ hJ V)

/-- The value of the literal leg isometry is the leg isometry of the value. -/
theorem litVal_litLegJ (hJ : LitGood L (q * q) q Jl) :
    ∀ W, litVal L (ws1 (carW W)) (ws2 W) (litLegJ q Jl W) = legJ q (litVal L (q * q) q Jl) W
  | .empty => litVal_litId
  | .letter (.inl false) => litVal_litId
  | .letter (.inl true) => rfl
  | .letter (.inr e) => e.elim
  | .tensor U V => by
    show litVal L (ws1 (carW U) * ws1 (carW V)) (ws2 U * ws2 V)
        (litKron (ws1 (carW U)) (ws2 U) (ws1 (carW V)) (ws2 V) (litLegJ q Jl U) (litLegJ q Jl V)) = _
    rw [litVal_litKron, litVal_litLegJ hJ U, litVal_litLegJ hJ V]
    rfl

/-- **`J` scaled by `s` on the letters `X`** scales `legJ` by `s` to the number of letters `X`. -/
theorem legJ_smul (s : ℂ) (J₀ : FM) : ∀ W, legJ q (s • J₀) W = s ^ nX W • legJ q J₀ W
  | .empty => by simp [legJ, nX]
  | .letter (.inl false) => by simp [legJ, nX]
  | .letter (.inl true) => by simp [legJ, nX]
  | .letter (.inr e) => e.elim
  | .tensor U V => by
    show fkron _ _ _ _ (legJ q (s • J₀) U) (legJ q (s • J₀) V) = s ^ (nX U + nX V) • fkron _ _ _ _ _ _
    rw [legJ_smul s J₀ U, legJ_smul s J₀ V, fkron_smul_left, fkron_smul_right, smul_smul, pow_add]

/-- The number of rows of a palette state is the size of its word. -/
theorem palState_fstAt (c : SheetCode) (k : ℕ) :
    (palStateAt pf c k).1 = SymPlGH.Decision.Diagram.wsize (sz2 (qOfAt pf c)) (palW k) := by
  have hss : palSorts k = palSS k := by rw [palSorts, srcSA_eq, tgtSA_eq]
  show nCls c ^ (ordDegAt pf c * lenI k) =
    SymPlGH.Decision.Diagram.wsize (sz2 (qOfAt pf c)) (SymPlGH.Decision.Diagram.wT sortL (palSorts k))
  rw [wsize_sz2_wT, hss, length_palSS, qOfAt, pow_mul]

end Leg

/-! ### The literals of the leaf expressions -/

section Leaf

variable (c : SheetCode) (Jl : List (List NumC)) (pw : ℕ → Word Unit)

local notation "q" => qOfAt pf c
local notation "ws1" => SymPlGH.Decision.Diagram.wsize (sz1 (qOfAt pf c))
local notation "ws2" => SymPlGH.Decision.Diagram.wsize (sz2 (qOfAt pf c))

/-- **The literal of the encoded primitive state of the palette entry `k`** (`encVal`): `Jl` on every letter `X`
applied to the literal of the palette entry. -/
def encValLitAt (k : ℕ) : List (List NumC) :=
  litProd (ws1 (carW (palW k))) (ws2 (palW k)) 1 (litLegJ q Jl (palW k)) (palStateAt pf c k).2.2

/-- `encValLitAt` at the period of the procedure. -/
abbrev encValLit := @encValLitAt codePeriod

/-- **The literal of the self-pairing of `X`** (`capXRow`): `1 ⊗ w^†` applied to the nested literal cup of four
letters `A`, with `w` the literal of the encoded cup of `X` (the palette entry `14`) and the cup of a letter the
palette entry `12`. -/
def capXLitAt : List (List NumC) :=
  litProd (q ^ (4 + 0)) (q ^ (4 + 4)) (q ^ 0)
    (litKron (q ^ 4) (q ^ 4) (q ^ 0) (q ^ 4) (litId (q ^ 4)) (litAdj (q ^ 4) (q ^ 0) (encValLitAt pf c Jl 14)))
    (nestLit q (palStateAt pf c 12).2.2 4)

/-- `capXLitAt` at the period of the procedure. -/
abbrev capXLit := @capXLitAt codePeriod

/-- **The literal of a leaf expression**: the literal value `ordLeafVal` with `J` replaced by the literal `Jl` and the
palette by its literal slots. -/
def leafLitAt : LeafExpr → List (List NumC)
  | .unit => litId 1
  | .pal k => if k < npAt pf c then encValLitAt pf c Jl k else if k = npAt pf c then capXLitAt pf c Jl else []
  | .join a b => litKron (q ^ wlen (a.word pw)) 1 (q ^ wlen (b.word pw)) 1 (leafLitAt a) (leafLitAt b)
  | .bend a => litProd (q * q ^ wlen (a.word pw) * q) (q * 1 * q) 1
      (litKron (q * q ^ wlen (a.word pw)) (q * 1) q q
        (litKron q q (q ^ wlen (a.word pw)) 1 (litId q) (leafLitAt a)) (litId q))
      (palStateAt pf c 12).2.2
  | .smul _ a => leafLitAt a

/-- `leafLitAt` at the period of the procedure. -/
abbrev leafLit := @leafLitAt codePeriod

/-- The number of letters `X` of the palette leaves of a leaf expression. -/
def leafXAt : LeafExpr → ℕ
  | .unit => 0
  | .pal k => if k < npAt pf c then nX (palW k) else 0
  | .join a b => leafXAt a + leafXAt b
  | .bend a => leafXAt a
  | .smul _ a => leafXAt a

/-- `leafXAt` at the period of the procedure. -/
abbrev leafX := @leafXAt codePeriod

/-- The number of conjugated letters `X` of the palette leaves of a leaf expression: the letters `X` of the encoded
cup of `X` in the self-pairing of `X`. -/
def leafXcAt : LeafExpr → ℕ
  | .unit => 0
  | .pal k => if k = npAt pf c then nX (palW 14) else 0
  | .join a b => leafXcAt a + leafXcAt b
  | .bend a => leafXcAt a
  | .smul _ a => leafXcAt a

/-- `leafXcAt` at the period of the procedure. -/
abbrev leafXc := @leafXcAt codePeriod

variable (Lv : List ℝ)

/-- Scaling the encoding by `s` scales the encoded palette value by `s` to the number of odd
    letters. -/
theorem encVal_smulJAt (s : ℂ) (J₀ : FM) (k : ℕ) : encValAt pf c Lv (s • J₀) k = s ^ nX (palW k) • encValAt pf c Lv J₀ k := by
  rw [encValAt, encValAt, legJ_smul, fmul_smul_left]

/-- The crossing cap row is conjugate linear in the column. -/
theorem capXRow_smul (q' : ℕ) (cu w : FM) (a : ℂ) : capXRow q' cu (a • w) = star a • capXRow q' cu w := by
  rw [capXRow, capXRow, fadj_smul, fkron_smul_right, fmul_smul_left]

/-- **`J` scaled by `s`** scales the literal value of a plain leaf expression by `s` to its number of letters `X` and
by `s̄` to its number of conjugated letters `X`. -/
theorem ordLeafVal_smulJAt (s : ℂ) (J₀ : FM) :
    ∀ e : LeafExpr, e.Plain →
      ordLeafValAt pf c Lv (s • J₀) pw e = (s ^ leafXAt pf c e * star s ^ leafXcAt pf c e) • ordLeafValAt pf c Lv J₀ pw e
  | .unit, _ => by simp [ordLeafValAt, leafXAt, leafXcAt]
  | .pal k, _ => by
    simp only [ordLeafValAt, leafXAt, leafXcAt]
    by_cases hk : k < npAt pf c
    · rw [ite_eq_left hk, ite_eq_right (Nat.ne_of_lt hk), pow_zero, mul_one, leafPrim_ltAt pf hk, leafPrim_ltAt pf hk,
        encVal_smulJAt pf]
    · by_cases hk' : k = npAt pf c
      · subst hk'
        rw [ite_eq_right hk, ite_eq_left (rfl : npAt pf c = npAt pf c), pow_zero, one_mul, leafPrim_npAt, leafPrim_npAt,
          encVal_smulJAt pf, capXRow_smul, star_pow]
      · have h0 : ∀ J : FM, leafPrimAt pf c Lv J k = 0 := fun J => by
          rw [leafPrimAt, ite_eq_right hk, ite_eq_right hk']
        rw [h0, h0, smul_zero]
  | .join a b, h => by
    simp only [ordLeafValAt, leafXAt, leafXcAt]
    rw [ordLeafVal_smulJAt s J₀ a h.1, ordLeafVal_smulJAt s J₀ b h.2, fkron_smul_left, fkron_smul_right, smul_smul,
      pow_add, pow_add, mul_mul_mul_comm]
  | .bend a, h => by
    simp only [ordLeafValAt, leafXAt, leafXcAt]
    rw [ordLeafVal_smulJAt s J₀ a h, fkron_smul_right, fkron_smul_left, fmul_smul_left]
  | .smul _ _, h => h.elim

/-- `ordLeafVal_smulJAt` at the period of the procedure. -/
theorem ordLeafVal_smulJ (c : SheetCode) (pw : ℕ → Word Unit) (Lv : List ℝ) (s : ℂ) (J₀ : FM) :
    ∀ e : LeafExpr, e.Plain →
      ordLeafVal c Lv (s • J₀) pw e = (s ^ leafX c e * star s ^ leafXc c e) • ordLeafVal c Lv J₀ pw e :=
  ordLeafVal_smulJAt codePeriod (c := c) (pw := pw) (Lv := Lv) (s := s) (J₀ := J₀)

variable {c Jl pw Lv}

/-- Palette value twelve is the value of its literal. -/
theorem palVal_twelve_litAt : palValAt pf c Lv 12 = litVal Lv (q ^ (1 + 0 + 1)) (q ^ 0) (palStateAt pf c 12).2.2 := by
  rw [palValAt, palState_twelveAt, pow_zero, show q ^ (1 + 0 + 1) = q * q by ring]
  rfl

/-- **The literal of an encoded primitive state is good and has the value `encVal`** at the value of `Jl`. -/
theorem encValLit_specAt (hJ : LitGood Lv (q * q) q Jl) {k : ℕ} (hk : LitGood Lv (palStateAt pf c k).1 1 (palStateAt pf c k).2.2) :
    LitGood Lv (ws1 (carW (palW k))) 1 (encValLitAt pf c Jl k) ∧
      litVal Lv (ws1 (carW (palW k))) 1 (encValLitAt pf c Jl k) = encValAt pf c Lv (litVal Lv (q * q) q Jl) k := by
  have hp : LitGood Lv (ws2 (palW k)) 1 (palStateAt pf c k).2.2 := by
    rw [← palState_fstAt]
    exact hk
  refine ⟨litGood_litProd (litGood_litLegJ hJ _) hp, ?_⟩
  rw [encValLitAt, litVal_litProd (litGood_litLegJ hJ _) hp, litVal_litLegJ hJ, encValAt, palValAt, palState_fstAt]
  rfl

/-- **The literal of the self-pairing of `X` is good and has the value `capXRow`** at the value of `Jl`. -/
theorem capXLit_specAt (hJ : LitGood Lv (q * q) q Jl) (h14 : LitGood Lv (palStateAt pf c 14).1 1 (palStateAt pf c 14).2.2)
    (h12 : LitGood Lv (palStateAt pf c 12).1 1 (palStateAt pf c 12).2.2) :
    LitGood Lv (q ^ (4 + 0)) (q ^ 0) (capXLitAt pf c Jl) ∧ litVal Lv (q ^ (4 + 0)) (q ^ 0) (capXLitAt pf c Jl) =
      capXRow q (palValAt pf c Lv 12) (encValAt pf c Lv (litVal Lv (q * q) q Jl) 14) := by
  obtain ⟨gw, vw⟩ := encValLit_specAt pf hJ h14
  have e4 : ws1 (carW (palW 14)) = q ^ 4 := wsize_carW_wT _ [true, true]
  rw [e4, ← pow_zero q] at gw vw
  have hcu : LitGood Lv (q ^ (1 + 0 + 1)) (q ^ 0) (palStateAt pf c 12).2.2 := by
    rw [pow_zero, show q ^ (1 + 0 + 1) = (palStateAt pf c 12).1 by rw [palState_twelveAt]; ring]
    exact h12
  obtain ⟨gn, vn⟩ := nestLit_spec hcu 4
  have gk := litGood_litKron' (pow_add q 4 0) (pow_add q 4 4) (litGood_litId (L := Lv) (n := q ^ 4))
    (litGood_litAdj gw)
  refine ⟨litGood_litProd gk gn, ?_⟩
  rw [capXLitAt, litVal_litProd gk gn, litVal_litKron' (pow_add q 4 0) (pow_add q 4 4), litVal_litId, litVal_litAdj, vw,
    vn, palVal_twelve_litAt pf]
  rfl

/-- **The literal of a plain leaf expression is good and has the literal value of the expression** with `J` the
value of `Jl`. -/
theorem leafLit_specAt (hJ : LitGood Lv (q * q) q Jl)
    (hpal : ∀ x ∈ ordPalAt pf c, ∀ i < x.1, ∀ j < x.2.1, NumC.Good (envOf Lv) (Shape.lnum x.2.2 i j))
    (hpwl : ∀ k < npAt pf c + 1, wlen (pw k) = leafLenAt pf c k) :
    ∀ e : LeafExpr, e.Plain → LitGood Lv (q ^ wlen (e.word pw)) 1 (leafLitAt pf c Jl pw e) ∧
      litVal Lv (q ^ wlen (e.word pw)) 1 (leafLitAt pf c Jl pw e) = ordLeafValAt pf c Lv (litVal Lv (q * q) q Jl) pw e := by
  have hpal' : ∀ k < npAt pf c, LitGood Lv (palStateAt pf c k).1 1 (palStateAt pf c k).2.2 := fun k hk i hi j hj =>
    hpal _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩) i hi j hj
  intro e
  induction e with
  | unit =>
    intro _
    have h1 : q ^ wlen (LeafExpr.unit.word pw) = 1 := pow_zero _
    rw [h1]
    exact ⟨litGood_litId, litVal_litId⟩
  | pal k =>
    intro _
    by_cases hk : k < npAt pf c
    · have hr : q ^ wlen ((LeafExpr.pal k).word pw) = ws1 (carW (palW k)) := by
        show q ^ wlen (pw k) = _
        rw [hpwl k (Nat.lt_succ_of_lt hk), leafLen_ltAt pf hk]
        exact (wsize_carW_wT _ _).symm
      rw [hr, leafLitAt, ite_eq_left hk, ordLeafValAt, leafPrim_ltAt pf hk]
      exact encValLit_specAt pf hJ (hpal' k hk)
    · by_cases hk' : k = npAt pf c
      · subst hk'
        have hr : q ^ wlen ((LeafExpr.pal (npAt pf c)).word pw) = q ^ 4 := by
          show q ^ wlen (pw (npAt pf c)) = _
          rw [hpwl (npAt pf c) (Nat.lt_succ_self _), leafLen_npAt]
        rw [hr, leafLitAt, ite_eq_right hk, ite_eq_left (rfl : npAt pf c = npAt pf c), ordLeafValAt, leafPrim_npAt]
        exact capXLit_specAt pf hJ (hpal' 14 (by unfold npAt; omega)) (hpal' 12 (by unfold npAt; omega))
      · rw [leafLitAt, ite_eq_right hk, ite_eq_right hk', ordLeafValAt, leafPrimAt, ite_eq_right hk, ite_eq_right hk']
        exact ⟨litGood_nil, litVal_nil⟩
  | join a b iha ihb =>
    intro h
    obtain ⟨ga, va⟩ := iha h.1
    obtain ⟨gb, vb⟩ := ihb h.2
    have hr : q ^ wlen ((LeafExpr.join a b).word pw) = q ^ wlen (a.word pw) * q ^ wlen (b.word pw) := pow_add _ _ _
    refine ⟨litGood_litKron' hr rfl ga gb, ?_⟩
    rw [leafLitAt, litVal_litKron' hr (Nat.mul_one 1).symm, va, vb]
    rfl
  | bend a iha =>
    intro h
    obtain ⟨ga, va⟩ := iha h
    have hr : q ^ wlen ((LeafExpr.bend a).word pw) = q * q ^ wlen (a.word pw) * q := by
      show q ^ (1 + wlen (a.word pw) + 1) = _
      rw [pow_succ, pow_add, pow_one]
    have hcup : LitGood Lv (q * 1 * q) 1 (palStateAt pf c 12).2.2 := by
      rw [mul_one, ← palState_twelveAt]
      exact hpal' 12 (by unfold npAt; omega)
    have hk1 : LitGood Lv (q * q ^ wlen (a.word pw)) (q * 1)
        (litKron q q (q ^ wlen (a.word pw)) 1 (litId q) (leafLitAt pf c Jl pw a)) := litGood_litKron litGood_litId ga
    have hk2 := litGood_litKron hk1 (litGood_litId (L := Lv) (n := q))
    rw [hr]
    refine ⟨litGood_litProd hk2 hcup, ?_⟩
    rw [leafLitAt, litVal_litProd hk2 hcup, litVal_litKron, litVal_litKron, litVal_litId, va, ordLeafValAt, palValAt,
      palState_twelveAt pf, mul_one]
    rfl
  | smul _ _ _ => exact fun h => h.elim

/-- `leafLit_specAt` at the period of the procedure. -/
theorem leafLit_spec (c : SheetCode) (Jl : List (List NumC)) (pw : ℕ → Word Unit) (Lv : List ℝ) {c Jl pw Lv} (hJ : LitGood Lv ((qOf c) * (qOf c)) (qOf c) Jl)
    (hpal : ∀ x ∈ ordPal c, ∀ i < x.1, ∀ j < x.2.1, NumC.Good (envOf Lv) (Shape.lnum x.2.2 i j))
    (hpwl : ∀ k < np c + 1, wlen (pw k) = leafLen c k) :
    ∀ e : LeafExpr, e.Plain → LitGood Lv ((qOf c) ^ wlen (e.word pw)) 1 (leafLit c Jl pw e) ∧
      litVal Lv ((qOf c) ^ wlen (e.word pw)) 1 (leafLit c Jl pw e) = ordLeafVal c Lv (litVal Lv ((qOf c) * (qOf c)) (qOf c) Jl) pw e :=
  leafLit_specAt codePeriod (c := c) (Jl := Jl) (pw := pw) (Lv := Lv) (hJ := hJ) (hpal := hpal) (hpwl := hpwl)

end Leaf

/-! ### Sizes of the literal numbers -/

section Norm

open SymPlGH.Decision.Bounded SymPlGH.Decision.RealTest.Prog SymPlGH.Decision.Run.Prog

/-- The size of a literal number. -/
abbrev numNorm (a : NumC) : ℕ := tyNorm Prog.numT a

/-- Summing the entries of a list over a range at least its length gives its sum. -/
theorem norm_list_nat_sum : ∀ (e : List ℕ) {N : ℕ}, e.length ≤ N → ∑ i ∈ range N, e.getD i 0 = e.sum
  | [], N, _ => by simp
  | x :: e, N, h => by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by simp at h; omega⟩
    rw [Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.sum_cons]
    rw [norm_list_nat_sum e (by simp at h; omega)]
    ring

/-- The size of a list of naturals is its sum plus its length. -/
theorem tyNorm_list_nat (e : List ℕ) : tyNorm (.list .nat) e = e.sum + e.length := by
  induction e with
  | nil => rfl
  | cons x e ih =>
    show x + 1 + tyNorm (.list .nat) e = (x :: e).sum + (x :: e).length
    rw [ih, List.sum_cons, List.length_cons]
    ring

/-- The sum of a mapped range list is the finite sum over the range. -/
theorem sum_map_range_eq (N : ℕ) (g : ℕ → ℕ) : ((List.range N).map g).sum = ∑ i ∈ range N, g i := by
  induction N with
  | zero => rfl
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- The size of the sum of two exponent lists is at most the sum of their sizes. -/
theorem tyNorm_addExp (e f : List ℕ) :
    tyNorm (.list .nat) (MPoly.addExp e f) ≤ tyNorm (.list .nat) e + tyNorm (.list .nat) f := by
  have h1 : tyNorm (.list .nat) (MPoly.addExp e f) =
      ∑ i ∈ range (max e.length f.length), (e.getD i 0 + f.getD i 0 + 1) := by
    show ((List.map _ ((List.range (max e.length f.length)).map _)).sum) = _
    rw [List.map_map]
    exact sum_map_range_eq _ _
  rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, norm_list_nat_sum e (le_max_left _ _),
    norm_list_nat_sum f (le_max_right _ _), tyNorm_list_nat, tyNorm_list_nat]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  omega

/-- The size of a product of monomials, plus one, is at most the product of their sizes plus one. -/
theorem tyNorm_mono_mul (a b : Mono) :
    tyNorm monoT (a.1 * b.1, MPoly.addExp a.2 b.2) + 1 ≤ (tyNorm monoT a + 1) * (tyNorm monoT b + 1) := by
  have h := tyNorm_addExp a.2 b.2
  show (a.1 * b.1).natAbs + tyNorm (.list .nat) (MPoly.addExp a.2 b.2) + 1 ≤
    (a.1.natAbs + tyNorm (.list .nat) a.2 + 1) * (b.1.natAbs + tyNorm (.list .nat) b.2 + 1)
  rw [Int.natAbs_mul]
  have e : (a.1.natAbs + tyNorm (.list .nat) a.2 + 1) * (b.1.natAbs + tyNorm (.list .nat) b.2 + 1) =
      a.1.natAbs * b.1.natAbs + (a.1.natAbs * tyNorm (.list .nat) b.2 + a.1.natAbs +
        tyNorm (.list .nat) a.2 * b.1.natAbs + tyNorm (.list .nat) a.2 * tyNorm (.list .nat) b.2 + b.1.natAbs) +
      (tyNorm (.list .nat) a.2 + tyNorm (.list .nat) b.2) + 1 := by ring
  rw [e]
  omega

/-- The size of a polynomial multiplied by a monomial is at most the monomial size plus one times
    the polynomial size. -/
theorem tyNorm_mpoly_map_mul (a : Mono) (q : MPoly) :
    tyNorm mpolyT (q.map fun b => (a.1 * b.1, MPoly.addExp a.2 b.2)) ≤ (tyNorm monoT a + 1) * tyNorm mpolyT q := by
  induction q with
  | nil => exact Nat.zero_le _
  | cons b q ih =>
    show tyNorm monoT (a.1 * b.1, MPoly.addExp a.2 b.2) + 1 + tyNorm mpolyT (q.map _) ≤
      (tyNorm monoT a + 1) * (tyNorm monoT b + 1 + tyNorm mpolyT q)
    rw [mul_add]
    exact Nat.add_le_add (tyNorm_mono_mul a b) ih

/-- The size of a product of polynomials is at most the product of their sizes. -/
theorem tyNorm_mpoly_mul (p q : MPoly) : tyNorm mpolyT (MPoly.mul p q) ≤ tyNorm mpolyT p * tyNorm mpolyT q := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons a p ih =>
    show tyNorm mpolyT ((q.map fun b => (a.1 * b.1, MPoly.addExp a.2 b.2)) ++ MPoly.mul p q) ≤
      (tyNorm monoT a + 1 + tyNorm mpolyT p) * tyNorm mpolyT q
    have h1 : tyNorm mpolyT ((q.map fun b => (a.1 * b.1, MPoly.addExp a.2 b.2)) ++ MPoly.mul p q) =
        tyNorm mpolyT (q.map fun b => (a.1 * b.1, MPoly.addExp a.2 b.2)) + tyNorm mpolyT (MPoly.mul p q) := by
      show (((q.map fun b => (a.1 * b.1, MPoly.addExp a.2 b.2)) ++ MPoly.mul p q).map
        fun m => tyNorm monoT m + 1).sum = _
      rw [List.map_append, List.sum_append]
      rfl
    rw [h1, add_mul]
    exact Nat.add_le_add (tyNorm_mpoly_map_mul a q) ih

/-- The size of a sum of polynomials is the sum of their sizes. -/
theorem tyNorm_mpoly_add (p q : MPoly) : tyNorm mpolyT (MPoly.add p q) = tyNorm mpolyT p + tyNorm mpolyT q := by
  show ((p ++ q).map _).sum = _
  rw [List.map_append, List.sum_append]
  rfl

/-- Negating a polynomial does not change its size. -/
theorem tyNorm_mpoly_neg (p : MPoly) : tyNorm mpolyT (MPoly.neg p) = tyNorm mpolyT p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    show (-a.1).natAbs + tyNorm (.list .nat) a.2 + 1 + tyNorm mpolyT (MPoly.neg p) =
      a.1.natAbs + tyNorm (.list .nat) a.2 + 1 + tyNorm mpolyT p
    rw [Int.natAbs_neg, ih]

/-- The size of a product of complex polynomials is at most the product of their sizes. -/
theorem tyNorm_cp_mul (p q : CP) : tyNorm cpT (CP.mul p q) ≤ tyNorm cpT p * tyNorm cpT q := by
  show tyNorm mpolyT (MPoly.add (MPoly.mul p.1 q.1) (MPoly.neg (MPoly.mul p.2 q.2))) +
      tyNorm mpolyT (MPoly.add (MPoly.mul p.1 q.2) (MPoly.mul p.2 q.1)) ≤
    (tyNorm mpolyT p.1 + tyNorm mpolyT p.2) * (tyNorm mpolyT q.1 + tyNorm mpolyT q.2)
  rw [tyNorm_mpoly_add, tyNorm_mpoly_add, tyNorm_mpoly_neg]
  have e : (tyNorm mpolyT p.1 + tyNorm mpolyT p.2) * (tyNorm mpolyT q.1 + tyNorm mpolyT q.2) =
      tyNorm mpolyT p.1 * tyNorm mpolyT q.1 + tyNorm mpolyT p.2 * tyNorm mpolyT q.2 +
        (tyNorm mpolyT p.1 * tyNorm mpolyT q.2 + tyNorm mpolyT p.2 * tyNorm mpolyT q.1) := by ring
  rw [e]
  exact Nat.add_le_add (Nat.add_le_add (tyNorm_mpoly_mul _ _) (tyNorm_mpoly_mul _ _))
    (Nat.add_le_add (tyNorm_mpoly_mul _ _) (tyNorm_mpoly_mul _ _))

/-- The size of a sum of complex polynomials is the sum of their sizes. -/
theorem tyNorm_cp_add (p q : CP) : tyNorm cpT (CP.add p q) = tyNorm cpT p + tyNorm cpT q := by
  show tyNorm mpolyT (MPoly.add p.1 q.1) + tyNorm mpolyT (MPoly.add p.2 q.2) =
    tyNorm mpolyT p.1 + tyNorm mpolyT p.2 + (tyNorm mpolyT q.1 + tyNorm mpolyT q.2)
  rw [tyNorm_mpoly_add, tyNorm_mpoly_add]
  ring

/-- The norm of a product of described numbers is at most the product of the norms. -/
theorem numNorm_mul (a b : NumC) : numNorm (NumC.mul a b) ≤ numNorm a * numNorm b := by
  show tyNorm cpT (CP.mul a.1 b.1) + tyNorm cpT (CP.mul a.2 b.2) ≤
    (tyNorm cpT a.1 + tyNorm cpT a.2) * (tyNorm cpT b.1 + tyNorm cpT b.2)
  have e : (tyNorm cpT a.1 + tyNorm cpT a.2) * (tyNorm cpT b.1 + tyNorm cpT b.2) =
      tyNorm cpT a.1 * tyNorm cpT b.1 + tyNorm cpT a.2 * tyNorm cpT b.2 +
        (tyNorm cpT a.1 * tyNorm cpT b.2 + tyNorm cpT a.2 * tyNorm cpT b.1) := by ring
  rw [e]
  exact Nat.le_add_right_of_le (Nat.add_le_add (tyNorm_cp_mul _ _) (tyNorm_cp_mul _ _))

/-- The size of a sum of number codes is at most the product of their sizes. -/
theorem numNorm_add (a b : NumC) : numNorm (NumC.add a b) ≤ numNorm a * numNorm b := by
  show tyNorm cpT (CP.add (CP.mul a.1 b.2) (CP.mul b.1 a.2)) + tyNorm cpT (CP.mul a.2 b.2) ≤
    (tyNorm cpT a.1 + tyNorm cpT a.2) * (tyNorm cpT b.1 + tyNorm cpT b.2)
  rw [tyNorm_cp_add]
  have e : (tyNorm cpT a.1 + tyNorm cpT a.2) * (tyNorm cpT b.1 + tyNorm cpT b.2) =
      tyNorm cpT a.1 * tyNorm cpT b.2 + tyNorm cpT b.1 * tyNorm cpT a.2 + tyNorm cpT a.2 * tyNorm cpT b.2 +
        tyNorm cpT a.1 * tyNorm cpT b.1 := by ring
  rw [e]
  exact Nat.le_add_right_of_le (Nat.add_le_add (Nat.add_le_add (tyNorm_cp_mul _ _) (tyNorm_cp_mul _ _))
    (tyNorm_cp_mul _ _))

/-- The zero number code has size three. -/
theorem numNorm_zeroN : numNorm zeroN = 3 := rfl

/-- The one number code has size four. -/
theorem numNorm_oneN : numNorm oneN = 4 := rfl

/-- Conjugating a number code does not change its size. -/
theorem numNorm_conj (a : NumC) : numNorm (NumC.conj a) = numNorm a := by
  show tyNorm mpolyT a.1.1 + tyNorm mpolyT (MPoly.neg a.1.2) + (tyNorm mpolyT a.2.1 + tyNorm mpolyT (MPoly.neg a.2.2)) =
    tyNorm mpolyT a.1.1 + tyNorm mpolyT a.1.2 + (tyNorm mpolyT a.2.1 + tyNorm mpolyT a.2.2)
  rw [tyNorm_mpoly_neg, tyNorm_mpoly_neg]

end Norm

/-! ### Bounds on the entries of the literals -/

section Bound

open SymPlGH.Decision.Bounded

/-- Every entry of a literal matrix, read at any position, has size at most `B`. -/
def LitNorm (B : ℕ) (A : List (List NumC)) : Prop := ∀ i j, numNorm (Shape.lnum A i j) ≤ B

/-- Outside its range a literal read from a function is zero. -/
theorem lnum_litOfFn_out {r c : ℕ} (f : ℕ → ℕ → NumC) {i j : ℕ} (h : ¬(i < r ∧ j < c)) :
    Shape.lnum (litOfFn r c f) i j = zeroN := by
  by_cases hi : i < r
  · have hj : ¬j < c := fun hj => h ⟨hi, hj⟩
    simp [Shape.lnum, litOfFn, List.getD_eq_getElem?_getD, hi, hj, zeroN, NumC.ofInt]
  · simp [Shape.lnum, litOfFn, List.getD_eq_getElem?_getD, hi, zeroN, NumC.ofInt]

/-- A literal norm bound is at least three. -/
theorem LitNorm.three {B : ℕ} {A : List (List NumC)} (h : LitNorm B A) : 3 ≤ B := by
  have h1 := h A.length 0
  have h2 : Shape.lnum A A.length 0 = zeroN := by
    simp [Shape.lnum, List.getD_eq_getElem?_getD, zeroN, NumC.ofInt]
  rw [h2, numNorm_zeroN] at h1
  exact h1

/-- A literal read from a function with entries of size at most `B ≥ 3` has entries of size at most
    `B`. -/
theorem litNorm_litOfFn {r c B : ℕ} {f : ℕ → ℕ → NumC} (h3 : 3 ≤ B)
    (hf : ∀ i < r, ∀ j < c, numNorm (f i j) ≤ B) : LitNorm B (litOfFn r c f) := by
  intro i j
  by_cases h : i < r ∧ j < c
  · rw [lnum_litOfFn _ h.1 h.2]
    exact hf i h.1 j h.2
  · rw [lnum_litOfFn_out _ h, numNorm_zeroN]
    exact h3

/-- The size of a sum of `n` number codes of size at most `B` is at most `3 B^n`. -/
theorem numNorm_numSum {B : ℕ} {f : ℕ → NumC} (hf : ∀ k, numNorm (f k) ≤ B) :
    ∀ n, numNorm (numSum n f) ≤ 3 * B ^ n
  | 0 => by rw [numSum, numNorm_zeroN, pow_zero, mul_one]
  | n + 1 => by
    rw [numSum, pow_succ, ← mul_assoc]
    exact (numNorm_add _ _).trans (Nat.mul_le_mul (numNorm_numSum hf n) (hf n))

/-- The entries of a literal product are bounded by `3 (BA BB)^n`. -/
theorem litNorm_litProd {r n c BA BB : ℕ} {A B : List (List NumC)} (hA : LitNorm BA A) (hB : LitNorm BB B) :
    LitNorm (3 * (BA * BB) ^ n) (litProd r n c A B) := by
  have h1 : 1 ≤ BA * BB := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := hA.three; omega)
    (by have := hB.three; omega))
  refine litNorm_litOfFn (Nat.le_mul_of_pos_right 3 (Nat.one_le_pow _ _ h1)) fun i _ j _ => ?_
  exact numNorm_numSum (fun k => (numNorm_mul _ _).trans (Nat.mul_le_mul (hA i k) (hB k j))) n

/-- The entries of a literal Kronecker product are bounded by `BA BB`. -/
theorem litNorm_litKron {r₁ c₁ r₂ c₂ BA BB : ℕ} {A B : List (List NumC)} (hA : LitNorm BA A)
    (hB : LitNorm BB B) : LitNorm (BA * BB) (litKron r₁ c₁ r₂ c₂ A B) := by
  have h3 : 3 ≤ BA * BB := le_trans hA.three (Nat.le_mul_of_pos_right _ (by have := hB.three; omega))
  exact litNorm_litOfFn h3 fun i _ j _ => (numNorm_mul _ _).trans (Nat.mul_le_mul (hA _ _) (hB _ _))

/-- The entries of the literal identity are bounded by four. -/
theorem litNorm_litId (n : ℕ) : LitNorm 4 (litId n) :=
  litNorm_litOfFn (by norm_num) fun i _ j _ => by
    by_cases h : i = j
    · simp [h, numNorm_oneN]
    · simp [h, numNorm_zeroN]

/-- The entries of the empty literal are bounded by three. -/
theorem litNorm_nil : LitNorm 3 [] := fun i j => by
  have : Shape.lnum [] i j = zeroN := by simp [Shape.lnum, zeroN, NumC.ofInt]
  rw [this, numNorm_zeroN]

/-- The literal norm bound is monotone. -/
theorem LitNorm.mono {B B' : ℕ} {A : List (List NumC)} (h : LitNorm B A) (hB : B ≤ B') : LitNorm B' A :=
  fun i j => (h i j).trans hB

/-- The literal adjoint keeps the entry bound. -/
theorem litNorm_litAdj {r c B : ℕ} {A : List (List NumC)} (hA : LitNorm B A) : LitNorm B (litAdj r c A) :=
  litNorm_litOfFn hA.three fun i _ j _ => (numNorm_conj _).trans_le (hA j i)

/-- The bound of the entries of the nested literal cup of `m` letters, from the letter size `q` and the bound `P` of
the entries of the cup of a letter. -/
def nestB (q P : ℕ) : ℕ → ℕ
  | 0 => 4
  | m + 1 => 3 * (4 * nestB q P m * 4 * P) ^ (q ^ (1 + 0 + 1))

/-- The entries of a nested cup literal are bounded by the nesting bound. -/
theorem litNorm_nestLit {q P : ℕ} {cu : List (List NumC)} (hcu : LitNorm P cu) :
    ∀ m, LitNorm (nestB q P m) (nestLit q cu m)
  | 0 => litNorm_litId _
  | m + 1 => litNorm_litProd (litNorm_litKron (litNorm_litKron (litNorm_litId _) (litNorm_nestLit hcu m))
      (litNorm_litId _)) hcu

/-- The bound of the entries of the literal of the self-pairing of `X`, from the letter size `q`, the bound `P` of the
palette entries and the bound `BJ` of the entries of `Jl`. -/
def capXB (q P BJ : ℕ) : ℕ := 3 * (4 * (3 * (BJ ^ 3 * P) ^ (q ^ 2)) * nestB q P 4) ^ (q ^ (4 + 4))

/-- The cap bound `capXB` is monotone in its last argument. -/
theorem capXB_le_of_le (q P : ℕ) {BJ BJ' : ℕ} (h : BJ ≤ BJ') : capXB q P BJ ≤ capXB q P BJ' :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)) _)))) _)

/-- The number of letters and empty words at the leaves of a word. -/
def wcount : Word (Bool ⊕ Empty) → ℕ
  | .empty => 1
  | .letter _ => 1
  | .tensor U V => wcount U + wcount V

/-- The entries of the literal leg isometry of a word are bounded by `BJ` to the number of its
    letters. -/
theorem litNorm_litLegJ {q BJ : ℕ} {Jl : List (List NumC)} (hJ : LitNorm BJ Jl) (h4 : 4 ≤ BJ) :
    ∀ W, LitNorm (BJ ^ wcount W) (litLegJ q Jl W)
  | .empty => (litNorm_litId 1).mono (by simpa [wcount] using h4)
  | .letter (.inl false) => (litNorm_litId q).mono (by simpa [wcount] using h4)
  | .letter (.inl true) => hJ.mono (by simp [wcount])
  | .letter (.inr e) => e.elim
  | .tensor U V => by
    rw [wcount, pow_add]
    exact litNorm_litKron (litNorm_litLegJ hJ h4 U) (litNorm_litLegJ hJ h4 V)

/-- The word of a sign list has one more letter count than the list length. -/
theorem wcount_wT : ∀ ss : List Bool, wcount (SymPlGH.Decision.Diagram.wT sortL ss) = ss.length + 1
  | [] => rfl
  | s :: ss => by
    show 1 + wcount (SymPlGH.Decision.Diagram.wT sortL ss) = ss.length + 1 + 1
    rw [wcount_wT ss]
    ring

/-- A sign list is no longer than its encoded codes. -/
theorem length_le_encCodes : ∀ ss : List Bool, ss.length ≤ (encCodes 0 ss).length
  | [] => le_rfl
  | false :: ss => by
    show ss.length + 1 ≤ ([0] ++ encCodes 0 ss).length
    rw [List.length_append]
    have := length_le_encCodes ss
    simp only [List.length_singleton]
    omega
  | true :: ss => by
    show ss.length + 1 ≤ ([0, 0] ++ encCodes 0 ss).length
    rw [List.length_append]
    have := length_le_encCodes ss
    simp only [List.length_cons, List.length_nil]
    omega

/-- **The bound of the entries of the literals of the leaf expressions of depth `d`**, from the letter size `q`, the
bound `P` of the palette entries, the bound `BJ` of the entries of `Jl` and the bound `w` of the palette lengths. -/
def leafEntryB (q P BJ w : ℕ) : ℕ → ℕ
  | 0 => max 4 (max (3 * (BJ ^ (w + 1) * P) ^ ((q + 1) ^ w)) (capXB q P BJ))
  | d + 1 => max (leafEntryB q P BJ w d ^ 2) (3 * (4 * leafEntryB q P BJ w d * 4 * P) ^ (q * 1 * q))

/-- The leaf entry bound is at least four. -/
theorem four_le_leafEntryB (q P BJ w : ℕ) : ∀ d, 4 ≤ leafEntryB q P BJ w d
  | 0 => le_max_left _ _
  | d + 1 => by
    have h := four_le_leafEntryB q P BJ w d
    refine le_trans ?_ (le_max_left _ _)
    nlinarith

/-- The leaf entry bound is monotone in the depth. -/
theorem leafEntryB_mono (q P BJ w : ℕ) : Monotone (leafEntryB q P BJ w) := by
  refine monotone_nat_of_le_succ fun d => ?_
  have h := four_le_leafEntryB q P BJ w d
  refine le_trans ?_ (le_max_left _ _)
  nlinarith

end Bound

/-! ### The size of the literals of the leaf expressions -/

section LeafBound

open SymPlGH.Decision.Bounded

variable {c : SheetCode} {Jl : List (List NumC)} {pw : ℕ → Word Unit}

local notation "q" => qOfAt pf c

/-- The entries of the encoded palette literal of slot `k` have size at most `3 * (BJ ^ (|palSorts
    k| + 1) * P) ^ (q ^ |palSorts k|)`. -/
theorem litNorm_encValLitAt {P BJ : ℕ} (hJ : LitNorm BJ Jl) (h4 : 4 ≤ BJ) {k : ℕ} (hP : LitNorm P (palStateAt pf c k).2.2) :
    LitNorm (3 * (BJ ^ ((palSorts k).length + 1) * P) ^ (q ^ (palSorts k).length)) (encValLitAt pf c Jl k) := by
  have h1 := litNorm_litProd (r := SymPlGH.Decision.Diagram.wsize (sz1 q) (carW (palW k)))
    (n := SymPlGH.Decision.Diagram.wsize (sz2 q) (palW k)) (c := 1) (@litNorm_litLegJ (qOfAt pf c) _ _ hJ h4 (palW k)) hP
  refine h1.mono (le_of_eq ?_)
  rw [wcount_wT, wsize_sz2_wT]

/-- The entries of the crossing cap literal are within the crossing cap bound. -/
theorem litNorm_capXLitAt {P BJ : ℕ} (hJ : LitNorm BJ Jl) (h4 : 4 ≤ BJ) (h14 : LitNorm P (palStateAt pf c 14).2.2)
    (h12 : LitNorm P (palStateAt pf c 12).2.2) : LitNorm (capXB q P BJ) (capXLitAt pf c Jl) := by
  have hw := litNorm_encValLitAt pf hJ h4 h14
  rw [show (palSorts 14).length = 2 from rfl] at hw
  exact litNorm_litProd (litNorm_litKron (litNorm_litId _) (litNorm_litAdj hw)) (litNorm_nestLit h12 4)

/-- **The entries of the literal of a plain leaf expression are bounded by its depth.** -/
theorem leafLit_litNormAt {P BJ w : ℕ} (hJ : LitNorm BJ Jl) (h4 : 4 ≤ BJ)
    (hP : ∀ k < npAt pf c, LitNorm P (palStateAt pf c k).2.2)
    (hpwl : ∀ k < npAt pf c + 1, wlen (pw k) = leafLenAt pf c k) (hpww : ∀ k < npAt pf c + 1, wlen (pw k) ≤ w) :
    ∀ e : LeafExpr, e.Plain → LitNorm (leafEntryB q P BJ w e.depth) (leafLitAt pf c Jl pw e) := by
  intro e
  induction e with
  | unit => exact fun _ => (litNorm_litId 1).mono (four_le_leafEntryB _ _ _ _ 0)
  | pal k =>
    intro _
    by_cases hk : k < npAt pf c
    · rw [leafLitAt, ite_eq_left hk]
      have hP3 := (hP k hk).three
      have hlen : (palSorts k).length ≤ w := (length_le_encCodes _).trans
        (((hpwl k (Nat.lt_succ_of_lt hk)).trans (leafLen_ltAt pf hk)).symm.le.trans (hpww k (Nat.lt_succ_of_lt hk)))
      refine (litNorm_encValLitAt pf hJ h4 (hP k hk)).mono (le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _)))
      refine Nat.mul_le_mul_left 3 (le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by omega) (by omega))) _) (Nat.pow_le_pow_right ?_ ?_))
      · exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      · exact (Nat.pow_le_pow_left (Nat.le_succ q) _).trans (Nat.pow_le_pow_right (Nat.succ_pos q) hlen)
    · by_cases hk' : k = npAt pf c
      · subst hk'
        rw [leafLitAt, ite_eq_right hk, ite_eq_left (rfl : npAt pf c = npAt pf c)]
        exact (litNorm_capXLitAt pf hJ h4 (hP 14 (by unfold npAt; omega)) (hP 12 (by unfold npAt; omega))).mono
          (le_trans (le_max_right _ _) (le_max_right _ _))
      · rw [leafLitAt, ite_eq_right hk, ite_eq_right hk']
        exact litNorm_nil.mono (le_trans (by norm_num) (four_le_leafEntryB _ _ _ _ _))
  | join a b iha ihb =>
    intro h
    have ha := (iha h.1).mono (leafEntryB_mono q P BJ w (le_max_left a.depth b.depth))
    have hb := (ihb h.2).mono (leafEntryB_mono q P BJ w (le_max_right a.depth b.depth))
    refine (litNorm_litKron ha hb).mono ?_
    show _ ≤ leafEntryB q P BJ w (max a.depth b.depth + 1)
    rw [leafEntryB, ← sq]
    exact le_max_left _ _
  | bend a iha =>
    intro h
    have h12 : 12 < npAt pf c := by unfold npAt; omega
    have h1 := litNorm_litProd (r := q * q ^ wlen (a.word pw) * q) (n := q * 1 * q) (c := 1)
      (litNorm_litKron (r₁ := q * q ^ wlen (a.word pw)) (c₁ := q * 1) (r₂ := q) (c₂ := q)
        (litNorm_litKron (r₁ := q) (c₁ := q) (r₂ := q ^ wlen (a.word pw)) (c₂ := 1) (litNorm_litId q) (iha h))
        (litNorm_litId q)) (hP 12 h12)
    refine h1.mono ?_
    show _ ≤ leafEntryB q P BJ w (a.depth + 1)
    rw [leafEntryB]
    exact le_max_right _ _
  | smul _ _ _ => exact fun h => h.elim

/-- `leafLit_litNormAt` at the period of the procedure. -/
theorem leafLit_litNorm {c : SheetCode} {Jl : List (List NumC)} {pw : ℕ → Word Unit} {P BJ w : ℕ} (hJ : LitNorm BJ Jl) (h4 : 4 ≤ BJ)
    (hP : ∀ k < np c, LitNorm P (palState c k).2.2)
    (hpwl : ∀ k < np c + 1, wlen (pw k) = leafLen c k) (hpww : ∀ k < np c + 1, wlen (pw k) ≤ w) :
    ∀ e : LeafExpr, e.Plain → LitNorm (leafEntryB (qOf c) P BJ w e.depth) (leafLit c Jl pw e) :=
  leafLit_litNormAt codePeriod (c := c) (Jl := Jl) (pw := pw) (P := P) (BJ := BJ) (w := w) (hJ := hJ) (h4 := h4) (hP := hP) (hpwl := hpwl) (hpww := hpww)

/-- The size of a literal read from a function with bounded entries is at most `r (c (B + 1) + 1)`. -/
theorem tyNorm_litOfFn {r cc B : ℕ} {f : ℕ → ℕ → NumC} (hf : ∀ i < r, ∀ j < cc, numNorm (f i j) ≤ B) :
    tyNorm (.list (.list Prog.numT)) (litOfFn r cc f) ≤ r * (cc * (B + 1) + 1) := by
  show (((List.range r).map fun i => (List.range cc).map (f i)).map
    fun y => tyNorm (.list Prog.numT) y + 1).sum ≤ _
  rw [List.map_map]
  refine (List.sum_le_length_nsmul _ (cc * (B + 1) + 1) ?_).trans (by simp)
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  have hi' := List.mem_range.1 hi
  show (((List.range cc).map (f i)).map fun y => numNorm y + 1).sum + 1 ≤ _
  rw [List.map_map]
  refine Nat.add_le_add_right ((List.sum_le_length_nsmul _ (B + 1) ?_).trans (by simp)) 1
  intro y hy
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
  exact Nat.add_le_add_right (hf i hi' j (List.mem_range.1 hj)) 1

/-- The size of a literal with entries bounded by `B` is at most `r (c (B + 1) + 1)`. -/
theorem tyNorm_litOfFn_of_litNorm {r cc B : ℕ} {f : ℕ → ℕ → NumC} (h : LitNorm B (litOfFn r cc f)) :
    tyNorm (.list (.list Prog.numT)) (litOfFn r cc f) ≤ r * (cc * (B + 1) + 1) :=
  tyNorm_litOfFn fun i hi j hj => by
    have := h i j
    rwa [lnum_litOfFn _ hi hj] at this

/-- **The size of the literal of a plain leaf expression** is at most its number of entries times the entry bound
plus two. -/
theorem tyNorm_leafLitAt {B : ℕ} (hpwl : ∀ k < npAt pf c + 1, wlen (pw k) = leafLenAt pf c k) :
    ∀ e : LeafExpr, e.Plain → LitNorm B (leafLitAt pf c Jl pw e) →
      tyNorm (.list (.list Prog.numT)) (leafLitAt pf c Jl pw e) ≤ q ^ wlen (e.word pw) * (B + 2)
  | .unit, _, hn => by
    refine (tyNorm_litOfFn_of_litNorm hn).trans (le_of_eq ?_)
    show 1 * (1 * (B + 1) + 1) = q ^ 0 * (B + 2)
    ring
  | .pal k, _, hn => by
    by_cases hk : k < npAt pf c
    · have hr : SymPlGH.Decision.Diagram.wsize (sz1 q) (carW (palW k)) = q ^ wlen ((LeafExpr.pal k).word pw) := by
        show _ = q ^ wlen (pw k)
        rw [hpwl k (Nat.lt_succ_of_lt hk), leafLen_ltAt pf hk]
        exact wsize_carW_wT _ _
      rw [leafLitAt, ite_eq_left hk, encValLitAt] at hn ⊢
      refine (tyNorm_litOfFn_of_litNorm hn).trans (le_of_eq ?_)
      rw [hr]
      ring
    · by_cases hk' : k = npAt pf c
      · subst hk'
        rw [leafLitAt, ite_eq_right hk, ite_eq_left (rfl : npAt pf c = npAt pf c), capXLitAt] at hn ⊢
        refine (tyNorm_litOfFn_of_litNorm hn).trans (le_of_eq ?_)
        show q ^ (4 + 0) * (q ^ 0 * (B + 1) + 1) = q ^ wlen (pw (npAt pf c)) * (B + 2)
        rw [hpwl (npAt pf c) (Nat.lt_succ_self _), leafLen_npAt]
        ring
      · rw [leafLitAt, ite_eq_right hk, ite_eq_right hk']
        exact Nat.zero_le _
  | .join a b, _, hn => by
    refine (tyNorm_litOfFn_of_litNorm hn).trans (le_of_eq ?_)
    show q ^ wlen (a.word pw) * q ^ wlen (b.word pw) * (1 * 1 * (B + 1) + 1) =
      q ^ (wlen (a.word pw) + wlen (b.word pw)) * (B + 2)
    rw [pow_add]
    ring
  | .bend a, _, hn => by
    refine (tyNorm_litOfFn_of_litNorm hn).trans (le_of_eq ?_)
    show q * q ^ wlen (a.word pw) * q * (1 * (B + 1) + 1) = q ^ (1 + wlen (a.word pw) + 1) * (B + 2)
    rw [pow_succ, pow_add, pow_one]
    ring
  | .smul _ _, h, _ => h.elim

/-- `tyNorm_leafLitAt` at the period of the procedure. -/
theorem tyNorm_leafLit {c : SheetCode} {Jl : List (List NumC)} {pw : ℕ → Word Unit} {B : ℕ} (hpwl : ∀ k < np c + 1, wlen (pw k) = leafLen c k) :
    ∀ e : LeafExpr, e.Plain → LitNorm B (leafLit c Jl pw e) →
      tyNorm (.list (.list Prog.numT)) (leafLit c Jl pw e) ≤ (qOf c) ^ wlen (e.word pw) * (B + 2) :=
  tyNorm_leafLitAt codePeriod (c := c) (Jl := Jl) (pw := pw) (B := B) (hpwl := hpwl)

end LeafBound

/-! ### The size bound at a code -/

section Code

open SymPlGH.Decision.Bounded

/-- Every entry of a literal has size at most the size of the literal plus three. -/
theorem numNorm_lnum_le (A : List (List NumC)) (i j : ℕ) :
    numNorm (Shape.lnum A i j) ≤ tyNorm (.list (.list Prog.numT)) A + 3 := by
  have hrow : tyNorm (.list Prog.numT) (A.getD i []) ≤ tyNorm (.list (.list Prog.numT)) A := by
    by_cases hi : i < A.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact (Nat.le_succ _).trans (List.le_sum_of_mem (List.mem_map.2 ⟨A[i], List.getElem_mem hi, rfl⟩))
    · rw [List.getD_eq_default _ _ (by omega)]
      exact Nat.zero_le _
  unfold Shape.lnum
  by_cases hj : j < (A.getD i []).length
  · rw [List.getD_eq_getElem _ _ hj]
    have h1 : numNorm (A.getD i [])[j] + 1 ≤ tyNorm (.list Prog.numT) (A.getD i []) :=
      List.le_sum_of_mem (List.mem_map.2 ⟨_, List.getElem_mem hj, rfl⟩)
    omega
  · rw [List.getD_eq_default _ _ (by omega)]
    show numNorm zeroN ≤ _
    rw [numNorm_zeroN]
    omega

/-- Every literal has entries bounded by its size plus four. -/
theorem litNorm_of_tyNorm (A : List (List NumC)) : LitNorm (tyNorm (.list (.list Prog.numT)) A + 4) A :=
  fun i j => (numNorm_lnum_le A i j).trans (by omega)

/-- **The bound of the palette entries of a code**: three more than the total size of its palette literals. -/
def palNormBAt (c : SheetCode) : ℕ := ((ordPalAt pf c).map fun x => tyNorm (.list (.list Prog.numT)) x.2.2).sum + 3

/-- `palNormBAt` at the period of the procedure. -/
abbrev palNormB := @palNormBAt codePeriod

/-- The entries of every palette state are within the palette bound. -/
theorem litNorm_palStateAt (c : SheetCode) {k : ℕ} (hk : k < npAt pf c) : LitNorm (palNormBAt pf c) (palStateAt pf c k).2.2 := by
  have hmem : tyNorm (.list (.list Prog.numT)) (palStateAt pf c k).2.2 ∈
      (ordPalAt pf c).map fun x => tyNorm (.list (.list Prog.numT)) x.2.2 :=
    List.mem_map.2 ⟨palStateAt pf c k, List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩, rfl⟩
  exact fun i j => (numNorm_lnum_le _ i j).trans (Nat.add_le_add_right (List.le_sum_of_mem hmem) 3)

/-- `litNorm_palStateAt` at the period of the procedure. -/
theorem litNorm_palState (c : SheetCode) {k : ℕ} (hk : k < np c) : LitNorm (palNormB c) (palState c k).2.2 :=
  litNorm_palStateAt codePeriod (c := c) (k := k) (hk := hk)

/-- **The size bound of the literal leaves** at a code, a size `nJ` of the literal of `J`, a depth bound `D` and a
length bound `w` of the palette words: `(q + 1)^(2^D w) (leafEntryB q P (nJ + 4) w D + 2)`. -/
def leafLitLTAt (c : SheetCode) (nJ D w : ℕ) : ℕ :=
  (qOfAt pf c + 1) ^ (2 ^ D * w) * (leafEntryB (qOfAt pf c) (palNormBAt pf c) (nJ + 4) w D + 2)

/-- `leafLitLTAt` at the period of the procedure. -/
abbrev leafLitLT := @leafLitLTAt codePeriod

/-- The leaf entry bound is an iteration of its step function. -/
theorem leafEntryB_eq_iterate (q P BJ w : ℕ) : ∀ d, leafEntryB q P BJ w d =
    (fun E => max (E ^ 2) (3 * (4 * E * 4 * P) ^ (q * 1 * q)))^[d]
      (max 4 (max (3 * (BJ ^ (w + 1) * P) ^ ((q + 1) ^ w)) (capXB q P BJ)))
  | 0 => rfl
  | d + 1 => by rw [leafEntryB, leafEntryB_eq_iterate q P BJ w d, Function.iterate_succ_apply']

/-- The nesting bound is an iteration of its step function. -/
theorem nestB_eq_iterate (q P : ℕ) : ∀ m, nestB q P m = (fun N => 3 * (4 * N * 4 * P) ^ (q ^ (1 + 0 + 1)))^[m] 4
  | 0 => rfl
  | m + 1 => by rw [nestB, nestB_eq_iterate q P m, Function.iterate_succ_apply']

/-- `capXB` is primitive recursive as a function of the tuple of its arguments. -/
theorem capXB_primrec : Primrec fun x : ℕ × ℕ × ℕ => capXB x.1 x.2.1 x.2.2 := by
  have hq : Primrec fun x : ℕ × ℕ × ℕ => x.1 := Primrec.fst
  have hP : Primrec fun x : ℕ × ℕ × ℕ => x.2.1 := Primrec.fst.comp Primrec.snd
  have hB : Primrec fun x : ℕ × ℕ × ℕ => x.2.2 := Primrec.snd.comp Primrec.snd
  have pow := natPow_primrec
  have mul := Primrec.nat_mul
  have hstep : Primrec₂ fun (x : ℕ × ℕ × ℕ) (N : ℕ) => 3 * (4 * N * 4 * x.2.1) ^ (x.1 ^ (1 + 0 + 1)) :=
    mul.comp₂ (Primrec₂.const 3) (pow.comp₂ (mul.comp₂ (mul.comp₂ (mul.comp₂ (Primrec₂.const 4) Primrec₂.right)
      (Primrec₂.const 4)) (hP.comp₂ Primrec₂.left)) (pow.comp₂ (hq.comp₂ Primrec₂.left) (Primrec₂.const _)))
  have hN : Primrec fun x : ℕ × ℕ × ℕ => nestB x.1 x.2.1 4 :=
    (Primrec.nat_iterate (Primrec.const 4) (Primrec.const 4) hstep).of_eq fun x => (nestB_eq_iterate _ _ 4).symm
  have hE : Primrec fun x : ℕ × ℕ × ℕ => 3 * (x.2.2 ^ 3 * x.2.1) ^ (x.1 ^ 2) :=
    mul.comp (Primrec.const 3) (pow.comp (mul.comp (pow.comp hB (Primrec.const 3)) hP) (pow.comp hq (Primrec.const 2)))
  exact (mul.comp (Primrec.const 3) (pow.comp (mul.comp (mul.comp (Primrec.const 4) hE) hN)
    (pow.comp hq (Primrec.const (4 + 4))))).of_eq fun _ => rfl

/-- The function `palNormB` is computable. -/
theorem palNormB_computableAt : Computable (palNormBAt pf) := by
  have h1 : Primrec fun l : List (ℕ × ℕ × List (List NumC)) =>
      (l.map fun x => tyNorm (.list (.list Prog.numT)) x.2.2).sum + 3 :=
    Primrec.nat_add.comp ((Primrec.list_sum_of_add Primrec.nat_add).comp (Primrec.list_map Primrec.id
      ((tyNorm_primrec (.list (.list Prog.numT))).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂))
      (Primrec.const 3)
  exact h1.to_comp.comp (Prog.ordPal_computableAt pf)

/-- `leafEntryB` is primitive recursive as a function of the tuple of its arguments. -/
theorem leafEntryB_primrec :
    Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => leafEntryB x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have hq : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.1 := Primrec.fst
  have hP : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.1 := Primrec.fst.comp Primrec.snd
  have hB : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hw : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hd : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have pow := natPow_primrec
  have mul := Primrec.nat_mul
  have add := Primrec.nat_add
  have hE : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => 3 * (x.2.2.1 ^ (x.2.2.2.1 + 1) * x.2.1) ^ ((x.1 + 1) ^ x.2.2.2.1) :=
    mul.comp (Primrec.const 3) (pow.comp (mul.comp (pow.comp hB (add.comp hw (Primrec.const 1))) hP)
      (pow.comp (add.comp hq (Primrec.const 1)) hw))
  have hX : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => capXB x.1 x.2.1 x.2.2.1 :=
    (capXB_primrec.comp (Primrec.pair hq (Primrec.pair hP hB))).of_eq fun _ => rfl
  have hbase : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
      max 4 (max (3 * (x.2.2.1 ^ (x.2.2.2.1 + 1) * x.2.1) ^ ((x.1 + 1) ^ x.2.2.2.1)) (capXB x.1 x.2.1 x.2.2.1)) :=
    (Primrec.nat_max.comp (Primrec.const 4) (Primrec.nat_max.comp hE hX)).of_eq fun _ => rfl
  have hstep : Primrec₂ fun (x : ℕ × ℕ × ℕ × ℕ × ℕ) (E : ℕ) =>
      max (E ^ 2) (3 * (4 * E * 4 * x.2.1) ^ (x.1 * 1 * x.1)) :=
    Primrec.nat_max.comp₂ (pow.comp₂ Primrec₂.right (Primrec₂.const 2))
      (mul.comp₂ (Primrec₂.const 3) (pow.comp₂ (mul.comp₂ (mul.comp₂ (mul.comp₂ (Primrec₂.const 4) Primrec₂.right)
        (Primrec₂.const 4)) (hP.comp₂ Primrec₂.left)) (mul.comp₂ (mul.comp₂ (hq.comp₂ Primrec₂.left)
          (Primrec₂.const 1)) (hq.comp₂ Primrec₂.left))))
  exact (Primrec.nat_iterate hd hbase hstep).of_eq fun x => (leafEntryB_eq_iterate _ _ _ _ _).symm

/-- **The size bound of the literal leaves is computable** in the code, `nJ`, `D` and `w`. -/
theorem leafLitLT_computableAt :
    Computable fun x : SheetCode × ℕ × ℕ × ℕ => leafLitLTAt pf x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have hc : Computable fun x : SheetCode × ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hJ : Computable fun x : SheetCode × ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
  have hD : Computable fun x : SheetCode × ℕ × ℕ × ℕ => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hw : Computable fun x : SheetCode × ℕ × ℕ × ℕ => x.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hq := (qOf_computableAt pf).comp hc
  have pow := natPow_primrec.to_comp
  have mul := Primrec.nat_mul.to_comp
  have add := Primrec.nat_add.to_comp
  have hE : Computable fun x : SheetCode × ℕ × ℕ × ℕ =>
      leafEntryB (qOfAt pf x.1) (palNormBAt pf x.1) (x.2.1 + 4) x.2.2.2 x.2.2.1 :=
    leafEntryB_primrec.to_comp.comp (Computable.pair hq (Computable.pair ((palNormB_computableAt pf).comp hc)
      (Computable.pair (add.comp hJ (Computable.const 4)) (Computable.pair hw hD))))
  exact (mul.comp (pow.comp (add.comp hq (Computable.const 1)) (mul.comp (pow.comp (Computable.const 2) hD) hw))
    (add.comp hE (Computable.const 2))).of_eq fun _ => rfl

/-- `leafLitLT_computableAt` at the period of the procedure. -/
theorem leafLitLT_computable :
    Computable fun x : SheetCode × ℕ × ℕ × ℕ => leafLitLT x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  leafLitLT_computableAt codePeriod

end Code

/-! ### The literal table of the ordinary line -/

section Table

open CategoryTheory MonoidalCategory Module SymPlGH.Decision.Bounded
open SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Assembly SymPlGH.FiniteType
open SymPlGH.Evaluation.Ordinary (classLibrary)
open SymPlGH.Evaluation.Ordinary.Palette (LibRep)

/-- The product of the scales of the leaves of a row. -/
def rowLeafScale (σ : ℕ → ℂ) : ORow → ℂ
  | .empty => 1
  | .join a b => σ a * σ b
  | .bend a => σ a
  | .pal _ => 1
  | .capX => 1

/-- **Scaling the leaves scales the rows** by the inverse product of the scales of their leaves. -/
theorem rowVal_inv_smulAt (c : SheetCode) (Lv : List ℝ) (J : FM) (σ : ℕ → ℂ) (len : ℕ → ℕ) (u : ℕ → FM) :
    ∀ r : ORow, rowValAt pf c Lv J len (fun a => (σ a)⁻¹ • u a) r = (rowLeafScale σ r)⁻¹ • rowValAt pf c Lv J len u r
  | .empty => by simp [rowValAt, rowLeafScale]
  | .join a b => by
    simp only [rowValAt, rowLeafScale]
    rw [fkron_smul_left, fkron_smul_right, smul_smul, mul_inv]
  | .bend a => by
    simp only [rowValAt, rowLeafScale]
    rw [fkron_smul_right, fkron_smul_left, fmul_smul_left]
  | .pal k => by simp [rowValAt, rowLeafScale]
  | .capX => by simp [rowValAt, rowLeafScale]

/-- `rowVal_inv_smulAt` at the period of the procedure. -/
theorem rowVal_inv_smul (c : SheetCode) (Lv : List ℝ) (J : FM) (σ : ℕ → ℂ) (len : ℕ → ℕ) (u : ℕ → FM) :
    ∀ r : ORow, rowVal c Lv J len (fun a => (σ a)⁻¹ • u a) r = (rowLeafScale σ r)⁻¹ • rowVal c Lv J len u r :=
  rowVal_inv_smulAt codePeriod (c := c) (Lv := Lv) (J := J) (σ := σ) (len := len) (u := u)

/-- A row over `nl` leaves depends only on the values of its leaves. -/
theorem rowVal_congrAt (c : SheetCode) (Lv : List ℝ) (J : FM) {nl : ℕ} {len : ℕ → ℕ} {u v : ℕ → FM}
    (h : ∀ a < nl, u a = v a) {r : ORow} (hr : r ∈ oRowsAt pf c nl) : rowValAt pf c Lv J len u r = rowValAt pf c Lv J len v r := by
  cases r with
  | empty => rfl
  | join a b =>
    obtain ⟨ha, hb⟩ := mem_oRows_joinAt pf hr
    simp only [rowValAt, h a ha, h b hb]
  | bend a => simp only [rowValAt, h a (mem_oRows_bendAt pf hr)]
  | pal k => rfl
  | capX => rfl

/-- `rowVal_congrAt` at the period of the procedure. -/
theorem rowVal_congr (c : SheetCode) (Lv : List ℝ) (J : FM) {nl : ℕ} {len : ℕ → ℕ} {u v : ℕ → FM}
    (h : ∀ a < nl, u a = v a) {r : ORow} (hr : r ∈ oRows c nl) : rowVal c Lv J len u r = rowVal c Lv J len v r :=
  rowVal_congrAt codePeriod (c := c) (Lv := Lv) (J := J) (nl := nl) (len := len) (u := u) (v := v) (h := h) (r := r) (hr := hr)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
  (frt : OrdinaryFRT M) (c : SheetCode) (Lv : List ℝ) (J : FM) (pw : ℕ → Word Unit)
  (pv : ∀ k, Word.Mat (scalarAlphabet L.order).dim .empty (pw k))
  (cup : Word.Mat (scalarAlphabet L.order).dim .empty (.tensor (.letter ()) (.letter ())))
  (ev : Fin ((scalarAlphabet L.order).dim ()) ≃ Fin (qOfAt pf c))

/-- **The literal table of the ordinary line** (Theorem 43.4): with `J = s · Jl` for a literal `Jl`
good at `Lv`, the row table of the line read with literal leaves, each leaf the literal of a leaf expression scaled by
`s` to minus its number of letters `X` and by `s̄` to minus its number of conjugated letters `X`; at most
`2 · 3^(b (q²)²)` leaves of length at most `2^D w` and literal size at most `leafLitLT c (size of Jl) D w`, the
coefficients multiples of flat matrices of maps natural for the aggregate detector. -/
theorem exists_ordLitTableAt [CharZero K] [FiniteDimensional ℚ K]
    (hJb : Boxed (qOfAt pf c * qOfAt pf c) (qOfAt pf c) J)
    (hJi : fmul (qOfAt pf c) (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (fadj (qOfAt pf c * qOfAt pf c) (qOfAt pf c) J) J = fid (qOfAt pf c))
    {s : ℂ} (hs : s ≠ 0) {Jl : List (List NumC)} (hJl : J = s • litVal Lv (qOfAt pf c * qOfAt pf c) (qOfAt pf c) Jl)
    (hJg : LitGood Lv (qOfAt pf c * qOfAt pf c) (qOfAt pf c) Jl)
    (hpal : ∀ x ∈ ordPalAt pf c, ∀ i < x.1, ∀ j < x.2.1, NumC.Good (envOf Lv) (Shape.lnum x.2.2 i j))
    (hpvl : ∀ k, matE (treeNum ev (pw k)) finOneEquiv.symm (pv k) = leafPrimAt pf c Lv J k)
    (hcupl : matE (treeNum ev (.tensor (.letter ()) (.letter ()))) finOneEquiv.symm cup = palValAt pf c Lv 12)
    (hpv : ∀ k, LibRep (classLibrary L) (X := .empty) (Y := pw k) (pv k))
    (hcup : LibRep (classLibrary L) (X := .empty) (Y := .tensor (.letter ()) (.letter ())) cup)
    (hpwl : ∀ k < npAt pf c + 1, wlen (pw k) = leafLenAt pf c k)
    {w : ℕ} (hw : 2 ≤ w) (hpww : ∀ k < npAt pf c + 1, wlen (pw k) ≤ w)
    {D : ℕ} (hD : 2 * 3 ^ (finrank ℚ K * (L.order ^ 2) ^ 2) ≤ D) :
    ∃ T : OrdLitTableAt pf c Lv, T.J = J ∧ T.nl ≤ 2 * 3 ^ (finrank ℚ K * (L.order ^ 2) ^ 2) ∧
      (∀ b < T.nl, T.len b ≤ 2 ^ D * w) ∧
      (∀ b < T.nl, tyNorm (.list (.list Prog.numT)) (T.lit b) ≤
        leafLitLTAt pf c (tyNorm (.list (.list Prog.numT)) Jl) D w) ∧
      (∀ b < T.nl, ∃ (e : LeafExpr) (μ : ℂ), μ ≠ 0 ∧ T.len b = wlen (e.word pw) ∧
        leafValAt pf c Lv (T.len b) (T.lit b) = μ • ordLeafValAt pf c Lv J pw e) ∧
      ∀ r ∈ oRowsAt pf c T.nl, ∃ (X Y : Word Unit) (B : (⟨X⟩ : BalObj (scalarLetter L.order)) ⟶ ⟨Y⟩) (μ : ℂ),
        wlen X = T.len (T.leaf r) ∧ wlen Y = rowLen T.len r ∧ (liftAggDetector L hdiag scale frt).Natural B ∧
          T.coef r = μ • matE (treeNum ev Y) (treeNum ev X) (sflat B) := by
  obtain ⟨nl, e, leaf, coef, hnl, he, hrows⟩ := exists_ordRowTableAt pf L hdiag scale frt c Lv J pw pv cup ev hpvl hcupl
    hpv hcup hpwl hw hpww
  set J₀ := litVal Lv (qOfAt pf c * qOfAt pf c) (qOfAt pf c) Jl
  set σ : ℕ → ℂ := fun a => s ^ leafXAt pf c (e a) * star s ^ leafXcAt pf c (e a)
  have hσ0 : ∀ a, σ a ≠ 0 := fun a => mul_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ (star_ne_zero.2 hs))
  have hlit : ∀ b < nl, LitGood Lv (qOfAt pf c ^ wlen ((e b).word pw)) 1 (leafLitAt pf c Jl pw (e b)) ∧
      leafValAt pf c Lv (wlen ((e b).word pw)) (leafLitAt pf c Jl pw (e b)) = (σ b)⁻¹ • ordLeafValAt pf c Lv J pw (e b) := by
    intro b hb
    obtain ⟨hg, hv⟩ := leafLit_specAt pf hJg hpal hpwl (e b) (he b hb).1
    refine ⟨hg, ?_⟩
    rw [leafValAt, hv, hJl, ordLeafVal_smulJAt pf c pw Lv s J₀ (e b) (he b hb).1, smul_smul, inv_mul_cancel₀ (hσ0 b),
      one_smul]
  let T : OrdLitTableAt pf c Lv :=
    { J := J
      nl := nl
      len := fun a => wlen ((e a).word pw)
      lit := fun a => leafLitAt pf c Jl pw (e a)
      leaf := leaf
      coef := fun r => (σ (leaf r) * (rowLeafScale σ r)⁻¹) • coef r
      J_boxed := hJb
      J_iso := hJi
      lit_good := fun a ha i hi j hj => (hlit a ha).1 i hi j hj
      leaf_lt := fun r hr => (hrows r hr).1
      coef_boxed := fun r hr => (hrows r hr).2.2.1.smul _
      row_eq := fun r hr => by
        obtain ⟨hlt, hval, -, -⟩ := hrows r hr
        rw [rowVal_congrAt pf c Lv J (fun a ha => (hlit a ha).2) hr, rowVal_inv_smulAt, hval, (hlit _ hlt).2, fmul_smul_left,
          fmul_smul_right, smul_smul]
        first | refine congrArg (fun t => t • _) ?_ | congr 1
        rw [mul_comm (σ (leaf r)), mul_assoc, mul_inv_cancel₀ (hσ0 _), mul_one] }
  refine ⟨T, rfl, hnl, fun b hb => ?_, fun b hb => ?_, fun b hb => ⟨e b, (σ b)⁻¹, inv_ne_zero (hσ0 b), rfl,
    (hlit b hb).2⟩, fun r hr => ?_⟩
  · exact (he b hb).2.2.trans (Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num) hD))
  · have hn := leafLit_litNormAt pf (c := c) (Jl := Jl) (pw := pw) (litNorm_of_tyNorm Jl) (by omega)
      (fun k hk => litNorm_palStateAt pf c hk) hpwl hpww (e b) (he b hb).1
    refine (tyNorm_leafLitAt pf hpwl (e b) (he b hb).1 hn).trans ?_
    refine Nat.mul_le_mul ?_ (Nat.add_le_add_right (leafEntryB_mono _ _ _ _ ((he b hb).2.1.trans hD)) 2)
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
      ((he b hb).2.2.trans (Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num) hD))))
  · obtain ⟨-, -, -, X, Y, B, hX, hY, hB, hC⟩ := hrows r hr
    exact ⟨X, Y, B, σ (leaf r) * (rowLeafScale σ r)⁻¹, hX, hY, hB, by rw [← hC]⟩

end Table

end SymPlGH.Decision.Compile.Bal.OrdPal
