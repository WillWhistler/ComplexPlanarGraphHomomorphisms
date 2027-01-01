module

public import SymPlGH.Problem.Binary.BinaryClassifiedForms
public import SymPlGH.Problem.BooleanCSPProductTypeSemantics

/-!
# Mixed-weight symmetric product-type signatures

The product-type definition in Cai–Fu–Guo–Williams Definition 2.6 is a
product of unary factors and equality or disequality factors. A nonzero
mixed-weight layer of a symmetric signature contains assignments with
either parity on any distinct pair of ports. Consequently every binary
factor in such a presentation is a self-equality, and the table is a
product of nonzero unary coordinates. The proportional-unary argument then gives the symmetric product-type
normal form in arity at least three, including zero and isolated support
cases.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement
open Classical

private def assignmentOfSupport {n : ℕ} (s : Finset (Fin n)) : Fin n → Fin 2 :=
  fun i => if i ∈ s then 1 else 0

private theorem assignmentOfSupport_weight {n : ℕ} (s : Finset (Fin n)) :
    binaryOneCount (assignmentOfSupport s) = s.card := by
  classical
  rw [← binaryOneSupport_card]
  have hs : binaryOneSupport (assignmentOfSupport s) = s := by
    ext i
    simp [binaryOneSupport, assignmentOfSupport]
  rw [hs]

/-- For arity at least three and a mixed Hamming weight, there are words of that weight agreeing at
    two given positions and words disagreeing there. -/
theorem binary_mixed_weight_pair_variation
    (n k : ℕ) (hn : 3 ≤ n) (hkpos : 0 < k) (hklt : k < n)
    (i j : Fin n) (hij : i ≠ j) :
    (∃ x : Fin n → Fin 2,
      binaryOneCount x = k ∧ x i = x j) ∧
    (∃ x : Fin n → Fin 2,
      binaryOneCount x = k ∧ x i ≠ x j) := by
  classical
  let rest := ((Finset.univ : Finset (Fin n)).erase i).erase j
  have hjmem : j ∈ (Finset.univ : Finset (Fin n)).erase i := by
    simp [hij.symm]
  have hrestcard : rest.card = n - 2 := by
    simp [rest, Finset.card_erase_of_mem, hjmem]
    omega
  have hinot : i ∉ rest := by simp [rest]
  have hjnot : j ∉ rest := by simp [rest]
  have hunequalbound : k - 1 ≤ rest.card := by omega
  obtain ⟨u, husub, hucard⟩ := Finset.exists_subset_card_eq hunequalbound
  have huinot : i ∉ u := fun h => hinot (husub h)
  have hujnot : j ∉ u := fun h => hjnot (husub h)
  have hunequal : ∃ x : Fin n → Fin 2,
      binaryOneCount x = k ∧ x i ≠ x j := by
    refine ⟨assignmentOfSupport (insert i u), ?_, ?_⟩
    · rw [assignmentOfSupport_weight, Finset.card_insert_of_notMem huinot,
        hucard]
      omega
    · simp [assignmentOfSupport, hujnot, hij.symm]
  refine ⟨?_, hunequal⟩
  by_cases hkcase : k ≤ n - 2
  · obtain ⟨v, hvsub, hvcard⟩ := Finset.exists_subset_card_eq
      (show k ≤ rest.card by omega)
    have hvinot : i ∉ v := fun h => hinot (hvsub h)
    have hvjnot : j ∉ v := fun h => hjnot (hvsub h)
    refine ⟨assignmentOfSupport v, ?_, ?_⟩
    · rw [assignmentOfSupport_weight, hvcard]
    · simp [assignmentOfSupport, hvinot, hvjnot]
  · have hk2 : 2 ≤ k := by omega
    obtain ⟨v, hvsub, hvcard⟩ := Finset.exists_subset_card_eq
      (show k - 2 ≤ rest.card by omega)
    have hvinot : i ∉ v := fun h => hinot (hvsub h)
    have hvjnot : j ∉ v := fun h => hjnot (hvsub h)
    refine ⟨assignmentOfSupport (insert i (insert j v)), ?_, ?_⟩
    · rw [assignmentOfSupport_weight]
      simp [Finset.card_insert_of_notMem, hvinot, hvjnot, hvcard, hij]
      omega
    · simp [assignmentOfSupport, hij.symm]


/-- A mixed Hamming layer contains words with either value at each
specified port. -/
theorem binary_mixed_weight_port_values
    (n k : ℕ) (hkpos : 0 < k) (hklt : k < n) (i : Fin n) :
    (∃ x : Fin n → Fin 2,
      binaryOneCount x = k ∧ x i = 0) ∧
    (∃ x : Fin n → Fin 2,
      binaryOneCount x = k ∧ x i = 1) := by
  classical
  let rest := (Finset.univ : Finset (Fin n)).erase i
  have hrestcard : rest.card = n - 1 := by
    simp [rest, Finset.card_erase_of_mem]
  have hinot : i ∉ rest := by simp [rest]
  obtain ⟨s0, hs0sub, hs0card⟩ := Finset.exists_subset_card_eq
    (show k ≤ rest.card by omega)
  obtain ⟨s1, hs1sub, hs1card⟩ := Finset.exists_subset_card_eq
    (show k - 1 ≤ rest.card by omega)
  have hi0 : i ∉ s0 := fun h => hinot (hs0sub h)
  have hi1 : i ∉ s1 := fun h => hinot (hs1sub h)
  constructor
  · refine ⟨assignmentOfSupport s0, ?_, ?_⟩
    · rw [assignmentOfSupport_weight, hs0card]
    · simp [assignmentOfSupport, hi0]
  · refine ⟨assignmentOfSupport (insert i s1), ?_, ?_⟩
    · rw [assignmentOfSupport_weight, Finset.card_insert_of_notMem hi1,
        hs1card]
      omega
    · simp [assignmentOfSupport]

open SymPlGH.Statement
open SymPlGH.Problem.CSP

/-- For a symmetric product-type signature with support at a mixed weight, every product relation
    is a trivial equality. -/
theorem symmetricProductType_mixedWeight_relationsTrivial
    {K : Type} [Field K]
    (f : Statement.Signature K 2) (hsym : IsBinarySymmetric f)
    (scalar : K) (unary : Fin f.arity → Fin 2 → K)
    (relations : List (BooleanPortParity f.arity))
    (hfactor : ∀ x : Fin f.arity → Fin 2,
      f.table x = scalar * (∏ port, unary port (x port)) *
        (if ∀ relation ∈ relations, relation.Holds x then 1 else 0))
    (hn : 3 ≤ f.arity) (k : ℕ) (hkpos : 0 < k) (hklt : k < f.arity)
    (x0 : Fin f.arity → Fin 2)
    (hx0 : binaryOneCount x0 = k) (hnonzero : f.table x0 ≠ 0) :
    ∀ relation ∈ relations,
      relation.left = relation.right ∧ relation.unequal = false := by
  classical
  have hvalue : ∀ x : Fin f.arity → Fin 2,
      binaryOneCount x = k → f.table x ≠ 0 := by
    intro x hx
    rw [hsym x x0 (hx.trans hx0.symm)]
    exact hnonzero
  have hall : ∀ (x : Fin f.arity → Fin 2), binaryOneCount x = k →
      ∀ relation ∈ relations, relation.Holds x := by
    intro x hx
    by_contra h
    have hzero : f.table x = 0 := by
      rw [hfactor x, ite_eq_right h]
      ring
    exact hvalue x hx hzero
  intro relation hr
  by_cases hports : relation.left = relation.right
  · constructor
    · exact hports
    · cases hbool : relation.unequal with
      | false => rfl
      | true =>
          have h := hall x0 hx0 relation hr
          simp [BooleanPortParity.Holds, hbool, hports] at h
  · obtain ⟨⟨xe, hxe, he⟩, ⟨xu, hxu, hu⟩⟩ :=
      binary_mixed_weight_pair_variation f.arity k hn hkpos hklt
        relation.left relation.right hports
    cases hbool : relation.unequal with
    | false =>
        have heq : xu relation.left = xu relation.right := by
          simpa [BooleanPortParity.Holds, hbool] using
            (hall xu hxu relation hr)
        exact (hu heq).elim
    | true =>
        have hne : xe relation.left ≠ xe relation.right := by
          simpa [BooleanPortParity.Holds, hbool] using
            (hall xe hxe relation hr)
        exact (hne he).elim


/-- At a nonzero mixed Hamming layer, every parity factor in a symmetric
product-type representation is a tautological self-equality. The full
table therefore equals its unary product on all assignments. -/
theorem symmetricProductType_mixedWeight_eqUnaryProduct
    {K : Type} [Field K]
    (f : Statement.Signature K 2) (hsym : IsBinarySymmetric f)
    (scalar : K) (unary : Fin f.arity → Fin 2 → K)
    (relations : List (BooleanPortParity f.arity))
    (hfactor : ∀ x : Fin f.arity → Fin 2,
      f.table x = scalar * (∏ port, unary port (x port)) *
        (if ∀ relation ∈ relations, relation.Holds x then 1 else 0))
    (hn : 3 ≤ f.arity) (k : ℕ) (hkpos : 0 < k) (hklt : k < f.arity)
    (x0 : Fin f.arity → Fin 2)
    (hx0 : binaryOneCount x0 = k) (hnonzero : f.table x0 ≠ 0) :
    ∀ x : Fin f.arity → Fin 2,
      f.table x = scalar * ∏ port, unary port (x port) := by
  classical
  have htriv := symmetricProductType_mixedWeight_relationsTrivial
    f hsym scalar unary relations hfactor hn k hkpos hklt x0 hx0 hnonzero
  intro x
  have hholds : ∀ relation ∈ relations, relation.Holds x := by
    intro relation hr
    obtain ⟨hports, hbool⟩ := htriv relation hr
    simp [BooleanPortParity.Holds, hports, hbool]
  rw [hfactor x, ite_eq_left hholds]
  ring


/-- Every unary coordinate in a product representation is nonzero if
the symmetric signature is nonzero on a mixed Hamming layer. -/
theorem symmetricProductType_mixedWeight_unary_ne_zero
    {K : Type} [Field K]
    (f : Statement.Signature K 2) (hsym : IsBinarySymmetric f)
    (scalar : K) (unary : Fin f.arity → Fin 2 → K)
    (relations : List (BooleanPortParity f.arity))
    (hfactor : ∀ x : Fin f.arity → Fin 2,
      f.table x = scalar * (∏ port, unary port (x port)) *
        (if ∀ relation ∈ relations, relation.Holds x then 1 else 0))
    (hn : 3 ≤ f.arity) (k : ℕ) (hkpos : 0 < k) (hklt : k < f.arity)
    (x0 : Fin f.arity → Fin 2)
    (hx0 : binaryOneCount x0 = k) (hnonzero : f.table x0 ≠ 0) :
    ∀ i : Fin f.arity, ∀ b : Fin 2, unary i b ≠ 0 := by
  classical
  have hvalue : ∀ x : Fin f.arity → Fin 2,
      binaryOneCount x = k → f.table x ≠ 0 := by
    intro x hx
    rw [hsym x x0 (hx.trans hx0.symm)]
    exact hnonzero
  have hproduct := symmetricProductType_mixedWeight_eqUnaryProduct
    f hsym scalar unary relations hfactor hn k hkpos hklt x0 hx0 hnonzero
  intro i b
  obtain ⟨⟨xa, hxa, ha⟩, ⟨xb, hxb, hb⟩⟩ :=
    binary_mixed_weight_port_values f.arity k hkpos hklt i
  fin_cases b
  · intro hz
    have hprodzero : (∏ port : Fin f.arity, unary port (xa port)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simpa [ha] using hz
    have hzero : f.table xa = 0 := by
      rw [hproduct xa, hprodzero, mul_zero]
    exact hvalue xa hxa hzero
  · intro hz
    have hprodzero : (∏ port : Fin f.arity, unary port (xb port)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simpa [hb] using hz
    have hzero : f.table xb = 0 := by
      rw [hproduct xb, hprodzero, mul_zero]
    exact hvalue xb hxb hzero

private theorem unaryProduct_singleton_ratio
    {K : Type} [Field K] {n : ℕ}
    (unary : Fin n → Fin 2 → K)
    (hu0 : ∀ i : Fin n, unary i 0 ≠ 0)
    (i : Fin n) :
    (∏ j : Fin n, unary j (assignmentOfSupport {i} j)) =
      (∏ j : Fin n, unary j 0) * (unary i 1 / unary i 0) := by
  classical
  have hpoint : ∀ j : Fin n,
      unary j (assignmentOfSupport {i} j) =
        unary j 0 * (if j = i then unary j 1 / unary j 0 else 1) := by
    intro j
    by_cases hji : j = i
    · subst j
      simp [assignmentOfSupport]
      field_simp [hu0 i]
    · simp [assignmentOfSupport, hji]
  calc
    (∏ j : Fin n, unary j (assignmentOfSupport {i} j)) =
      ∏ j : Fin n,
        unary j 0 * (if j = i then unary j 1 / unary j 0 else 1) := by
        apply Finset.prod_congr rfl
        intro j _
        exact hpoint j
    _ = (∏ j : Fin n, unary j 0) *
        (∏ j : Fin n,
          if j = i then unary j 1 / unary j 0 else 1) := by
        rw [Finset.prod_mul_distrib]
    _ = (∏ j : Fin n, unary j 0) * (unary i 1 / unary i 0) := by
        simp


private theorem symmetricUnaryProduct_ratio_constant
    {K : Type} [Field K]
    (f : Statement.Signature K 2) (hn : 0 < f.arity)
    (hsym : IsBinarySymmetric f)
    (scalar : K) (unary : Fin f.arity → Fin 2 → K)
    (hscalar : scalar ≠ 0)
    (hu0 : ∀ i : Fin f.arity, unary i 0 ≠ 0)
    (hproduct : ∀ x : Fin f.arity → Fin 2,
      f.table x = scalar * ∏ j, unary j (x j)) :
    ∃ r : K, ∀ i : Fin f.arity, unary i 1 / unary i 0 = r := by
  classical
  let base : Fin f.arity := ⟨0, hn⟩
  refine ⟨unary base 1 / unary base 0, ?_⟩
  intro i
  have hprod0 : (∏ j : Fin f.arity, unary j 0) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact hu0 j
  have hbase : scalar * (∏ j : Fin f.arity, unary j 0) ≠ 0 :=
    mul_ne_zero hscalar hprod0
  have hweight (j : Fin f.arity) :
      binaryOneCount (assignmentOfSupport {j}) = 1 := by
    rw [assignmentOfSupport_weight]
    simp
  have hsym' : f.table (assignmentOfSupport {i}) =
      f.table (assignmentOfSupport {base}) := by
    apply hsym
    rw [hweight, hweight]
  rw [hproduct (assignmentOfSupport {i}),
      hproduct (assignmentOfSupport {base}),
      unaryProduct_singleton_ratio unary hu0 i,
      unaryProduct_singleton_ratio unary hu0 base] at hsym'
  apply (mul_left_cancel₀ hbase)
  simpa only [mul_assoc] using hsym'


/-- A symmetric product table with nonzero zero-colour factors has one geometric ratio. -/
theorem symmetricUnaryProduct_eq_geometric
    {K : Type} [Field K]
    (f : Statement.Signature K 2) (hn : 0 < f.arity)
    (hsym : IsBinarySymmetric f)
    (scalar : K) (unary : Fin f.arity → Fin 2 → K)
    (hscalar : scalar ≠ 0)
    (hu0 : ∀ i : Fin f.arity, unary i 0 ≠ 0)
    (hproduct : ∀ x : Fin f.arity → Fin 2,
      f.table x = scalar * ∏ j, unary j (x j)) :
    ∃ r : K, ∀ x : Fin f.arity → Fin 2,
      f.table x =
        (scalar * ∏ j : Fin f.arity, unary j 0) *
          r ^ binaryOneCount x := by
  classical
  obtain ⟨r, hr⟩ := symmetricUnaryProduct_ratio_constant
    f hn hsym scalar unary hscalar hu0 hproduct
  refine ⟨r, ?_⟩
  intro x
  have hpoint (j : Fin f.arity) :
      unary j (x j) =
        unary j 0 * (if x j = 1 then r else 1) := by
    by_cases hj : x j = 1
    · rw [hj, ite_eq_left rfl]
      calc
        unary j 1 = unary j 0 * (unary j 1 / unary j 0) := by
          field_simp [hu0 j]
        _ = unary j 0 * r := by rw [hr j]
    · have hj0 : x j = 0 := by omega
      simp [hj0]
  have hprodite :
      (∏ j : Fin f.arity, if x j = 1 then r else 1) =
        r ^ binaryOneCount x := by
    rw [Finset.prod_ite]
    simp [binaryOneCount]
  calc
    f.table x = scalar * ∏ j : Fin f.arity, unary j (x j) := hproduct x
    _ = scalar * ∏ j : Fin f.arity,
        (unary j 0 * (if x j = 1 then r else 1)) := by
          congr 1
          apply Finset.prod_congr rfl
          intro j _
          exact hpoint j
    _ = (scalar * ∏ j : Fin f.arity, unary j 0) *
          (∏ j : Fin f.arity, if x j = 1 then r else 1) := by
          rw [Finset.prod_mul_distrib]
          ring
    _ = (scalar * ∏ j : Fin f.arity, unary j 0) *
          r ^ binaryOneCount x := by rw [hprodite]


/-- The local form of CFGW Definition 2.6, with one scalar, unary
factors, and equality or disequality factors on ordered ports. -/
def IsBinaryProductType {K : Type} [Field K]
    (f : Statement.Signature K 2) : Prop :=
  ∃ (scalar : K) (unary : Fin f.arity → Fin 2 → K)
    (relations : List (BooleanPortParity f.arity)),
    ∀ x : Fin f.arity → Fin 2,
      f.table x = scalar * (∏ port, unary port (x port)) *
        (if ∀ relation ∈ relations, relation.Holds x then 1 else 0)

/-- In arity at least three, a symmetric product-type table is either
a weighted equality or a scalar tensor power. The binary disequality
exception in the source classification has arity two. -/
theorem symmetricProductType_normalForm
    {K : Type} [Field K]
    (f : Statement.Signature K 2) (hn : 3 ≤ f.arity)
    (hsym : IsBinarySymmetric f) (hprod : IsBinaryProductType f) :
    (∃ a b : K,
      f.table = (binaryWeightedEqualitySignature a b f.arity).table) ∨
    (∃ c r : K,
      f.table = fun x => c * r ^ binaryOneCount x) := by
  classical
  obtain ⟨scalar, unary, relations, hfactor⟩ := hprod
  by_cases hmixed : ∃ (k : ℕ) (x : Fin f.arity → Fin 2),
      0 < k ∧ k < f.arity ∧ binaryOneCount x = k ∧ f.table x ≠ 0
  · obtain ⟨k, x0, hkpos, hklt, hx0, hnonzero⟩ := hmixed
    have hproduct := symmetricProductType_mixedWeight_eqUnaryProduct
      f hsym scalar unary relations hfactor hn k hkpos hklt x0 hx0 hnonzero
    have hunary := symmetricProductType_mixedWeight_unary_ne_zero
      f hsym scalar unary relations hfactor hn k hkpos hklt x0 hx0 hnonzero
    have hscalar : scalar ≠ 0 := by
      intro hz
      have hzero : f.table x0 = 0 := by
        rw [hproduct x0, hz, zero_mul]
      exact hnonzero hzero
    obtain ⟨r, hr⟩ := symmetricUnaryProduct_eq_geometric
      f (by omega) hsym scalar unary hscalar (fun i => hunary i 0) hproduct
    right
    exact ⟨scalar * ∏ j : Fin f.arity, unary j 0, r, funext hr⟩
  · left
    let a := binarySignatureCoordinate f 0
    let b := binarySignatureCoordinate f f.arity
    refine ⟨a, b, ?_⟩
    funext x
    have hcount : binaryOneCount x ≤ f.arity := binaryOneCount_le_arity x
    change f.table x =
      if binaryOneCount x = 0 then a
      else if binaryOneCount x = f.arity then b else 0
    by_cases hzero : binaryOneCount x = 0
    · rw [ite_eq_left hzero]
      dsimp [a, binarySignatureCoordinate]
      apply hsym x (binaryCanonicalAssignment f.arity 0)
      rw [hzero, binaryOneCount_canonical]
      omega
    · rw [ite_eq_right hzero]
      by_cases hfull : binaryOneCount x = f.arity
      · rw [ite_eq_left hfull]
        dsimp [b, binarySignatureCoordinate]
        apply hsym x (binaryCanonicalAssignment f.arity f.arity)
        rw [hfull, binaryOneCount_canonical]
        exact le_rfl
      · rw [ite_eq_right hfull]
        have hnon : f.table x = 0 := by
          by_contra hval
          apply hmixed
          exact ⟨binaryOneCount x, x, by omega, by omega, rfl, hval⟩
        exact hnon


end SymPlGH.GHStatement
