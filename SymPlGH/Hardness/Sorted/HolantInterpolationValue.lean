module

public import SymPlGH.Hardness.Sorted.HolantTied
public import SymPlGH.Problem.Nonplanar.NonplanarCSPSelectiveRaw
public import PlanarHom.ComputedRecoveryCorrectness
public import PlanarHom.ProductInterpolationPreparationMachines

/-!
# Holant values as polynomials in an appended binary label

Lemma 21.2 at the level of plane Holant codes. Fix a palette and a raw
code, and read the rows of the appended left label (label number
`pal.left.length`) as marked. For every binary table `X` on the colours,
the value of the code over the palette extended by `X` is
`∑_σ rest(σ) ∏_{marked rows r} X(σ r₀, σ r₁)`: the marked rows contribute
a product of entries of `X`, the other rows a weight independent of `X`
(`holant_extend_binary`). Hence the values at the Hadamard powers `B^{∘j}`,
`j = 1, …, m`, of a binary `B` determine the value at any `N` whose
entries on products of every length are a function of those of `B`, by the
Lagrange recovery over the classes of products (`recover_holant_extend`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.HolantLadder

open SymPlGH.Statement SymPlGH.Hardness.Sorted.Cycles
open PlanarHom.ProductCompatibility PlanarHom.ExponentProductTables PlanarHom.LagrangeRecovery
open scoped BigOperators Classical

variable {K : Type} [Field K] {d : ℕ}

/-- The rows of the appended left label. -/
def markedRows (pal : Palette K d) (code : RawCode) : List (Row code.edgeCount) :=
  code.left.filter (fun row => decide (row.label = pal.left.length))

/-- The other left rows. -/
def unmarkedRows (pal : Palette K d) (code : RawCode) : List (Row code.edgeCount) :=
  code.left.filter (fun row => decide (row.label ≠ pal.left.length))

/-- The weight of an assignment on the rows other than the marked ones. -/
def restWeight (pal : Palette K d) (code : RawCode) (σ : Fin code.edgeCount → Fin d) : K :=
  ((unmarkedRows pal code).map (rowValue pal.left σ)).prod *
    (code.right.map (rowValue pal.right σ)).prod

/-- The colour pair of a binary row, as one letter of the alphabet of pairs. -/
def pairLetter {e : ℕ} (σ : Fin e → Fin d) (row : Row e) : Option (Fin (d * d)) :=
  match row.ports with
  | [a, b] => some (finProdFinEquiv (σ a, σ b))
  | _ => none

/-- The word of colour pairs at the marked rows. -/
def markedWord (pal : Palette K d) (code : RawCode) (σ : Fin code.edgeCount → Fin d) :
    List (Fin (d * d)) :=
  (markedRows pal code).filterMap (pairLetter σ)

/-- The value of a binary table at a row with two ports. -/
def binaryRowValue {e : ℕ} (X : Fin d → Fin d → K) (σ : Fin e → Fin d) (row : Row e) : K :=
  match row.ports with
  | [a, b] => X (σ a) (σ b)
  | _ => 0

/-- A binary table read on the alphabet of colour pairs. -/
def pairTable (X : Fin d → Fin d → K) (i : Fin (d * d)) : K :=
  X (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

/-- A marked row over the appended binary has the binary row value. -/
theorem binaryOfColours_rowValue {e : ℕ} (side : List (SymPlGH.Statement.Signature K d)) (X : Fin d → Fin d → K)
    (σ : Fin e → Fin d) (row : Row e) (marked : row.label = side.length) (binary : row.ports.length = 2) :
    rowValue (side ++ [binaryOfColours X]) σ row = binaryRowValue X σ row := by
  obtain ⟨label, ports⟩ := row
  simp only at marked binary
  subst marked
  rcases ports with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp at binary
  · simp at binary
  · let sig := binaryOfColours X
    have bound : side.length < (side ++ [sig]).length := by simp
    have lookup : (side ++ [sig]).get ⟨side.length, bound⟩ = sig := by
      rw [List.get_eq_getElem, List.getElem_append_right (le_refl _)]
      simp
    let evaluate (s : SymPlGH.Statement.Signature K d) :=
      if h : [a, b].length = s.arity then
        s.table (fun port => σ ([a, b].get ⟨port.val, by simp [h, port.isLt]⟩))
      else 0
    have eval : rowValue (side ++ [sig]) σ ⟨side.length, [a, b]⟩ = evaluate sig := by
      rw [rowValue, dite_eq_left bound]
      exact congrArg evaluate lookup
    rw [eval]
    simp [evaluate, sig, binaryOfColours, binaryRowValue]
  · simp at binary

omit [Field K] in
/-- A valid row over a side with one appended signature either has the new label and its arity, or
    is valid over the old side. -/
theorem row_cases {e : ℕ} (side : List (SymPlGH.Statement.Signature K d)) (sig : SymPlGH.Statement.Signature K d) (row : Row e)
    (valid : row.Valid (side ++ [sig])) :
    (row.label = side.length → row.ports.length = sig.arity) ∧
      (row.label ≠ side.length → row.Valid side) := by
  obtain ⟨bound, arity⟩ := valid
  have size : (side ++ [sig]).length = side.length + 1 := by simp
  constructor
  · intro marked
    have same : (side ++ [sig]).get ⟨row.label, bound⟩ = sig := by
      rw [List.get_eq_getElem, List.getElem_append_right marked.ge]
      simp [marked]
    simpa only [same] using arity
  · intro unmarked
    have existing : row.label < side.length := by omega
    refine ⟨existing, ?_⟩
    simpa only [List.get_eq_getElem, List.getElem_append_left existing] using arity

/-- The product of binary row values is the product over the letters of the marked word, and the
    word has one letter per row. -/
theorem marked_product {e : ℕ} (rows : List (Row e)) (X : Fin d → Fin d → K) (σ : Fin e → Fin d)
    (binary : ∀ row ∈ rows, row.ports.length = 2) :
    (rows.map (binaryRowValue X σ)).prod = ((rows.filterMap (pairLetter σ)).map (pairTable X)).prod ∧
      (rows.filterMap (pairLetter σ)).length = rows.length := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have tail := ih (fun r hr => binary r (List.mem_cons_of_mem _ hr))
    obtain ⟨label, ports⟩ := row
    have two := binary ⟨label, ports⟩ List.mem_cons_self
    match ports, two with
    | [a, b], _ =>
      simp only [List.map_cons, List.prod_cons, List.filterMap_cons, pairLetter, List.length_cons,
        binaryRowValue]
      refine ⟨?_, by rw [tail.2]⟩
      rw [tail.1]
      simp [pairTable]

/-- **The value of a code with an appended binary label** is a sum over
assignments of a rest weight times the product of the appended table over
the marked colour pairs. -/
theorem holant_extend_binary (pal : Palette K d) (code : RawCode) (X : Fin d → Fin d → K)
    (well : code.WellFormed (pal.extend [binaryOfColours X] [])) :
    holant (pal.extend [binaryOfColours X] []) code =
      ∑ σ, restWeight pal code σ * ((markedWord pal code σ).map (pairTable X)).prod := by
  unfold holant
  apply Finset.sum_congr rfl
  intro σ _
  have left : (code.left.map (rowValue (pal.left ++ [binaryOfColours X]) σ)).prod =
      ((unmarkedRows pal code).map (rowValue pal.left σ)).prod *
        ((markedRows pal code).map (binaryRowValue X σ)).prod := by
    unfold unmarkedRows markedRows
    rw [SymPlGH.Problem.CSP.list_prod_filter_map_eq_prod_ite,
      SymPlGH.Problem.CSP.list_prod_filter_map_eq_prod_ite, ← List.prod_map_mul]
    congr 1
    apply List.map_congr_left
    intro row member
    obtain ⟨binary, existing⟩ := row_cases pal.left (binaryOfColours X) row (well.1 row member)
    by_cases marked : row.label = pal.left.length
    · simp only [marked, ne_eq, not_true_eq_false, ite_false, ite_true, one_mul]
      exact binaryOfColours_rowValue pal.left X σ row marked (binary marked)
    · simp only [marked, ne_eq, not_false_eq_true, ite_true, ite_false, mul_one]
      exact rowValue_append pal.left [binaryOfColours X] σ row (existing marked)
  have binaryRows : ∀ row ∈ markedRows pal code, row.ports.length = 2 := by
    intro row member
    have hm := List.mem_filter.mp member
    exact (row_cases pal.left (binaryOfColours X) row (well.1 row hm.1)).1 (of_decide_eq_true hm.2)
  simp only [SymPlGH.Statement.Palette.extend, List.append_nil] at left ⊢
  rw [left, (marked_product _ X σ binaryRows).1]
  unfold restWeight markedWord
  ring

/-- The marked word of a colouring has one letter per marked row. -/
theorem markedWord_length (pal : Palette K d) (code : RawCode) (X : Fin d → Fin d → K)
    (well : code.WellFormed (pal.extend [binaryOfColours X] [])) (σ : Fin code.edgeCount → Fin d) :
    (markedWord pal code σ).length = (markedRows pal code).length := by
  have binaryRows : ∀ row ∈ markedRows pal code, row.ports.length = 2 := by
    intro row member
    have hm := List.mem_filter.mp member
    exact (row_cases pal.left (binaryOfColours X) row (well.1 row hm.1)).1 (of_decide_eq_true hm.2)
  exact (marked_product (K := K) _ X σ binaryRows).2

/-- **Recovery over the classes of products.** If the entries of `N` on
products of every length are a function of those of `B`, the replacement
recovery at the representative table of length `m` turns the power sums
`∑ rest · (∏ B)^{j}` into `∑ rest · ∏ N`. -/
theorem evaluateReplacement_words {S : Type} [Fintype S] {t : ℕ} (A B : Fin t → K)
    (compatible : Compatible A B) (zero : ∀ i, A i = 0 → B i = 0) (m : ℕ)
    (word : S → List (Fin t)) (length : ∀ s, (word s).length = m) (rest : S → K) :
    evaluateReplacement (sourceNode A B m) (targetNode A B m)
        (fun h => ∑ s, rest s * ((word s).map A).prod ^ (h.val + 1)) =
      ∑ s, rest s * ((word s).map B).prod := by
  have node (s : {s // ((word s).map A).prod ≠ 0}) :
      ∃ i, sourceNode A B m i = ((word s.val).map A).prod ∧
        targetNode A B m i = ((word s.val).map B).prod := by
    have weak := PlanarHom.WordFrequencies.frequencies_mem_weak (word s.val)
    rw [length] at weak
    obtain ⟨i, hi, ht⟩ := exists_node_for_weak A B compatible _ weak
      (by rw [PlanarHom.ExponentProductSemantics.value_frequencies]; exact s.property)
    exact ⟨i, hi.trans (PlanarHom.ExponentProductSemantics.value_frequencies A _),
      ht.trans (PlanarHom.ExponentProductSemantics.value_frequencies B _)⟩
  choose classOf hs ht using node
  refine evaluateReplacement_nonzero_classes (fun s => ((word s).map A).prod)
    (fun s => ((word s).map B).prod) rest ?_ classOf _ _ (sourceNode_injective A B m)
    (sourceNode_nonzero A B m) hs ht
  intro s hz
  obtain ⟨x, hx, hzero⟩ := List.mem_map.mp ((List.prod_eq_zero_iff).mp hz)
  exact List.prod_eq_zero_iff.mpr (List.mem_map.mpr ⟨x, hx, zero x hzero⟩)

end SymPlGH.Hardness.Sorted.HolantLadder
