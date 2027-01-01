module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKKSize
public import SymPlGH.Paper.Section14PlusDiscFamilyLinearUse

/-!
# A common polynomial bound for all prefixes of the key table

Each reference occurs at most once. The cost of a row is therefore
bounded by the sum of the local costs of the rows processed so far.
Converting that bound to bits after the fold gives a single polynomial
in the size of the entire input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Paper.Section14Record

/-- A single cap for the table after any number of steps. -/
theorem kkFold_fit {A : Type} (eA : BitEncoding A) (step : List KK → A → KK)
    (refs : A → List ℕ) (own : A → ℕ)
    (hown : ∃ f, dPoly f ∧ ∀ (n : ℕ) (a : A), eA.size a ≤ n → own a ≤ f n)
    (hs : ∀ l a, kkCost (step l a) ≤ own a + ((refs a).map fun j => kkCost (l.getD j ([], []))).sum) :
    ∃ C e : ℕ, ∀ xs : List A, (xs.flatMap refs).Nodup → ∀ k : ℕ,
      (listBitEncoding kkB).size ((xs.take k).foldl (fun l a => l ++ [step l a]) []) ≤
        C * ((prodBitEncoding (listBitEncoding kkB) (listBitEncoding eA)).size ([], xs) + 1)^e := by
  obtain ⟨f, hf, hlocal⟩ := hown
  have hrow := (dPoly_const 10000).mul (((dPoly_id.mul hf).add (dPoly_const 1)).pow 2)
  obtain ⟨C, e, hcap⟩ := (dPoly_const 2).mul ((dPoly_id.mul (hrow.add (dPoly_const 1))).add (dPoly_const 1))
  refine ⟨C, e, ?_⟩
  intro xs hd k
  let N := (prodBitEncoding (listBitEncoding kkB) (listBitEncoding eA)).size ([], xs)
  have hin : (listBitEncoding eA).size xs ≤ N := by
    unfold N
    rw [prodBitEncoding_size]
    exact Nat.le_add_left _ _
  have hlen : (xs.take k).length ≤ N := by
    rw [List.length_take]
    exact (min_le_right _ _).trans ((length_le_listBitEncodingSize eA xs).trans hin)
  have hd' : ((xs.take k).flatMap refs).Nodup := by
    have he := congrArg (List.flatMap refs) (List.take_append_drop k xs)
    rw [List.flatMap_append] at he
    rw [← he] at hd
    exact hd.of_append_left
  have hw (a : A) (ha : a ∈ xs.take k) (l : List KK) (j : ℕ) (_ : j < (xs.take k).length) :
      kkCost (step l a) ≤ f N + ((refs a).map fun j => kkCost (l.getD j ([], []))).sum :=
    (hs l a).trans (Nat.add_le_add_right
      (hlocal N a ((elementSize_le_listBitEncodingSize eA (List.mem_of_mem_take ha)).trans hin)) _)
  have hcost := snocFold_linear_use step refs ([], []) (fun _ => kkCost) (fun _ _ => le_rfl)
    (f N) (xs.take k) hd' hw [] 0 (by simp) (by simp)
  have hsize : ∀ d ∈ snocFold step [] (xs.take k), kkB.size d ≤ 10000 * (N * f N + 1)^2 := by
    intro d hd
    have hc : kkCost d ≤ N * f N := by
      have hh := hcost d hd
      rw [Nat.zero_add] at hh
      exact hh.trans (Nat.mul_le_mul_right _ hlen)
    exact (kkB_size_le d).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hc 1) 2))
  have htable : (snocFold step [] (xs.take k)).length ≤ N := by
    rw [length_snocFold, List.length_nil, Nat.zero_add]
    exact hlen
  refine (listBitEncoding_size_le kkB _ _ hsize).trans (le_trans ?_ (hcap N))
  exact Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ htable) 1)

end SymPlGH.Paper.Section14Composite
