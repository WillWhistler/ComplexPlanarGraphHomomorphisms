module

public import SymPlGH.Bridge.Palette.PaletteUnaryRetainedPrefix

/-!
# Exact flat sum for a retained planar prefix

The repeated last-port collar has the same value as a single sum over
the physical suffix assignments. This records the scalar and ordered
assignment exactly, including empty prefixes and empty suffixes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

/-- Assemble the retained prefix assignment and the contracted suffix
assignment in their original physical order. -/
def retainedPrefixFill (keep count : ℕ)
    (boundary : Fin keep → Domain d)
    (internal : Fin count → Domain d) :
    Fin (keep + count) → Domain d :=
  Fin.append boundary internal

/-- The retained prefix fill takes the boundary value at each kept position. -/
@[simp] theorem retainedPrefixFill_prefix (keep count : ℕ)
    (boundary : Fin keep → Domain d)
    (internal : Fin count → Domain d)
    (j : Fin keep) :
    retainedPrefixFill keep count boundary internal
      (retainedPrefixPort keep count j) = boundary j := by
  have hindex : retainedPrefixPort keep count j =
      Fin.castAdd count j := Fin.ext rfl
  rw [hindex]
  exact Fin.append_left boundary internal j

/-- The retained prefix fill takes the internal value at each internal position. -/
@[simp] theorem retainedPrefixFill_suffix (keep count : ℕ)
    (boundary : Fin keep → Domain d)
    (internal : Fin count → Domain d)
    (j : Fin count) :
    retainedPrefixFill keep count boundary internal
      (retainedSuffixPort keep count j) = internal j := by
  have hindex : retainedSuffixPort keep count j =
      Fin.natAdd keep j := Fin.ext rfl
  rw [hindex]
  exact Fin.append_right boundary internal j

/-- Appending the final contracted colour commutes with rebuilding
the physical assignment. -/
theorem retainedPrefixFill_snoc (keep count : ℕ)
    (boundary : Fin keep → Domain d)
    (internal : Fin count → Domain d)
    (last : Domain d) :
    retainedPrefixFill keep (count + 1) boundary
      (Fin.snoc internal last) =
        Fin.snoc (retainedPrefixFill keep count boundary internal)
          last := by
  exact Fin.append_snoc boundary internal last

/-- The recursively closed prefix tensor equals the direct sum over
all physical suffix assignments, with no projective factor. -/
theorem contractAfterPrefix_eq_sum (keep count : ℕ)
    (tensor : (Fin (keep + count) → Domain d) → F)
    (probes : Fin count → Domain d → F)
    (boundary : Fin keep → Domain d) :
    contractAfterPrefix keep count tensor probes boundary =
      ∑ internal : Fin count → Domain d,
        (∏ j : Fin count, probes j (internal j)) *
          tensor (retainedPrefixFill keep count boundary internal) := by
  classical
  induction count with
  | zero =>
      have hfill (internal : Fin 0 → Domain d) :
          retainedPrefixFill keep 0 boundary internal =
            boundary := by
        funext j
        change Fin.append boundary internal j = boundary j
        simpa using Fin.append_left boundary internal j
      simp [contractAfterPrefix, hfill]
  | succ count ih =>
      let tensor' : (Fin (keep + count) → Domain d) → F :=
        fun assignment => ∑ x : Domain d,
          tensor (Fin.snoc assignment x) *
            probes (Fin.last count) x
      let probes' : Fin count → Domain d → F :=
        fun j => probes j.castSucc
      have hprod (internal : Fin count → Domain d)
          (x : Domain d) :
          (∏ j : Fin (count + 1),
            probes j ((Fin.snoc internal x :
              Fin (count + 1) → Domain d) j)) =
            (∏ j : Fin count,
              probes j.castSucc (internal j)) *
              probes (Fin.last count) x := by
        rw [Fin.prod_univ_castSucc]
        simp
      let e : ((Fin count → Domain d) × Domain d) ≃
          (Fin (count + 1) → Domain d) :=
        (Equiv.prodComm _ _).trans
          (Fin.snocEquiv (fun _ => Domain d))
      calc
        contractAfterPrefix keep (count + 1)
            tensor probes boundary =
            contractAfterPrefix keep count
              tensor' probes' boundary := rfl
        _ = ∑ internal : Fin count → Domain d,
              (∏ j : Fin count,
                probes j.castSucc (internal j)) *
              (∑ x : Domain d,
                tensor (Fin.snoc
                    (retainedPrefixFill keep count
                      boundary internal) x) *
                  probes (Fin.last count) x) := by
            exact ih tensor' probes' |>.trans (by rfl)
        _ = ∑ internal : Fin count → Domain d,
              ∑ x : Domain d,
                ((∏ j : Fin count,
                  probes j.castSucc (internal j)) *
                    probes (Fin.last count) x) *
                  tensor (retainedPrefixFill keep (count + 1)
                    boundary (Fin.snoc internal x)) := by
            apply Finset.sum_congr rfl
            intro internal _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x _
            rw [retainedPrefixFill_snoc]
            ring
        _ = ∑ internal : Fin (count + 1) → Domain d,
              (∏ j : Fin (count + 1),
                probes j (internal j)) *
                tensor (retainedPrefixFill keep (count + 1)
                  boundary internal) := by
            calc
              _ = ∑ pair : (Fin count → Domain d) × Domain d,
                    (∏ j : Fin (count + 1),
                      probes j ((e pair) j)) *
                      tensor (retainedPrefixFill keep (count + 1)
                        boundary (e pair)) := by
                  rw [Fintype.sum_prod_type]
                  apply Finset.sum_congr rfl
                  intro internal _
                  apply Finset.sum_congr rfl
                  intro x _
                  change
                    ((∏ j : Fin count,
                      probes j.castSucc (internal j)) *
                        probes (Fin.last count) x) *
                      tensor (retainedPrefixFill keep (count + 1)
                        boundary (Fin.snoc internal x)) =
                    (∏ j : Fin (count + 1),
                      probes j ((Fin.snoc internal x :
                        Fin (count + 1) → Domain d) j)) *
                      tensor (retainedPrefixFill keep (count + 1)
                        boundary (Fin.snoc internal x))
                  rw [hprod]
              _ = _ := by
                  exact Fintype.sum_equiv e
                    (fun pair =>
                      (∏ j : Fin (count + 1),
                        probes j ((e pair) j)) *
                        tensor (retainedPrefixFill keep (count + 1)
                          boundary (e pair)))
                    (fun internal =>
                      (∏ j : Fin (count + 1),
                        probes j (internal j)) *
                        tensor (retainedPrefixFill keep (count + 1)
                          boundary internal))
                    (by intro pair; rfl)

/-- The flat suffix sum is an actual outer-plane boundary at every
retained prefix length. All probes are genuine opposite-colour
palette resources. -/
theorem actualBoundaryValues_retainedPrefixSum
    (palette : Palette F d) (keep count : ℕ)
    (word : Fin (keep + count) → Bool)
    (tensor : (Fin (keep + count) → Domain d) → F)
    (probes : Fin count → Domain d → F)
    (htensor : tensor ∈
      actualBoundaryValues palette (keep + count) word)
    (hprobes : ∀ j : Fin count,
      unaryBoundaryValue (probes j) ∈
        actualBoundaryValues palette 1
          ![!word (retainedSuffixPort keep count j)]) :
    (fun boundary : Fin keep → Domain d =>
      ∑ internal : Fin count → Domain d,
        (∏ j : Fin count, probes j (internal j)) *
          tensor (retainedPrefixFill keep count
            boundary internal)) ∈
      actualBoundaryValues palette keep
        (fun j => word (retainedPrefixPort keep count j)) := by
  have h := actualBoundaryValues_contractAfterPrefix
    palette keep count word tensor probes htensor hprobes
  convert h using 1
  funext boundary
  exact (contractAfterPrefix_eq_sum keep count tensor
    probes boundary).symm

end SymPlGH.Bridge
