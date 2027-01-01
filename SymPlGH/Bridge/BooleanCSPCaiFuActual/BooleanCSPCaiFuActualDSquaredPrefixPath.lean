module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualDSquaredFlipFold

/-!
# Prefix parity chooses the adjacent D-squared path

For an even Boolean word, the edge after position `i` is selected
exactly when the prefix through `i` has odd parity. The selected edge
masks telescope to the original word, so the actual adjacent-flip
fold normalizes a chosen supported point to zero.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.GHStatement

/-- Cumulative parity through the selected port. -/
def caiFuPrefixParity (n : ℕ)
    (point : Fin (n + 2) → Fin 2) (edge : Fin (n + 1)) : Fin 2 :=
  ∑ j ∈ Finset.range (edge.val + 1),
    point (Fin.ofNat (n + 2) j)

/-- Select an edge precisely when its prefix parity is one. -/
def caiFuPrefixSelectedEdges (n : ℕ)
    (point : Fin (n + 2) → Fin 2) : List (Fin (n + 1)) :=
  (List.ofFn (fun edge : Fin (n + 1) => edge)).filter
    (fun edge => caiFuPrefixParity n point edge = 1)

private theorem list_sum_filter_map {α β : Type}
    [AddCommMonoid β]
    (items : List α) (selected : α → Prop) [DecidablePred selected]
    (f : α → β) :
    ((items.filter selected).map f).sum =
      (items.map fun item => if selected item then f item else 0).sum := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
      by_cases h : selected item <;>
        simp [h, ih]

private theorem adjacentPathMask_selected_sum (n : ℕ)
    (point : Fin (n + 2) → Fin 2)
    (port : Fin (n + 2)) :
    caiFuAdjacentPathMask n (caiFuPrefixSelectedEdges n point) port =
      ∑ edge : Fin (n + 1),
        if caiFuPrefixParity n point edge = 1 then
          caiFuAdjacentPairMask n edge port else 0 := by
  have hpath (edges : List (Fin (n + 1))) :
      caiFuAdjacentPathMask n edges port =
        ((edges.map fun edge => caiFuAdjacentPairMask n edge port).sum) := by
    induction edges with
    | nil => rfl
    | cons edge rest ih =>
        simp [caiFuAdjacentPathMask, binaryXor, ih]
  rw [hpath, caiFuPrefixSelectedEdges,
    list_sum_filter_map]
  simp only [List.map_ofFn, List.sum_ofFn]
  rfl

private theorem prefixParity_succ (n : ℕ)
    (point : Fin (n + 2) → Fin 2) (k : ℕ)
    (hk : k + 1 < n + 2) :
    (∑ j ∈ Finset.range (k + 2), point (Fin.ofNat (n + 2) j)) =
      (∑ j ∈ Finset.range (k + 1), point (Fin.ofNat (n + 2) j)) +
        point ⟨k + 1, hk⟩ := by
  rw [Finset.sum_range_succ]
  congr 1
  apply congrArg point
  apply Fin.ext
  simp [Nat.mod_eq_of_lt hk]

private theorem prefixParity_total (n : ℕ)
    (point : Fin (n + 2) → Fin 2) :
    (∑ j ∈ Finset.range (n + 2), point (Fin.ofNat (n + 2) j)) =
      ∑ j : Fin (n + 2), point j := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg point
  apply Fin.ext
  simp

private theorem finTwo_sum_eq_weight_mod (m : ℕ)
    (point : Fin m → Fin 2) :
    (∑ j : Fin m, point j).val = booleanHammingWeight point % 2 := by
  have hsum (s : Finset (Fin m)) :
      (∑ j ∈ s, point j).val =
        (∑ j ∈ s, (point j).val) % 2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj,
          Fin.val_add, ih]
        rw [Nat.add_mod]
        simp [Nat.mod_eq_of_lt (point j).isLt]
  simpa only [booleanHammingWeight] using hsum Finset.univ

private theorem finTwo_sum_zero_of_even (n : ℕ)
    (point : Fin (n + 2) → Fin 2)
    (heven : booleanHammingWeight point % 2 = 0) :
    (∑ j : Fin (n + 2), point j) = 0 := by
  apply Fin.ext
  rw [finTwo_sum_eq_weight_mod, heven]
  rfl

private theorem finTwo_add_self (bit : Fin 2) : bit + bit = 0 := by
  fin_cases bit <;> decide

/-- The prefix-selected adjacent edge masks telescope to the input
point. The final coordinate uses exactly the even-weight premise. -/
theorem caiFuPrefixSelectedEdges_mask_eq_point (n : ℕ)
    (point : Fin (n + 2) → Fin 2)
    (heven : booleanHammingWeight point % 2 = 0) :
    caiFuAdjacentPathMask n (caiFuPrefixSelectedEdges n point) =
      point := by
  funext port
  rw [adjacentPathMask_selected_sum]
  have hterm (edge : Fin (n + 1)) :
      (if caiFuPrefixParity n point edge = 1 then
        caiFuAdjacentPairMask n edge port else 0) =
      (if port.val = edge.val ∨ port.val = edge.val + 1 then
        caiFuPrefixParity n point edge else 0) := by
    by_cases h : port.val = edge.val ∨ port.val = edge.val + 1
    · simp only [caiFuAdjacentPairMask, h, ↓reduceIte]
      have hbit : ∀ bit : Fin 2,
          (if bit = 1 then 1 else 0) = bit := by decide
      exact hbit _
    · simp [caiFuAdjacentPairMask, h]
  simp_rw [hterm]
  by_cases hfirst : port.val = 0
  · let edge : Fin (n + 1) := ⟨0, by omega⟩
    have hsum :
        (∑ i : Fin (n + 1),
          if port.val = i.val ∨ port.val = i.val + 1 then
            caiFuPrefixParity n point i else 0) =
        caiFuPrefixParity n point edge := by
      calc
        _ = (if port.val = edge.val ∨ port.val = edge.val + 1 then
              caiFuPrefixParity n point edge else 0) := by
          apply Finset.sum_eq_single edge
          · intro other _ hne
            have hfirstNe : port.val ≠ other.val := by
              intro heq
              apply hne
              apply Fin.ext
              simp only [edge]
              omega
            have hsecondNe : port.val ≠ other.val + 1 := by omega
            simp [hfirstNe, hsecondNe]
          · simp
        _ = _ := by simp [edge, hfirst]
    rw [hsum]
    have hport : port = (0 : Fin (n + 2)) := Fin.ext hfirst
    subst port
    simp [caiFuPrefixParity, edge]
  · by_cases hlast : port.val = n + 1
    · let edge : Fin (n + 1) := ⟨n, by omega⟩
      have hsum :
          (∑ i : Fin (n + 1),
            if port.val = i.val ∨ port.val = i.val + 1 then
              caiFuPrefixParity n point i else 0) =
          caiFuPrefixParity n point edge := by
        calc
          _ = (if port.val = edge.val ∨ port.val = edge.val + 1 then
                caiFuPrefixParity n point edge else 0) := by
            apply Finset.sum_eq_single edge
            · intro other _ hne
              have hfirstNe : port.val ≠ other.val := by omega
              have hsecondNe : port.val ≠ other.val + 1 := by
                intro heq
                apply hne
                apply Fin.ext
                simp only [edge]
                omega
              simp [hfirstNe, hsecondNe]
            · simp
          _ = _ := by simp [edge, hlast]
      rw [hsum]
      have htotal := finTwo_sum_zero_of_even n point heven
      rw [← prefixParity_total] at htotal
      rw [Finset.sum_range_succ] at htotal
      have hlastPoint :
          point (Fin.ofNat (n + 2) (n + 1)) = point port := by
        congr 1
        apply Fin.ext
        simp
        omega
      rw [hlastPoint] at htotal
      change caiFuPrefixParity n point edge + point port = 0 at htotal
      have hcollapse := finTwo_add_self (point port)
      calc
        caiFuPrefixParity n point edge =
            caiFuPrefixParity n point edge +
              (point port + point port) := by rw [hcollapse]; simp
        _ = (caiFuPrefixParity n point edge + point port) +
              point port := by rw [add_assoc]
        _ = point port := by rw [htotal]; simp
    · let left : Fin (n + 1) := ⟨port.val - 1, by omega⟩
      let right : Fin (n + 1) := ⟨port.val, by omega⟩
      have hne : left ≠ right := by
        intro heq
        have hval := congrArg Fin.val heq
        change port.val - 1 = port.val at hval
        omega
      have hsum :
          (∑ i : Fin (n + 1),
            if port.val = i.val ∨ port.val = i.val + 1 then
              caiFuPrefixParity n point i else 0) =
          caiFuPrefixParity n point left +
            caiFuPrefixParity n point right := by
        have h := Finset.sum_eq_add_of_mem left right
          (by simp) (by simp) hne (s := Finset.univ)
          (f := fun i : Fin (n + 1) =>
            if port.val = i.val ∨ port.val = i.val + 1 then
              caiFuPrefixParity n point i else 0)
          (by
            intro other _ hother
            have hfirstNe : port.val ≠ other.val := by
              intro heq
              exact hother.2 (Fin.ext (by
                simp only [right]
                exact heq.symm))
            have hsecondNe : port.val ≠ other.val + 1 := by
              intro heq
              apply hother.1
              apply Fin.ext
              simp only [left]
              omega
            simp [hfirstNe, hsecondNe])
        have hl : port.val = left.val ∨
            port.val = left.val + 1 := by
          right
          change port.val = (port.val - 1) + 1
          omega
        have hr : port.val = right.val ∨
            port.val = right.val + 1 := by
          left
          rfl
        simpa only [hl, hr, ↓reduceIte] using h
      rw [hsum]
      have hprefix :
          caiFuPrefixParity n point right =
            caiFuPrefixParity n point left + point port := by
        change (∑ j ∈ Finset.range (port.val + 1),
          point (Fin.ofNat (n + 2) j)) =
          (∑ j ∈ Finset.range (port.val - 1 + 1),
            point (Fin.ofNat (n + 2) j)) + point port
        have hstep := prefixParity_succ n point (port.val - 1)
          (by omega : port.val - 1 + 1 < n + 2)
        have hindex : (⟨port.val - 1 + 1, by omega⟩ : Fin (n + 2)) =
            port := by
          apply Fin.ext
          simp only
          omega
        rw [hindex] at hstep
        have hrange : port.val - 1 + 2 = port.val + 1 := by omega
        have hrange' : port.val - 1 + 1 = port.val := by omega
        rw [hrange, hrange'] at hstep
        rw [hrange']
        exact hstep
      rw [hprefix]
      rw [← add_assoc, finTwo_add_self, zero_add]

variable {K : Type} [Field K] {palette : Palette K 2}

/-- Normalize a nonzero even-support zero-vacuum source by a planar
path of actual adjacent D-squared pair flips. The selected point is
the source point used by the original D-squared construction; every
path edge charges exactly that fixed nonzero value. -/
theorem caiFuActual_zeroVacuum_evenPointNormalize
    [CharZero K]
    (palette : Palette K 2)
    (pin : CaiFuZeroPinResource palette)
    (traceGate : CaiFuEvenParityGateResource palette 1)
    (parityGate : CaiFuEvenParityGateResource palette 2)
    (caps : ActualEqualityCaps palette)
    (n : ℕ) (hn : 0 < n)
    (resource : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (nonzero : ∃ bits, resource.sourceValue bits ≠ 0)
    (vacuumZero : resource.sourceValue (fun _ => 0) = 0)
    (evenSupport : ∀ bits, resource.sourceValue bits ≠ 0 →
      booleanHammingWeight bits % 2 = 0) :
    ∃ (point : Fin (n + 2) → Fin 2) (scalar : K)
      (normalized : PaletteFormalBoundary palette
        (fun _ : Fin (n + 2) => false)),
      resource.sourceValue point ≠ 0 ∧
      scalar = (resource.sourceValue point) ^
        (caiFuPrefixSelectedEdges n point).length ∧
      scalar ≠ 0 ∧
      (∀ bits, normalized.sourceValue bits =
        scalar * resource.sourceValue (binaryXor bits point)) ∧
      normalized.sourceValue (fun _ => 0) ≠ 0 := by
  obtain ⟨point, block, hpoint, hblock⟩ :=
    caiFuActual_zeroVacuum_evenDSquared_turn palette pin traceGate
      parityGate (n + 2) resource nonzero vacuumZero evenSupport
  let edges := caiFuPrefixSelectedEdges n point
  let scalar := (resource.sourceValue point) ^ edges.length
  let normalized :=
    caiFuActualAdjacentFlipPath n hn edges caps resource block
  have hscalar : scalar ≠ 0 := pow_ne_zero _ hpoint
  have hvalue (bits : Fin (n + 2) → Fin 2) :
      normalized.sourceValue bits =
        scalar * resource.sourceValue (binaryXor bits point) := by
    rw [caiFuActualAdjacentFlipPath_value n hn edges caps resource
      block (resource.sourceValue point) hblock bits]
    rw [caiFuPrefixSelectedEdges_mask_eq_point n point
      (evenSupport point hpoint)]
  refine ⟨point, scalar, normalized, hpoint, rfl, hscalar, hvalue, ?_⟩
  rw [hvalue, binaryXor_zero_left]
  exact mul_ne_zero hscalar hpoint

/-- Source-facing form using actual left EQ₄ and right EQ₂ in place
of a separately packaged equality-cap record. -/
theorem caiFuActual_zeroVacuum_evenPointNormalize_of_eqFour
    [CharZero K]
    (palette : Palette K 2)
    (pin : CaiFuZeroPinResource palette)
    (traceGate : CaiFuEvenParityGateResource palette 1)
    (parityGate : CaiFuEvenParityGateResource palette 2)
    (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (rightEq : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (hfour : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (hright : ∀ x y : Fin 2, rightEq.sourceValue ![x,y] =
      if x = y then 1 else 0)
    (n : ℕ) (hn : 0 < n)
    (resource : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (nonzero : ∃ bits, resource.sourceValue bits ≠ 0)
    (vacuumZero : resource.sourceValue (fun _ => 0) = 0)
    (evenSupport : ∀ bits, resource.sourceValue bits ≠ 0 →
      booleanHammingWeight bits % 2 = 0) :
    ∃ (point : Fin (n + 2) → Fin 2) (scalar : K)
      (normalized : PaletteFormalBoundary palette
        (fun _ : Fin (n + 2) => false)),
      resource.sourceValue point ≠ 0 ∧
      scalar = (resource.sourceValue point) ^
        (caiFuPrefixSelectedEdges n point).length ∧
      scalar ≠ 0 ∧
      (∀ bits, normalized.sourceValue bits =
        scalar * resource.sourceValue (binaryXor bits point)) ∧
      normalized.sourceValue (fun _ => 0) ≠ 0 :=
  caiFuActual_zeroVacuum_evenPointNormalize palette pin traceGate
    parityGate (caiFuTernaryParityTransferCaps eqFour rightEq hfour hright)
    n hn resource nonzero vacuumZero evenSupport

end SymPlGH.Bridge
