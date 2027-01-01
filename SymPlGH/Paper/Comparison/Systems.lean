module

public import SymPlGH.Paper.Comparison.Groups

/-!
# The matrices of the exhaustive comparison

For a model `Ξ`, a *system* is a good parameter `p` (a nondegenerate symmetric bicharacter
`b = i^(β_p)`), the sizes `s` of the fibres of a map of the eight colours onto `Ξ` (the colours
are ordered by the fibres, in the order of the numbering of `Ξ`), a coset bit `c` and exponents
`k : Fin 8 → ℤ/4`: the phases are `θ_x = ζ^c i^(k x)` with `ζ² = i`, eighth roots of unity that
are all fourth roots of unity (`c = 0`) or all not (`c = 1`). Its matrix is
`D(x, x') = θ_x θ_x' b(a_x, a_x') = i^(k x + k x' + c + β_p(a_x, a_x'))`.

Each such matrix has the bicharacter form onto `Ξ`, and so it does not agree with the matrix of
order eight on the graphs of Lemma 50.11. There are `#p · #s · 2 · 4⁸` systems on a model.
-/

@[expose] public section

namespace SymPlGH.Paper.Comparison

open SymPlGH.Paper.OrderEight

variable (X : Model)

/-! ### Fibre sizes and the block map -/

/-- The sizes of the fibres of a map of eight colours onto the model, in the order of its
numbering: positive numbers with the sum `8`. -/
def Comp : Type := {s : Fin X.N → ℕ // (∀ j, 0 < s j) ∧ ∑ j, s j = 8}

/-- The positive tuples with the sum `8`, as the tuples with the sum `8 - N` shifted by one. -/
def compFinset (N : ℕ) : Finset (Fin N → ℕ) :=
  ((Finset.Nat.antidiagonalTuple N (8 - N)).map
    ⟨fun t j => t j + 1, fun t t' h => funext fun j => by simpa using congrFun h j⟩).filter
      fun s => ∑ j, s j = 8

theorem mem_compFinset {N : ℕ} (s : Fin N → ℕ) :
    s ∈ compFinset N ↔ (∀ j, 0 < s j) ∧ ∑ j, s j = 8 := by
  simp only [compFinset, Finset.mem_filter, Finset.mem_map, Finset.Nat.mem_antidiagonalTuple]
  constructor
  · rintro ⟨⟨t, -, rfl⟩, hs⟩
    exact ⟨fun j => Nat.succ_pos _, hs⟩
  · rintro ⟨hpos, hs⟩
    refine ⟨⟨fun j => s j - 1, ?_, funext fun j => Nat.sub_add_cancel (hpos j)⟩, hs⟩
    rw [Finset.sum_tsub_distrib _ (fun j _ => hpos j), hs]
    simp

instance : Fintype (Comp X) := Fintype.subtype (compFinset X.N) mem_compFinset

instance : DecidableEq (Comp X) := fun s t => decidable_of_iff (s.1 = t.1) Subtype.ext_iff.symm

theorem N_pos : 0 < X.N := (X.enum.symm 0).pos

/-- The number of the fibre of a colour: the number of fibres that end at or before it. -/
def blockIdx (s : Fin X.N → ℕ) (x : Fin 8) : ℕ :=
  (Finset.univ.filter fun j : Fin X.N =>
    (∑ j' ∈ Finset.univ.filter (fun j' : Fin X.N => j' ≤ j), s j') ≤ x).card

/-- The map of the colours onto the model given by the fibre sizes: the first `s 0` colours go
to the first element, the next `s 1` to the second, and so on. -/
def blockMap (s : Fin X.N → ℕ) (x : Fin 8) : X.G :=
  X.enum ⟨blockIdx X s x % X.N, Nat.mod_lt _ (N_pos X)⟩

/-! ### Systems -/

/-- A system: a good parameter, fibre sizes, a coset bit and the exponents of the phases. -/
abbrev Sys : Type := {p : Fin X.P → ZMod 4 // Good X p} × Comp X × Bool × (Fin 8 → ZMod 4)

/-- The coset exponent `c`. -/
def cosetExp (c : Bool) : ZMod 4 := if c then 1 else 0

/-- The exponent table of a system: `k x + k x' + c + β_p(a_x, a_x')`. -/
def sysExp (σ : Sys X) (x x' : Fin 8) : ZMod 4 :=
  σ.2.2.2 x + σ.2.2.2 x' + cosetExp σ.2.2.1 + form X σ.1.1 (blockMap X σ.2.1.1 x) (blockMap X σ.2.1.1 x')

/-- **The matrix of a system**: `D(x, x') = θ_x θ_x' b(a_x, a_x')`. -/
noncomputable def sysMatrix (σ : Sys X) : Matrix (Fin 8) (Fin 8) ℂ := fun x x' => cpow (sysExp X σ x x')

theorem card_sys :
    Fintype.card (Sys X) =
      (Finset.univ.filter (Good X)).card * Fintype.card (Comp X) * 2 * 4 ^ 8 := by
  simp only [Fintype.card_prod, Fintype.card_subtype, Fintype.card_bool, Fintype.card_fun,
    Fintype.card_fin, ZMod.card]
  ring

/-! ### The bicharacter form -/

/-- The fibres of the block map have the prescribed sizes (a finite check on each model). -/
def BlockFibres : Prop :=
  ∀ s : Comp X, ∀ j, (Finset.univ.filter fun x => blockMap X s.1 x = X.enum j).card = s.1 j

variable {X}

theorem blockMap_surjective (hfib : BlockFibres X) (s : Comp X) :
    Function.Surjective (blockMap X s.1) := by
  intro g
  have h := hfib s (X.enum.symm g)
  rw [Equiv.apply_symm_apply] at h
  have hpos : 0 < (Finset.univ.filter fun x => blockMap X s.1 x = g).card := by
    rw [h]; exact s.2.1 _
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  exact ⟨x, (Finset.mem_filter.mp hx).2⟩

/-- A square root of `i`, an eighth root of unity. -/
theorem exists_sq_eq_I : ∃ ζ : ℂ, ζ ^ 2 = Complex.I := IsAlgClosed.exists_pow_nat_eq _ two_pos

/-- **The matrix of a system has the bicharacter form onto the group**: with `ζ² = i`,
`D(x, x') = θ_x θ_x' b(a_x, a_x')` for the phases `θ_x = ζ^c i^(k x)`, the bicharacter
`b = i^(β_p)` and the block map `a`, which is onto. -/
theorem hasBicharacterFormOnto_sysMatrix (hX : X.Valid) (hfib : BlockFibres X) (σ : Sys X) :
    HasBicharacterFormOnto (sysMatrix X σ) X.G := by
  obtain ⟨ζ, hζ⟩ := exists_sq_eq_I
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    simp at hζ
    exact Complex.I_ne_zero hζ.symm
  refine ⟨blockMap X σ.2.1.1, bichar X σ.1.1, 1, fun x => ζ ^ (if σ.2.2.1 then 1 else 0) *
    cpow (σ.2.2.2 x), blockMap_surjective hfib σ.2.1,
    isNondegenerateSymmetricBicharacter_bichar hX σ.1.2, one_ne_zero,
    fun x => mul_ne_zero (pow_ne_zero _ hζ0) (cpow_ne_zero _), fun x x' => ?_⟩
  have hc : cpow (cosetExp σ.2.2.1) = ζ ^ (if σ.2.2.1 then 1 else 0) * ζ ^ (if σ.2.2.1 then 1 else 0) := by
    rw [← pow_add]
    cases σ.2.2.1
    · simp [cosetExp, cpow_zero']
    · simp [cosetExp, cpow_one', hζ]
  rw [sysMatrix, sysExp, cpow_add, cpow_add, cpow_add, hc, bichar]
  ring

/-- **The comparison, for the matrices of the systems**: no system has the values of the matrix of
order eight on the graphs of Lemma 50.11. -/
theorem not_agreesOnComparisonGraphs_sysMatrix (hX : X.Valid) (hfib : BlockFibres X) (σ : Sys X) :
    ¬ AgreesOnComparisonGraphs (sysMatrix X σ) orderEightComplex :=
  not_agreesOnComparisonGraphs_orderEight_of_bicharacterFormOnto
    (hasBicharacterFormOnto_sysMatrix hX hfib σ)

end SymPlGH.Paper.Comparison
