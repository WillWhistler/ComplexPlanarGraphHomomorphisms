module

public import SymPlGH.Paper.Types
public import SymPlGH.Paper.Statement.Gadget
public import SymPlGH.Paper.RealHadamard.Defs
public import SymPlGH.Paper.RealHadamard.ParityStatement
public import SymPlGH.Paper.ZModTwo

/-!
# The twist of order sixteen has finite type

The twist `T((i,x),(j,y)) = (-1)^(i·y + x·j + Q(x) Q(y))` on `𝔽₂² × 𝔽₂²`, with
`Q(x) = x₁ x₂`, and the character table `Γ((i,x),(j,y)) = (-1)^(i·y + x·j)` of
`𝔽₂⁴` take the same value on every plane bipartite multigraph. Summing the
frequencies `i` and `j`, both values are `4^|V|` times a sum over the labellings
`ℓ : V → 𝔽₂²` at which every vertex sees neighbouring labels summing to zero;
for `Γ` the summand is `1`, and for `T` it is `(-1)^N`, with `N` the number of
edges between two vertices labelled `11`, which is even on a plane bipartite
multigraph by the planar parity lemma (Lemma 15.2).

The closed values of `Γ` are `0` or powers of two, so `Γ`, as a bipartite block,
has finite type: the Gram matrices of its gadget values have entries in a
finitely generated group with zero. Since equal values on plane bipartite
graphs give equal types, the twist has finite type as a bipartite block, over
`ℚ` and hence over every field of characteristic zero; it is not a character
table and fails the group condition.
-/

@[expose] public section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.Paper.RealHadamard SymPlGH.Paper.Example
open SymPlGH.BooleanCurrent (bitSign bitSign_zero bitSign_one bitSign_add)
open SymPlGH.Paper (bitSign_sum)

/-! ### Coordinates in `𝔽₂²` -/

/-- The dot product on `𝔽₂²`. -/
def pairDot (p q : ZMod 2 × ZMod 2) : ZMod 2 := p.1 * q.1 + p.2 * q.2

/-- The quadratic form `Q(x) = x₁ x₂` on `𝔽₂²`. -/
def pairQ (p : ZMod 2 × ZMod 2) : ZMod 2 := p.1 * p.2

/-- The character sum over `𝔽₂²`. -/
theorem sum_bitSign_pairDot (n : ZMod 2 × ZMod 2) :
    ∑ p : ZMod 2 × ZMod 2, (bitSign (pairDot p n) : ℤ) = if n = 0 then 4 else 0 := by
  revert n; decide

theorem pairDot_add_right (p a b : ZMod 2 × ZMod 2) :
    pairDot p (a + b) = pairDot p a + pairDot p b := by
  simp only [pairDot, Prod.fst_add, Prod.snd_add]; ring

theorem pairDot_zero_right (p : ZMod 2 × ZMod 2) : pairDot p 0 = 0 := by
  simp [pairDot]

theorem pairDot_comm (p q : ZMod 2 × ZMod 2) : pairDot p q = pairDot q p := by
  simp only [pairDot]; ring

theorem pairDot_sum_right {ι : Type} (p : ZMod 2 × ZMod 2) (s : Finset ι)
    (g : ι → ZMod 2 × ZMod 2) : pairDot p (∑ i ∈ s, g i) = ∑ i ∈ s, pairDot p (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact pairDot_zero_right p
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pairDot_add_right, ih]

theorem pairQ_mul_pairQ (p q : ZMod 2 × ZMod 2) :
    pairQ p * pairQ q = if p = (1, 1) ∧ q = (1, 1) then 1 else 0 := by
  revert p q; decide

/-- A pair of bits as a point of `𝔽₂²`. -/
def pairOfBits (b : Bits) : ZMod 2 × ZMod 2 := (if b.1 then 1 else 0, if b.2 then 1 else 0)

/-- A point of `𝔽₂²` as a pair of bits. -/
def bitsOfPair (p : ZMod 2 × ZMod 2) : Bits := (decide (p.1 = 1), decide (p.2 = 1))

/-- The sixteen indices of the twist are the pairs `(i, x)` of points of `𝔽₂²`,
the frequency `i` and the label `x`. -/
def twistCoords : Fin 16 ≃ (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) where
  toFun r := (pairOfBits (twistFreq r), pairOfBits (twistLabel r))
  invFun p := twistIndex (bitsOfPair p.1) (bitsOfPair p.2)
  left_inv r := by revert r; decide
  right_inv p := by revert p; decide

/-- The matrix `(-1)^(i·y + x·j + φ(x, y))` on `𝔽₂² × 𝔽₂²`. -/
def phaseTable (φ : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 → ZMod 2) :
    Matrix (Fin 16) (Fin 16) ℤ := fun r c =>
  bitSign (pairDot (twistCoords r).1 (twistCoords c).2 + pairDot (twistCoords r).2
    (twistCoords c).1 +
    φ (twistCoords r).2 (twistCoords c).2)

/-- **The character table of `𝔽₂⁴`**, in the indexing of the twist:
`Γ((i,x),(j,y)) = (-1)^(i·y + x·j)`. -/
def characterTable16 : Matrix (Fin 16) (Fin 16) ℤ := fun r c =>
  if bitsDot (twistFreq r) (twistLabel c) ^^ bitsDot (twistLabel r) (twistFreq c) then -1 else 1

theorem twistPhase_sign (i x j y : Bits) :
    (if twistPhase i x j y then -1 else 1 : ℤ) =
      bitSign (pairDot (pairOfBits i) (pairOfBits y) + pairDot (pairOfBits x) (pairOfBits j) +
        pairQ (pairOfBits x) * pairQ (pairOfBits y)) := by
  revert i x j y; decide

theorem characterPhase_sign (i x j y : Bits) :
    (if bitsDot i y ^^ bitsDot x j then -1 else 1 : ℤ) =
      bitSign (pairDot (pairOfBits i) (pairOfBits y) + pairDot (pairOfBits x)
        (pairOfBits j) + 0) := by
  revert i x j y; decide

theorem twistPhase_symm (i x j y : Bits) : twistPhase i x j y = twistPhase j y i x := by
  revert i x j y; decide

theorem characterPhase_symm (i x j y : Bits) :
    (bitsDot i y ^^ bitsDot x j) = (bitsDot j x ^^ bitsDot y i) := by
  revert i x j y; decide

theorem twist16_eq_phaseTable : twist16 = phaseTable fun x y => pairQ x * pairQ y := by
  ext r c
  exact twistPhase_sign _ _ _ _

theorem characterTable16_eq_phaseTable : characterTable16 = phaseTable fun _ _ => 0 := by
  ext r c
  exact characterPhase_sign _ _ _ _

theorem twist16_symm (r c : Fin 16) : twist16 r c = twist16 c r := by
  unfold twist16
  rw [twistPhase_symm]

theorem characterTable16_symm (r c : Fin 16) : characterTable16 r c = characterTable16 c r := by
  unfold characterTable16
  rw [characterPhase_symm]

/-! ### The values on a multigraph -/

section Values

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

theorem sum_ite_endpoint (g : E → V) (h : V → E → ZMod 2) :
    ∑ v, ∑ e, (if g e = v then h v e else 0) = ∑ e, h (g e) e := by
  rw [Finset.sum_comm]
  simp

/-- Summing the frequency at each vertex against its neighbours' labels. -/
theorem sum_pairDot_neighbourSum (G : MultiGraph V E) (f ℓ : V → ZMod 2 × ZMod 2) :
    ∑ v, pairDot (f v) (neighbourSum G ℓ v) =
      ∑ e, (pairDot (f (G.src e)) (ℓ (G.dst e)) + pairDot (ℓ (G.src e)) (f (G.dst e))) := by
  calc ∑ v, pairDot (f v) (neighbourSum G ℓ v)
      = ∑ v, ((∑ e, if G.src e = v then pairDot (f v) (ℓ (G.dst e)) else 0) +
          ∑ e, if G.dst e = v then pairDot (f v) (ℓ (G.src e)) else 0) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [neighbourSum, pairDot_add_right, pairDot_sum_right, pairDot_sum_right]
        congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_ <;> split_ifs <;>
          simp [pairDot_zero_right]
    _ = _ := by
        rw [Finset.sum_add_distrib,
          sum_ite_endpoint G.src fun v e => pairDot (f v) (ℓ (G.dst e)),
          sum_ite_endpoint G.dst fun v e => pairDot (f v) (ℓ (G.src e)),
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ => by rw [pairDot_comm (f (G.dst e))]

/-- The colourings by the sixteen indices are the pairs of a frequency map and a
label map. -/
def twistColourings : (V → Fin 16) ≃ (V → ZMod 2 × ZMod 2) × (V → ZMod 2 × ZMod 2) where
  toFun a := (fun v => (twistCoords (a v)).1, fun v => (twistCoords (a v)).2)
  invFun p v := twistCoords.symm (p.1 v, p.2 v)
  left_inv a := by funext v; simp
  right_inv p := by ext v <;> simp

/-- **Summing the frequencies.** On any multigraph, the value of the matrix
`(-1)^(i·y + x·j + φ(x, y))` is `4^|V|` times the sum, over the labellings
`ℓ : V → 𝔽₂²` at which every vertex sees neighbouring labels summing to zero,
of `(-1)^(∑ₑ φ(ℓ(src e), ℓ(dst e)))`. -/
theorem partitionFunction_phaseTable (G : MultiGraph V E)
    (φ : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 → ZMod 2) :
    partitionFunction G (phaseTable φ) = ∑ ℓ : V → ZMod 2 × ZMod 2,
      if ∀ v, neighbourSum G ℓ v = 0 then
        4 ^ Fintype.card V * bitSign (∑ e, φ (ℓ (G.src e)) (ℓ (G.dst e))) else 0 := by
  classical
  rw [partitionFunction, ← twistColourings.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have hterm (f : V → ZMod 2 × ZMod 2) :
      ∏ e, phaseTable φ (twistColourings.symm (f, ℓ) (G.src e))
          (twistColourings.symm (f, ℓ) (G.dst e)) =
        (∏ v, bitSign (pairDot (f v) (neighbourSum G ℓ v))) *
          bitSign (∑ e, φ (ℓ (G.src e)) (ℓ (G.dst e))) := by
    simp only [twistColourings, Equiv.coe_fn_symm_mk, phaseTable, Equiv.apply_symm_apply]
    rw [← bitSign_sum, ← bitSign_sum, ← bitSign_add, sum_pairDot_neighbourSum,
      ← Finset.sum_add_distrib]
  simp only [hterm, ← Finset.sum_mul]
  rw [← Fintype.prod_sum (fun v p => bitSign (pairDot p (neighbourSum G ℓ v)))]
  simp only [sum_bitSign_pairDot]
  rw [Finset.prod_ite_zero, Finset.prod_const, Finset.card_univ]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (fun v => h1 v (Finset.mem_univ v)) h2
  · exact absurd (fun v _ => h2 v) h1
  · rw [zero_mul]

/-- **The value of the character table of `𝔽₂⁴`**: on any multigraph, `4^|V|`
times the number of labellings `ℓ : V → 𝔽₂²` at which every vertex sees
neighbouring labels summing to zero, that is, of solutions of a homogeneous
linear system over `𝔽₂`. -/
theorem partitionFunction_characterTable16 (G : MultiGraph V E) :
    partitionFunction G characterTable16 = 4 ^ Fintype.card V *
      ((Finset.univ.filter fun ℓ : V → ZMod 2 × ZMod 2 => ∀ v, neighbourSum G ℓ v = 0).card :
        ℤ) := by
  classical
  rw [characterTable16_eq_phaseTable, partitionFunction_phaseTable]
  simp only [Finset.sum_const_zero]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  simp [bitSign, mul_comm]

/-- The labellings with zero neighbour sums form an additive subgroup. -/
def neighbourSumHom (G : MultiGraph V E) :
    (V → ZMod 2 × ZMod 2) →+ (V → ZMod 2 × ZMod 2) where
  toFun ℓ := neighbourSum G ℓ
  map_zero' := by funext v; simp [neighbourSum]
  map_add' ℓ ℓ' := by
    funext v
    have h1 : ∀ (c : Prop) [Decidable c] (a b : ZMod 2 × ZMod 2),
        (if c then a + b else 0) = (if c then a else 0) + (if c then b else 0) := by
      intros; split_ifs <;> simp
    simp only [neighbourSum, Pi.add_apply, h1, Finset.sum_add_distrib]
    abel

/-- The value of the character table of `𝔽₂⁴` on any multigraph is a power of
two. -/
theorem exists_partitionFunction_characterTable16_eq_pow (G : MultiGraph V E) :
    ∃ k : ℕ, partitionFunction G characterTable16 = 2 ^ k := by
  classical
  have hcard : (Finset.univ.filter fun ℓ : V → ZMod 2 × ZMod 2 =>
      ∀ v, neighbourSum G ℓ v = 0).card = Nat.card (neighbourSumHom G).ker := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun ℓ => ?_)
    rw [AddMonoidHom.mem_ker]
    exact ⟨fun h => funext h, fun h v => congrFun h v⟩
  have hdvd := AddSubgroup.card_addSubgroup_dvd_card (neighbourSumHom G).ker
  rw [Nat.card_eq_fintype_card (α := V → ZMod 2 × ZMod 2), Fintype.card_fun, Fintype.card_prod,
    ZMod.card, show 2 * 2 = 2 ^ 2 from rfl, ← pow_mul] at hdvd
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  refine ⟨2 * Fintype.card V + j, ?_⟩
  rw [partitionFunction_characterTable16, hcard, hj, pow_add, pow_mul]
  push_cast
  ring

end Values

/-! ### Equal values on plane bipartite graphs -/

section Plane

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- For a proper shore assignment, an edge joins a left vertex labelled `a` to a
right vertex labelled `a` exactly when both its ends are labelled `a`. -/
theorem joinsLabels_iff {G : MultiGraph V E} {side : V → Bool} (hside : G.ProperSide side)
    (ℓ : V → ZMod 2 × ZMod 2) (a : ZMod 2 × ZMod 2) (e : E) :
    JoinsLabels G side ℓ a a e ↔ ℓ (G.src e) = a ∧ ℓ (G.dst e) = a := by
  have he := hside e
  unfold JoinsLabels
  constructor
  · rintro (⟨-, h1, h2⟩ | ⟨-, h1, h2⟩)
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩
    cases hs : side (G.src e)
    · exact Or.inl ⟨rfl, h1, h2⟩
    · rw [hs] at he
      exact Or.inr ⟨Bool.eq_false_iff.mpr (Ne.symm he), h2, h1⟩

/-- On a plane bipartite multigraph, for a labelling with zero neighbour sums,
the number of edges between two vertices labelled `11` is even. -/
theorem sum_pairQ_eq_zero (hP : PlanarParity) {G : MultiGraph V E} (hG : G.IsPlane)
    {side : V → Bool} (hside : G.ProperSide side) (ℓ : V → ZMod 2 × ZMod 2)
    (hℓ : ∀ v, neighbourSum G ℓ v = 0) :
    ∑ e, pairQ (ℓ (G.src e)) * pairQ (ℓ (G.dst e)) = 0 := by
  classical
  simp only [pairQ_mul_pairQ]
  rw [Finset.sum_boole]
  have heven := hP G hG side hside ℓ (fun v _ => hℓ v) (1, 1) (1, 1) (by decide) (by decide)
  have hfil : (Finset.univ.filter fun e => ℓ (G.src e) = (1, 1) ∧ ℓ (G.dst e) = (1, 1)) =
      Finset.univ.filter fun e => JoinsLabels G side ℓ (1, 1) (1, 1) e := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (joinsLabels_iff hside ℓ (1, 1) e).symm
  have hc : (Finset.univ.filter fun e => JoinsLabels G side ℓ (1, 1) (1, 1) e).card =
      labelEdgeCount G side ℓ (1, 1) (1, 1) := by
    unfold labelEdgeCount
    congr!
  rw [hfil, hc]
  exact (ZMod.natCast_eq_zero_iff_even).mpr heven

/-- **The twist on plane graphs.** Given the planar parity lemma, the twist of
order sixteen and the character table of `𝔽₂⁴` take the same value on every
plane bipartite multigraph. -/
theorem partitionFunction_twist16_eq_of_parity (hP : PlanarParity) (G : MultiGraph V E)
    (hG : G.IsPlane)
    (hbip : Bipartite G) :
    partitionFunction G twist16 = partitionFunction G characterTable16 := by
  obtain ⟨side, hside⟩ := hbip
  rw [twist16_eq_phaseTable, characterTable16_eq_phaseTable, partitionFunction_phaseTable,
    partitionFunction_phaseTable]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  split_ifs with h
  · rw [sum_pairQ_eq_zero hP hG hside ℓ h, Finset.sum_const_zero]
  · rfl

end Plane

/-! ### Block values of a symmetric matrix -/

section Block

variable {K L : Type} [CommRing K] [Fintype L] {U E : Type} [Fintype U] [Fintype E]

theorem fin2_eq_one {k : Fin 2} (h : k ≠ 0) : k = 1 := by
  fin_cases k <;> simp_all

/-- Colourings with declared shores of a square block are colourings by its
index set. -/
def shoreColourings (sort : U → Fin 2) :
    {f : U → L ⊕ L // ∀ v, shore (f v) = sort v} ≃ (U → L) where
  toFun f v := Sum.elim id id (f.val v)
  invFun a := ⟨fun v => if sort v = 0 then .inl (a v) else .inr (a v), fun v => by
    by_cases h : sort v = 0
    · dsimp only; rw [ite_eq_left h, h]; rfl
    · dsimp only; rw [ite_eq_right h, fin2_eq_one h]; rfl⟩
  left_inv f := by
    apply Subtype.ext
    funext v
    have hv := f.2 v
    rcases hf : f.val v with x | x <;> rw [hf] at hv <;> simp only [shore, Sum.elim_inl,
      Sum.elim_inr] at hv <;> simp [hf, ← hv]
  right_inv a := by
    funext v
    by_cases h : sort v = 0 <;> simp [h]

/-- The block value of a symmetric square block is its partition function when
the declared shores are proper, and zero otherwise. -/
theorem blockValue_of_symm [DecidableEq U] (B : Matrix L L K) (hB : ∀ a b, B a b = B b a)
    (G : MultiGraph U E) (sort : U → Fin 2) :
    blockValue B G sort =
      if ∀ e, sort (G.src e) ≠ sort (G.dst e) then partitionFunction G B else 0 := by
  classical
  have hentry (a : U → L) (x y : U) :
      blockTable B (((shoreColourings sort).symm a).val x) (((shoreColourings sort).symm a).val y) =
        if sort x = sort y then 0 else B (a x) (a y) := by
    simp only [shoreColourings, Equiv.coe_fn_symm_mk, Subtype.coe_mk]
    by_cases hx : sort x = 0 <;> by_cases hy : sort y = 0
    · simp [hx, hy, blockTable]
    · simp [hx, hy, blockTable, Ne.symm hy]
    · simpa [hx, hy, blockTable] using hB (a y) (a x)
    · simp [blockTable, fin2_eq_one hx, fin2_eq_one hy]
  rw [blockValue, ← (shoreColourings sort).symm.sum_comp]
  simp only [hentry]
  unfold partitionFunction
  split_ifs with h
  · refine Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun e _ => ?_
    rw [ite_eq_right (h e)]
  · push Not at h
    obtain ⟨e, he⟩ := h
    exact Finset.sum_eq_zero fun a _ => Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he])

end Block

/-! ### Finite type -/

/-- The character table of `𝔽₂⁴`, as a bipartite block over `ℚ`. -/
abbrev characterTable16Q : Matrix (Fin 16) (Fin 16) ℚ := characterTable16.map (Int.cast : ℤ → ℚ)

/-- The twist of order sixteen, as a bipartite block over `ℚ`. -/
abbrev twist16Q : Matrix (Fin 16) (Fin 16) ℚ := twist16.map (Int.cast : ℤ → ℚ)

/-- The block values of the character table of `𝔽₂⁴` are zero or powers of two. -/
theorem blockValue_characterTable16Q {U E : Type} [Fintype U] [DecidableEq U] [Fintype E]
    (G : MultiGraph U E)
    (sort : U → Fin 2) : blockValue characterTable16Q G sort = 0 ∨
      ∃ k : ℕ, blockValue characterTable16Q G sort = 2 ^ k := by
  classical
  rw [blockValue_of_symm _ (fun a b => by simp [characterTable16_symm a b])]
  split_ifs
  · obtain ⟨k, hk⟩ := exists_partitionFunction_characterTable16_eq_pow G
    exact Or.inr ⟨k, by rw [partitionFunction_map_intCast, hk]; norm_cast⟩
  · exact Or.inl rfl

/-- **The character table of `𝔽₂⁴` has finite type** as a bipartite block: the
Gram matrices of its gadget values have entries zero or powers of two. -/
theorem finiteTypeBlock_characterTable16Q : FiniteTypeBlock characterTable16Q := by
  intro n m occ hocc word
  classical
  refine SymPlGH.finite_projectiveRays_of_coordinateUnitGram (Rat.castHom ℂ) (RingHom.id ℚ)
    (fun a => by simp) twoPowers twoPowers_fg _ ?_
  rintro a ⟨_, ⟨V, E, _, _, G, ⟨dG⟩, sG, rfl⟩, rfl⟩ b ⟨_, ⟨W, F, _, _, H, ⟨dH⟩, sH, rfl⟩, rfl⟩
  have hglue := blockConjEdgeValue_glueGraph (RingHom.id ℚ) characterTable16Q G H word sG sH
  rw [blockConjEdgeValue_id] at hglue
  rw [sum_conj_identifyTerminals_mul (RingHom.id ℚ) occ hocc, ← hglue]
  rcases blockValue_characterTable16Q (glueGraph G H) (Sum.elim word (Sum.elim sG sH)) with
    h | ⟨k, h⟩
  · rw [h]; exact Or.inl rfl
  · rw [h]
    exact Or.inr ⟨twoUnit ^ k, twoPowers.pow_mem (Subgroup.subset_closure (by simp)) _,
      by simp [twoUnit]⟩

theorem decide_eq_one_ne {a b : Fin 2} (h : a ≠ b) : decide (a = 1) ≠ decide (b = 1) := by
  revert a b; decide

/-- **The untwinned twist of order sixteen has finite type** over `ℚ`, as a
bipartite block, given the planar parity lemma: it takes the values of the
character table of `𝔽₂⁴` on plane bipartite graphs, and equal values give equal
types. -/
theorem finiteTypeBlock_twist16Q_of_parity (hP : PlanarParity) : FiniteTypeBlock twist16Q := by
  refine (finiteTypeBlock_iff_of_blockValue_eq_ordered fun V E _ _ _ G hG sort => ?_).mpr
    finiteTypeBlock_characterTable16Q
  classical
  rw [blockValue_of_symm _ (fun a b => by simp [twist16_symm a b]),
    blockValue_of_symm _ (fun a b => by simp [characterTable16_symm a b])]
  split_ifs with hp
  · have hside : G.ProperSide fun v => decide (sort v = 1) :=
      fun e => decide_eq_one_ne (hp e)
    rw [partitionFunction_map_intCast, partitionFunction_map_intCast,
      partitionFunction_twist16_eq_of_parity hP G hG ⟨_, hside⟩]
  · rfl

/-- **The untwinned twist of order sixteen has finite type**, as a bipartite
block over any field of characteristic zero, given the planar parity lemma. -/
theorem finiteTypeBlock_twist16_of_parity (hP : PlanarParity) {K : Type} [Field K] [CharZero K] :
    FiniteTypeBlock (twist16.map (Int.cast : ℤ → K)) := by
  have e : twist16.map (Int.cast : ℤ → K) = twist16Q.map (Rat.castHom K) := by
    ext r c; simp
  rw [e, finiteTypeBlock_iff_sortedFRT, SymPlGH.FiniteType.sortedFRT_map_iff,
    ← finiteTypeBlock_iff_sortedFRT]
  exact finiteTypeBlock_twist16Q_of_parity hP

end SymPlGH.Paper
