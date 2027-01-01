module

public import SymPlGH.Decision.Bounded.BalSkelBound
public import SymPlGH.Decision.Bounded.PairDims
public import SymPlGH.Decision.Bounded.Normal
public import SymPlGH.Decision.Bounded.SharpB
public import SymPlGH.Decision.Compile.Bal.DetectorBranchB
public import SymPlGH.Decision.Bounds.TreeHeight

/-!
# The bounded pair theorem (Section 44)

Sections 43 and 44 with Theorem 45.2: `PairShapeDataB₀ (shapeNorm ∘ pairParams)`. From pair
data with `n` self-dual generators realized with at most `p` coordinates, central letters with at most `p²`, a
reference of dimension at most `k ≤ p`, and listed constants (maps of the realized category) and generators
with at most `dG` leaves, at most `cnt` of them, the shape of the bounded sharp data (Lemma 43.8) read in the
balanced word category, with all pairs of words of bounded depth as queries, has size at most
`shapeNorm (pairParams …)`, and its completion by the universal diagram lists carries the conclusions of
`pair_shapeData`. The numbers `pBf` bound every number and list length of that shape outside its literal
entries and further identities.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Bounded

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces.Pair.PairSetup (blockBound)

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

/-! ### Numbers -/

/-- The tree height bound is monotone in the bounding function. -/
theorem treeHeight_mono {k : ℕ} {B B' : ℕ → ℕ} (h : ∀ j, B j ≤ B' j) :
    SymPlGH.Decision.Bounds.treeHeight k B ≤ SymPlGH.Decision.Bounds.treeHeight k B' := by
  classical
  have hE : IsEmpty (SymPlGH.Decision.Bounds.ValidList k B (SymPlGH.Decision.Bounds.treeHeight k B')) := by
    refine ⟨fun v => (SymPlGH.Decision.Bounds.treeHeight_spec k B').false ⟨v.1, v.2.1, fun j => ?_⟩⟩
    exact (v.2.2 j).trans (h j)
  unfold SymPlGH.Decision.Bounds.treeHeight
  exact Nat.find_min' _ hE

/-- There are fewer than `2^(n+1)` Boolean lists of length at most `n`. -/
theorem length_boolLists_succ_le : ∀ n : ℕ, (boolLists n).length + 1 ≤ 2 ^ (n + 1)
  | 0 => by simp [boolLists]
  | n + 1 => by
    have := length_boolLists_succ_le n
    simp only [boolLists, List.length_cons, List.length_flatMap, List.length_cons, List.length_nil]
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
    rw [pow_succ 2 (n + 1)]
    omega

/-- There are at most `2^(n+1)` Boolean lists of length at most `n`. -/
theorem length_boolLists_le (n : ℕ) : (boolLists n).length ≤ 2 ^ (n + 1) := by
  have := length_boolLists_succ_le n; omega

/-- The right-nested word of a list has at most one more leaf than the list has entries. -/
theorem nlv_canonL {α : Type} : ∀ l : List α, nlv (canonL l) ≤ l.length + 1
  | [] => by simp [canonL]
  | [_] => by simp [canonL]
  | a :: b :: l => by
    have := nlv_canonL (b :: l)
    simp only [canonL, nlv_tensor, nlv_letter, List.length_cons] at this ⊢
    omega

/-- The sequence `sharpSeq Gl` is monotone. -/
theorem sharpSeq_mono (Gl : ℕ → ℕ) : Monotone (sharpSeq Gl) :=
  mseq_mono _ (fun m => by omega) 6

/-- The block bound `blockBound n` is monotone in `n`. -/
theorem blockBound_mono {n n' : ℕ} (h : n ≤ n') : blockBound n ≤ blockBound n' := by
  unfold blockBound
  exact Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    (Nat.pow_le_pow_left (by omega) _)

/-! ### The parameters -/

section Params

variable (n p k dG cnt : ℕ)

/-- The size bound `(n + n²) c²` of the letters `D`, `D̄`, with `c = p² + 1`. -/
def pDl : ℕ := (n + n * n) * ((p * p + 1) * (p * p + 1))
/-- The size bound of the remainders and their duals. -/
def pRm : ℕ := max k (n * (p * p + 1)) * ((p + 1) ^ n * k)
/-- The bound on all letter sizes and the reference dimension. -/
def pDm : ℕ := k + pDl n p + pRm n p k + 1
/-- The bound `2 + 2^{n+1}` on the number of letters. -/
def pNl : ℕ := 2 + 2 ^ (n + 1)
/-- The bound on the number of maps `b` for a pair of remainders. -/
def pNb : ℕ := (pRm n p k * pRm n p k) ^ 2
/-- The bound on the total dimension `r` of the endomorphism spaces. -/
def pRQ : ℕ := pNl n * pNl n * pNb n p k
/-- The bound `p₀` on the states per letter of the nonempty words and on the coordinates of each ordinary
reading. -/
def pP0 : ℕ := max 1 (pDl n p * k)
/-- The bound `2n + 2` on the words of the blocks. -/
def pE : ℕ := 2 * n + 2
/-- The length function `G(m) = 2m + 2e + 4 + e·dG` of these shapes; the sharp sequence steps by `2(G(m) + m)`
(`sharpSeq`). -/
def pGl (m : ℕ) : ℕ := 2 * m + 2 * pE n + 4 + pE n * dG
/-- The bound on the index `a` of the stable length: at most `k² + 1` ordinary readings, each in `p₀`
coordinates. -/
def pA : ℕ := pRQ n p k + SymPlGH.Decision.Bounds.treeHeight (2 * (k * k + 1) * pP0 n p k * pP0 n p k)
  (fun j => sharpSeq (pGl n dG) (pRQ n p k + (j + 1)))
/-- The bound on the stable length `m_a`. -/
def pM : ℕ := sharpSeq (pGl n dG) (pA n p k dG)
/-- The bound on the leaves of the words of the data. -/
def pLw : ℕ := pM n p k dG + pE n + dG + 4
/-- The bound on the number of symmetric generators. -/
def pNs : ℕ := 2 + (k * k + 1) * (2 ^ (pM n p k dG + 1) * pP0 n p k ^ pM n p k dG)
/-- The bound on the number of slots. -/
def pSlots : ℕ := cnt + 4 + 2 * pNl n + (pNl n + 1) * ((pNl n + 1) * pNb n p k) +
  pNl n * (pNl n * blockBound n) + pNs n p k dG + 2 * ((pNl n + 1) * k)
/-- The bound on the numbers of the shape without its queries. -/
def pB0 : ℕ := pDm n p k ^ pLw n p k dG + pSlots n p k dG cnt + 2 * pLw n p k dG + 4 + pNl n + 2 + k +
  blockBound n + pDm n p k
/-- The bound on the numbers of the shape with its queries. -/
def pBf : ℕ := pB0 n p k dG cnt + qBound 2 (hLeaves (pB0 n p k dG cnt))

end Params

/-- **The shape parameters of the bounded pair theorem.** -/
def pairParams (x : PairInts) : ShapeParams :=
  ⟨pBf x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2⟩

/-- **The size bound of the bounded pair theorem.** -/
def pairNorm (x : PairInts) : ℕ := shapeNorm (pairParams x)

section States

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)

/-- **The states of the nonempty symmetric words** have dimension at most `max 1 (c k)` raised to the length,
for letters realized with at most `c` coordinates and a unit with at most `k`. -/
theorem finrank_states_le_pos (D : Bool → C) {c₀ k₀ : ℕ}
    (hc : ∀ b, Fintype.card (G.obj (D b)).bim.ι ≤ c₀) (hk : Fintype.card (G.obj (𝟙_ C)).bim.ι ≤ k₀)
    (U : Word Bool) (hU : 0 < wlen U) : Module.finrank ℂ (𝟙_ C ⟶ real D U) ≤ max 1 (c₀ * k₀) ^ wlen U := by
  have hpm : max (Fintype.card (G.obj (D false)).bim.ι) (Fintype.card (G.obj (D true)).bim.ι) ≤ c₀ :=
    max_le (hc false) (hc true)
  calc Module.finrank ℂ (𝟙_ C ⟶ real D U) ≤ Fintype.card (G.obj (real D U)).bim.ι * k₀ :=
        (finrank_hom_le G _ _).trans (Nat.mul_le_mul_left _ hk)
    _ ≤ c₀ ^ wlen U * k₀ := Nat.mul_le_mul_right _ ((card_real_le G D U hU).trans (Nat.pow_le_pow_left hpm _))
    _ ≤ (c₀ * k₀) ^ wlen U := by
        rw [mul_pow]
        rcases Nat.eq_zero_or_pos k₀ with h0 | h0
        · rw [h0, mul_zero]; exact Nat.zero_le _
        · exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) k₀)
    _ ≤ max 1 (c₀ * k₀) ^ wlen U := Nat.pow_le_pow_left (le_max_right _ _) _

/-- **The states of the symmetric words at a scalar unit** have dimension at most `max 1 (c k)` raised to the
length. -/
theorem finrank_states_le (D : Bool → C) (hunit : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : ℂ, f = c • 𝟙 _) {c₀ k₀ : ℕ}
    (hc : ∀ b, Fintype.card (G.obj (D b)).bim.ι ≤ c₀) (hk : Fintype.card (G.obj (𝟙_ C)).bim.ι ≤ k₀) :
    ∀ U : Word Bool, Module.finrank ℂ (𝟙_ C ⟶ real D U) ≤ max 1 (c₀ * k₀) ^ wlen U := by
  intro U
  rcases Nat.eq_zero_or_pos (wlen U) with hU | hU
  · obtain ⟨e⟩ := nonempty_iso_unit D U hU
    rw [hU, pow_zero, ← LinearEquiv.finrank_eq (Linear.homCongr ℂ (Iso.refl (𝟙_ C)) e).symm]
    exact finrank_le_one (𝟙 _) fun w => (hunit w).elim fun a ha => ⟨a, ha.symm⟩
  · exact finrank_states_le_pos G D hc hk U hU

/-- **The endomorphisms of the unit** have dimension at most `k²` for a unit realized with at most `k`
coordinates. -/
theorem finrank_unit_le {k₀ : ℕ} (hk : Fintype.card (G.obj (𝟙_ C)).bim.ι ≤ k₀) :
    Module.finrank ℂ (𝟙_ C ⟶ 𝟙_ C) ≤ k₀ * k₀ :=
  (finrank_hom_le G _ _).trans (Nat.mul_le_mul hk hk)

/-- **The states of the symmetric words** have dimension at most `(k² + 1) · max 1 (c k)` raised to the length:
the states of the empty words are the endomorphisms of the unit. -/
theorem finrank_states_le_units (D : Bool → C) {c₀ k₀ : ℕ}
    (hc : ∀ b, Fintype.card (G.obj (D b)).bim.ι ≤ c₀) (hk : Fintype.card (G.obj (𝟙_ C)).bim.ι ≤ k₀)
    (U : Word Bool) : Module.finrank ℂ (𝟙_ C ⟶ real D U) ≤ (k₀ * k₀ + 1) * max 1 (c₀ * k₀) ^ wlen U := by
  rcases Nat.eq_zero_or_pos (wlen U) with hU | hU
  · obtain ⟨e⟩ := nonempty_iso_unit D U hU
    rw [hU, pow_zero, mul_one, ← LinearEquiv.finrank_eq (Linear.homCongr ℂ (Iso.refl (𝟙_ C)) e).symm]
    exact (finrank_unit_le G hk).trans (Nat.le_succ _)
  · exact (finrank_states_le_pos G D hc hk U hU).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

end States

/-- At most `k² + 1` readings in `p₀` coordinates each fit the bound `2 (k² + 1) p₀²` of the witness
coordinates. -/
theorem units_mul_le {a k₀ P : ℕ} (h : a ≤ k₀ * k₀ + 1) : a * (2 * P * P) ≤ 2 * (k₀ * k₀ + 1) * P * P :=
  calc a * (2 * P * P) ≤ (k₀ * k₀ + 1) * (2 * P * P) := Nat.mul_le_mul_right _ h
    _ = 2 * (k₀ * k₀ + 1) * P * P := by ring

section Dims

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)

/-- If the letters, the remainders and `z` all realize with at most `Dm` coordinates, every
    bimodule dimension in the list `bimDims` is at most `Dm`. -/
theorem bimDims_le {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) (z : C) {Dm : ℕ}
    (hD : ∀ b, Fintype.card (G.obj (D b)).bim.ι ≤ Dm) (hR : ∀ l, Fintype.card (G.obj (R l)).bim.ι ≤ Dm)
    (hz : Fintype.card (G.obj z).bim.ι ≤ Dm) : ∀ x ∈ bimDims G R D z, x ≤ Dm := by
  intro x hx
  simp only [bimDims, List.mem_map, List.mem_range] at hx
  obtain ⟨g, -, rfl⟩ := hx
  unfold numW
  rcases h : ldec (Fintype.equivFin κ) g with _ | (b | l)
  · exact hz
  · exact hD b
  · exact hR l

/-- If the base dimension and all listed dimensions are at most `Dm`, every letter dimension of the
    balanced data is at most `Dm`. -/
theorem dimU_le {dims : List ℕ} (A₀ : ℕ → BimCat F) (hcard : ∀ g, Fintype.card (A₀ g).bim.ι = dims.getD g 0)
    {Dm : ℕ} (hk : F.k ≤ Dm) (hd : ∀ x ∈ dims, x ≤ Dm) : ∀ c, (balData A₀ dims hcard).dimU c ≤ Dm
  | 0 => hk
  | g + 1 => by
    show dims.getD g 0 ≤ Dm
    by_cases hg : g < dims.length
    · rw [List.getD_eq_getElem _ _ hg]; exact hd _ (List.getElem_mem hg)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

end Dims

section StatesList

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : Bool → C}
  (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))

/-- If the space of states on each word `V` has dimension at most `q * p₀ ^ |V|`, with `1 ≤ p₀`,
    the list of target states up to length `m` has length at most `q * (2 ^ (m + 1) * p₀ ^ m)`. -/
theorem length_statesList_le {q p₀ : ℕ} (hp1 : 1 ≤ p₀)
    (hsize : ∀ V : Word Bool, Module.finrank ℂ (𝟙_ C ⟶ real D V) ≤ q * p₀ ^ wlen V) (m : ℕ) :
    (statesList (D := D) fin m).length ≤ q * (2 ^ (m + 1) * p₀ ^ m) := by
  simp only [statesList, List.length_flatMap, List.length_ofFn]
  refine (List.sum_le_length_nsmul _ (q * p₀ ^ m) fun x hx => ?_).trans ?_
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    refine (hsize _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp1 ?_))
    rw [wlen_canonL]; exact length_le_of_mem_boolLists m hl
  · rw [List.length_map, smul_eq_mul]
    calc _ ≤ 2 ^ (m + 1) * (q * p₀ ^ m) := Nat.mul_le_mul_right _ (length_boolLists_le m)
      _ = q * (2 ^ (m + 1) * p₀ ^ m) := by ring

/-- Both words of every state in the list up to length `m` have at most `m + 1` leaves. -/
theorem nlv_statesList {m : ℕ} {g : Σ U V : Word Bool, real D U ⟶ real D V} (hg : g ∈ statesList (D := D) fin m) :
    nlv g.1 ≤ m + 1 ∧ nlv g.2.1 ≤ m + 1 := by
  simp only [statesList, List.mem_flatMap, List.mem_ofFn] at hg
  obtain ⟨l, hl, i, rfl⟩ := hg
  refine ⟨by simp, (nlv_canonL l).trans ?_⟩
  have := length_le_of_mem_boolLists m hl; omega

/-- Both words of every generator listed in `stGens fin r s m` have at most `m + 2` leaves. -/
theorem nlv_stGens {m : ℕ} {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false}
    {g : Σ U V : Word Bool, real D U ⟶ real D V} (hg : g ∈ stGens fin r s m) :
    nlv g.1 ≤ m + 2 ∧ nlv g.2.1 ≤ m + 2 := by
  rcases List.mem_append.1 hg with hg | hg
  · simp only [cupsList, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> simp
  · have := nlv_statesList fin hg; omega

end StatesList

/-- The token bound `TokLe B` is monotone in `B`. -/
theorem TokLe.mono {B B' : ℕ} {l : List ℕ} (h : TokLe B l) (hB : B ≤ B') : TokLe B' l :=
  ⟨h.1.trans hB, fun x hx => (h.2 x hx).trans hB⟩

/-- The nested length bound `NestLe B` is monotone in `B`. -/
theorem NestLe.mono {α : Type} {B B' : ℕ} {L : List (List α)} (h : NestLe B L) (hB : B ≤ B') : NestLe B' L :=
  ⟨h.1.trans hB, fun l hl => (h.2 l hl).trans hB⟩

/-- A skeleton within the bound `B` is within every larger bound. -/
theorem _root_.SymPlGH.Decision.Compile.Bal.Skel.WithinB.mono {k : Skel} {B B' : ℕ} (h : k.WithinB B)
    (hB : B ≤ B') : k.WithinB B' :=
  ⟨h.dims.mono hB, h.nsym.trans hB, h.kdim.trans hB, h.nslots.trans hB,
    fun t ht => ⟨(h.sizes t ht).1.trans hB, (h.sizes t ht).2.trans hB⟩, h.sw.mono hB, h.rp.mono hB,
    h.al.mono hB, h.ar.mono hB,
    fun b hb => ⟨(h.bm b hb).1.trans hB, (h.bm b hb).2.1.trans hB, (h.bm b hb).2.2.mono hB⟩,
    ⟨h.eb.1.trans hB, fun R hR => ⟨(h.eb.2 R hR).1.mono hB, fun row hrow x hx =>
      ⟨((h.eb.2 R hR).2 row hrow x hx).1.trans hB, ((h.eb.2 R hR).2 row hrow x hx).2.mono hB⟩⟩⟩,
    fun g hg => ⟨(h.sy g hg).1.mono hB, (h.sy g hg).2.mono hB⟩,
    fun g hg => ⟨(h.cg g hg).1.mono hB, (h.cg g hg).2.mono hB⟩⟩

universe u v

/-! ### Computability of the size bound -/

/-- The sequence `mseq g m₀` is the iteration of `g` starting at `m₀`. -/
theorem mseq_eq_iterate (g : ℕ → ℕ) (m₀ : ℕ) : ∀ a, mseq g m₀ a = g^[a] m₀
  | 0 => rfl
  | a + 1 => by rw [mseq_succ, mseq_eq_iterate g m₀ a, Function.iterate_succ_apply']

/-- The word count `cntW N D` is the `D`-fold iterate of `c ↦ N + 1 + c²` at `N + 1`. -/
theorem cntW_eq_iterate (N : ℕ) : ∀ D, cntW N D = (fun c => N + 1 + c * c)^[D] (N + 1)
  | 0 => rfl
  | D + 1 => by rw [cntW, cntW_eq_iterate N D, Function.iterate_succ_apply']

/-- The integers of a pair setup as a code type. -/
abbrev PairT : SymPlGH.Algorithm.Language.Ty :=
  .prod .nat (.prod .nat (.prod .nat (.prod .nat (.prod .nat (.prod .nat .nat)))))

section Comp

open SymPlGH.Algorithm

private theorem hpow : Primrec₂ (fun a b : ℕ => a ^ b) := primrec₂_natPow

/-- The function `cntW` is primitive recursive. -/
theorem cntW_primrec : Primrec₂ cntW := by
  have h : Primrec₂ fun N D : ℕ => (fun c => N + 1 + c * c)^[D] (N + 1) :=
    Primrec.nat_iterate Primrec.snd (Primrec.succ.comp Primrec.fst)
      (Primrec.nat_add.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.nat_mul.comp Primrec.snd Primrec.snd)).to₂
  exact h.of_eq fun N D => (cntW_eq_iterate N D).symm

/-- The query bound `qBound` is primitive recursive. -/
theorem qBound_primrec : Primrec₂ qBound := by
  have h1 := cntW_primrec
  exact (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp h1 h1) (hpow.comp (Primrec.const 2) (Primrec.succ.comp Primrec.snd)))
    Primrec.fst) (Primrec.const 1)).to₂

/-- The leaf bound `hLeaves` is primitive recursive. -/
theorem hLeaves_primrec : Primrec hLeaves :=
  Primrec.nat_mul.comp (Primrec.const 4) (hpow.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 3))
    (Primrec.const 2))

/-- The block bound `blockBound` is primitive recursive. -/
theorem blockBound_primrec : Primrec blockBound :=
  Primrec.nat_mul.comp (hpow.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.succ)
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))
    (hpow.comp Primrec.succ (Primrec.const 4))

variable {α : Type} [Primcodable α] {fn fp fk fd fc : α → ℕ}
  (hn : Primrec fn) (hp : Primrec fp) (hk : Primrec fk) (hd : Primrec fd) (hc : Primrec fc)
include hn hp hk

/-- The pair-criterion integer `pDl` is primitive recursive in its arguments. -/
theorem pDl_primrec' : Primrec fun a => pDl (fn a) (fp a) := by
  unfold pDl
  have hpp := Primrec.succ.comp (Primrec.nat_mul.comp hp hp)
  exact Primrec.nat_mul.comp (Primrec.nat_add.comp hn (Primrec.nat_mul.comp hn hn))
    (Primrec.nat_mul.comp hpp hpp)

/-- The pair-criterion integer `pRm` is primitive recursive in its arguments. -/
theorem pRm_primrec' : Primrec fun a => pRm (fn a) (fp a) (fk a) := by
  unfold pRm
  exact Primrec.nat_mul.comp (Primrec.nat_max.comp hk (Primrec.nat_mul.comp hn
      (Primrec.succ.comp (Primrec.nat_mul.comp hp hp))))
    (Primrec.nat_mul.comp (hpow.comp (Primrec.succ.comp hp) hn) hk)

/-- The pair-criterion integer `pNl` is primitive recursive in its argument. -/
theorem pNl_primrec' : Primrec fun a => pNl (fn a) :=
  Primrec.nat_add.comp (Primrec.const 2) (hpow.comp (Primrec.const 2) (Primrec.succ.comp hn))

/-- The pair-criterion integer `pNb` is primitive recursive in its arguments. -/
theorem pNb_primrec' : Primrec fun a => pNb (fn a) (fp a) (fk a) := by
  unfold pNb
  have h := pRm_primrec' hn hp hk
  exact hpow.comp (Primrec.nat_mul.comp h h) (Primrec.const 2)

/-- The pair-criterion integer `pRQ` is primitive recursive in its arguments. -/
theorem pRQ_primrec' : Primrec fun a => pRQ (fn a) (fp a) (fk a) := by
  unfold pRQ
  have h := pNl_primrec' hn hp hk
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp h h) (pNb_primrec' hn hp hk)

/-- The pair-criterion integer `pP0` is primitive recursive in its arguments. -/
theorem pP0_primrec' : Primrec fun a => pP0 (fn a) (fp a) (fk a) := by
  unfold pP0
  exact Primrec.nat_max.comp (Primrec.const 1) (Primrec.nat_mul.comp (pDl_primrec' hn hp hk) hk)

/-- `pDm` is primitive recursive as a function of the tuple of its arguments. -/
theorem pDm_primrec' : Primrec fun a => pDm (fn a) (fp a) (fk a) := by
  unfold pDm
  exact Primrec.succ.comp (Primrec.nat_add.comp (Primrec.nat_add.comp hk (pDl_primrec' hn hp hk))
    (pRm_primrec' hn hp hk))

include hd in
/-- `sharpSeq` is primitive recursive as a function of the tuple of its arguments. -/
theorem sharpSeq_primrec' : Primrec₂ fun a j => sharpSeq (pGl (fn a) (fd a)) j := by
  have hE : Primrec fun a : α => pE (fn a) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hn) (Primrec.const 2)
  have hG : Primrec₂ fun a m => 2 * (pGl (fn a) (fd a) m + m) := by
    unfold pGl
    exact (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
        (Primrec.nat_mul.comp (Primrec.const 2) (hE.comp Primrec.fst))) (Primrec.const 4))
        (Primrec.nat_mul.comp (hE.comp Primrec.fst) (hd.comp Primrec.fst))) Primrec.snd)).to₂
  have h : Primrec₂ fun a j => (fun m => 2 * (pGl (fn a) (fd a) m + m))^[j] 6 :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 6) (hG.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  exact h.of_eq fun a j => (mseq_eq_iterate _ 6 j).symm

end Comp

/-- Taking the component `.1` of a tuple is primitive recursive. -/
theorem pr_n : Primrec fun x : PairInts => x.1 := Primrec.fst
/-- Taking the component `.2.1` of a tuple is primitive recursive. -/
theorem pr_p : Primrec fun x : PairInts => x.2.1 := Primrec.fst.comp Primrec.snd
/-- Taking the component `.2.2.1` of a tuple is primitive recursive. -/
theorem pr_k : Primrec fun x : PairInts => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
/-- Taking the component `.2.2.2.1` of a tuple is primitive recursive. -/
theorem pr_d : Primrec fun x : PairInts => x.2.2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
/-- Taking the component `.2.2.2.2.1` of a tuple is primitive recursive. -/
theorem pr_c : Primrec fun x : PairInts => x.2.2.2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
/-- Taking the component `.2.2.2.2.2.1` of a tuple is primitive recursive. -/
theorem pr_l : Primrec fun x : PairInts => x.2.2.2.2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
/-- Taking the component `.2.2.2.2.2.2` of a tuple is primitive recursive. -/
theorem pr_e : Primrec fun x : PairInts => x.2.2.2.2.2.2 :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

/-- `SymPlGH.Decision.Bounds.treeHeight` is computable as a function of the tuple of its arguments. -/
theorem treeArg_computable : Computable fun x : PairT.denote =>
    SymPlGH.Decision.Bounds.treeHeight (2 * (x.2.2.1 * x.2.2.1 + 1) * pP0 x.1 x.2.1 x.2.2.1 * pP0 x.1 x.2.1 x.2.2.1)
      (fun j => sharpSeq (pGl x.1 x.2.2.2.1) (pRQ x.1 x.2.1 x.2.2.1 + (j + 1))) := by
  have hrq := pRQ_primrec' pr_n pr_p pr_k
  have hp0 := pP0_primrec' pr_n pr_p pr_k
  have hs := sharpSeq_primrec' pr_n pr_p pr_k pr_d
  have hK : Computable fun x : PairT.denote =>
      2 * (x.2.2.1 * x.2.2.1 + 1) * pP0 x.1 x.2.1 x.2.2.1 * pP0 x.1 x.2.1 x.2.2.1 :=
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.succ.comp (Primrec.nat_mul.comp pr_k pr_k))) hp0) hp0).to_comp
  have hB : Computable₂ fun (x : PairT.denote) (j : ℕ) =>
      sharpSeq (pGl x.1 x.2.2.2.1) (pRQ x.1 x.2.1 x.2.2.1 + (j + 1)) :=
    (hs.comp Primrec.fst (Primrec.nat_add.comp (hrq.comp Primrec.fst)
      (Primrec.succ.comp Primrec.snd))).to_comp
  exact SymPlGH.Decision.Bounds.treeHeight_computable (σ := PairT) _ _ hK hB

/-- `pA` is computable as a function of the tuple of its arguments. -/
theorem pA_computable : Computable fun x : PairInts => pA x.1 x.2.1 x.2.2.1 x.2.2.2.1 :=
  Primrec.nat_add.to_comp.comp (pRQ_primrec' pr_n pr_p pr_k).to_comp treeArg_computable

/-- `pM` is computable as a function of the tuple of its arguments. -/
theorem pM_computable : Computable fun x : PairInts => pM x.1 x.2.1 x.2.2.1 x.2.2.2.1 :=
  (sharpSeq_primrec' pr_n pr_p pr_k pr_d).to_comp.comp Computable.id pA_computable

/-- `pLw` is computable as a function of the tuple of its arguments. -/
theorem pLw_computable : Computable fun x : PairInts => pLw x.1 x.2.1 x.2.2.1 x.2.2.2.1 := by
  have hE : Primrec fun x : PairInts => pE x.1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) pr_n) (Primrec.const 2)
  have hadd := Primrec.nat_add.to_comp
  exact hadd.comp (hadd.comp (hadd.comp pM_computable hE.to_comp) pr_d.to_comp) (Computable.const 4)

/-- `pNs` is computable as a function of the tuple of its arguments. -/
theorem pNs_computable : Computable fun x : PairInts => pNs x.1 x.2.1 x.2.2.1 x.2.2.2.1 := by
  have hp0 := pP0_primrec' pr_n pr_p pr_k
  exact Primrec.nat_add.to_comp.comp (Computable.const 2) (Primrec.nat_mul.to_comp.comp
    (Primrec.succ.comp (Primrec.nat_mul.comp pr_k pr_k)).to_comp (Primrec.nat_mul.to_comp.comp
      (hpow.to_comp.comp (Computable.const 2) (Primrec.succ.to_comp.comp pM_computable))
      (hpow.to_comp.comp hp0.to_comp pM_computable)))

/-- `pSlots` is computable as a function of the tuple of its arguments. -/
theorem pSlots_computable : Computable fun x : PairInts => pSlots x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 := by
  have hNl := pNl_primrec' pr_n pr_p pr_k
  have hNb := pNb_primrec' pr_n pr_p pr_k
  have hbb := blockBound_primrec.comp pr_n
  have h1 : Primrec fun x : PairInts => x.2.2.2.2.1 + 4 + 2 * pNl x.1 +
      (pNl x.1 + 1) * ((pNl x.1 + 1) * pNb x.1 x.2.1 x.2.2.1) + pNl x.1 * (pNl x.1 * blockBound x.1) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp pr_c
      (Primrec.const 4)) (Primrec.nat_mul.comp (Primrec.const 2) hNl))
      (Primrec.nat_mul.comp (Primrec.succ.comp hNl) (Primrec.nat_mul.comp (Primrec.succ.comp hNl) hNb)))
      (Primrec.nat_mul.comp hNl (Primrec.nat_mul.comp hNl hbb))
  have h2 : Primrec fun x : PairInts => 2 * ((pNl x.1 + 1) * x.2.2.1) :=
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.succ.comp hNl) pr_k)
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp h1.to_comp pNs_computable) h2.to_comp

/-- The pair-criterion bound `pB0` is computable from its five integer inputs. -/
theorem pB0_computable : Computable fun x : PairInts => pB0 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 := by
  have hNl := pNl_primrec' pr_n pr_p pr_k
  have hDm := pDm_primrec' pr_n pr_p pr_k
  have hbb := blockBound_primrec.comp pr_n
  have hadd := Primrec.nat_add.to_comp
  have h1 : Computable fun x : PairInts =>
      pDm x.1 x.2.1 x.2.2.1 ^ pLw x.1 x.2.1 x.2.2.1 x.2.2.2.1 + pSlots x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 +
        2 * pLw x.1 x.2.1 x.2.2.1 x.2.2.2.1 + 4 :=
    hadd.comp (hadd.comp (hadd.comp (hpow.to_comp.comp hDm.to_comp pLw_computable) pSlots_computable)
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) pLw_computable)) (Computable.const 4)
  have h2 : Primrec fun x : PairInts => pNl x.1 + 2 + x.2.2.1 + blockBound x.1 + pDm x.1 x.2.1 x.2.2.1 :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp hNl
      (Primrec.const 2)) pr_k) hbb) hDm
  refine (hadd.comp h1 h2.to_comp).of_eq fun x => ?_
  unfold pB0; ring

/-- The shape-norm bound `pairNorm` of the bounded pair theorem is computable. -/
theorem pairNorm_computable : Computable pairNorm := by
  have hBf : Computable fun x : PairInts => pBf x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 :=
    Primrec.nat_add.to_comp.comp pB0_computable (qBound_primrec.to_comp.comp (Computable.const 2)
      (hLeaves_primrec.to_comp.comp pB0_computable))
  have h := shapeNorm_computable.comp (hBf.pair (pr_l.to_comp.pair pr_e.to_comp))
  refine h.of_eq fun x => ?_
  simp only [pairNorm, pairParams]

end SymPlGH.Decision.Bounded
