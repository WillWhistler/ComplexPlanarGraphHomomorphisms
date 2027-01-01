module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.RefinementSigns
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.Statements
public import SymPlGH.Evaluation.Odd.Overlap.Programs.CompressedOverlap

/-!
# The overlap along a refinement

See Lemma 10.8 and Theorem 15.22.

For a refinement `R` (every site type an ordered graded tensor product of `width` factor types, by an
even isometry) and its law on the spinor list (every block spinor carried to the factor word of its
block is a scalar times a product of blocks of a second list), a pair of block lists on a word is
carried to the pair `refineRaw` on the factor word: the block of a site list at positions `ps` is
replaced by the blocks of its law, read on the word through `l ↦ (expand w ps)[l]`.

* `transported_product`: the transport `∑_x T(x, x') a(x)` of a product state is the product of the
  scalars times the refined product state at `x'` (the Koszul signs by `Koszul.kz_refined`);
* `sum_kernel`: the transport is an isometry, `∑_{x'} conj T(y, x') T(x, x') = [x = y]`;
* `overlapValue_refineRaw`: `b^* a = (∏ s_A) conj(∏ s_B) b'^* a'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open Koszul
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {S S' : SiteAlphabet}

namespace Refinement

variable {K : Type} [Field K] (R : Refinement S S' K)

/-- Each site has `width` factors. -/
theorem length_factors (t : Fin S.types) : (R.factors t).length = R.width := by simp [factors]

/-- The factor word of `u` has length `width · |u|`. -/
theorem length_factorWord (u : List (Fin S.types)) : (R.factorWord u).length = R.width * u.length := by
  induction u with
  | nil => simp [factorWord]
  | cons t u ih =>
    simp only [factorWord, List.flatMap_cons, List.length_append] at ih ⊢
    rw [ih, length_factors, List.length_cons, Nat.mul_succ, Nat.add_comm]

/-- The factor word at `p · width + f` is the `f`-th factor of the `p`-th letter. -/
theorem factorWord_getElem? (u : List (Fin S.types)) {p f : ℕ} (hp : p < u.length)
    (hf : f < R.width) : (R.factorWord u)[p * R.width + f]? = some (R.factor u[p] ⟨f, hf⟩) := by
  induction u generalizing p with
  | nil => simp at hp
  | cons t u ih =>
    simp only [factorWord, List.flatMap_cons] at ih ⊢
    cases p with
    | zero =>
      rw [List.getElem?_append_left (by rw [length_factors]; omega)]
      simp [factors, hf]
    | succ p =>
      rw [List.getElem?_append_right (by rw [length_factors]; nlinarith), length_factors]
      have : (p + 1) * R.width + f - R.width = p * R.width + f := by rw [Nat.succ_mul]; omega
      rw [this, ih (by simpa using hp)]
      simp

/-- The factor indices of the group of the position `p`. -/
def chunk {u : List (Fin S.types)} (x' : Assignment (R.factorWord u)) (p : ℕ) : List ℕ :=
  (List.range R.width).map fun f => letterAt x' (p * R.width + f)

/-- The transport coefficient at a position. -/
def kernelAt {u : List (Fin S.types)} (x' : Assignment (R.factorWord u)) (x : Assignment u) (p : ℕ) :
    K :=
  if h : p < u.length then R.iso u[p] (x ⟨p, h⟩) (R.chunk x' p) else 1

/-- The transport `T(x, x') = ∏_p iso(u_p, x_p, chunk_p x')` of the product basis vector `x` of
the word `u` at the factor assignment `x'`. -/
def kernel {u : List (Fin S.types)} (x' : Assignment (R.factorWord u)) (x : Assignment u) : K :=
  ∏ i : Fin u.length, R.kernelAt x' x i

/-- The parities of the chunk of a refined assignment at the letter `p` are the parities of the
    assignment at the positions `p · width + f` for `f < width`. -/
theorem letterParities_chunk {u : List (Fin S.types)} (x' : Assignment (R.factorWord u)) {p : ℕ}
    (hp : p < u.length) :
    letterParities S' (R.factors u[p]) (R.chunk x' p) =
      (List.range R.width).map fun f => parityAt x' (p * R.width + f) := by
  apply List.ext_getElem
  · simp [letterParities, chunk, factors]
  · intro f h1 h2
    have hf : f < R.width := by simpa using h2
    have hget := R.factorWord_getElem? u hp hf
    have hlt : p * R.width + f < (R.factorWord u).length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hget
      exact absurd hget (by simp)
    have he : (R.factorWord u)[p * R.width + f] = R.factor u[p] ⟨f, hf⟩ := by
      rw [List.getElem?_eq_getElem hlt] at hget
      exact Option.some.inj hget
    simp only [letterParities, chunk, factors, List.getElem_zipWith, List.getElem_ofFn,
      List.getElem_map, List.getElem_range, parityAt, hlt, ↓reduceDIte, letterAt]
    rw [he]

/-- The total parity of the chunk at a letter is the grouped parity. -/
theorem sum_letterParities_chunk {u : List (Fin S.types)} (x' : Assignment (R.factorWord u)) {p : ℕ}
    (hp : p < u.length) :
    (letterParities S' (R.factors u[p]) (R.chunk x' p)).sum = groupPar R.width (parityAt x') p := by
  rw [R.letterParities_chunk x' hp]
  rfl

/-- The transport of the letters of a block is the product of the transport coefficients at its
positions. -/
theorem transport_eq {u : List (Fin S.types)} (x' : Assignment (R.factorWord u)) (x : Assignment u) :
    ∀ (ps : List ℕ) (s : List (Fin S.types)), ps.map (fun p => u[p]?) = s.map some →
      R.transport s (ps.map (letterAt x)) ((expand R.width ps).map (letterAt x')) =
        (ps.map (R.kernelAt x' x)).prod
  | [], [], _ => by simp [transport]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: ps, t :: s, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hp, hrest⟩ := h
    have hpl : p < u.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hp
      exact absurd hp (by simp)
    have ht : u[p] = t := by
      rw [List.getElem?_eq_getElem hpl] at hp
      exact Option.some.inj hp
    rw [List.map_cons, List.map_cons, List.prod_cons, expand_cons, List.map_append,
      ← transport_eq x' x ps s hrest]
    simp only [transport]
    have hlen : ((List.range R.width).map (fun f => p * R.width + f)).map (letterAt x') =
        R.chunk x' p := by simp [chunk, List.map_map, Function.comp_def]
    have hlen' : (((List.range R.width).map (fun f => p * R.width + f)).map (letterAt x')).length =
        R.width := by simp
    rw [List.take_left' hlen', List.drop_left' hlen', hlen]
    congr 1
    subst ht
    have hx : letterAt x p < S.spin u[p] := by
      simp only [letterAt, hpl, ↓reduceDIte]; exact (x ⟨p, hpl⟩).isLt
    simp only [hx, ↓reduceDIte, kernelAt, hpl]
    congr 1
    ext
    simp [letterAt, hpl]

end Refinement

/-- The Koszul exponent depends only on the parities at the listed positions. -/
theorem Koszul.kz_congr {q q' : ℕ → ZMod 2} {l : List ℕ} (h : ∀ x ∈ l, q x = q' x) : kz q l = kz q' l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [kz]
    rw [ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    congr 1
    congr 1
    apply List.map_congr_left
    intro y hy
    rw [h x (by simp), h y (List.mem_cons_of_mem _ hy)]

namespace Refinement

variable {L' : ExactFieldPresentation} (R : Refinement S S' L'.K)

/-- The spinor list of the factor groups of a word (the coefficients are not used). -/
abbrev groupSpinors (u : List (Fin S.types)) : SpinorList L' S' where
  size := u.length
  sites p := R.factors u[p]
  coeff _ _ := 0

/-- The blocks of the factor groups of a word. -/
def groupBlocks (u : List (Fin S.types)) : List (Block (R.groupSpinors (L' := L') u).size) :=
  (List.finRange u.length).map fun p => (p, (List.range R.width).map fun f => p.val * R.width + f)

/-- The positions of the group blocks are the range of the factor word. -/
theorem positions_groupBlocks (u : List (Fin S.types)) :
    positions (R.groupBlocks (L' := L') u) = List.range (R.width * u.length) := by
  rw [range_mul_eq_expand]
  unfold positions groupBlocks expand
  rw [List.flatMap_map]
  have : List.range' 0 u.length = (List.finRange u.length).map Fin.val := by
    rw [List.map_coe_finRange_eq_range, List.range_eq_range']
  rw [this, List.flatMap_map]

/-- The group blocks cover the factor word. -/
theorem cover_groupBlocks (u : List (Fin S.types)) :
    BlocksCover (R.groupSpinors (L' := L') u) (R.factorWord u) (R.groupBlocks (L' := L') u) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [positions_groupBlocks]; exact List.nodup_range
  · intro β hβ
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hβ
    simp only [groupSpinors, factors, List.map_map]
    apply List.ext_getElem
    · simp
    · intro f h1 h2
      have hf : f < R.width := by simpa using h1
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply, List.getElem_ofFn]
      exact R.factorWord_getElem? u p.isLt hf
  · intro q
    rw [positions_groupBlocks, List.mem_range, R.length_factorWord]

/-- **The transport is an isometry**: `∑_{x'} conj T(y, x') T(x, x') = [x = y]`. -/
theorem sum_kernel {conj : L'.K →+* L'.K} (hiso : R.Isometry conj) (u : List (Fin S.types))
    (x y : Assignment u) :
    ∑ x' : Assignment (R.factorWord u), conj (R.kernel x' y) * R.kernel x' x =
      if x = y then 1 else 0 := by
  classical
  set G : Block (R.groupSpinors (L' := L') u).size → List ℕ → L'.K := fun β ℓ =>
    conj (R.iso u[β.1.val] (y β.1) ℓ) * R.iso u[β.1.val] (x β.1) ℓ
  have hterm : ∀ x' : Assignment (R.factorWord u), conj (R.kernel x' y) * R.kernel x' x =
      ((R.groupBlocks (L' := L') u).map fun β => G β (β.2.map (letterAt x'))).prod := by
    intro x'
    unfold kernel
    rw [map_prod, ← Finset.prod_mul_distrib, groupBlocks, List.map_map, ← List.ofFn_eq_map,
      List.prod_ofFn]
    apply Finset.prod_congr rfl
    intro p _
    simp only [kernelAt, p.isLt, ↓reduceDIte, G, Function.comp_apply, chunk, List.map_map]
    rfl
  simp only [hterm]
  rw [Factor.sum_prod_blocks (R.groupSpinors (L' := L') u) (R.groupBlocks u) (R.cover_groupBlocks u) G]
  have hblock : ∀ β ∈ R.groupBlocks (L' := L') u,
      ∑ ℓ ∈ Factor.validLists ((R.groupSpinors (L' := L') u).sites β.1), G β ℓ =
        if x β.1 = y β.1 then 1 else 0 := by
    intro β _
    have := hiso u[β.1] (y β.1) (x β.1)
    have h2 : (if y β.1 = x β.1 then (1 : L'.K) else 0) = if x β.1 = y β.1 then 1 else 0 := by
      by_cases h : x β.1 = y β.1
      · simp [h]
      · simp [h, Ne.symm h]
    exact this.trans h2
  rw [List.map_congr_left hblock, groupBlocks, List.map_map, ← List.ofFn_eq_map, List.prod_ofFn]
  by_cases h : x = y
  · subst h; simp
  · simp only [h, ↓reduceIte]
    obtain ⟨p, hp⟩ : ∃ p, x p ≠ y p := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hp])

end Refinement

section Law

variable {L L' : ExactFieldPresentation} {spinors : SpinorList L S} {ι : L.K →+* L'.K}
  {R : Refinement S S' L'.K} {spinors' : SpinorList L' S'}
  (law : RefinementLaw spinors ι R spinors')

/-- The blocks of the law of a block at positions `ps`, read on the factor word. -/
def refineBlock (β : Block spinors.size) : List (Block spinors'.size) :=
  (law.blocks β.1).map fun β' => (β'.1, β'.2.map fun l => (expand R.width β.2).getD l 0)

/-- The refined block list. -/
def refineBlocks (bl : List (Block spinors.size)) : List (Block spinors'.size) :=
  bl.flatMap (refineBlock law)

/-- **The refined pair** on the factor word. -/
def refineRaw (raw : RawProductPair S spinors.size) : RawProductPair S' spinors'.size :=
  (R.factorWord raw.1, (refineBlocks law raw.2.1, refineBlocks law raw.2.2))

/-- The positions of the refined blocks are, block by block, the positions of the law blocks read
    through the expansion of the block positions. -/
theorem positions_refineBlocks (bl : List (Block spinors.size)) :
    positions (refineBlocks law bl) =
      bl.flatMap fun β => (positions (law.blocks β.1)).map fun l => (expand R.width β.2).getD l 0 := by
  induction bl with
  | nil => rfl
  | cons β bl ih =>
    simp only [refineBlocks, List.flatMap_cons, positions] at ih ⊢
    rw [List.flatMap_append, ih]
    congr 1
    simp [refineBlock, List.flatMap_map, List.map_flatMap]

/-- The factor types of a block read on the word are those of its own factor word. -/
theorem local_type {u : List (Fin S.types)} (β : Block spinors.size)
    (hfit : β.2.map (fun p => u[p]?) = (spinors.sites β.1).map some) {l : ℕ}
    (hl : l < (R.factorWord (spinors.sites β.1)).length) :
    ∃ h : (expand R.width β.2).getD l 0 < (R.factorWord u).length,
      (R.factorWord u)[(expand R.width β.2).getD l 0] = (R.factorWord (spinors.sites β.1))[l] := by
  have hlen : β.2.length = (spinors.sites β.1).length := by simpa using congrArg List.length hfit
  rw [R.length_factorWord] at hl
  have hw : 0 < R.width := Nat.pos_of_ne_zero fun h => by simp [h] at hl
  have hg : l / R.width < β.2.length := by
    rw [hlen, Nat.div_lt_iff_lt_mul hw]; linarith [Nat.mul_comm R.width (spinors.sites β.1).length]
  have hf := Nat.mod_lt l hw
  have hl' : l = l / R.width * R.width + l % R.width := (Nat.div_add_mod' l R.width).symm
  have hφ : (expand R.width β.2).getD l 0 = β.2[l / R.width] * R.width + l % R.width := by
    conv_lhs => rw [hl']
    exact getD_expand R.width β.2 hg hf
  have hu : u[β.2[l / R.width]]? = some (spinors.sites β.1)[l / R.width] := by
    have := congrArg (fun m => m[l / R.width]?) hfit
    simpa [List.getElem?_eq_getElem hg, List.getElem?_eq_getElem (hlen ▸ hg)] using this
  have hpu : β.2[l / R.width] < u.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hu
    exact absurd hu (by simp)
  have hut : u[β.2[l / R.width]] = (spinors.sites β.1)[l / R.width] := by
    rw [List.getElem?_eq_getElem hpu] at hu; exact Option.some.inj hu
  have e1 := R.factorWord_getElem? u hpu hf
  have e2 := R.factorWord_getElem? (spinors.sites β.1) (hlen ▸ hg) hf
  rw [← hl'] at e2
  rw [← hφ] at e1
  have h1 : (expand R.width β.2).getD l 0 < (R.factorWord u).length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at e1
    exact absurd e1 (by simp)
  refine ⟨h1, ?_⟩
  rw [List.getElem?_eq_getElem h1] at e1
  rw [List.getElem?_eq_getElem (by rw [R.length_factorWord]; exact hl)] at e2
  rw [Option.some.inj e1, Option.some.inj e2, hut]

/-- The assignment of the factor word of a block read from an assignment of the factor word. -/
def localAssign {u : List (Fin S.types)} (β : Block spinors.size)
    (hfit : β.2.map (fun p => u[p]?) = (spinors.sites β.1).map some)
    (x' : Assignment (R.factorWord u)) : Assignment (R.factorWord (spinors.sites β.1)) :=
  fun l => ⟨letterAt x' ((expand R.width β.2).getD l 0), by
    obtain ⟨h, he⟩ := local_type (R := R) β hfit l.isLt
    simp only [letterAt, h, ↓reduceDIte]
    exact lt_of_lt_of_eq (x' ⟨_, h⟩).isLt (congrArg S'.spin he)⟩

/-- The letter of the local assignment of a block is the letter of the refined assignment at the
    expanded position. -/
theorem letterAt_localAssign {u : List (Fin S.types)} (β : Block spinors.size)
    (hfit : β.2.map (fun p => u[p]?) = (spinors.sites β.1).map some)
    (x' : Assignment (R.factorWord u)) {l : ℕ} (hl : l < (R.factorWord (spinors.sites β.1)).length) :
    letterAt (localAssign β hfit x') l = letterAt x' ((expand R.width β.2).getD l 0) := by
  simp [letterAt, hl, localAssign]

/-- The parity of the local assignment of a block is the parity of the refined assignment at the
    expanded position. -/
theorem parityAt_localAssign {u : List (Fin S.types)} (β : Block spinors.size)
    (hfit : β.2.map (fun p => u[p]?) = (spinors.sites β.1).map some)
    (x' : Assignment (R.factorWord u)) {l : ℕ} (hl : l < (R.factorWord (spinors.sites β.1)).length) :
    parityAt (localAssign β hfit x') l = parityAt x' ((expand R.width β.2).getD l 0) := by
  obtain ⟨h, he⟩ := local_type (R := R) β hfit hl
  simp only [parityAt, hl, h, ↓reduceDIte, localAssign, letterAt]
  rw [he]

/-- The values of the local assignment of a block are the letters at its expanded positions. -/
theorem ofFn_localAssign {u : List (Fin S.types)} (β : Block spinors.size)
    (hfit : β.2.map (fun p => u[p]?) = (spinors.sites β.1).map some)
    (x' : Assignment (R.factorWord u)) :
    (List.ofFn fun l => (localAssign β hfit x' l).val) =
      (expand R.width β.2).map (letterAt x') := by
  have hlen : β.2.length = (spinors.sites β.1).length := by simpa using congrArg List.length hfit
  apply List.ext_getElem
  · simp [R.length_factorWord, length_expand, hlen]
  · intro l h1 h2
    simp only [List.getElem_ofFn, List.getElem_map, localAssign]
    rw [List.getD_eq_getElem _ _ (by simpa using h2)]

/-- The product value of a local assignment is a Koszul sign times the product of the refined block
    coefficients. -/
theorem productValue_localAssign {u : List (Fin S.types)} (β : Block spinors.size)
    (hfit : β.2.map (fun p => u[p]?) = (spinors.sites β.1).map some)
    (x' : Assignment (R.factorWord u)) :
    productValue spinors' (law.blocks β.1) (localAssign β hfit x') =
      signOf L' (kz (parityAt x' ∘ fun l => (expand R.width β.2).getD l 0) (positions (law.blocks β.1))) *
        ((law.blocks β.1).map fun β' => spinors'.coeff β'.1
          (β'.2.map (letterAt x' ∘ fun l => (expand R.width β.2).getD l 0))).prod := by
  have hlt : ∀ l ∈ positions (law.blocks β.1), l < (R.factorWord (spinors.sites β.1)).length :=
    fun l hl => ((law.cover β.1).2 l).mp hl
  unfold productValue
  rw [koszulExponent_eq_kz, kz_congr fun l hl => parityAt_localAssign β hfit x' (hlt l hl)]
  congr 1
  congr 1
  apply List.map_congr_left
  intro β' hβ'
  congr 1
  apply List.map_congr_left
  intro l hl
  exact letterAt_localAssign β hfit x' (hlt l (List.mem_flatMap.mpr ⟨β', hβ', hl⟩))

/-- The positions of the refined blocks of a fitting block are a permutation of the expanded range. -/
theorem perm_positions_law {u : List (Fin S.types)} (β : Block spinors.size)
    (hfit : β.2.map (fun p => u[p]?) = (spinors.sites β.1).map some) :
    (positions (law.blocks β.1)).Perm (List.range (R.width * β.2.length)) := by
  have hlen : β.2.length = (spinors.sites β.1).length := by simpa using congrArg List.length hfit
  rw [List.perm_ext_iff_of_nodup (law.cover β.1).1.1 List.nodup_range]
  intro l
  rw [(law.cover β.1).2 l, List.mem_range, R.length_factorWord, hlen]

/-- **The transport of a product state is the refined product state** times the scalars of the
law. -/
theorem transported_product (hev : R.Even) {u : List (Fin S.types)} (A : List (Block spinors.size))
    (cover : BlocksCover spinors u A) (x' : Assignment (R.factorWord u)) :
    ∑ x : Assignment u, R.kernel x' x * productValue (spinors.map ι) A x =
      (A.map fun β => law.scalar β.1).prod * productValue spinors' (refineBlocks law A) x' := by
  classical
  set π := groupPar R.width (parityAt x')
  have hfit : ∀ β ∈ A, β.2.map (fun p => u[p]?) = (spinors.sites β.1).map some :=
    fun β hβ => cover.1.2 β hβ
  have hposlt : ∀ p ∈ positions A, p < u.length := fun p hp => (cover.2 p).mp hp
  have step1 : ∀ x : Assignment u, R.kernel x' x * productValue (spinors.map ι) A x =
      signOf L' (kz π (positions A)) *
        (R.kernel x' x * (A.map fun β => ι (spinors.coeff β.1 (β.2.map (letterAt x)))).prod) := by
    intro x
    by_cases hK : R.kernel x' x = 0
    · simp [hK]
    · have hpar : ∀ p ∈ positions A, parityAt x p = π p := by
        intro p hp
        have hpl := hposlt p hp
        have hk : R.kernelAt x' x p ≠ 0 := by
          intro h0
          apply hK
          exact Finset.prod_eq_zero (Finset.mem_univ ⟨p, hpl⟩) h0
        simp only [Refinement.kernelAt, hpl, ↓reduceDIte] at hk
        have := hev _ _ _ hk
        rw [R.sum_letterParities_chunk x' hpl] at this
        simp only [parityAt, hpl, ↓reduceDIte]
        exact this
      unfold productValue
      rw [koszulExponent_eq_kz, kz_congr hpar]
      ring
  set G : Block spinors.size → List ℕ → L'.K := fun β ℓ =>
    R.transport (spinors.sites β.1) ℓ ((expand R.width β.2).map (letterAt x')) * ι (spinors.coeff β.1 ℓ)
  have step2 : ∀ x : Assignment u,
      R.kernel x' x * (A.map fun β => ι (spinors.coeff β.1 (β.2.map (letterAt x)))).prod =
        (A.map fun β => G β (β.2.map (letterAt x))).prod := by
    intro x
    unfold Refinement.kernel
    rw [Compress.prod_positions spinors A cover (R.kernelAt x' x), ← List.prod_map_mul]
    congr 1
    apply List.map_congr_left
    intro β hβ
    simp only [G]
    rw [R.transport_eq x' x β.2 _ (hfit β hβ)]
  have step4 : ∀ β ∈ A, ∑ ℓ ∈ Factor.validLists (spinors.sites β.1), G β ℓ =
      law.scalar β.1 * (signOf L' (kz (parityAt x' ∘ fun l => (expand R.width β.2).getD l 0)
        (positions (law.blocks β.1))) *
        ((law.blocks β.1).map fun β' => spinors'.coeff β'.1
          (β'.2.map (letterAt x' ∘ fun l => (expand R.width β.2).getD l 0))).prod) := by
    intro β hβ
    rw [← productValue_localAssign law β (hfit β hβ) x', ← law.law β.1 (localAssign β (hfit β hβ) x'),
      ofFn_localAssign]
    apply Finset.sum_congr rfl
    intro ℓ _
    simp only [G]
    ring
  simp only [step1, ← Finset.mul_sum, step2]
  rw [Factor.sum_prod_blocks spinors A cover G, List.map_congr_left step4, List.prod_map_mul,
    List.prod_map_mul]
  unfold productValue
  rw [koszulExponent_eq_kz, positions_refineBlocks]
  have hk : kz (parityAt x') (A.flatMap fun β =>
        (positions (law.blocks β.1)).map fun l => (expand R.width β.2).getD l 0) =
      kz π (positions A) + (A.map fun β =>
        kz (parityAt x' ∘ fun l => (expand R.width β.2).getD l 0) (positions (law.blocks β.1))).sum := by
    have := kz_refined R.width (parityAt x') (A.map fun β => (β.2, positions (law.blocks β.1)))
      (by
        intro b hb
        obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hb
        exact perm_positions_law law β (hfit β hβ))
      (by simpa [List.flatMap_map, positions] using cover.1.1)
    simpa [List.flatMap_map, List.map_map, positions, Function.comp_def] using this
  rw [hk, Doubling.signOf_add, ← Doubling.prod_signOf]
  have hc : ((refineBlocks law A).map fun β'' => spinors'.coeff β''.1 (β''.2.map (letterAt x'))).prod =
      (A.map fun β => ((law.blocks β.1).map fun β' => spinors'.coeff β'.1
        (β'.2.map (letterAt x' ∘ fun l => (expand R.width β.2).getD l 0))).prod).prod := by
    have hpf : ∀ (l : List (Block spinors.size)) (f : Block spinors.size → List (Block spinors'.size))
        (g : Block spinors'.size → L'.K),
        ((l.flatMap f).map g).prod = (l.map fun a => ((f a).map g).prod).prod := by
      intro l f g
      induction l with
      | nil => rfl
      | cons a l ih => simp [List.flatMap_cons, List.prod_append, ih]
    unfold refineBlocks
    rw [hpf]
    congr 1
    apply List.map_congr_left
    intro β _
    simp [refineBlock, List.map_map, Function.comp_def]
  rw [hc]
  ring

/-- **The overlap along a refinement**: `b^* a = (∏ s_A) conj(∏ s_B) b'^* a'`. -/
theorem overlapValue_refineRaw {conj' : L'.K →+* L'.K} (hiso : R.Isometry conj') (hev : R.Even)
    (raw : RawProductPair S spinors.size) (hv : OverlapValid spinors raw) :
    overlapValue (spinors.map ι) conj' raw =
      (raw.2.1.map fun β => law.scalar β.1).prod * conj' ((raw.2.2.map fun β => law.scalar β.1).prod) *
        overlapValue spinors' conj' (refineRaw law raw) := by
  classical
  obtain ⟨u, A, B⟩ := raw
  have hA := transported_product law hev A hv.1
  have hB := transported_product law hev B hv.2
  have hR : overlapValue spinors' conj' (refineRaw law (u, A, B)) =
      ∑ x' : Assignment (R.factorWord u), conj' (productValue spinors' (refineBlocks law B) x') *
        productValue spinors' (refineBlocks law A) x' := rfl
  have hL : overlapValue (spinors.map ι) conj' (u, A, B) =
      ∑ x : Assignment u, conj' (productValue (spinors.map ι) B x) *
        productValue (spinors.map ι) A x := rfl
  rw [hR, hL, Finset.mul_sum]
  have step : ∀ x' : Assignment (R.factorWord u),
      (A.map fun β => law.scalar β.1).prod * conj' ((B.map fun β => law.scalar β.1).prod) *
        (conj' (productValue spinors' (refineBlocks law B) x') *
          productValue spinors' (refineBlocks law A) x') =
        ∑ y : Assignment u, ∑ x : Assignment u,
          conj' (productValue (spinors.map ι) B y) * productValue (spinors.map ι) A x *
            (conj' (R.kernel x' y) * R.kernel x' x) := by
    intro x'
    have e : (A.map fun β => law.scalar β.1).prod * conj' ((B.map fun β => law.scalar β.1).prod) *
        (conj' (productValue spinors' (refineBlocks law B) x') *
          productValue spinors' (refineBlocks law A) x') =
        conj' ((B.map fun β => law.scalar β.1).prod * productValue spinors' (refineBlocks law B) x') *
          ((A.map fun β => law.scalar β.1).prod * productValue spinors' (refineBlocks law A) x') := by
      rw [map_mul]; ring
    rw [e, ← hA x', ← hB x', map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro x _
    rw [map_mul]
    ring
  simp only [step]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, R.sum_kernel hiso u]
  rw [Finset.sum_eq_single y]
  · simp
  · intro x _ hxy; simp [hxy]
  · simp

end Law

end SymPlGH.Evaluation.Odd.Overlap
