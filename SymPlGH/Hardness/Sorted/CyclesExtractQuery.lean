module

public import SymPlGH.Hardness.Sorted.CyclesExtractReading
public import SymPlGH.Hardness.Sorted.CyclesExtractCounts
public import SymPlGH.Hardness.Sorted.CyclesExtractPalette
public import SymPlGH.Hardness.Sorted.CyclesExtractPower

/-!
# The queries of the extraction

See Lemma 27.12. Tied edges multiply by multiplying their
weights (`tiedEdge_mul`), so a chain of `j` seeds with weights
`(1/2, [h = g])` is `2^{-e}` times the tied edge of parameter `2^j` on the
group `g` and zero elsewhere (`seed_pow`). Over the extraction palette the
query code of chain length `j` is a well-formed plane code
(`extractionInput`), and its value, read in `ℂ`, is `2^{-e E}` times the
network value of the incidence network with the class tensors at the
constraints and that tied edge on every link (`holant_extractionInput`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles.Extract

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Boolean (Cube)
open SymPlGH SymPlGH.Statement SymPlGH.Bridge SymPlGH.Hardness.Sorted.PumpOne
open scoped Classical

variable {e : ℕ} {G : Type}

/-! ### Products of tied edges -/

/-- **Tied edges multiply by their weights.** -/
theorem tiedEdge_mul (group : Fin e → G) (w w' : G → Bool → ℂ) :
    tiedEdge group w * tiedEdge group w' =
      (2 : ℂ) ^ e • tiedEdge group (fun g t => w g t * w' g t) := by
  ext x y
  simp only [Matrix.mul_apply, tiedEdge, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  have hinner : ∀ c' : Cube e, ∑ z : Cube e, tiedWeight group w c * (chr c x * chr c z) *
      (tiedWeight group w' c' * (chr c' z * chr c' y)) =
      tiedWeight group w c * tiedWeight group w' c' * chr c x * chr c' y *
        ∑ z : Cube e, chr c z * chr c' z := by
    intro c'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  simp_rw [hinner, sum_chr_mul_chr, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  simp only [tiedWeight, ← Finset.prod_mul_distrib]
  ring

/-- Powers of a tied edge. -/
theorem tiedEdge_pow (group : Fin e → G) (w : G → Bool → ℂ) (j : ℕ) :
    tiedEdge group w ^ (j + 1) =
      ((2 : ℂ) ^ e) ^ j • tiedEdge group (fun g t => w g t ^ (j + 1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, Matrix.smul_mul, tiedEdge_mul, smul_smul, pow_succ]
    congr 2

/-- Scaling the weights of a tied edge by a constant. -/
theorem tiedEdge_smul_weight (group : Fin e → G) (w : G → Bool → ℂ) (a : ℂ) :
    tiedEdge group (fun g t => a * w g t) = (a ^ e) • tiedEdge group w := by
  ext x y
  simp only [tiedEdge, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, tiedWeight,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-- The seed weights at the group `g`: `1/2` on the empty character, the
indicator of `g` on the full one. -/
def seedW (g : G) : G → Bool → ℂ := fun h t => if t then (if h = g then 1 else 0) else 1 / 2

/-- The pin weights of parameter `s` at the group `g`. -/
def pinW (g : G) (s : ℂ) : G → Bool → ℂ := fun h t => if t then (if h = g then s else 0) else 1

/-- **A chain of seeds** is `2^{-e}` times the pin edge of parameter `2^j`. -/
theorem seed_pow (group : Fin e → G) (g : G) (j : ℕ) :
    tiedEdge group (seedW g) ^ (j + 1) =
      ((1 / 2 : ℂ) ^ e) • tiedEdge group (pinW g ((2 : ℂ) ^ (j + 1))) := by
  rw [tiedEdge_pow]
  have hw : (fun h t => seedW g h t ^ (j + 1)) =
      fun h t => (1 / 2 : ℂ) ^ (j + 1) * pinW g ((2 : ℂ) ^ (j + 1)) h t := by
    funext h t
    unfold seedW pinW
    by_cases ht : t <;> by_cases hg : h = g <;> simp [ht, hg]
  rw [hw, tiedEdge_smul_weight, smul_smul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  rw [← pow_mul (1 / 2 : ℂ) (j + 1) e, show (j + 1) * e = e * j + e by ring, pow_add, ← mul_assoc]
  simp only [← pow_mul]
  rw [← mul_pow]
  norm_num

/-! ### Rows over a palette given by labels -/

/-- A row whose label reads a signature has the value of that signature at its ports. -/
theorem rowValue_of_getElem? {K : Type} [Zero K] {d m : ℕ} (side : List (SymPlGH.Statement.Signature K d))
    (x : Fin m → Fin d) (l : ℕ) (ports : List (Fin m)) (σ : SymPlGH.Statement.Signature K d)
    (h : side[l]? = some σ) (ha : ports.length = σ.arity) :
    rowValue side x ⟨l, ports⟩ = σ.table (fun i => x (ports.get ⟨i.val, by omega⟩)) := by
  obtain ⟨hl, hget⟩ := List.getElem?_eq_some_iff.mp h
  subst hget
  simp [rowValue, hl, ha]

/-- A row whose label reads a signature of matching arity is valid. -/
theorem valid_of_getElem? {K : Type} {d m : ℕ} (side : List (SymPlGH.Statement.Signature K d)) (l : ℕ)
    (ports : List (Fin m)) (σ : SymPlGH.Statement.Signature K d) (h : side[l]? = some σ)
    (ha : ports.length = σ.arity) : Row.Valid side ⟨l, ports⟩ := by
  obtain ⟨hl, hget⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨hl, by simpa [List.get_eq_getElem, hget] using ha⟩

/-! ### The query codes -/

variable (F : ExactFieldPresentation) {d : ℕ} (cube : Fin d ≃ Cube e)
  (P : SymPlGH.Statement.Palette F.K d) (B : ℕ) (group : Fin e → G) (g : G)
  (wI : G → Bool → ℂ) (n : ℕ) (Q : Tensor e)
  (Ω : RawCode) (hL : ∀ edge : Fin Ω.edgeCount, (sidePorts Ω.left).count edge = 1)
  (hR : ∀ edge : Fin Ω.edgeCount, (sidePorts Ω.right).count edge = 1)

/-- The constraint labels: `0` (Ising) and `1` (the member). -/
def conLab (l : ℕ) : ℕ := if l = 0 then B + 2 else B + 3

/-- The code of the query of chain length `j`. -/
def queryCode (j : ℕ) : RawCode := extractionCode Ω hL j B (B + 4) (B + 1) (conLab B)

/-- The constraint rows of the incidence code are Ising rows of arity two
or member rows of arity `n`. -/
def LabelOK : Prop :=
  ∀ r ∈ Ω.right, (r.label = 0 ∧ r.ports.length = 2) ∨ (r.label = 1 ∧ r.ports.length = n)

include hR in
/-- Over a palette satisfying `PaletteShape`, for admissible labels, the query code of every chain
    length is well formed. -/
theorem queryCode_wellFormed (hP : PaletteShape F cube P B group (seedW g) wI n Q)
    (hlab : LabelOK n Ω) (j : ℕ) : (queryCode B Ω hL j).WellFormed P := by
  refine ⟨?_, ?_, fun x => extractionCode_left_count (Ω := Ω) (hleft := hL) (hright := hR) (j := j)
    (eqL := B) (isoL := B + 4) (seedL := B + 1) (conL := conLab B) x,
    fun x => extractionCode_right_count (Ω := Ω) (hleft := hL) (j := j)
    (eqL := B) (isoL := B + 4) (seedL := B + 1) (conL := conLab B) x⟩
  · intro row hrow
    have hrow' : row ∈ ringRows Ω j B ++ conRows Ω j (conLab B) ++ seedRows Ω j (B + 1) ++
      isoRows Ω j (B + 4) := hrow
    rcases List.mem_append.mp hrow' with h | h
    rotate_left
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      exact valid_of_getElem? _ _ _ _ hP.iso rfl
    rcases List.mem_append.mp h with h | h
    rotate_left
    · obtain ⟨_, _, h'⟩ := List.mem_flatMap.mp h
      obtain ⟨_, rfl⟩ := List.mem_ofFn.mp h'
      exact valid_of_getElem? _ _ _ _ hP.seed rfl
    rcases List.mem_append.mp h with h | h
    · obtain ⟨_, rfl⟩ := List.mem_ofFn.mp h
      exact valid_of_getElem? _ _ _ _ hP.eq rfl
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
      rcases hlab r hr with ⟨h0, hl⟩ | ⟨h1, hl⟩
      · have hc : conLab B r.label = B + 2 := by simp [conLab, h0]
        rw [hc]
        exact valid_of_getElem? _ _ _ _ hP.ising (by exact (List.length_map _).trans hl)
      · have hc : conLab B r.label = B + 3 := by simp [conLab, h1]
        rw [hc]
        exact valid_of_getElem? _ _ _ _ hP.mem (by exact (List.length_map _).trans hl)
  · have hid : P.right[0]? = some (idSig F.K d) := by rw [hP.right]; rfl
    intro row hrow
    have hrow' : row ∈ strandRows Ω hL j ++ chainRows Ω j := hrow
    rcases List.mem_append.mp hrow' with h | h
    · obtain ⟨_, rfl⟩ := List.mem_ofFn.mp h
      exact valid_of_getElem? _ _ _ _ hid rfl
    · obtain ⟨_, _, h'⟩ := List.mem_flatMap.mp h
      obtain ⟨_, rfl⟩ := List.mem_ofFn.mp h'
      exact valid_of_getElem? _ _ _ _ hid rfl

/-- **The query of chain length `j`**, a plane input of the extraction palette. -/
def queryInput (hP : PaletteShape F cube P B group (seedW g) wI n Q) (hlab : LabelOK n Ω)
    (hplane : Ω.IsPlane) (j : ℕ) : PlaneInput (exactPresentation F P) :=
  ⟨queryCode B Ω hL j, queryCode_wellFormed F cube P B group g wI n Q Ω hL hR hP hlab j,
    extractionCode_isPlane Ω hL hR j _ _ _ _ hplane⟩

/-- The tensor at a constraint row of label `l`. -/
def conTensor (l : ℕ) : Tensor e := if l = 0 then ofBinary (tiedEdge group wI) else Q


/-- The values of the equality lie in every subfield. -/
theorem eq3_mem (S : Subfield ℂ) (l : List (Cube e)) : eq3 l ∈ S := by
  unfold eq3
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

/-- A tied edge with weights in a subfield has its list values in that subfield. -/
theorem ofBinary_tiedEdge_mem (S : Subfield ℂ) (w : G → Bool → ℂ) (hw : ∀ g t, w g t ∈ S)
    (l : List (Cube e)) : ofBinary (tiedEdge group w) l ∈ S :=
  tiedEdge_mem group S w hw _ _

include hR in
/-- **The value of a query.** Read in `ℂ`, the Holant value of the query of
chain length `j + 1` is `2^{-e E}` times the value of the incidence network
with the class tensors at the constraints and the pin edge of parameter
`2^{j+1}` on every link. -/
theorem holant_queryCode [NeZero d] (hP : PaletteShape F cube P B group (seedW g) wI n Q)
    (hlab : LabelOK n Ω) (hQval : ∀ l : List (Cube e), l.length = n → Q l ∈ coeffField F)
    (hwI : ∀ h t, wI h t ∈ coeffField F) (j : ℕ) :
    F.complexEmbedding (holant P (queryCode B Ω hL (j + 1))) =
      ((1 / 2 : ℂ) ^ e) ^ Ω.edgeCount * (incNet Ω hL hR).origValue
        (fun c => conTensor group wI Q (Ω.right.get c).label)
        (fun _ => tiedEdge group (pinW g ((2 : ℂ) ^ (j + 1)))) := by
  have hseedW : ∀ h t, seedW g h t ∈ coeffField F := by
    intro h t
    unfold seedW
    split_ifs
    · exact (coeffField F).one_mem
    · exact (coeffField F).zero_mem
    · exact half_mem _
  let seedSig := sigOf F cube 2 (ofBinary (tiedEdge group (seedW g)))
  let isingSig := sigOf F cube 2 (ofBinary (tiedEdge group wI))
  let memSig := sigOf F cube n Q
  let S : Matrix (Fin d) (Fin d) F.K := fun a b => seedSig.table fun i => if i.val = 0 then a else b
  let rd : (r : Row Ω.edgeCount) → (Fin r.ports.length → Fin d) → ℕ → Fin d := fun r u i =>
    if h : i < r.ports.length then u ⟨i, h⟩ else ⟨0, NeZero.pos d⟩
  let Tab : (r : Row Ω.edgeCount) → (Fin r.ports.length → Fin d) → F.K := fun r u =>
    if r.label = 0 then isingSig.table (fun i => rd r u i.val) else memSig.table (fun i => rd r u i.val)
  have hIsingVal : ∀ v, F.complexEmbedding (isingSig.table v) =
      toB cube 2 (ofBinary (tiedEdge group wI)) v :=
    sigOf_table F cube 2 _ (fun l _ => ofBinary_tiedEdge_mem group _ wI hwI l)
  have hMemVal : ∀ v, F.complexEmbedding (memSig.table v) = toB cube n Q v :=
    sigOf_table F cube n Q hQval
  refine holant_extraction_origValue Ω hL hR P (j + 1) B (B + 4) (B + 1) (conLab B) cube
    F.complexEmbedding S Tab _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x a b
    rw [rowValue_of_getElem? P.right x 0 [a, b] (idSig F.K d) (by rw [hP.right]; rfl) (by rfl)]
    rfl
  · intro x a b c
    rw [rowValue_of_getElem? _ _ _ _ _ hP.eq (by rfl)]
    apply F.complexEmbedding.injective
    refine (sigOf_table F cube 3 eq3 (fun l _ => eq3_mem _ l) _).trans ?_
    simp only [toB, eq3, List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero, List.getD_cons_succ]
    by_cases h1 : x a = x b <;> by_cases h2 : x b = x c <;>
      simp [h1, h2, cube.injective.eq_iff]
  · intro x a b
    rw [rowValue_of_getElem? _ _ _ _ _ hP.seed (by rfl)]
    congr 1
    funext i
    obtain ⟨k, hk⟩ := i
    have hk2 : k < 2 := hk
    interval_cases k <;> rfl
  · intro x
    rw [rowValue_of_getElem? _ _ _ _ _ hP.iso (by rfl)]
    rfl
  · intro x r hr
    rcases hlab r hr with ⟨h0, hl⟩ | ⟨h1, hl⟩
    · have hc : conLab B r.label = B + 2 := by simp [conLab, h0]
      rw [hc, rowValue_of_getElem? _ _ _ _ _ hP.ising (by exact (List.length_map _).trans hl)]
      simp only [Tab, h0, ↓reduceIte]
      congr 1
      funext i
      have hi : i.val < r.ports.length := by have h' : i.val < 2 := i.isLt; omega
      simp only [rd, hi, ↓reduceDIte, List.get_eq_getElem, List.getElem_map]
    · have hc : conLab B r.label = B + 3 := by simp [conLab, h1]
      rw [hc, rowValue_of_getElem? _ _ _ _ _ hP.mem (by exact (List.length_map _).trans hl)]
      simp only [Tab, h1, one_ne_zero, ↓reduceIte]
      congr 1
      funext i
      have hi : i.val < r.ports.length := by have h' : i.val < n := i.isLt; omega
      simp only [rd, hi, ↓reduceDIte, List.get_eq_getElem, List.getElem_map]
  · intro c u
    have hr : Ω.right.get c ∈ Ω.right := List.get_mem _ _
    rcases hlab _ hr with ⟨h0, hl⟩ | ⟨h1, hl⟩
    · simp only [Tab, conTensor, h0, ↓reduceIte]
      refine (hIsingVal _).trans ?_
      unfold toB
      congr 1
      apply List.ext_getElem (by simp only [List.length_ofFn]; exact hl.symm)
      intro k h1 h2
      have hk : k < (Ω.right.get c).ports.length := by simpa using h2
      rw [List.getElem_ofFn, List.getElem_ofFn]
      simp only [rd, hk, ↓reduceDIte]
    · simp only [Tab, conTensor, h1, one_ne_zero, ↓reduceIte]
      refine (hMemVal _).trans ?_
      unfold toB
      congr 1
      apply List.ext_getElem (by simp only [List.length_ofFn]; exact hl.symm)
      intro k h1 h2
      have hk : k < (Ω.right.get c).ports.length := by simpa using h2
      rw [List.getElem_ofFn, List.getElem_ofFn]
      simp only [rd, hk, ↓reduceDIte]
  · intro a b
    have hmap : S.map F.complexEmbedding = (tiedEdge group (seedW g)).submatrix cube cube := by
      ext a b
      change F.complexEmbedding (seedSig.table _) = _
      refine (sigOf_table F cube 2 _ (fun l _ => ofBinary_tiedEdge_mem group _ _ hseedW l) _).trans ?_
      simp [toB, ofBinary, List.ofFn_succ]
    have hpow : F.complexEmbedding ((S ^ (j + 1)) a b) = ((S.map F.complexEmbedding) ^ (j + 1)) a b := by
      have := congrFun (congrFun (map_pow F.complexEmbedding.mapMatrix S (j + 1)) a) b
      simpa [RingHom.mapMatrix_apply] using this
    have hre := map_pow (Matrix.reindexRingEquiv ℂ cube.symm) (tiedEdge group (seedW g)) (j + 1)
    simp only [Matrix.coe_reindexRingEquiv, Matrix.reindex_apply, Equiv.symm_symm] at hre
    rw [hpow, hmap, ← hre, seed_pow]
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
    rw [tiedEdge_symm]

end SymPlGH.Hardness.Sorted.Cycles.Extract
