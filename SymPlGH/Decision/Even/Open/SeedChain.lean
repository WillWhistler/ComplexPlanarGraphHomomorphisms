module

public import SymPlGH.Decision.Even.Open.SeedState
public import SymPlGH.Decision.Even.Open.TreePush
public import SymPlGH.Decision.Even.Open.BigonMerge

/-!
# The chain of a vertex of the seed state

Lemma 14.21 (the entrance at a fixed colouring), read on the root tree of a vertex of the seed state.
The legs of the root tree are the two sides of the strips on the black corners `b_1, …, b_{m-1}` and the legs of the
decoder (`SeedMap.tree_legs`), their letters the string of the strip, its dual and the input word of the decoder
(`SeedMap.ltr_stripA`, `SeedMap.ltr_stripB`, `SeedMap.ltr_decLegs`). At a colour `p` of the vertex the root tree is the
product of the strips of the dual strings, the decoder and the leaves of the marks (`SeedMap.val_tree`). Summed over
its legs against the contents of its white corners, the root tree is the chain of the vertex (`SeedMap.sum_vertex`),
whose value is given by `chain_law`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open scoped BigOperators

namespace SeedMap

variable {V : Type} [Fintype V] [DecidableEq V] (SM : SeedMap V)

/-! ### Names and letters -/

/-- The dart code is injective. -/
theorem code_injective : Function.Injective SM.code := by
  intro d e h
  exact (Fintype.equivFin SM.D).injective (Fin.ext h)

/-- Every dart code is below the number of darts. -/
theorem code_lt (d : SM.D) : SM.code d < Fintype.card SM.D := (Fintype.equivFin SM.D d).isLt

/-- The name `nm d j` determines `d` and `j`. -/
theorem nm_injective {d e : SM.D} {j k : ℕ} (h : SM.nm d j = SM.nm e k) : d = e ∧ j = k := by
  unfold nm at h
  have := congrArg Nat.unpair h
  simp only [Nat.unpair_pair, Prod.mk.injEq] at this
  exact ⟨SM.code_injective this.1, this.2⟩

/-- The corner name is injective. -/
theorem cnm_injective : Function.Injective SM.cnm := by
  intro d e h
  unfold cnm at h
  exact SM.code_injective (by omega)

/-- No corner name is the first mark. -/
theorem cnm_ne_markOne (d : SM.D) : SM.cnm d ≠ markOne := by unfold cnm markOne; omega

/-- No corner name is the second mark. -/
theorem cnm_ne_markTwo (d : SM.D) : SM.cnm d ≠ markTwo := by unfold cnm markTwo; omega

variable {Kt : OpenKit} (EK : EntKit Kt) (vcp : V → VCoupon)

/-- The letter of the name `nm d j` is the `j`-th letter at `d`. -/
theorem ltr_nm (d : SM.D) (j : ℕ) : SM.ltr EK vcp (SM.nm d j) = SM.letterAt EK vcp d j := by
  unfold ltr nm
  simp only [Nat.unpair_pair]
  simp only [SM.code_lt d, ↓reduceDIte]
  congr 1
  apply (Fintype.equivFin SM.D).injective
  rw [Equiv.apply_symm_apply]
  rfl

/-- The dart of the black corner `b_i` of a vertex (`1 ≤ i < m`) is `(v, 2i)`. -/
theorem stripDart_val (v : V) {i : ℕ} (him : i < SM.half v) : (SM.stripDart v i).2.val = 2 * i := by
  simp only [stripDart]
  exact Nat.mod_eq_of_lt (by omega)

/-- The strip dart of `v` at `i` is hosted at `v`. -/
theorem stripDart_fst (v : V) (i : ℕ) : (SM.stripDart v i).1 = v := rfl

/-- The strip darts of a vertex are distinct below its half degree. -/
theorem stripDart_injective (v : V) {i i' : ℕ} (him : i < SM.half v) (him' : i' < SM.half v)
    (h : SM.stripDart v i = SM.stripDart v i') : i = i' := by
  have := congrArg (fun d : SM.D => d.2.val) h
  rw [SM.stripDart_val v him, SM.stripDart_val v him'] at this
  omega

/-- The letters of the first strip names at `v` and `i` are the strip word. -/
theorem ltr_stripA (v : V) {i : ℕ} (hi : 1 ≤ i) (him : i < SM.half v) :
    (SM.stripA EK vcp v i).map (SM.ltr EK vcp) = SM.stripWord EK vcp v i := by
  unfold stripA
  rw [List.map_map]
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply, ltr_nm, letterAt, SM.stripDart_val v him,
    SM.stripDart_fst]
  have h0 : (2 * i) ≠ 0 := by omega
  have he : (2 * i) % 2 = 0 := by omega
  simp only [h0, ↓reduceIte, he, Nat.mul_div_cancel_left i (by norm_num : 0 < 2)]
  rw [List.getD_eq_getElem _ _ (by simp at h₁; simp; omega), List.getElem_append_left (by simpa using h₁)]

/-- The letters of the second strip names at `v` and `i` are the dual strip word. -/
theorem ltr_stripB (v : V) {i : ℕ} (hi : 1 ≤ i) (him : i < SM.half v) :
    (SM.stripB EK vcp v i).map (SM.ltr EK vcp) = WordNode.dualWord (SM.stripWord EK vcp v i) := by
  unfold stripB
  rw [List.map_map]
  apply List.ext_getElem (by simp [WordNode.dualWord])
  intro j h₁ h₂
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply, ltr_nm, letterAt, SM.stripDart_val v him,
    SM.stripDart_fst]
  have h0 : (2 * i) ≠ 0 := by omega
  have he : (2 * i) % 2 = 0 := by omega
  simp only [h0, ↓reduceIte, he, Nat.mul_div_cancel_left i (by norm_num : 0 < 2)]
  have hj : j < (WordNode.dualWord (SM.stripWord EK vcp v i)).length := by
    simpa [WordNode.dualWord] using h₁
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_append]; omega),
    List.getElem_append_right (by omega)]
  congr 1
  omega

/-- The letters of the decoder legs at `v` are the decoder word of its shore. -/
theorem ltr_decLegs (v : V) :
    (SM.decLegs Kt vcp v).map (SM.ltr EK vcp) = Kt.decWord (SM.shore v) (vcp v).dec := by
  unfold decLegs
  rw [List.map_map]
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply, ltr_nm, letterAt, root]
  simp only [↓reduceIte]
  rw [List.getD_eq_getElem _ _ (by simpa using h₁)]

end SeedMap

end SymPlGH.Decision.Even.Open
