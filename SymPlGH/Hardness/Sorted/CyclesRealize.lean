module

public import SymPlGH.Hardness.Sorted.CyclesMirrorFree
public import SymPlGH.Bridge.Palette.PaletteBoundaryJuxtaposition
public import SymPlGH.Bridge.Palette.PaletteVisibleRotation
public import SymPlGH.Bridge.Palette.PaletteAdjacentGlue
public import SymPlGH.Bridge.Palette.PaletteAdjacentWrapContextOpening
public import SymPlGH.Bridge.OuterPairContractionKernel
public import SymPlGH.Bridge.PaletteActual.PaletteActualCorollaAtArity

/-!
# Generated members as planar palette gadgets

Members of a generated class are realized, up to a nonzero scalar, by
actual planar gadgets over a palette holding their base tensors on the
left and the identity binary on the right. All exposed ports lie on one
shore. A contraction of the first two ports juxtaposes the identity
binary at the end and closes the wrap pair twice: each closure joins the
current last port to the current first port.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open SymPlGH SymPlGH.Statement SymPlGH.Bridge SymPlGH.Bridge.PaletteFormalBoundary
open SymPlGH.Diagram SymPlGH.Diagram.HalfEdge
open PlanarHom.Boolean (Cube)
open scoped ComplexConjugate

variable {d : ℕ} {F : Type} [Field F]

/-- The word of a wrap closure: the surviving ports keep their colours. -/
theorem deleteBoundaryWord_wrap {n : ℕ} (word : Fin (n + 2) → Bool) :
    deleteBoundaryWord word (wrapPairFirst n) (wrapPairSecond n) (wrapPair_distinct n) =
      fun i : Fin (n + 2 - 2) => word ⟨i.val + 1, by omega⟩ := by
  funext i
  unfold deleteBoundaryWord
  congr 1
  apply Fin.ext
  exact wrapPair_survivor_val n i

/-- Close the wrap pair (last port, first port) of a boundary with at
least three ports and opposite colours there. -/
def closeWrap {palette : Palette F d} {n : ℕ} {word : Fin (n + 3) → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (hcolour : word (wrapPairFirst (n + 1)) ≠ word (wrapPairSecond (n + 1))) :
    PaletteFormalBoundary palette
      (deleteBoundaryWord word (wrapPairFirst (n + 1)) (wrapPairSecond (n + 1))
        (wrapPair_distinct (n + 1))) :=
  diagram.closeAdjacentCanonical (wrapPairFirst (n + 1)) (wrapPairSecond (n + 1))
    ⟨n + 1, by omega⟩ (wrapPair_distinct (n + 1))
    (by simp [wrapPairFirst, lastPairSecond, Fin.ext_iff])
    (by simp [wrapPairSecond, firstPairFirst, Fin.ext_iff])
    (by
      rw [Equiv.symm_apply_eq]
      exact (finRotate_of_lt (n := n + 2) (k := n + 1) (by omega)).symm)
    (by
      rw [Equiv.symm_apply_eq]
      exact (finRotate_last' (n := n + 2)).symm)
    hcolour

/-- Closing the wrap of a boundary evaluates the source at the wrapped colouring. -/
theorem sourceValue_closeWrap {palette : Palette F d} {n : ℕ} {word : Fin (n + 3) → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (hcolour : word (wrapPairFirst (n + 1)) ≠ word (wrapPairSecond (n + 1)))
    (outer : Fin (n + 1) → Fin d) :
    (closeWrap diagram hcolour).sourceValue outer =
      ∑ y : Fin d, diagram.sourceValue (Fin.cons y (Fin.snoc outer y)) := by
  unfold closeWrap
  exact (sourceValue_closeAdjacentCanonical diagram _ _ _ _ _ _ _ _ hcolour outer).trans
    (wrapPair_contract_value (n + 1) diagram.sourceValue outer)

/-- The identity binary as a right signature of the palette. -/
structure IdentityRight (palette : Palette F d) where
  index : Fin (paletteSide palette true).length
  arity : ((paletteSide palette true).get index).arity = 2
  table : ∀ a : Fin 2 → Fin d,
    ((paletteSide palette true).get index).table (a ∘ Fin.cast arity) = if a 0 = a 1 then 1 else 0

/-- The identity binary as a boundary with both ports on the left shore. -/
def IdentityRight.boundary {palette : Palette F d} (I : IdentityRight palette) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => !true) :=
  paletteCorollaBoundaryAtArity palette true I.index 2 I.arity

/-- The identity boundary has value one on equal colours and zero otherwise. -/
theorem IdentityRight.sourceValue_boundary {palette : Palette F d} (I : IdentityRight palette)
    (a : Fin 2 → Fin d) : I.boundary.sourceValue a = if a 0 = a 1 then 1 else 0 := by
  rw [IdentityRight.boundary, paletteCorollaBoundaryAtArity_sourceValue]
  exact I.table a

/-- The contraction value of a binary closure. -/
theorem contractBoundaryPair_two {R : Type} [AddCommMonoid R] (v : (Fin 2 → Fin d) → R)
    (a : Fin 0 → Fin d) :
    contractBoundaryPair v (0 : Fin 2) 1
        (a ∘ SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct (0 : Fin 2) 1 (by decide)) =
      ∑ b : Fin d, v ![b, b] := by
  unfold contractBoundaryPair
  refine Finset.sum_congr rfl fun b _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  funext i
  fin_cases i <;> simp [extendBoundaryAssignment]

section Indices

variable {α : Type} {m : ℕ}

/-- The first part of a wrapped tuple is the wrapped prefix. -/
theorem wrap_castAdd (o : Fin (m + 2) → α) (y : α) :
    (Fin.cons y (Fin.snoc o y) : Fin (m + 4) → α) ∘ Fin.castAdd 2 = Fin.cons y (o ∘ Fin.castSucc) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · have h : (Fin.castAdd 2 j.succ : Fin (m + 4)) = (Fin.castSucc (Fin.castSucc j)).succ := by
      ext; simp
    simp only [Function.comp_apply]
    rw [h, Fin.cons_succ, Fin.snoc_castSucc, Fin.cons_succ]
    rfl

/-- The first appended entry of a wrapped tuple is the last outer entry. -/
theorem wrap_natAdd_zero (o : Fin (m + 2) → α) (y : α) :
    (Fin.cons y (Fin.snoc o y) : Fin (m + 4) → α) (Fin.natAdd (m + 2) (0 : Fin 2)) =
      o (Fin.last (m + 1)) := by
  have h : (Fin.natAdd (m + 2) (0 : Fin 2) : Fin (m + 4)) = (Fin.castSucc (Fin.last (m + 1))).succ := by
    ext; simp
  rw [h, Fin.cons_succ, Fin.snoc_castSucc]

/-- The second appended entry of a wrapped tuple is the wrap colour. -/
theorem wrap_natAdd_one (o : Fin (m + 2) → α) (y : α) :
    (Fin.cons y (Fin.snoc o y) : Fin (m + 4) → α) (Fin.natAdd (m + 2) (1 : Fin 2)) = y := by
  have h : (Fin.natAdd (m + 2) (1 : Fin 2) : Fin (m + 4)) = (Fin.last (m + 2)).succ := by
    ext; simp
  rw [h, Fin.cons_succ, Fin.snoc_last]

/-- The last entry of `cons b (snoc r b)` is `b`. -/
theorem cons_snoc_last (r : Fin m → α) (b : α) :
    (Fin.cons b (Fin.snoc r b) : Fin (m + 2) → α) (Fin.last (m + 1)) = b := by
  have h : (Fin.last (m + 1) : Fin (m + 2)) = (Fin.last m).succ := by ext; simp
  rw [h, Fin.cons_succ, Fin.snoc_last]

/-- The initial entries of `cons b (snoc r b)` are `cons b r`. -/
theorem cons_snoc_castSucc (r : Fin m → α) (b : α) :
    (Fin.cons b (Fin.snoc r b) : Fin (m + 2) → α) ∘ Fin.castSucc = Fin.cons b r := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · have h : (Fin.castSucc j.succ : Fin (m + 2)) = (Fin.castSucc j).succ := by ext; simp
    simp only [Function.comp_apply]
    rw [h, Fin.cons_succ, Fin.snoc_castSucc, Fin.cons_succ]

end Indices

/-- **Contraction of the first two ports.** -/
theorem actual_contractFirst {palette : Palette F d} (I : IdentityRight palette) {m : ℕ}
    {v : (Fin (m + 2) → Fin d) → F}
    (hv : v ∈ actualBoundaryValues palette (m + 2) (fun _ => true)) :
    (fun r : Fin m → Fin d => ∑ b : Fin d, v (Fin.cons b (Fin.cons b r))) ∈
      actualBoundaryValues palette m (fun _ => true) := by
  obtain ⟨D, rfl⟩ : v ∈ Set.range (sourceValue (first := palette)
      (colour := fun _ : Fin (m + 2) => true)) := by
    rw [range_sourceValue]; exact hv
  let W : Fin (m + 2 + 2) → Bool := Fin.append (fun _ : Fin (m + 2) => true) (fun _ : Fin 2 => !true)
  let J : PaletteFormalBoundary palette W := D.juxtapose I.boundary
  have hJ : ∀ p, J.sourceValue p =
      D.sourceValue (p ∘ Fin.castAdd 2) * (if p (Fin.natAdd (m + 2) 0) = p (Fin.natAdd (m + 2) 1)
        then 1 else 0) := by
    intro p
    simp only [J, sourceValue_juxtapose, juxtaposeBoundaryTensor]
    rw [IdentityRight.sourceValue_boundary]
    rfl
  have hW : ∀ j : Fin (m + 2 + 2), W j = decide (j.val < m + 2) := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp [W, Fin.append_left, i.isLt]
    · simp [W, Fin.append_right]
  have hc1 : W (wrapPairFirst (m + 2)) ≠ W (wrapPairSecond (m + 2)) := by
    rw [hW, hW]; simp [wrapPairFirst, wrapPairSecond, lastPairSecond, firstPairFirst]
  let J1 := closeWrap (n := m + 1) J hc1
  have hJ1 : ∀ o : Fin (m + 2) → Fin d, J1.sourceValue o =
      D.sourceValue (Fin.cons (o (Fin.last (m + 1))) (o ∘ Fin.castSucc)) := by
    intro o
    show (closeWrap (n := m + 1) J hc1).sourceValue o = _
    rw [sourceValue_closeWrap]
    simp only [hJ, wrap_castAdd, wrap_natAdd_zero, wrap_natAdd_one, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  let W1 : Fin (m + 2) → Bool :=
    deleteBoundaryWord W (wrapPairFirst (m + 2)) (wrapPairSecond (m + 2)) (wrapPair_distinct (m + 2))
  have hW1 : ∀ j : Fin (m + 2), W1 j = decide (j.val < m + 1) := by
    intro j
    show deleteBoundaryWord W _ _ _ j = _
    simp only [deleteBoundaryWord_wrap, hW]
    simp
  cases m with
  | zero =>
    have hc2 : W1 0 ≠ W1 1 := by
      rw [hW1, hW1]; decide
    let J2 := J1.closeBinaryCanonical hc2
    have hword : deleteBoundaryWord W1 0 1 (by decide) = fun _ : Fin 0 => true := by
      funext i; exact i.elim0
    refine ⟨⟨(J2.relabelColour hword).gadget, (J2.relabelColour hword).planar,
      (J2.relabelColour hword).cert, (J2.relabelColour hword).word⟩, ?_⟩
    funext r
    change (J2.relabelColour hword).sourceValue r = _
    rw [sourceValue_relabelColour]
    show (J1.closeBinaryCanonical hc2).sourceValue r = _
    rw [sourceValue_closeBinaryCanonical, contractBoundaryPair_two]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hJ1]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · fin_cases j; rfl
  | succ m =>
    have hc2 : W1 (wrapPairFirst (m + 1)) ≠ W1 (wrapPairSecond (m + 1)) := by
      rw [hW1, hW1]; simp [wrapPairFirst, wrapPairSecond, lastPairSecond, firstPairFirst]
    let J2 := closeWrap (n := m) (J1 : PaletteFormalBoundary palette W1) hc2
    have hword : deleteBoundaryWord W1 (wrapPairFirst (m + 1)) (wrapPairSecond (m + 1))
        (wrapPair_distinct (m + 1)) = fun _ => true := by
      funext i
      simp only [deleteBoundaryWord_wrap, hW1]
      simp only [decide_eq_true_eq]
      have := i.isLt
      omega
    refine ⟨⟨(J2.relabelColour hword).gadget, (J2.relabelColour hword).planar,
      (J2.relabelColour hword).cert, (J2.relabelColour hword).word⟩, ?_⟩
    funext r
    change (J2.relabelColour hword).sourceValue r = _
    rw [sourceValue_relabelColour]
    show (closeWrap (n := m) (J1 : PaletteFormalBoundary palette W1) hc2).sourceValue r = _
    rw [sourceValue_closeWrap]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hJ1, cons_snoc_last, cons_snoc_castSucc]

/-! ### Tensors on the cube as boundary tensors -/

variable {e : ℕ} {G : Type}

/-- A tensor on lists of cube colours, read on `n` ports through `cube`. -/
def toB (cube : Fin d ≃ Cube e) (n : ℕ) (f : Tensor e) : (Fin n → Fin d) → ℂ :=
  fun a => f (List.ofFn fun i => cube (a i))

/-- The list of a rotated tuple is the rotated list. -/
theorem ofFn_finRotate {α : Type} {n : ℕ} (g : Fin n → α) :
    List.ofFn (g ∘ finRotate n) = (List.ofFn g).rotate 1 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [List.ofFn_succ' (g ∘ finRotate (n + 1)), List.ofFn_succ]
    simp only [List.rotate_cons_succ, List.rotate_zero, Function.comp_apply, finRotate_last,
      List.concat_eq_append]
    congr 1
    congr 1
    funext i
    congr 1
    apply Fin.ext
    rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last i).ne]
    simp

/-- **Realized**: an actual planar value with all ports on one shore reads,
through `emb`, as a nonzero multiple of the tensor. -/
def Realized (cube : Fin d ≃ Cube e) (emb : F →+* ℂ) (palette : Palette F d) (n : ℕ)
    (f : Tensor e) : Prop :=
  ∃ c : F, c ≠ 0 ∧ ∃ v ∈ actualBoundaryValues palette n (fun _ => true),
    ∀ a, emb (v a) = emb c * toB cube n f a

/-- The tensor is, through `emb`, a left signature of the palette. -/
def LeftHas (cube : Fin d ≃ Cube e) (emb : F →+* ℂ) (palette : Palette F d) (n : ℕ)
    (f : Tensor e) : Prop :=
  ∃ (i : Fin (paletteSide palette false).length)
    (h : ((paletteSide palette false).get i).arity = n),
    ∀ a, emb (((paletteSide palette false).get i).table (a ∘ Fin.cast h)) = toB cube n f a

variable {cube : Fin d ≃ Cube e} {emb : F →+* ℂ} {palette : Palette F d}

/-- A tensor held on the left of the palette is realized. -/
theorem Realized.of_leftHas {n : ℕ} {f : Tensor e} (h : LeftHas cube emb palette n f) :
    Realized cube emb palette n f := by
  obtain ⟨i, hi, htable⟩ := h
  refine ⟨1, one_ne_zero, _, (paletteCorollaBoundaryAtArity palette false i n hi).sourceValue_mem,
    fun a => ?_⟩
  rw [paletteCorollaBoundaryAtArity_sourceValue, map_one, one_mul]
  exact htable a

/-- A tensor agreeing on lists of length `n` with a realized tensor is realized. -/
theorem Realized.congr {n : ℕ} {f g : Tensor e} (h : Realized cube emb palette n f)
    (hfg : ∀ l : List (Cube e), l.length = n → f l = g l) : Realized cube emb palette n g := by
  obtain ⟨c, hc, v, hv, hval⟩ := h
  refine ⟨c, hc, v, hv, fun a => ?_⟩
  rw [hval a]
  congr 1
  exact hfg _ (by simp)

/-- The juxtaposition of two realized tensors is realized. -/
theorem Realized.juxt {m n : ℕ} {f g : Tensor e} (hf : Realized cube emb palette m f)
    (hg : Realized cube emb palette n g) :
    Realized cube emb palette (m + n) (fun l => f (l.take m) * g (l.drop m)) := by
  obtain ⟨c, hc, v, hv, hvf⟩ := hf
  obtain ⟨c', hc', v', hv', hvg⟩ := hg
  have hmem := actualBoundaryValues_juxtapose_mem palette _ _ hv hv'
  have hword : Fin.append (fun _ : Fin m => true) (fun _ : Fin n => true) = fun _ => true := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp
  rw [hword] at hmem
  refine ⟨c * c', mul_ne_zero hc hc', _, hmem, fun a => ?_⟩
  simp only [juxtaposeBoundaryTensor, map_mul, hvf, hvg, toB]
  rw [List.ofFn_add]
  simp only [List.take_left', List.length_ofFn, List.drop_left', Function.comp_apply]
  simp only [Fin.castAdd]
  ring

/-- Rotating a realized tensor by one gives a realized tensor. -/
theorem Realized.rotate {n : ℕ} {f : Tensor e} (hf : Realized cube emb palette n f) :
    Realized cube emb palette n (fun l => f (l.rotate 1)) := by
  obtain ⟨c, hc, v, hv, hval⟩ := hf
  have h := actualBoundaryValues_rotate_mem palette n _ hv
  have hword : rotateBoundaryColour (fun _ : Fin n => true) = fun _ => true := rfl
  rw [hword] at h
  refine ⟨c, hc, _, h, fun a => ?_⟩
  change emb (v (a ∘ finRotate n)) = _
  rw [hval]
  simp only [toB]
  congr 2
  rw [← ofFn_finRotate (fun i => cube (a i))]
  rfl

/-- With the identity on the right, contracting the first two legs of a realized tensor gives a
    realized tensor. -/
theorem Realized.contract_first (I : IdentityRight palette) {m : ℕ} {f : Tensor e}
    (hf : Realized cube emb palette (m + 2) f) :
    Realized cube emb palette m (fun l => ∑ z : Cube e, f (z :: z :: l)) := by
  obtain ⟨c, hc, v, hv, hval⟩ := hf
  refine ⟨c, hc, _, actual_contractFirst I hv, fun r => ?_⟩
  simp only [map_sum, hval, toB, Finset.mul_sum]
  rw [← cube.sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]

/-- A nonzero scalar multiple of a realized tensor is realized. -/
theorem Realized.smul {n : ℕ} {f : Tensor e} (hf : Realized cube emb palette n f) (c₀ : F)
    (hc : c₀ ≠ 0) : Realized cube emb palette n (fun l => emb c₀ * f l) := by
  obtain ⟨c', hc', v, hv, hval⟩ := hf
  refine ⟨c' / c₀, div_ne_zero hc' hc, v, hv, fun a => ?_⟩
  rw [hval a, map_div₀]
  simp only [toB]
  have : emb c₀ ≠ 0 := (map_ne_zero emb).mpr hc
  field_simp

/-- A realized tensor of arity `n` is realized of any equal arity. -/
theorem Realized.cast {n n' : ℕ} {f : Tensor e} (h : Realized cube emb palette n f)
    (hn : n = n') : Realized cube emb palette n' f :=
  hn ▸ h

/-- Every rotation of a realized tensor is realized. -/
theorem Realized.rotateN {n : ℕ} {f : Tensor e} (h : Realized cube emb palette n f) (j : ℕ) :
    Realized cube emb palette n (fun l => f (l.rotate j)) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    refine (ih.rotate).congr fun l _ => ?_
    simp only [List.rotate_rotate, Nat.add_comm 1 j]

/-- The zero tensor of any realized arity, from a realized zero binary. -/
theorem Realized.zero (I : IdentityRight palette)
    (hz : Realized cube emb palette 2 (fun _ => 0))
    {n : ℕ} {f : Tensor e} (hf : Realized cube emb palette n f) :
    Realized cube emb palette n (fun l => 0 * f l) := by
  have h0 : Realized cube emb palette 0
      (fun l => ∑ z : Cube e, (fun _ : List (Cube e) => (0 : ℂ)) (z :: z :: l)) :=
    hz.contract_first I
  refine ((h0.juxt hf).cast (Nat.zero_add n)).congr fun l _ => ?_
  simp

/-- The contraction at positions `m, m + 1` through the first pair. -/
theorem contract_eq_rotate {m k : ℕ} (f : Tensor e) (l : List (Cube e)) (hl : l.length = m + k) :
    (∑ z : Cube e, f (l.take m ++ z :: z :: l.drop m)) =
      ∑ z : Cube e, (fun l' => f (l'.rotate (k + 2))) (z :: z :: l.rotate m) := by
  refine Finset.sum_congr rfl fun z _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  have hm : m ≤ l.length := by omega
  rw [List.rotate_eq_drop_append_take hm]
  rw [List.rotate_eq_drop_append_take (by simp; omega)]
  have h1 : (z :: z :: (l.drop m ++ l.take m)) = ([z, z] ++ l.drop m) ++ l.take m := by simp
  have hd : ([z, z] ++ l.drop m).length = k + 2 := by simp; omega
  rw [h1, List.drop_left' hd, List.take_left' hd]
  simp

/-- With the identity on the right, contracting two adjacent legs of a realized tensor gives a
    realized tensor. -/
theorem Realized.contract (I : IdentityRight palette) {m k : ℕ} {f : Tensor e}
    (h : Realized cube emb palette (m + 2 + k) f) :
    Realized cube emb palette (m + k)
      (fun l => ∑ z : Cube e, f (l.take m ++ z :: z :: l.drop m)) := by
  have h3 := ((h.rotateN (k + 2)).cast (show m + 2 + k = m + k + 2 by omega)).contract_first I
  refine (h3.rotateN m).congr fun l hl => ?_
  exact (contract_eq_rotate f l hl).symm

/-- **The base tensors** of a generated class: the palette atoms and their
conjugate mirrors, the equality, the zero binary and the tied frame edges
with weights in `S`. Rotations need no base tensor: a rotated row is the
same plane vertex. -/
def BaseTensor (group : Fin e → G) (S : Subfield ℂ) (pal : ℕ → Set (Tensor e)) (n : ℕ)
    (f : Tensor e) : Prop :=
  f ∈ pal n ∨ (∃ f₀ ∈ pal n, f = fun l => conj (f₀ l.reverse)) ∨ (n = 3 ∧ f = eq3) ∨
    (n = 2 ∧ f = fun _ => 0) ∨
    (n = 2 ∧ ∃ w : G → Bool → ℂ, (∀ g t, w g t ∈ S) ∧ f = ofBinary (tiedEdge group w))

/-- **Generated members are realized** over every palette holding the base
tensors of their derivation on the left and the identity binary on the
right. -/
theorem GenFree.realized {group : Fin e → G} {S : Subfield ℂ} {pal : ℕ → Set (Tensor e)}
    (hS : ∀ z ∈ S, z ∈ Set.range emb)
    {n : ℕ} {f : Tensor e} (h : GenFree group S pal n f) :
    ∃ L : List ((_ : ℕ) × Tensor e), (∀ x ∈ L, BaseTensor group S pal x.1 x.2) ∧
      ∀ palette : Palette F d, IdentityRight palette →
        (∀ x ∈ L, LeftHas cube emb palette x.1 x.2) → Realized cube emb palette n f := by
  induction h with
  | @atom n f hf =>
    refine ⟨[⟨n, f⟩], fun x hx => ?_, fun P _ hL => .of_leftHas (hL ⟨n, f⟩ (by simp))⟩
    rw [List.mem_singleton.mp hx]
    exact Or.inl hf
  | @atomMirror n f hf =>
    refine ⟨[⟨n, mirrorT f⟩], ?_, fun P _ hL => .of_leftHas (hL ⟨n, mirrorT f⟩ (by simp))⟩
    simp only [List.mem_singleton, forall_eq]
    exact Or.inr (Or.inl ⟨f, hf, rfl⟩)
  | equality =>
    refine ⟨[⟨3, eq3⟩], ?_, fun P _ hL => .of_leftHas (hL ⟨3, eq3⟩ (by simp))⟩
    simp only [List.mem_singleton, forall_eq]
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  | tied w hw =>
    refine ⟨[⟨2, ofBinary (tiedEdge group w)⟩], ?_, fun P _ hL => .of_leftHas (hL ⟨2, ofBinary (tiedEdge group w)⟩ (by simp))⟩
    simp only [List.mem_singleton, forall_eq]
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, w, hw, rfl⟩)))
  | congr _ hfg ih =>
    obtain ⟨L, hB, hR⟩ := ih
    exact ⟨L, hB, fun P I hL => (hR P I hL).congr hfg⟩
  | @smul n f c hcS _ ih =>
    obtain ⟨L, hB, hR⟩ := ih
    by_cases hc : c = 0
    · subst hc
      refine ⟨⟨2, fun _ => 0⟩ :: L, ?_, fun P I hL => ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        · exact hB x hx
      · exact Realized.zero I (.of_leftHas (hL ⟨2, fun _ => 0⟩ (by simp)))
          (hR P I fun x hx => hL x (List.mem_cons_of_mem _ hx))
    · obtain ⟨c₀, rfl⟩ := hS c hcS
      have hc₀ : c₀ ≠ 0 := fun h => hc (by rw [h, map_zero])
      exact ⟨L, hB, fun P I hL => (hR P I hL).smul c₀ hc₀⟩
  | juxt _ _ ihf ihg =>
    obtain ⟨L₁, hB₁, hR₁⟩ := ihf
    obtain ⟨L₂, hB₂, hR₂⟩ := ihg
    refine ⟨L₁ ++ L₂, fun x hx => ?_, fun P I hL => ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact hB₁ x hx
      · exact hB₂ x hx
    · exact (hR₁ P I fun x hx => hL x (List.mem_append_left _ hx)).juxt
        (hR₂ P I fun x hx => hL x (List.mem_append_right _ hx))
  | contract _ ih =>
    obtain ⟨L, hB, hR⟩ := ih
    exact ⟨L, hB, fun P I hL => (hR P I hL).contract I⟩
  | rotate _ ih =>
    obtain ⟨L, hB, hR⟩ := ih
    exact ⟨L, hB, fun P I hL => (hR P I hL).rotate⟩

end SymPlGH.Hardness.Sorted.Cycles
