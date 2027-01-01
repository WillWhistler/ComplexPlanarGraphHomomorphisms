module

public import SymPlGH.Problem.GadgetSeam
public import SymPlGH.Problem.SquareGadget
public import SymPlGH.Problem.CopyVertexGraph

@[expose] public section

attribute [local simp] Function.swap

/-!
# The drawn four-root gadget

See Lemma 37.5. The gadget is assembled from
boundary operations and seam joins, so it is plane by construction:

* the **core** (`coreGadget`): a centre joined to the roots `r₀ r₁ r₂ r₃` by
  spokes `s₀ … s₃`, the ties `f` between consecutive roots, a matching vertex
  between `r₀, r₁` (edges `k₁(m, r₁)`, `k₂(r₀, m)`, `k₃(r₀, m)`) and between
  `r₂, r₃`, the chord `φ(r₂, r₃)` and a port `u` with the chord `φ(u, r₁)`;
  ports `u, r₁, r₂, r₃, r₀` (`coreGadget_value`);
* the **reader** (`readerGadget`): the square `r₀ – L_k – u – L_i` with a tie
  `o(L_i, r₀)` and the leg `e(r₀, b₀)`; ports `b₀, L_k, u, r₀`
  (`readerGadget_value`);
* the **band** (`tagBand`): the path `o₀ – ω₀ – ℓ`, three crossings and the
  branches to `o₁, o₂`; ports `o₀ b₁ o₁ b₂ o₂ b₃ o₃ r₃ r₂ r₁ ℓ`
  (`bandGadget_value`).

The four-root gadget (`fourGadget`) joins the reader to the core along
`u, r₀`, mirrors the result, and joins it to the band along `r₃, r₂, r₁, ℓ`;
its ports are `b₀ o₀ b₁ o₁ b₂ o₂ b₃ o₃`.
-/

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace SymPlGH.Drawn

open PlanarHom PlanarHom.MultiGraph PlanarHom.Fisher
open scoped BigOperators

variable {b : ℕ}

/-- The star with four spokes. -/
def star4 (s : Fin 4 → Fin b) : Gadget b 4 :=
  ⟨Unit, Fin 4, copyVertexGraph 4, copyVertexOrderedDrawing 4, s⟩

variable {C K : Type} [Fintype C] [Field K] (M : Fin b → Matrix C C K)

/-- The four-star gadget sums the product of its four edges over the centre colour. -/
theorem star4_value (s : Fin 4 → Fin b) (x : Fin 4 → C) :
    (star4 s).value M x = ∑ w, ∏ i, M (s i) (x i) w := by
  unfold Gadget.value boundaryGraphValue star4
  simp only [Finset.prod_const_one, one_mul, copyVertexGraph, Sum.elim_inl, Sum.elim_inr]
  convert Fintype.sum_equiv (Equiv.funUnique Unit C) (fun c : Unit → C => ∏ i, M (s i) (x i) (c ()))
    (fun w => ∏ i, M (s i) (x i) w) (fun c => rfl) using 2
  congr 1; exact Subsingleton.elim _ _

/-- A vertex inserted between the ports `p₀` and `p₁` and summed: edges
`k₁(m, p₁)`, `k₂(p₀, m)`, `k₃(p₀, m)`; the ports become `p₁, p₂, p₃, p₀`. -/
def insertMid (k₁ k₂ k₃ : Fin b) (g : Gadget b 4) : Gadget b 4 :=
  sum0 (rot (rot (rot (rot (adj (adj (rot (adj (bare (rot (rot (rot g)))) ⟨0, by omega⟩ k₁)) ⟨0, by omega⟩ k₂)
    ⟨0, by omega⟩ k₃)))))

/-- Inserting a middle vertex multiplies by the sum over its colour of the three new edges. -/
theorem insertMid_value (k₁ k₂ k₃ : Fin b) (g : Gadget b 4) (x : Fin 4 → C) :
    (insertMid k₁ k₂ k₃ g).value M x = g.value M ![x 3, x 0, x 1, x 2] *
      ∑ m, M k₁ m (x 0) * M k₂ (x 3) m * M k₃ (x 3) m := by
  unfold insertMid
  rw [sum0_value, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [rot_value, adj_value, bare_value]
  have e1 : ∀ i : Fin 4, ((((((((((Fin.cons c x : Fin 5 → C) ∘ ⇑(finRotate (3 + 2))) ∘ ⇑(finRotate (3 + 2))) ∘ ⇑(finRotate (3 + 2))) ∘ ⇑(finRotate (3 + 2))) ∘ ⇑(finRotate (3 + 2))) ∘ Fin.succ) ∘ ⇑(finRotate (2 + 2))) ∘ ⇑(finRotate (2 + 2))) ∘ ⇑(finRotate (2 + 2))) i = ![x 3, x 0, x 1, x 2] i := by
    intro i; fin_cases i <;> rfl
  rw [funext e1]
  show g.value M ![x 3, x 0, x 1, x 2] * M k₁ c (x 0) * M k₂ (x 3) c * M k₃ (x 3) c = _
  ring

/-- The star with ties between consecutive roots. -/
def core0 (s : Fin 4 → Fin b) (f : Fin b) : Gadget b 4 :=
  adj (adj (adj (star4 s) ⟨0, by omega⟩ f) ⟨1, by omega⟩ f) ⟨2, by omega⟩ f

/-- **The core of the four-root gadget**, ports `r₃, r₂, r₁, u, r₀`. -/
def coreGadget (s : Fin 4 → Fin b) (f k₁ k₂ k₃ φ : Fin b) : Gadget b 5 :=
  rot (rot (rot (rot (Gadget.refl (adj (bare (rot (adj (rot (insertMid k₁ k₂ k₃
    (rot (rot (rot (insertMid k₁ k₂ k₃ (core0 s f))))))) ⟨0, by omega⟩ φ))) ⟨0, by omega⟩ φ)))))

/-- The basic core gadget is a four-star times a path of three edges. -/
theorem core0_value (s : Fin 4 → Fin b) (f : Fin b) (x : Fin 4 → C) :
    (core0 s f).value M x = (∑ w, ∏ i, M (s i) (x i) w) * M f (x 0) (x 1) * M f (x 1) (x 2) * M f (x 2) (x 3) := by
  unfold core0
  rw [adj_value, adj_value, adj_value, star4_value]
  rfl

/-- The core gadget value at `![r₃, r₂, r₁, u, r₀]` is the product of the `φ` and `f` edge weights,
    the two three-edge sums through `k₁`, `k₂`, `k₃`, and the four-way star sum through `s`. -/
theorem coreGadget_value (s : Fin 4 → Fin b) (f k₁ k₂ k₃ φ : Fin b) (r₀ r₁ r₂ r₃ u : C) :
    (coreGadget s f k₁ k₂ k₃ φ).value M ![r₃, r₂, r₁, u, r₀] =
      M φ u r₁ * M φ r₂ r₃ * (∑ m, M k₁ m r₃ * M k₂ r₂ m * M k₃ r₂ m) *
        ((∑ m, M k₁ m r₁ * M k₂ r₀ m * M k₃ r₀ m) *
          ((∑ w, ∏ i, M (s i) (![r₀, r₁, r₂, r₃] i) w) * M f r₀ r₁ * M f r₁ r₂ * M f r₂ r₃)) := by
  unfold coreGadget
  simp only [rot_value, refl_value, adj_value, bare_value]
  have e1 : ∀ i : Fin 4, (((((((((![r₃, r₂, r₁, u, r₀] : Fin 5 → C) ∘ ⇑(finRotate (3 + 2))) ∘ ⇑(finRotate (3 + 2))) ∘ ⇑(finRotate (3 + 2))) ∘ ⇑(finRotate (3 + 2))) ∘ Fin.rev) ∘ Fin.succ) ∘ ⇑(finRotate (2 + 2))) ∘ ⇑(finRotate (2 + 2))) i = ![r₃, r₀, r₁, r₂] i := by
    intro i; fin_cases i <;> rfl
  rw [funext e1]
  show (insertMid k₁ k₂ k₃ (rot (rot (rot (insertMid k₁ k₂ k₃ (core0 s f)))))).value M ![r₃, r₀, r₁, r₂] *
      M φ r₂ r₃ * M φ u r₁ = _
  rw [insertMid_value]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [rot_value, rot_value, rot_value]
  have e2 : ∀ i : Fin 4, ((((![r₂, r₃, r₀, r₁] : Fin 4 → C) ∘ ⇑(finRotate (2 + 2))) ∘ ⇑(finRotate (2 + 2))) ∘ ⇑(finRotate (2 + 2))) i = ![r₁, r₂, r₃, r₀] i := by
    intro i; fin_cases i <;> rfl
  rw [funext e2, insertMid_value, core0_value]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The four-cycle on four ports. -/
def cycle4 (a01 a21 a23 a03 : Fin b) : Gadget b 4 := squareCore a01 a21 a23 a03

/-- The four-cycle gadget is the product of its four edges. -/
theorem cycle4_value (a01 a21 a23 a03 : Fin b) (x : Fin 4 → C) :
    (cycle4 a01 a21 a23 a03).value M x =
      M a03 (x 0) (x 3) * M a23 (x 2) (x 3) * M a21 (x 1) (x 2) * M a01 (x 0) (x 1) := by
  simp only [cycle4, squareCore, rot_value, adj_value, bare_value, edge_value]
  simp only [Function.comp_apply, finRotate_apply, cons_eq_vecCons, Nat.reduceAdd, Fin.reduceSucc, Fin.reduceAdd,
    Fin.isValue, Matrix.cons_val, pathSource, pathTarget, Fin.mk_zero, Fin.mk_one,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]

/-- **The reader of root `r₀`**, ports `b₀, L_k, u, r₀`: the square
`r₀ –hp– L_k –hm– u –hp– L_i –hm– r₀`, the tie `o(L_i, r₀)` and the leg
`e(r₀, b₀)`. -/
def readerGadget (hp hm o e : Fin b) : Gadget b 4 :=
  rot (rot (rot (adj (rot (bare (rot (rot (sum0 (adj (rot (cycle4 hp hm hp hm)) ⟨0, by omega⟩ o))))))
    ⟨0, by omega⟩ e)))

/-- The reader gadget at `![b₀, lk, u, r₀]` is `M e r₀ b₀ * ∑ li, M hm r₀ li * M hp u li * M hm lk
    u * M hp r₀ lk * M o li r₀`. -/
theorem readerGadget_value (hp hm o e : Fin b) (b₀ lk u r₀ : C) :
    (readerGadget hp hm o e).value M ![b₀, lk, u, r₀] = M e r₀ b₀ *
      ∑ li, M hm r₀ li * M hp u li * M hm lk u * M hp r₀ lk * M o li r₀ := by
  unfold readerGadget
  simp only [rot_value, adj_value, bare_value, sum0_value, cycle4_value]
  have e1 : ∀ i : Fin 3, ((((((((![b₀, lk, u, r₀] : Fin 4 → C) ∘ ⇑(finRotate (2 + 2))) ∘ ⇑(finRotate (2 + 2))) ∘ ⇑(finRotate (2 + 2))) ∘ ⇑(finRotate (2 + 2))) ∘ Fin.succ) ∘ ⇑(finRotate (1 + 2))) ∘ ⇑(finRotate (1 + 2))) i = ![r₀, lk, u] i := by
    intro i; fin_cases i <;> rfl
  rw [funext e1]
  have e2 : ∀ x : C, ((Fin.cons x ![r₀, lk, u] : Fin 4 → C) ∘ ⇑(finRotate (1 + 1 + 2))) = ![r₀, lk, u, x] :=
    fun x => funext fun j => by fin_cases j <;> rfl
  simp only [e2]
  show (∑ x, M hm r₀ x * M hp u x * M hm lk u * M hp r₀ lk * M o x r₀) * M e r₀ b₀ = _
  ring

/-- A sum over one-letter words is a sum over letters. -/
theorem sum_fin1 {α : Type} [Fintype α] (f : (Fin 1 → α) → K) : ∑ z, f z = ∑ c, f ![c] :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) α) _ _ (fun z => by
    congr 1; funext i; fin_cases i; rfl)

/-- The path `o₀ – ω₀ – ℓ`, ports `ℓ, o₀, ω₀`. -/
def tagPath (o : Fin b) : Gadget b 3 := rot (rot (adj (rot (bare (edge o))) ⟨0, by omega⟩ o))

/-- The tag path is the product of its two edges. -/
theorem tagPath_value (o : Fin b) (l o₀ w₀ : C) :
    (tagPath o).value M ![l, o₀, w₀] = M o o₀ w₀ * M o w₀ l := by
  unfold tagPath
  simp only [rot_value, adj_value, bare_value, edge_value]
  rfl

/-- A slab of the band: the crossing `X` on `(ω, b, ω', r)` with the branch
`o(o', ω')`; ports `r, ω', o', b, ω`. -/
def slab (X : Gadget b 4) (o : Fin b) : Gadget b 5 :=
  Gadget.refl (rot (rot (adj (bare (rot (rot X))) ⟨0, by omega⟩ o)))

/-- A slab is the inner gadget times one edge. -/
theorem slab_value (X : Gadget b 4) (o : Fin b) (r w' o' bb w : C) :
    (slab X o).value M ![r, w', o', bb, w] = X.value M ![w, bb, w', r] * M o o' w' := by
  unfold slab
  simp only [refl_value, rot_value, adj_value, bare_value]
  have e1 : ∀ i : Fin 4, (((((((![r, w', o', bb, w] : Fin 5 → C) ∘ Fin.rev) ∘ ⇑(finRotate (3 + 2))) ∘ ⇑(finRotate (3 + 2))) ∘ Fin.succ) ∘ ⇑(finRotate (2 + 2))) ∘ ⇑(finRotate (2 + 2))) i = ![w, bb, w', r] i := by
    intro i; fin_cases i <;> rfl
  rw [funext e1]
  rfl

/-- The band, first slab: ports `ℓ, o₀, b₁, o₁, ω₁, r₁`. -/
def tagBand1 (X : Gadget b 4) (o : Fin b) : Gadget b 6 := Gadget.seam (a := 2) (k := 1) (c := 4) (tagPath o) (slab X o)

/-- The value of the first tag band at `![l, o₀, b₁, o₁, w₁, r₁]` is `∑ w₀, M o o₀ w₀ * M o w₀ l *
    (X.value M ![w₀, b₁, w₁, r₁] * M o o₁ w₁)`. -/
theorem tagBand1_value (X : Gadget b 4) (o : Fin b) (l o₀ b₁ o₁ w₁ r₁ : C) :
    (tagBand1 X o).value M ![l, o₀, b₁, o₁, w₁, r₁] =
      ∑ w₀, M o o₀ w₀ * M o w₀ l * (X.value M ![w₀, b₁, w₁, r₁] * M o o₁ w₁) := by
  unfold tagBand1
  rw [seam_value, sum_fin1]
  refine Finset.sum_congr rfl fun c _ => ?_
  have v1 : (Fin.append (fun i : Fin 2 => (![l, o₀, b₁, o₁, w₁, r₁] : Fin 6 → C) (Fin.castAdd 4 i)) ![c] :
      Fin 3 → C) = ![l, o₀, c] := by funext i; fin_cases i <;> rfl
  have v2 : (Fin.append (fun j : Fin 4 => (![l, o₀, b₁, o₁, w₁, r₁] : Fin 6 → C) (Fin.natAdd 2 j.rev)) ![c] :
      Fin 5 → C) = ![r₁, w₁, o₁, b₁, c] := by funext i; fin_cases i <;> rfl
  rw [v1, v2, tagPath_value, slab_value]

/-- The band, two slabs: ports `r₁, ℓ, o₀, b₁, o₁, b₂, o₂, ω₂, r₂`. -/
def tagBand2 (X : Gadget b 4) (o : Fin b) : Gadget b 9 :=
  Gadget.seam (a := 5) (k := 1) (c := 4) (rot (tagBand1 X o)) (slab X o)

/-- The value of the second tag band at `![r₁, l, o₀, b₁, o₁, b₂, o₂, w₂, r₂]` is the first tag
    band value with `w₁` summed out against `X.value M ![w₁, b₂, w₂, r₂] * M o o₂ w₂`. -/
theorem band2_value (X : Gadget b 4) (o : Fin b) (r₁ l o₀ b₁ o₁ b₂ o₂ w₂ r₂ : C) :
    (tagBand2 X o).value M ![r₁, l, o₀, b₁, o₁, b₂, o₂, w₂, r₂] =
      ∑ w₁, (∑ w₀, M o o₀ w₀ * M o w₀ l * (X.value M ![w₀, b₁, w₁, r₁] * M o o₁ w₁)) *
        (X.value M ![w₁, b₂, w₂, r₂] * M o o₂ w₂) := by
  unfold tagBand2
  rw [seam_value, sum_fin1]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [rot_value]
  have v1 : ((Fin.append (fun i : Fin 5 => (![r₁, l, o₀, b₁, o₁, b₂, o₂, w₂, r₂] : Fin 9 → C) (Fin.castAdd 4 i))
      ![c] : Fin 6 → C) ∘ ⇑(finRotate (4 + 2))) = ![l, o₀, b₁, o₁, c, r₁] := by
    funext i; fin_cases i <;> rfl
  have v2 : (Fin.append (fun j : Fin 4 => (![r₁, l, o₀, b₁, o₁, b₂, o₂, w₂, r₂] : Fin 9 → C) (Fin.natAdd 5 j.rev))
      ![c] : Fin 5 → C) = ![r₂, w₂, o₂, b₂, c] := by funext i; fin_cases i <;> rfl
  rw [v1, v2, tagBand1_value, slab_value]

/-- The band, three slabs: ports `r₂, r₁, ℓ, o₀, b₁, o₁, b₂, o₂, b₃, o₃, r₃`. -/
def tagBand3 (X : Gadget b 4) (o : Fin b) : Gadget b 11 :=
  Gadget.seam (a := 8) (k := 1) (c := 3) (rot (tagBand2 X o)) (Gadget.refl X)

/-- The value of the third tag band is the second tag band value with `w₂` summed out against
    `X.value M ![w₂, b₃, o₃, r₃]`. -/
theorem band3_value (X : Gadget b 4) (o : Fin b) (r₂ r₁ l o₀ b₁ o₁ b₂ o₂ b₃ o₃ r₃ : C) :
    (tagBand3 X o).value M ![r₂, r₁, l, o₀, b₁, o₁, b₂, o₂, b₃, o₃, r₃] =
      ∑ w₂, (∑ w₁, (∑ w₀, M o o₀ w₀ * M o w₀ l * (X.value M ![w₀, b₁, w₁, r₁] * M o o₁ w₁)) *
        (X.value M ![w₁, b₂, w₂, r₂] * M o o₂ w₂)) * X.value M ![w₂, b₃, o₃, r₃] := by
  unfold tagBand3
  rw [seam_value, sum_fin1]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [rot_value, refl_value]
  have v1 : ((Fin.append (fun i : Fin 8 => (![r₂, r₁, l, o₀, b₁, o₁, b₂, o₂, b₃, o₃, r₃] : Fin 11 → C)
      (Fin.castAdd 3 i)) ![c] : Fin 9 → C) ∘ ⇑(finRotate (7 + 2))) = ![r₁, l, o₀, b₁, o₁, b₂, o₂, c, r₂] := by
    funext i; fin_cases i <;> rfl
  have v2 : ((Fin.append (fun j : Fin 3 => (![r₂, r₁, l, o₀, b₁, o₁, b₂, o₂, b₃, o₃, r₃] : Fin 11 → C)
      (Fin.natAdd 8 j.rev)) ![c] : Fin 4 → C) ∘ Fin.rev) = ![c, b₃, o₃, r₃] := by
    funext i; fin_cases i <;> rfl
  rw [v1, v2, band2_value]

/-- **The band**, ports `o₀ b₁ o₁ b₂ o₂ b₃ o₃ r₃ r₂ r₁ ℓ`. -/
def tagBand (X : Gadget b 4) (o : Fin b) : Gadget b 11 :=
  rot (rot (rot (rot (rot (rot (rot (rot (tagBand3 X o))))))))

/-- The band gadget value at `![o₀, b₁, o₁, b₂, o₂, b₃, o₃, r₃, r₂, r₁, l]` is the triple sum over
    `w₀`, `w₁`, `w₂` chaining three copies of `X` with the tag weights `M o`. -/
theorem bandGadget_value (X : Gadget b 4) (o : Fin b) (o₀ b₁ o₁ b₂ o₂ b₃ o₃ r₃ r₂ r₁ l : C) :
    (tagBand X o).value M ![o₀, b₁, o₁, b₂, o₂, b₃, o₃, r₃, r₂, r₁, l] =
      ∑ w₂, (∑ w₁, (∑ w₀, M o o₀ w₀ * M o w₀ l * (X.value M ![w₀, b₁, w₁, r₁] * M o o₁ w₁)) *
        (X.value M ![w₁, b₂, w₂, r₂] * M o o₂ w₂)) * X.value M ![w₂, b₃, o₃, r₃] := by
  unfold tagBand
  simp only [rot_value]
  have v : ((((((((((![o₀, b₁, o₁, b₂, o₂, b₃, o₃, r₃, r₂, r₁, l] : Fin 11 → C) ∘ ⇑(finRotate (9 + 2))) ∘
      ⇑(finRotate (9 + 2))) ∘ ⇑(finRotate (9 + 2))) ∘ ⇑(finRotate (9 + 2))) ∘ ⇑(finRotate (9 + 2))) ∘
      ⇑(finRotate (9 + 2))) ∘ ⇑(finRotate (9 + 2))) ∘ ⇑(finRotate (9 + 2)))) =
      ![r₂, r₁, l, o₀, b₁, o₁, b₂, o₂, b₃, o₃, r₃] := by
    funext i; fin_cases i <;> rfl
  rw [v, band3_value]

/-- A sum over two-letter words is a double sum. -/
theorem sum_fin2v {α : Type} [Fintype α] (f : (Fin 2 → α) → K) : ∑ z, f z = ∑ a, ∑ c, f ![a, c] := by
  let e : α × α ≃ (Fin 2 → α) :=
    ⟨fun t => ![t.1, t.2], fun z => (z 0, z 1), fun t => rfl, fun z => by funext i; fin_cases i <;> rfl⟩
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rfl

/-- A sum over four-letter words is a fourfold sum. -/
theorem sum_fin4v {α : Type} [Fintype α] (f : (Fin 4 → α) → K) :
    ∑ z, f z = ∑ a, ∑ c, ∑ d, ∑ g, f ![a, c, d, g] := by
  let e : α × α × α × α ≃ (Fin 4 → α) :=
    ⟨fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2], fun z => (z 0, z 1, z 2, z 3), fun t => rfl,
      fun z => by funext i; fin_cases i <;> rfl⟩
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

/-- The reader joined to the core along `u, r₀`: ports `b₀, L_k, r₁, r₂, r₃`. -/
def innerGadget (s : Fin 4 → Fin b) (hp hm o e f k₁ k₂ k₃ φ : Fin b) : Gadget b 5 :=
  Gadget.seam (a := 2) (k := 2) (c := 3) (readerGadget hp hm o e) (coreGadget s f k₁ k₂ k₃ φ)

/-- The inner gadget value is the sum over `u` and `r₀` of the reader gadget value times the core
    gadget value. -/
theorem innerGadget_value (s : Fin 4 → Fin b) (hp hm o e f k₁ k₂ k₃ φ : Fin b) (b₀ lk r₁ r₂ r₃ : C) :
    (innerGadget s hp hm o e f k₁ k₂ k₃ φ).value M ![b₀, lk, r₁, r₂, r₃] =
      ∑ u, ∑ r₀, (readerGadget hp hm o e).value M ![b₀, lk, u, r₀] *
        (coreGadget s f k₁ k₂ k₃ φ).value M ![r₃, r₂, r₁, u, r₀] := by
  unfold innerGadget
  rw [seam_value, sum_fin2v]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun r₀ _ => ?_
  have v1 : (Fin.append (fun i : Fin 2 => (![b₀, lk, r₁, r₂, r₃] : Fin 5 → C) (Fin.castAdd 3 i)) ![u, r₀] :
      Fin 4 → C) = ![b₀, lk, u, r₀] := by funext i; fin_cases i <;> rfl
  have v2 : (Fin.append (fun j : Fin 3 => (![b₀, lk, r₁, r₂, r₃] : Fin 5 → C) (Fin.natAdd 2 j.rev)) ![u, r₀] :
      Fin 5 → C) = ![r₃, r₂, r₁, u, r₀] := by funext i; fin_cases i <;> rfl
  rw [v1, v2]

/-- **The four-root gadget**, ports `b₀ o₀ b₁ o₁ b₂ o₂ b₃ o₃`. -/
def fourGadget (X : Gadget b 4) (s : Fin 4 → Fin b) (hp hm o e f k₁ k₂ k₃ φ : Fin b) : Gadget b 8 :=
  rot (Gadget.seam (a := 7) (k := 4) (c := 1) (tagBand X o)
    (rot (Gadget.refl (innerGadget s hp hm o e f k₁ k₂ k₃ φ))))

/-- The four gadget value is the sum over `r₃`, `r₂`, `r₁`, `lk` of the tag band value times the
    inner gadget value. -/
theorem fourGadget_value (X : Gadget b 4) (s : Fin 4 → Fin b) (hp hm o e f k₁ k₂ k₃ φ : Fin b)
    (b₀ o₀ b₁ o₁ b₂ o₂ b₃ o₃ : C) :
    (fourGadget X s hp hm o e f k₁ k₂ k₃ φ).value M ![b₀, o₀, b₁, o₁, b₂, o₂, b₃, o₃] =
      ∑ r₃, ∑ r₂, ∑ r₁, ∑ lk, (tagBand X o).value M ![o₀, b₁, o₁, b₂, o₂, b₃, o₃, r₃, r₂, r₁, lk] *
        (innerGadget s hp hm o e f k₁ k₂ k₃ φ).value M ![b₀, lk, r₁, r₂, r₃] := by
  unfold fourGadget
  rw [rot_value, seam_value, sum_fin4v]
  refine Finset.sum_congr rfl fun r₃ _ => Finset.sum_congr rfl fun r₂ _ =>
    Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun lk _ => ?_
  rw [rot_value, refl_value]
  have v1 : (Fin.append (fun i : Fin 7 => ((![b₀, o₀, b₁, o₁, b₂, o₂, b₃, o₃] : Fin 8 → C) ∘ ⇑(finRotate (6 + 2)))
      (Fin.castAdd 1 i)) ![r₃, r₂, r₁, lk] : Fin 11 → C) = ![o₀, b₁, o₁, b₂, o₂, b₃, o₃, r₃, r₂, r₁, lk] := by
    funext i; fin_cases i <;> rfl
  have v2 : (((Fin.append (fun j : Fin 1 => ((![b₀, o₀, b₁, o₁, b₂, o₂, b₃, o₃] : Fin 8 → C) ∘ ⇑(finRotate (6 + 2)))
      (Fin.natAdd 7 j.rev)) ![r₃, r₂, r₁, lk] : Fin 5 → C) ∘ ⇑(finRotate (3 + 2))) ∘ Fin.rev) =
      ![b₀, lk, r₁, r₂, r₃] := by
    funext i; fin_cases i <;> rfl
  rw [v1, v2]

/-! ### Linkage -/

section Structure

open SymPlGH.HolantNetwork

/-- The four-star gadget is linked. -/
theorem star4_linked (s : Fin 4 → Fin b) : Linked (star4 s) := by
  have toCentre : ∀ i : Fin 4, Conn (star4 s).graph (.inl i) (.inr ()) := fun i => Conn.edge _ i
  rintro (i | u)
  · exact (toCentre i).trans' (toCentre 0).symm'
  · exact (toCentre 0).symm'

/-- Inserting a middle vertex keeps a gadget linked. -/
theorem insertMid_linked (k₁ k₂ k₃ : Fin b) (g : Gadget b 4) (h : Linked g) : Linked (insertMid k₁ k₂ k₃ g) := by
  unfold insertMid
  exact sum0_linked _ (rot_linked _ (rot_linked _ (rot_linked _ (rot_linked _ (adj_linked _ _ _ (adj_linked _ _ _
    (rot_linked _ (bare_adj_linked _ _ (rot_linked _ (rot_linked _ (rot_linked _ h)))))))))))

/-- The core gadget is linked. -/
theorem coreGadget_linked (s : Fin 4 → Fin b) (f k₁ k₂ k₃ φ : Fin b) : Linked (coreGadget s f k₁ k₂ k₃ φ) := by
  have h0 : Linked (core0 s f) := by
    unfold core0; exact adj_linked _ _ _ (adj_linked _ _ _ (adj_linked _ _ _ (star4_linked s)))
  have h1 := insertMid_linked k₁ k₂ k₃ _ (rot_linked _ (rot_linked _ (rot_linked _ (insertMid_linked k₁ k₂ k₃ _ h0))))
  have h2 := bare_adj_linked _ φ (rot_linked _ (adj_linked _ ⟨0, by omega⟩ φ (rot_linked _ h1)))
  unfold coreGadget
  exact rot_linked _ (rot_linked _ (rot_linked _ (rot_linked _ (linked_of_connected _
    (refl_connected _ (connected_of_linked _ h2))))))

/-- The four-cycle gadget is linked. -/
theorem cycle4_linked (a01 a21 a23 a03 : Fin b) : Linked (cycle4 a01 a21 a23 a03) := by
  unfold cycle4
  have h1 := edge_linked a03
  have h2 : Linked (adj (bare (rot (edge a03))) ⟨0, by omega⟩ a23) := bare_adj_linked _ a23 (rot_linked _ h1)
  exact adj_linked _ ⟨0, by omega⟩ a01 (rot_linked _ (bare_adj_linked _ a21 h2))

/-- The reader gadget is linked. -/
theorem readerGadget_linked (hp hm o e : Fin b) : Linked (readerGadget hp hm o e) := by
  unfold readerGadget
  exact rot_linked _ (rot_linked _ (rot_linked _ (rot_bare_adj_linked _ _ (rot_linked _ (rot_linked _
    (sum0_linked _ (adj_linked _ _ _ (rot_linked _ (cycle4_linked _ _ _ _)))))))))

/-- The tag path is linked. -/
theorem tagPath_linked (o : Fin b) : Linked (tagPath o) := by
  unfold tagPath
  exact rot_linked _ (rot_linked _ (rot_bare_adj_linked _ _ (edge_linked o)))

/-- A slab built from a linked gadget is connected. -/
theorem slab_connected (X : Gadget b 4) (o : Fin b) (h : Linked X) : Connected (slab X o) := by
  unfold slab
  exact refl_connected _ (connected_of_linked _ (rot_linked _ (rot_linked _ (bare_adj_linked _ _
    (rot_linked _ (rot_linked _ h))))))

/-- The four-root gadget is linked. -/
theorem fourGadget_linked (X : Gadget b 4) (hX : Linked X) (s : Fin 4 → Fin b) (hp hm o e f k₁ k₂ k₃ φ : Fin b) :
    Linked (fourGadget X s hp hm o e f k₁ k₂ k₃ φ) := by
  have b1 : Connected (tagBand1 X o) := by
    unfold tagBand1
    exact seam_connected (a := 2) (k := 0) (c := 4) _ _ (connected_of_linked _ (tagPath_linked o))
      (slab_connected X o hX)
  have b2 : Connected (tagBand2 X o) := by
    unfold tagBand2
    exact seam_connected (a := 5) (k := 0) (c := 4) _ _ (rot_connected _ b1) (slab_connected X o hX)
  have b3 : Connected (tagBand3 X o) := by
    unfold tagBand3
    exact seam_connected (a := 8) (k := 0) (c := 3) _ _ (rot_connected _ b2)
      (refl_connected _ (connected_of_linked _ hX))
  have bb : Connected (tagBand X o) := by
    unfold tagBand
    exact rot_connected _ (rot_connected _ (rot_connected _ (rot_connected _ (rot_connected _ (rot_connected _
      (rot_connected _ (rot_connected _ b3)))))))
  have ii : Connected (innerGadget s hp hm o e f k₁ k₂ k₃ φ) := by
    unfold innerGadget
    exact seam_connected (a := 2) (k := 1) (c := 3) _ _ (connected_of_linked _ (readerGadget_linked _ _ _ _))
      (connected_of_linked _ (coreGadget_linked _ _ _ _ _ _))
  unfold fourGadget
  exact linked_of_connected _ (rot_connected _ (seam_connected (a := 7) (k := 3) (c := 1) _ _ bb
    (rot_connected _ (refl_connected _ ii))))

variable (charge : Fin b → ℤ)

/-- A four-star with total charge zero is tallied by the charges of its edges. -/
theorem star4_tallied (s : Fin 4 → Fin b) (hc : ∑ i, charge (s i) = 0) :
    Tallied (star4 s) charge fun i => charge (s i) := by
  refine ⟨fun v => ?_, fun p => ?_⟩
  · cases v
    unfold graphTally
    simp only [star4, copyVertexGraph, reduceCtorEq, ite_false, zero_add, ite_true]
    exact hc
  · unfold graphTally
    simp only [star4, copyVertexGraph, Sum.inl.injEq, reduceCtorEq, ite_false, add_zero]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact absurd (Finset.mem_univ p) h

/-- Rotating three times keeps a gadget tallied with the rotated tally. -/
theorem rot3_tallied {n : ℕ} (g : Gadget b (n + 2)) {t t' : Fin (n + 2) → ℤ} (h : Tallied g charge t)
    (ht : ∀ j, t' (finRotate (n + 2) (finRotate (n + 2) (finRotate (n + 2) j))) = t j) :
    Tallied (rot (rot (rot g))) charge t' :=
  rot_tallied' charge _ (rot_tallied' charge _ (rot_tallied' charge _ h (t' := fun j => t' (finRotate _ (finRotate _ j)))
    (fun j => ht j)) (t' := fun j => t' (finRotate _ j)) (fun _ => rfl)) (fun _ => rfl)

/-- Inserting a middle vertex with total charge zero keeps the gadget tallied, adding the edge
    charges at the touched ports. -/
theorem insertMid_tallied (k₁ k₂ k₃ : Fin b) (g : Gadget b 4) {t : Fin 4 → ℤ} (h : Tallied g charge t)
    (hm : charge k₁ + charge k₂ + charge k₃ = 0) :
    Tallied (insertMid k₁ k₂ k₃ g) charge ![t 1 + charge k₁, t 2, t 3, t 0 + charge k₂ + charge k₃] := by
  unfold insertMid
  have a1 := rot3_tallied charge g h (t' := ![t 1, t 2, t 3, t 0]) (by intro j; fin_cases j <;> rfl)
  have a2 := (bare_tallied charge _ a1).congr charge (t' := ![0, t 1, t 2, t 3, t 0])
    (by funext p; fin_cases p <;> rfl)
  have a3 := (adj_tallied charge _ ⟨0, by omega⟩ k₁ a2).congr charge
    (t' := ![charge k₁, t 1 + charge k₁, t 2, t 3, t 0]) (by funext p; fin_cases p <;> simp [pathSource, pathTarget])
  have a4 := rot_tallied' charge _ a3 (t' := ![t 0, charge k₁, t 1 + charge k₁, t 2, t 3])
    (by intro j; fin_cases j <;> rfl)
  have a5 := (adj_tallied charge _ ⟨0, by omega⟩ k₂ a4).congr charge
    (t' := ![t 0 + charge k₂, charge k₁ + charge k₂, t 1 + charge k₁, t 2, t 3])
    (by funext p; fin_cases p <;> simp [pathSource, pathTarget])
  have a6 := (adj_tallied charge _ ⟨0, by omega⟩ k₃ a5).congr charge
    (t' := ![t 0 + charge k₂ + charge k₃, charge k₁ + charge k₂ + charge k₃, t 1 + charge k₁, t 2, t 3])
    (by funext p; fin_cases p <;> simp [pathSource, pathTarget])
  have a7 := rot_tallied' charge _ (rot_tallied' charge _ (rot_tallied' charge _ (rot_tallied' charge _ a6
    (t' := ![t 3, t 0 + charge k₂ + charge k₃, charge k₁ + charge k₂ + charge k₃, t 1 + charge k₁, t 2])
    (by intro j; fin_cases j <;> rfl))
    (t' := ![t 2, t 3, t 0 + charge k₂ + charge k₃, charge k₁ + charge k₂ + charge k₃, t 1 + charge k₁])
    (by intro j; fin_cases j <;> rfl))
    (t' := ![t 1 + charge k₁, t 2, t 3, t 0 + charge k₂ + charge k₃, charge k₁ + charge k₂ + charge k₃])
    (by intro j; fin_cases j <;> rfl))
    (t' := ![charge k₁ + charge k₂ + charge k₃, t 1 + charge k₁, t 2, t 3, t 0 + charge k₂ + charge k₃])
    (by intro j; fin_cases j <;> rfl)
  exact (sum0_tallied charge _ a7 (by simpa using hm)).congr charge (by funext p; fin_cases p <;> rfl)

/-- Summing out a port keeps a zero tally. -/
theorem sum0_tallied_zero {n : ℕ} (g : Gadget b (n + 2)) (h : Tallied g charge fun _ => 0) :
    Tallied (sum0 g) charge fun _ => 0 :=
  (sum0_tallied charge g h rfl).congr charge rfl

/-- An edge of charge zero has zero tally. -/
theorem edge_tallied_zero (k : Fin b) (hk : charge k = 0) : Tallied (edge k) charge fun _ => 0 :=
  (edge_tallied charge k).congr charge (by funext p; exact hk)

/-- The core gadget has zero tally when its star edges have alternating charges `1, -1, 1, -1`, the
    first two connector edges have charges `1` and `-1`, and the remaining edges have charge zero. -/
theorem coreGadget_tallied (s : Fin 4 → Fin b) (f k₁ k₂ k₃ φ : Fin b)
    (h0 : charge (s 0) = 1) (h1 : charge (s 1) = -1) (h2 : charge (s 2) = 1) (h3 : charge (s 3) = -1)
    (hf : charge f = 0) (hk₁ : charge k₁ = 1) (hk₂ : charge k₂ = -1) (hk₃ : charge k₃ = 0) (hφ : charge φ = 0) :
    Tallied (coreGadget s f k₁ k₂ k₃ φ) charge fun _ => 0 := by
  have st := star4_tallied charge s (by simp [Fin.sum_univ_four, h0, h1, h2, h3])
  have c0 : Tallied (core0 s f) charge ![1, -1, 1, -1] := by
    unfold core0
    refine (adj_tallied charge _ _ f (adj_tallied charge _ _ f (adj_tallied charge _ _ f st))).congr charge ?_
    funext p; fin_cases p <;> simp [hf, h0, h1, h2, h3, pathSource, pathTarget]
  have c6 := insertMid_tallied charge k₁ k₂ k₃ _ c0 (by rw [hk₁, hk₂, hk₃]; norm_num)
  have c6' := rot3_tallied charge _ c6 (t' := ![1, -1, 0, 0])
    (by intro j; fin_cases j <;> simp [hk₁, hk₂, hk₃])
  have c12 := (insertMid_tallied charge k₁ k₂ k₃ _ c6' (by rw [hk₁, hk₂, hk₃]; norm_num)).congr charge
    (t' := fun _ => 0) (by funext p; fin_cases p <;> simp [hk₁, hk₂, hk₃])
  unfold coreGadget
  exact rot_tallied_zero _ _ (rot_tallied_zero _ _ (rot_tallied_zero _ _ (rot_tallied_zero _ _
    (refl_tallied_zero _ _ (adj_tallied_zero _ _ _ _ hφ (bare_tallied_zero _ _ (rot_tallied_zero _ _
    (adj_tallied_zero _ _ _ _ hφ (rot_tallied_zero _ _ c12)))))))))

/-- The reader gadget has zero tally when its positive edge has charge one. -/
theorem readerGadget_tallied (hp hm o e : Fin b) (h1 : charge hp = 1) (h2 : charge hm = -1) (ho : charge o = 0)
    (he : charge e = 0) : Tallied (readerGadget hp hm o e) charge fun _ => 0 := by
  have cy : Tallied (cycle4 hp hm hp hm) charge fun _ => 0 := by
    unfold cycle4
    refine (squareCore_tallied charge hp hm hp hm).congr charge ?_
    funext p; fin_cases p <;> simp [h1, h2]
  unfold readerGadget
  exact rot_tallied_zero _ _ (rot_tallied_zero _ _ (rot_tallied_zero _ _ (adj_tallied_zero _ _ _ _ he
    (rot_tallied_zero _ _ (bare_tallied_zero _ _ (rot_tallied_zero _ _ (rot_tallied_zero _ _
    (sum0_tallied_zero _ _ (adj_tallied_zero _ _ _ _ ho (rot_tallied_zero _ _ cy))))))))))

/-- If the inner gadget has zero tally and the edge charges are as prescribed, the four-root gadget
    has zero tally. -/
theorem fourGadget_tallied (X : Gadget b 4) (hX : Tallied X charge fun _ => 0) (s : Fin 4 → Fin b)
    (hp hm o e f k₃ φ : Fin b) (h0 : charge (s 0) = 1) (h1 : charge (s 1) = -1) (h2 : charge (s 2) = 1)
    (h3 : charge (s 3) = -1) (hhp : charge hp = 1) (hhm : charge hm = -1) (ho : charge o = 0) (he : charge e = 0)
    (hf : charge f = 0) (hk₃ : charge k₃ = 0) (hφ : charge φ = 0) :
    Tallied (fourGadget X s hp hm o e f hp hm k₃ φ) charge fun _ => 0 := by
  have tp : Tallied (tagPath o) charge fun _ => 0 := by
    unfold tagPath
    exact rot_tallied_zero _ _ (rot_tallied_zero _ _ (adj_tallied_zero _ _ _ _ ho (rot_tallied_zero _ _
      (bare_tallied_zero _ _ (edge_tallied_zero _ _ ho)))))
  have sl : Tallied (slab X o) charge fun _ => 0 := by
    unfold slab
    exact refl_tallied_zero _ _ (rot_tallied_zero _ _ (rot_tallied_zero _ _ (adj_tallied_zero _ _ _ _ ho
      (bare_tallied_zero _ _ (rot_tallied_zero _ _ (rot_tallied_zero _ _ hX))))))
  have b1 : Tallied (tagBand1 X o) charge fun _ => 0 := by unfold tagBand1; exact seam_tallied _ _ _ tp sl
  have b2 : Tallied (tagBand2 X o) charge fun _ => 0 := by
    unfold tagBand2; exact seam_tallied _ _ _ (rot_tallied_zero _ _ b1) sl
  have b3 : Tallied (tagBand3 X o) charge fun _ => 0 := by
    unfold tagBand3; exact seam_tallied _ _ _ (rot_tallied_zero _ _ b2) (refl_tallied_zero _ _ hX)
  have bb : Tallied (tagBand X o) charge fun _ => 0 := by
    unfold tagBand
    exact rot_tallied_zero _ _ (rot_tallied_zero _ _ (rot_tallied_zero _ _ (rot_tallied_zero _ _
      (rot_tallied_zero _ _ (rot_tallied_zero _ _ (rot_tallied_zero _ _ (rot_tallied_zero _ _ b3)))))))
  have ii : Tallied (innerGadget s hp hm o e f hp hm k₃ φ) charge fun _ => 0 := by
    unfold innerGadget
    exact seam_tallied _ _ _ (readerGadget_tallied _ _ _ _ _ hhp hhm ho he)
      (coreGadget_tallied _ _ _ _ _ _ _ h0 h1 h2 h3 hf hhp hhm hk₃ hφ)
  unfold fourGadget
  exact rot_tallied_zero _ _ (seam_tallied _ _ _ bb (rot_tallied_zero _ _ (refl_tallied_zero _ _ ii)))

end Structure

end SymPlGH.Drawn
