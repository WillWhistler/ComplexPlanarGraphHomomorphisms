module

public import SymPlGH.Even.Support.WordAppend
public import SymPlGH.Problem.Native.NativeFramedMirrorPayment

@[expose] public section

attribute [local simp] Function.swap

/-!
# The mirror of the native category

Theorem 42.2 and Section 14, (the shores of a datum).

The transposed datum `D.transpose` exchanges the two shores. Every placed map of the transposed palette is read in the
palette of `D` with its shores exchanged and the same table up to the exchange of colour names
(`untransverseRectangle`, `MarkedRectangularOperator.swapShores`). Hence the native span of the transposed palette
maps into the native span of `D` (`nativeSpan_unmirror`), and every native object of the transposed palette gives a
native object of `D` on the exchanged cut with the same coordinates (`unmirrorObj`). Native maps, tensor products,
the unit, words and domination are carried along (`unmirror_mem`, `unmirror_tensor_mem`, `unmirror_tensor_mem'`,
`unmirrorWordIso`, `Dominated.unmirror`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator Matrix NativeObject
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

/-- A map applied after an ordered concatenation is the concatenation of the two applications. -/
theorem comp_finAppend {α β : Type} {m n : ℕ} (f : α → β) (x : Fin m → α) (y : Fin n → α) :
    f ∘ Fin.append x y = Fin.append (f ∘ x) (f ∘ y) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Function.comp_apply, Fin.append_left, Fin.append_right]

/-- **The native span of the transposed palette, read with the shores exchanged**, lies in the native span of `D`. -/
theorem nativeSpan_unmirror {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → D.transpose.residuePalette.PortCurrent} {q : Fin b → D.transpose.residuePalette.PortCurrent}
    {S : Matrix (Fin b → Fin r ⊕ Fin l) (Fin a → Fin r ⊕ Fin l) ℂ}
    (hS : S ∈ nativeSpan D.transpose.residuePalette u v p q) :
    S.submatrix (swapPacketPins b).symm (swapPacketPins a).symm ∈
      nativeSpan D.residuePalette (Bool.not ∘ u) (Bool.not ∘ v) (Prod.swap ∘ p) (Prod.swap ∘ q) := by
  let Sp := nativeSpan D.residuePalette (Bool.not ∘ u) (Bool.not ∘ v) (Prod.swap ∘ p) (Prod.swap ∘ q)
  refine Submodule.span_induction
    (p := fun G _ => G.submatrix (swapPacketPins b).symm (swapPacketPins a).symm ∈ Sp) ?_ ?_ ?_ ?_ hS
  · rintro _ ⟨G, rfl⟩
    have h := MarkedRectangularOperator.table_map_swapShores (R := D.residuePalette.transpose)
      (embed := D.presentation.field.complexEmbedding) (D.untransverseRectangle G)
    rw [D.table_untransverseRectangle] at h
    have hmem : (D.untransverseRectangle G).swapShores.table.map D.presentation.field.complexEmbedding ∈ Sp :=
      table_mem_nativeSpan ((D.untransverseRectangle G).swapShores)
    exact (congrArg (· ∈ Sp) h).mp hmem
  · rw [Matrix.submatrix_zero]
    exact Sp.zero_mem
  · intro _ _ _ _ h₁ h₂
    rw [Matrix.submatrix_add]
    exact Sp.add_mem h₁ h₂
  · intro z _ _ h
    rw [Matrix.submatrix_smul]
    exact Sp.smul_mem z h

/-- **The mirror of a native object of the transposed palette**: the exchanged cut, the same coordinates, the chart
with exchanged colour names. -/
abbrev unmirrorObj (Y : NativeObject D.transpose.residuePalette) : NativeObject D.residuePalette where
  n := Y.n
  word := Bool.not ∘ Y.word
  cur := Prod.swap ∘ Y.cur
  X := Y.X
  chart := swapPacketChart Y.chart
  iso := swapPacketChart_isometry Y.chart Y.iso
  proj := by
    have h := nativeSpan_unmirror D Y.proj
    have e := swapPacketChart_sandwich Y.chart Y.chart (1 : Matrix Y.X Y.X ℂ) 1
    rw [one_smul, one_smul, Matrix.mul_one, Matrix.mul_one] at e
    rw [e] at h
    exact h

/-- **The mirror carries native maps.** -/
theorem unmirror_mem {Y Z : NativeObject D.transpose.residuePalette} {f : Matrix Z.X Y.X ℂ} (hf : f ∈ Y.Hom Z) :
    f ∈ (unmirrorObj D Y).Hom (unmirrorObj D Z) := by
  refine mem_hom_iff.2 ?_
  have h := nativeSpan_unmirror D (mem_hom_iff.1 hf)
  have e := swapPacketChart_sandwich Y.chart Z.chart f 1
  rw [one_smul, one_smul] at e
  rw [e] at h
  exact h

/-- Membership in a native span along equalities of the matrix, the words and the currents. -/
theorem mem_nativeSpan_transfer {R : ResiduePalette P} {a b : ℕ} {u u' : Fin a → Bool} {v v' : Fin b → Bool}
    {p p' : Fin a → R.PortCurrent} {q q' : Fin b → R.PortCurrent}
    {S S' : Matrix (Fin b → Fin l ⊕ Fin r) (Fin a → Fin l ⊕ Fin r) ℂ} (h : S ∈ nativeSpan R u v p q)
    (hS : S = S') (hu : u = u') (hv : v = v') (hp : p = p') (hq : q = q') : S' ∈ nativeSpan R u' v' p' q' := by
  subst hS hu hv hp hq
  exact h

/-- The mirror of a tensor product reads the tensor product of the mirrors (the identity map). -/
theorem unmirror_tensor_mem (Y Z : NativeObject D.transpose.residuePalette) :
    (1 : Matrix (Y.X × Z.X) (Y.X × Z.X) ℂ) ∈
      (unmirrorObj D (Y.tensor Z)).Hom ((unmirrorObj D Y).tensor (unmirrorObj D Z)) :=
  mem_hom_iff.2 (mem_nativeSpan_transfer (unmirrorObj D (Y.tensor Z)).proj
    (by
      change swapPacketChart (orderedProductChart Y.chart Z.chart) *
          (swapPacketChart (orderedProductChart Y.chart Z.chart))ᴴ =
        orderedProductChart (swapPacketChart Y.chart) (swapPacketChart Z.chart) *
          (1 : Matrix (Y.X × Z.X) (Y.X × Z.X) ℂ) * (swapPacketChart (orderedProductChart Y.chart Z.chart))ᴴ
      rw [Matrix.mul_one, swapPacketChart_product])
    rfl (comp_finAppend Bool.not Y.word Z.word) rfl (comp_finAppend Prod.swap Y.cur Z.cur))

/-- The tensor product of the mirrors reads the mirror of the tensor product (the identity map). -/
theorem unmirror_tensor_mem' (Y Z : NativeObject D.transpose.residuePalette) :
    (1 : Matrix (Y.X × Z.X) (Y.X × Z.X) ℂ) ∈
      ((unmirrorObj D Y).tensor (unmirrorObj D Z)).Hom (unmirrorObj D (Y.tensor Z)) :=
  mem_hom_iff.2 (mem_nativeSpan_transfer (unmirrorObj D (Y.tensor Z)).proj
    (by
      change swapPacketChart (orderedProductChart Y.chart Z.chart) *
          (swapPacketChart (orderedProductChart Y.chart Z.chart))ᴴ =
        swapPacketChart (orderedProductChart Y.chart Z.chart) *
          (1 : Matrix (Y.X × Z.X) (Y.X × Z.X) ℂ) *
          (orderedProductChart (swapPacketChart Y.chart) (swapPacketChart Z.chart))ᴴ
      rw [Matrix.mul_one, swapPacketChart_product])
    (comp_finAppend Bool.not Y.word Z.word) rfl (comp_finAppend Prod.swap Y.cur Z.cur) rfl)

/-- The mirror of the unit object is the unit object (the identity map). -/
theorem unmirror_unit_mem :
    (1 : Matrix Unit Unit ℂ) ∈ (unitObj D.residuePalette).Hom (unmirrorObj D (unitObj D.transpose.residuePalette)) :=
  mem_hom_iff.2 (mem_nativeSpan_transfer (unitObj D.residuePalette).proj
    (by
      change emptyPacketChart * emptyPacketChartᴴ =
        swapPacketChart (emptyPacketChart (l := r) (r := l)) * (1 : Matrix Unit Unit ℂ) * emptyPacketChartᴴ
      rw [Matrix.mul_one]
      rfl)
    rfl (funext fun i => i.elim0) rfl (funext fun i => i.elim0))

/-- The unit object is the mirror of the unit object (the identity map). -/
theorem unmirror_unit_mem' :
    (1 : Matrix Unit Unit ℂ) ∈ (unmirrorObj D (unitObj D.transpose.residuePalette)).Hom (unitObj D.residuePalette) :=
  mem_hom_iff.2 (mem_nativeSpan_transfer (unitObj D.residuePalette).proj
    (by
      change emptyPacketChart * emptyPacketChartᴴ =
        emptyPacketChart * (1 : Matrix Unit Unit ℂ) * (swapPacketChart (emptyPacketChart (l := r) (r := l)))ᴴ
      rw [Matrix.mul_one]
      rfl)
    (funext fun i => i.elim0) rfl (funext fun i => i.elim0) rfl)

/-- **Domination is carried by the mirror.** -/
theorem Dominated.unmirror {β : Type} {Y : NativeObject D.transpose.residuePalette}
    {B : β → NativeObject D.transpose.residuePalette} (h : Dominated Y B) :
    Dominated (unmirrorObj D Y) (fun b => unmirrorObj D (B b)) := by
  obtain ⟨S, fS, j, ι, hι, hsum⟩ := h
  exact ⟨S, fS, j, ι, fun k => unmirror_mem D (hι k), hsum⟩

/-- **The mirror of a word and the word of the mirrors**: the identity of coordinates, read recursively. -/
def unmirrorWordIso {β : Type} (M : β → NativeObject D.transpose.residuePalette) :
    (w : List β) → Matrix (wordObj (fun b => unmirrorObj D (M b)) w).X (unmirrorObj D (wordObj M w)).X ℂ
  | [] => (1 : Matrix Unit Unit ℂ)
  | b :: w => (1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ unmirrorWordIso M w

/-- The unmirroring isomorphism of a word is an isometry. -/
theorem unmirrorWordIso_iso {β : Type} (M : β → NativeObject D.transpose.residuePalette) :
    ∀ w : List β, (unmirrorWordIso D M w)ᴴ * unmirrorWordIso D M w = 1
  | [] => by
    show (1 : Matrix Unit Unit ℂ)ᴴ * (1 : Matrix Unit Unit ℂ) = 1
    simp
  | b :: w => by
    have ih := unmirrorWordIso_iso M w
    show ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ unmirrorWordIso D M w)ᴴ *
      ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ unmirrorWordIso D M w) = 1
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.one_mul, ih,
      Matrix.one_kronecker_one]

/-- The unmirroring isomorphism of a word is a coisometry. -/
theorem unmirrorWordIso_coiso {β : Type} (M : β → NativeObject D.transpose.residuePalette) :
    ∀ w : List β, unmirrorWordIso D M w * (unmirrorWordIso D M w)ᴴ = 1
  | [] => by
    show (1 : Matrix Unit Unit ℂ) * (1 : Matrix Unit Unit ℂ)ᴴ = 1
    simp
  | b :: w => by
    have ih := unmirrorWordIso_coiso M w
    show ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ unmirrorWordIso D M w) *
      ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ unmirrorWordIso D M w)ᴴ = 1
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.one_mul, ih,
      Matrix.one_kronecker_one]

/-- The identity of coordinates from the mirror of a word to the word of the mirrors is native. -/
theorem unmirrorWordIso_mem {β : Type} (M : β → NativeObject D.transpose.residuePalette) :
    ∀ w : List β, unmirrorWordIso D M w ∈
      (unmirrorObj D (wordObj M w)).Hom (wordObj (fun b => unmirrorObj D (M b)) w)
  | [] => unmirror_unit_mem' D
  | b :: w => by
    have step := tensor_mem (one_mem (unmirrorObj D (M b))) (unmirrorWordIso_mem M w)
    have first := unmirror_tensor_mem D (M b) (wordObj M w)
    have h := comp_mem first step
    rw [Matrix.mul_one] at h
    exact h

end SymPlGH.Even.Support
