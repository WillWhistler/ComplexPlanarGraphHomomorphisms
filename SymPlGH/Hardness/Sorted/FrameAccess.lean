module

public import SymPlGH.Hardness.Sorted.FrameClassify
public import SymPlGH.Hardness.Sorted.CyclesSubstitute
public import SymPlGH.Hardness.Sorted.CyclesAccess

@[expose] public section

attribute [local simp] Function.swap

/-!
# Access of the balanced graphs over tied-free binaries

Theorem 28.6 and Lemma 21.5: the positive tests of the
frame of the tied-free binaries of a palette read binary networks of these
binaries in the host. Every tied-free binary is a plane one-shore gadget
over the base tensors of the palette (atoms, their conjugate mirrors and
the equality `eq3`; `GenFree.realized`), so the plane Holant problem of a
finite palette of base tensors extended by finitely many tied-free
binaries reduces to the host (base access and
`atomPaletteAccess_extend_realized`). The balanced plane graphs over these
binaries reduce to that Holant problem by the graph writer
(`GraphHolantWriter`: a vertex of degree `k ≥ 3` becomes a chain of
`k - 2` equalities `eq3`, a vertex of degree two the identity binary
between its two edges, a vertex of degree one an `eq3` with two legs
joined, an isolated vertex the scalar `|colours|`; every edge carries its
binary label between two right identity binaries).
`paletteAccess_tiedFree` gives the access hypothesis of
`classify_frameZero`, and `chart_frameZero_of_writer` the positive tests of
the frame from the writer, base access and the uniform half point.
-/

noncomputable section

namespace SymPlGH.Hardness.Sorted.PumpOne

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.TwoSorted SymPlGH.IsingProbes SymPlGH.GHStatement
open PlanarHom.Boolean (Cube tensor)
open Cycles SymPlGH SymPlGH.Bridge
open scoped Classical Matrix ComplexConjugate

variable {e d : ℕ}

local instance (F : ExactFieldPresentation) : CharZero F.K := F.charZero

/-- **The graph writer**: balanced plane graphs over the binary labels
`M` (charge zero) reduce to the plane Holant problem of any palette over
the exact field whose left signatures include the labels `M l` and the
equality `eq3`, with the identity binary on the right. Vertices of
degree `k ≥ 3` are chains of `eq3`, of degree two the identity, of degree
one an `eq3` with two legs joined, isolated vertices the scalar `d`. -/
def GraphHolantWriter (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e) : Prop :=
  ∀ {h b : ℕ} (host : SymPlGH.GHStatement.Presentation h) (M : Fin b → CubeMatrix e F.K)
    (pal' : SymPlGH.Statement.Palette F.K d),
    (∀ l, ∃ σ ∈ pal'.left, ∃ hσ : σ.arity = 2, ∀ x : Fin 2 → Fin d,
      σ.table (x ∘ Fin.cast hσ) = M l (cube (x 0)) (cube (x 1))) →
    (∃ σ ∈ pal'.left, ∃ hσ : σ.arity = 3, ∀ x : Fin 3 → Fin d,
      σ.table (x ∘ Fin.cast hσ) = if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0) →
    (∃ σ ∈ pal'.right, ∃ hσ : σ.arity = 2, ∀ x : Fin 2 → Fin d,
      σ.table (x ∘ Fin.cast hσ) = if x 0 = x 1 then 1 else 0) →
    AtomPaletteAccess host (exactPresentation F pal') → Sorted.PaletteAccess host F M (fun _ => 0)

/-- Tied-free members are mirror-free members for any tie groups. -/
theorem GenPal.to_gen_free' {G : Type} (group : Fin e → G) {S : Subfield ℂ}
    {pal : ℕ → Set (Cycles.Tensor e)} {n : ℕ} {f : Cycles.Tensor e} (h : GenPal S pal n f) :
    GenFree group S pal n f := by
  induction h with
  | atom h => exact .atom h
  | atomMirror h => exact .atomMirror h
  | equality => exact .equality
  | congr _ h ih => exact .congr ih h
  | smul c hc _ ih => exact .smul c hc ih
  | juxt _ _ ih₁ ih₂ => exact .juxt ih₁ ih₂
  | contract _ ih => exact .contract ih
  | rotate _ ih => exact .rotate ih

/-- The values of a base tensor on lists of its arity lie in the
coefficient field. -/
theorem baseTensor_mem {G : Type} {group : Fin e → G} {S : Subfield ℂ}
    {pal : ℕ → Set (Cycles.Tensor e)} (hS : ∀ z ∈ S, conj z ∈ S)
    (hpal : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → ∀ l : List (Cube e), l.length = n → f l ∈ S)
    {n : ℕ} {g : Cycles.Tensor e} (hg : BaseTensor group S pal n g) :
    ∀ l : List (Cube e), l.length = n → g l ∈ S := by
  intro l hl
  rcases hg with h | ⟨f₀, hf₀, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, w, hw, rfl⟩
  · exact hpal h l hl
  · exact hS _ (hpal hf₀ _ (by rw [List.length_reverse]; exact hl))
  · unfold eq3; split_ifs <;> simp [S.one_mem, S.zero_mem]
  · exact S.zero_mem
  · simp only [ofBinary, tiedEdge, Matrix.of_apply, tiedWeight]
    refine S.sum_mem fun c _ => S.mul_mem (S.prod_mem fun i _ => hw _ _) (S.mul_mem ?_ ?_) <;>
    · simp only [SymPlGH.Core.booleanCharacter]
      refine S.prod_mem fun i _ => ?_
      split_ifs <;> simp [S.one_mem, S.neg_mem]

/-- The signature over the exact field reading a tensor with exact values. -/
def sigOf (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e) (n : ℕ) (g : Cycles.Tensor e) :
    SymPlGH.Statement.Signature F.K d where
  arity := n
  table a := if h : g (List.ofFn fun i => cube (a i)) ∈ Set.range F.complexEmbedding then h.choose
    else 0

/-- The signature of a tensor with coefficients in the field reads, after the complex embedding, as
    the tensor on the cube colours. -/
theorem sigOf_table (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e) (n : ℕ)
    (g : Cycles.Tensor e) (hg : ∀ l : List (Cube e), l.length = n → g l ∈ coeffField F)
    (a : Fin n → Fin d) :
    F.complexEmbedding ((sigOf F cube n g).table a) = toB cube n g a := by
  have h : g (List.ofFn fun i => cube (a i)) ∈ Set.range F.complexEmbedding :=
    hg _ (List.length_ofFn)
  simp only [sigOf, h, ↓reduceDIte, toB]
  exact h.choose_spec

/-- A tensor with coefficients in the field is the signature tensor of its signature. -/
theorem signatureTensor_sigOf (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e) (n : ℕ)
    (g : Cycles.Tensor e) (hg : ∀ l : List (Cube e), l.length = n → g l ∈ coeffField F)
    (l : List (Cube e)) (hl : l.length = n) :
    g l = signatureTensor F.complexEmbedding cube (sigOf F cube n g) l := by
  unfold signatureTensor
  have hl' : l.length = (sigOf F cube n g).arity := hl
  split_ifs
  refine Eq.trans ?_ (sigOf_table F cube n g hg _).symm
  simp only [toB, Equiv.apply_symm_apply]
  congr 1
  apply List.ext_get (by simp [hl])
  intro i h1 h2
  simp

/-- A tensor read by a left signature of the palette is held on the left. -/
theorem leftHas_of_mem {K : Type} [Field K] (cube : Fin d ≃ Cube e) (emb : K →+* ℂ)
    (palette : SymPlGH.Statement.Palette K d) {σ : SymPlGH.Statement.Signature K d}
    (hσ : σ ∈ palette.left) {g : Cycles.Tensor e}
    (hg : ∀ a, emb (σ.table a) = toB cube σ.arity g a) :
    LeftHas cube emb palette σ.arity g := by
  obtain ⟨i, hi⟩ := List.get_of_mem hσ
  subst hi
  exact ⟨i, rfl, fun a => hg a⟩

end SymPlGH.Hardness.Sorted.PumpOne
