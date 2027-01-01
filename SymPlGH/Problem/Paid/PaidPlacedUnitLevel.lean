module

public import SymPlGH.Problem.Twin.TwinSplitGramCertificate
public import SymPlGH.Problem.Planar.PlanarHomFieldPresentation
public import SymPlGH.Problem.Flat.FlatGramUnitLevel
public import SymPlGH.Problem.Source.SourceDomainMixedProductBatch
public import SymPlGH.Problem.Source.SourceTypedGadgetAppendBatch
public import PlanarHom.ColoredGadgetReindex
public import PlanarHom.PlanarFaces

/-!
# The unit level of a paid placed binary

A one-edge alias pads the placed table by zero. A fixed scalar
normalizes that alias. Equal-length product interpolation then
pays its unit-level mask in the same language and coefficient field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open PlanarHom.TypedGadgetAppend PlanarHom.ProductCompatibility
open scoped Classical Matrix

variable {Q W : Type} {q b u d : ℕ}
variable {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W} {oracle : Q → W}

private def numberedEdge : TwoTerminal (Fin 0) (Fin 1) :=
  TwoTerminal.singleEdge.reindexInternal (Equiv.equivOfIsEmpty _ _) (Equiv.ofUnique _ _)

private theorem numberedEdge_planar : TwoTerminal.PlanarEdgeGadget numberedEdge :=
  TwoTerminal.reindexInternal_planar _ _ _ TwoTerminal.StripDrawing.singleEdge_planarEdgeGadget

/-- Dividing all fixed-length products by one fixed factor per
entry preserves the exact product collision relation. -/
theorem hasProductMaps_const_div {X K : Type} [Field K] (A : X → K) (c : K) :
    HasProductMaps A (fun x => A x / c) := by
  have product (L : List X) : (L.map (fun x => A x / c)).prod = (L.map A).prod / c ^ L.length := by
    induction L with
    | nil => simp
    | cons x L ih =>
      simp only [List.map_cons,List.prod_cons,List.length_cons,ih,pow_succ]
      rw [div_mul_div_comm, mul_comm c]
  apply hasProductMaps_of_compatible
  intro L R length _ _ equal
  rw [product,product,length,equal]

set_option backward.isDefEq.respectTransparency false in
/-- If a placed label, divided by a scale, takes values in the unit interval, the query can be
    extended by a mask label carrying the unit value mask of those values, keeping all original
    labels. -/
theorem exists_paidPlacedUnitLevelMask_retaining
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin d → Set (Fin q)) (B : Fin b → Fin d → Fin d → Prop) (T : Fin u → Fin d → Prop)
    (selected : Fin b) (s t : Fin d) (placed : B selected s t) (scale : F.K)
    (range : ∀ x : D s, ∀ y : D t, ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧
      F.complexEmbedding (M selected x.val y.val / scale) = (v : ℂ))
    (paid : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T qbits wbits oracle) :
    ∃ (c : ℕ) (M' : Fin c → Matrix (Fin q) (Fin q) F.K)
      (B' : Fin c → Fin d → Fin d → Prop) (retain : Fin b ↪ Fin c) (mask : Fin c),
      (∀ i, M' (retain i) = M i ∧ B' (retain i) = B i) ∧ B' mask s t ∧
      (∀ (x : D s) (y : D t), M' mask x.val y.val = unitValueMask (M selected x.val y.val / scale)) ∧
      Nonempty (DomainProductQuery F.planarHomBasis M' U (fun _ => 1) D B' T qbits wbits oracle) := by
  let place (x y : Fin d) := x = s ∧ y = t
  let pad : Matrix (Fin q) (Fin q) F.K := fun i j => if i ∈ D s ∧ j ∈ D t then M selected i j else 0
  let M₁ := appendOne M pad
  let B₁ := appendOne B place
  let slot := Fin.last b
  have padQuery := coloredAppendStructuredFiniteQuery_on_domains F.planarHomBasis
    numberedEdge (fun _ => selected) (fun _ => s) numberedEdge_planar M U D B T place s
    (by
      intro x y allowed edge
      change x = s ∧ y = t at allowed
      rw [allowed.1,allowed.2]
      exact placed)
    pad (by
      intro x y allowed i hi j hj
      change x = s ∧ y = t at allowed
      rw [allowed.1] at hi
      rw [allowed.2] at hj
      simp [coloredDomainInteraction, numberedEdge, TwoTerminal.reindexInternal,
        MultiGraph.reindex, TwoTerminal.singleEdge, TwoTerminal.extend, pad, hi, hj])
  let normalized : Matrix (Fin q) (Fin q) F.K := fun i j => pad i j / scale
  let M₂ := appendOne M₁ normalized
  let B₂ := appendOne B₁ place
  let normalizedSlot := Fin.last (b+1)
  have normQuery := domainBinaryAppendProductStructuredFiniteQuery F.planarHomBasis
    M₁ U (fun _ => 1) D B₁ T place normalized slot
    (by intro x y h; change appendOne B place (Fin.last b) x y; rwa [appendOne_aux])
    (by intro i j h; change appendOne M pad (Fin.last b) i j = 0 at h
        rw [appendOne_aux] at h
        simp [normalized,h])
    (by
      rw [show M₁ slot = pad from appendOne_aux _ _]
      exact hasProductMaps_const_div (fun p : Fin q × Fin q => pad p.1 p.2) scale)
  have interval (ij : Fin q × Fin q) : ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧
      F.complexEmbedding (normalized ij.1 ij.2) = (v : ℂ) := by
    by_cases h : ij.1 ∈ D s ∧ ij.2 ∈ D t
    · simpa only [normalized,pad,ite_eq_left h] using range ⟨ij.1,h.1⟩ ⟨ij.2,h.2⟩
    · exact ⟨0,le_rfl,zero_le_one,by simp [normalized,pad,h]⟩
  let mask : Matrix (Fin q) (Fin q) F.K := fun i j => unitValueMask (normalized i j)
  have maskQuery := domainBinaryAppendProductStructuredFiniteQuery F.planarHomBasis
    M₂ U (fun _ => 1) D B₂ T place mask normalizedSlot
    (by intro x y h; change appendOne B₁ place (Fin.last (b+1)) x y; rwa [appendOne_aux])
    (by intro i j h; change appendOne M₁ normalized (Fin.last (b+1)) i j = 0 at h
        rw [appendOne_aux] at h
        simp [mask,h])
    (by
      rw [show M₂ normalizedSlot = normalized from appendOne_aux _ _]
      exact unitValueMask_hasProductMaps F.complexEmbedding (fun p : Fin q × Fin q => normalized p.1 p.2) interval)
  let keep : Fin b ↪ Fin (b+1+1+1) := ((Fin.castAddEmb 1).trans (Fin.castAddEmb 1)).trans (Fin.castAddEmb 1)
  refine ⟨b+1+1+1,appendOne M₂ mask,appendOne B₂ place,keep,Fin.last (b+1+1),?_,?_,?_,
    ⟨paid.comp (padQuery.comp (normQuery.comp maskQuery))⟩⟩
  · intro i
    simp only [keep,Function.Embedding.trans_apply,Fin.castAddEmb_apply,M₂,M₁,B₂,B₁,appendOne_old,and_self]
  · simp only [appendOne_aux,place,and_self]
  · intro x y
    rw [appendOne_aux]
    simp only [mask,normalized,pad,ite_eq_left (And.intro x.property y.property)]

/-- If the entries of a placed table divided by `scale` are real numbers in `[0, 1]` on the domains
    `s`, `t`, then the matrix family can be enlarged, keeping the old tables and policies, by a
    mask table equal there to the unit value mask of those quotients, so that a domain product
    query still exists. -/
theorem exists_paidPlacedUnitLevelMask
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin d → Set (Fin q)) (B : Fin b → Fin d → Fin d → Prop) (T : Fin u → Fin d → Prop)
    (selected : Fin b) (s t : Fin d) (placed : B selected s t) (scale : F.K)
    (range : ∀ x : D s, ∀ y : D t, ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧
      F.complexEmbedding (M selected x.val y.val / scale) = (v : ℂ))
    (paid : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T qbits wbits oracle) :
    ∃ (c : ℕ) (M' : Fin c → Matrix (Fin q) (Fin q) F.K)
      (B' : Fin c → Fin d → Fin d → Prop) (retain : Fin b → Fin c) (mask : Fin c),
      (∀ i, M' (retain i) = M i ∧ B' (retain i) = B i) ∧ B' mask s t ∧
      (∀ (x : D s) (y : D t), M' mask x.val y.val = unitValueMask (M selected x.val y.val / scale)) ∧
      Nonempty (DomainProductQuery F.planarHomBasis M' U (fun _ => 1) D B' T qbits wbits oracle) := by
  obtain ⟨c,M',B',retain,mask,retained,placed,read,access⟩ :=
    exists_paidPlacedUnitLevelMask_retaining F M U D B T selected s t placed scale range paid
  exact ⟨c,M',B',retain,mask,retained,placed,read,access⟩

end SymPlGH.TwoSorted
