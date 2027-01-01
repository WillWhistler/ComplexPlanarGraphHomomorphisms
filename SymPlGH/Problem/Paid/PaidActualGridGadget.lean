module

public import SymPlGH.Problem.Actual.ActualBinaryGraphOperations
public import SymPlGH.Problem.Paid.PaidGridCollapse
public import SymPlGH.Problem.Source.SourceTypedGadgetAppendBatch
public import PlanarHom.ColoredGadgetReindex

/-!
# Lifting a planar grid gadget to a paid shore

Every private vertex contributes its full grid fibre. The terminals
retain their prescribed physical colours, so the same drawing and
all edge occurrences give the lifted quotient table up to a known
nonzero scalar.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom PlanarHom.TypedGadgetAppend PlanarHom.PrescribedDomains
open PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open PlanarHom.ProductCompatibility
open scoped BigOperators Classical Matrix

private theorem sum_uniformGridPullback
    {V C I K : Type} [Fintype V] [Fintype C] [Fintype I] [CommSemiring K]
    (projection : C → I) (width : ℕ)
    (fibres : ∀ i, Nat.card {x : C // projection x = i} = width)
    (value : (V → I) → K) :
    (∑ σ : V → C, value (projection ∘ σ)) =
      (width : K) ^ Fintype.card V * ∑ σ : V → I, value σ := by
  let colours : C ≃ I × Fin width :=
    (Equiv.sigmaFiberEquiv projection).symm.trans
      (Equiv.sigmaEquivProdOfEquiv fun i => Finite.equivFinOfCardEq (fibres i))
  let assignments : (V → C) ≃ (V → I) × (V → Fin width) :=
    (Equiv.piCongrRight fun _ => colours).trans
      (Equiv.arrowProdEquivProdArrow V (fun _ => I) (fun _ => Fin width))
  calc
    _ = ∑ pair : (V → I) × (V → Fin width), value pair.1 := by
      apply Fintype.sum_equiv assignments
      intro assignment
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      simp [nsmul_eq_mul]

set_option backward.isDefEq.respectTransparency false in
/-- In an actual grid graph all private vertices, including isolates,
range over the same prescribed physical shore. Each such vertex gives
one independent choice over its grid site. -/
theorem coloredDomainInteraction_uniformGridPullback
    {C I K : Type} [Fintype C] [Fintype I] [Field K] {p e b n dt : ℕ}
    (D : Fin dt → Set C) (tag : Fin dt)
    (projection : D tag → I) (width : ℕ)
    (fibres : ∀ i, Nat.card {x : D tag // projection x = i} = width)
    (G : TwoTerminal (Fin p) (Fin e)) (label : Fin e → Fin n)
    (old : Fin n → Fin b) (M : Fin b → Matrix C C K) (Y : Fin n → Matrix I I K)
    (read : ∀ l (x y : D tag), M (old l) x.val y.val = Y l (projection x) (projection y))
    (a b : D tag) :
    coloredDomainInteraction G (old ∘ label) (fun _ => tag) M D a.val b.val =
      (width : K) ^ p *
        TwoTerminal.coloredSignature G (fun k => Y (label k)) (fun _ => 1)
          (projection a) (projection b) := by
  let weight (σ : Fin p → C) : K :=
    ∏ k, M (old (label k)) (TwoTerminal.extend a.val b.val σ (G.src k))
      (TwoTerminal.extend a.val b.val σ (G.dst k))
  let gridWeight (σ : Fin p → I) : K :=
    ∏ k, Y (label k) (TwoTerminal.extend (projection a) (projection b) σ (G.src k))
      (TwoTerminal.extend (projection a) (projection b) σ (G.dst k))
  let restricted : (Fin p → D tag) ≃ {σ : Fin p → C // Allowed D (fun _ => tag) σ} := {
    toFun σ := ⟨fun v => (σ v).val, fun v => (σ v).property⟩
    invFun σ v := ⟨σ.val v, σ.property v⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have localRead (σ : Fin p → D tag) : weight (fun v => (σ v).val) = gridWeight (projection ∘ σ) := by
    have extendMap {A B : Type} (f : A → B) (x y : A) (σ : Fin p → A) (v : Bool ⊕ Fin p) :
        f (TwoTerminal.extend x y σ v) = TwoTerminal.extend (f x) (f y) (f ∘ σ) v := by
      rcases v with i | v
      · cases i <;> rfl
      · rfl
    unfold weight gridWeight
    apply Finset.prod_congr rfl
    intro k _
    let x := TwoTerminal.extend a b σ (G.src k)
    let y := TwoTerminal.extend a b σ (G.dst k)
    calc
      _ = M (old (label k)) x.val y.val := by
        rw [show x.val = _ from extendMap Subtype.val a b σ (G.src k),
          show y.val = _ from extendMap Subtype.val a b σ (G.dst k)]
        rfl
      _ = Y (label k) (projection x) (projection y) := read _ x y
      _ = _ := by
        exact congrArg₂ (Y (label k))
          (extendMap projection a b σ (G.src k)) (extendMap projection a b σ (G.dst k))
  change (∑ σ, (∏ v, indicator (D tag) (σ v)) * weight σ) = _
  calc
    _ = ∑ σ : Fin p → C, weight σ * ∏ v, indicator (D tag) (σ v) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = ∑ σ : {σ : Fin p → C // Allowed D (fun _ => tag) σ}, weight σ.val := by
      convert (sum_restricted_eq_indicators D (fun _ : Fin p => tag) weight).symm using 1 <;>
        congr 1 <;> ext z <;> simp only [Finset.mem_univ]
    _ = ∑ σ : Fin p → D tag, weight (fun v => (σ v).val) := by
      symm
      apply Fintype.sum_equiv restricted
      intro σ
      rfl
    _ = ∑ σ : Fin p → D tag, gridWeight (projection ∘ σ) :=
      Finset.sum_congr rfl fun σ _ => localRead σ
    _ = _ := by
      have uniform := sum_uniformGridPullback projection width fibres gridWeight
      rw [Fintype.card_fin] at uniform
      simp only [TwoTerminal.coloredSignature, Finset.prod_const_one, one_mul]
      convert uniform using 1
      congr 1
      ext z
      simp only [Finset.mem_univ]

variable {Q W I : Type} [Fintype I] {q b u dt n : ℕ}
variable {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W} {oracle : Q → W}

private theorem scalar_hasProductMaps {S K : Type} [Field K] (A : S → K) (c : K) :
    HasProductMaps A (fun i => c * A i) := by
  intro m _
  refine ⟨fun p => c ^ m * p.val, ?_⟩
  intro xs length _
  simp only [List.prod_map_mul, List.map_const', List.prod_replicate, length]

set_option backward.isDefEq.respectTransparency false in
/-- Pay a literal two-terminal grid graph inside the original typed
language. Scalar normalization is known from the private vertex count
and the projective graph witness, and all previous labels are retained. -/
theorem exists_paidActualGridGadget
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q)) (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (labels : Fin n → Fin b) (tag : Fin dt) (placed : ∀ l, B (labels l) tag tag)
    (projection : D tag → I) (width : ℕ) (positive : 0 < width)
    (fibres : ∀ i, Nat.card {x : D tag // projection x = i} = width)
    (Y : Fin n → Matrix I I F.K)
    (read : ∀ l (x y : D tag), M (labels l) x.val y.val = Y l (projection x) (projection y))
    (paid : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T qbits wbits oracle)
    (Z : Matrix I I F.K) (actual : PlanarBinaryGraphValue (Set.range Y) Z) :
    ∃ M' : Fin (b+1+1) → Matrix (Fin q) (Fin q) F.K,
      let policy (x y : Fin dt) := x = tag ∧ y = tag
      let B' := appendOne (appendOne B policy) policy
      (∀ l, M' ((l.castAdd 1).castAdd 1) = M l) ∧
      (∀ x y : D tag, M' (Fin.last (b+1)) x.val y.val = Z (projection x) (projection y)) ∧
      Nonempty (DomainProductQuery F.planarHomBasis M' U (fun _ => 1) D B' T qbits wbits oracle) := by
  obtain ⟨V,E,_,_,G,plane,Zs,labelsZ,c,readZ⟩ := actual
  let v := Fintype.equivFin V
  let e := Fintype.equivFin E
  let G' := G.reindexInternal v e
  choose label labelRead using (fun k : E => labelsZ k)
  let used := label ∘ e.symm
  let N := coloredDomainInteraction G' (labels ∘ used) (fun _ => tag) M D
  let policy (x y : Fin dt) := x = tag ∧ y = tag
  let M₁ := appendOne M N
  let B₁ := appendOne B policy
  let placement : ∀ i : Fin (Fintype.card E),
      B ((labels ∘ used) i) (TwoTerminal.extend tag tag (fun _ => tag) (G'.src i))
        (TwoTerminal.extend tag tag (fun _ => tag) (G'.dst i)) := by
    intro i
    have same (j : Bool ⊕ Fin (Fintype.card V)) :
        TwoTerminal.extend tag tag (fun _ => tag) j = tag := by
      rcases j with c | j
      · cases c <;> rfl
      · rfl
    rw [same, same]
    exact placed (used i)
  let payRaw := coloredAppendStructuredFiniteQuery_on_domains F.planarHomBasis
    G' (labels ∘ used) (fun _ => tag) (TwoTerminal.reindexInternal_planar _ _ _ plane)
    M U D B T policy tag
    (fun x y ⟨hx,hy⟩ i => by rw [hx, hy]; exact placement i)
    N (fun _ _ _ _ _ _ _ => rfl)
  let normalized : Matrix (Fin q) (Fin q) F.K :=
    fun x y => ((c : F.K) / (width : F.K) ^ Fintype.card V) * N x y
  let payNormalized := domainBinaryAppendProductStructuredFiniteQuery F.planarHomBasis
    M₁ U (fun _ => 1) D B₁ T policy normalized (Fin.last b)
    (by intro x y h; simpa only [B₁, appendOne_aux] using h)
    (by
      intro x y h
      simp only [M₁, appendOne_aux] at h
      simp only [normalized, h, mul_zero])
    (by
      simp only [M₁, appendOne_aux]
      exact scalar_hasProductMaps (fun pair : Fin q × Fin q => N pair.1 pair.2)
        ((c : F.K) / (width : F.K) ^ Fintype.card V))
  refine ⟨appendOne M₁ normalized, fun i => by simp only [M₁, appendOne_old], ?_,
    ⟨(paid.comp payRaw).comp payNormalized⟩⟩
  intro x y
  rw [appendOne_aux]
  change ((c : F.K) / (width : F.K) ^ Fintype.card V) * N x.val y.val = _
  rw [show N x.val y.val = _ from
    coloredDomainInteraction_uniformGridPullback D tag projection width fibres
      G' used labels M Y read x y]
  have labelsExact : (fun k => Y (used k)) = fun k => Zs (e.symm k) := by
    funext k
    exact labelRead (e.symm k)
  rw [labelsExact, TwoTerminal.coloredSignature_reindexInternal G v e]
  rw [readZ, Matrix.smul_apply, smul_eq_mul, ← mul_assoc]
  let _ : CharZero F.K := Algebra.charZero_of_charZero ℚ F.K
  rw [div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr positive.ne'))]

end SymPlGH.TwoSorted
