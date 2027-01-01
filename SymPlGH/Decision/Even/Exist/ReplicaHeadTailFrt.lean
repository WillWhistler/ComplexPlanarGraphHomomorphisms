module

public import SymPlGH.Decision.Even.Exist.ReplicaHeadTail
public import SymPlGH.Decision.Even.Exist.SiteObjects
public import SymPlGH.Decision.ReplicaDatum.MixedTwoPort

/-!
# The replica test on the native maps of the mark leg at FRT

Theorem 41.3, the cyclic data and the neutral pair: at FRT every such native span in the replica passes
the linear test. Indeed each contributing original diagram has a table in the entry field up to
scale and has torsion ratios
by parallel powers at the two bare terminals; Section 42 and Theorem 42.2 give the test of the output space at the
neutral left pair.

Let `D` be a mixed synchronized replica of a cyclic datum `D₀` over `q₀` colours at the digit exponents `(1,1,1,3)`
(`MixedReplicaOver`), with `D₀` of finite raw type, its block in `μ_N`, its fields in `μ_N ∪ {0}`, `N` even and prime
to `3`. A native endomorphism of the site of the left shore, and a native effect on two such sites, is read in the pin
charts from the native span of the two-port tables of the actual placed maps (`pinChart_read`, `unitObj_chart`,
`siteTensor_chart`). At replica colours these tables are mixed replicas of field representatives of two-port tables of
`D₀` (`MixedReplicaOver.twoPort_replica`, `siteEndRead_table`, `siteEffectRead_table`), read with the two ports
exchanged (`swapNative`), and those are flat at `N` (`twoPortNative_flat`), so they have torsion ratios. Both reads
lie in the span of the mixed replicas of field representatives with torsion ratios, and the head and tail coordinates
agree (`pass_of_mixedRead`): `replicaHeadTail_of_frt`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.TwoSorted Matrix
open SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.Decision.Replica SymPlGH.Decision.ReplicaDatum SymPlGH.Decision.Arithmetic
open scoped Matrix Kronecker BigOperators

/-! ### Reads in the pin charts -/

section Charts

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- A native map is the read of its chart read in the two charts. -/
theorem eq_chartRead (Y Z : NativeObject R) (f : Matrix Z.X Y.X ℂ) :
    f = Z.chartᴴ * (Z.chart * f * Y.chartᴴ) * Y.chart := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Z.iso, Matrix.one_mul, Matrix.mul_assoc, Y.iso, Matrix.mul_one]

/-- **A read in two pin charts** takes the entry at the pinned colours. -/
theorem pinChart_read {B B' I J : Type} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] [Fintype I]
    [Fintype J] (f : I ↪ B) (g : J ↪ B') (T : Matrix B' B ℂ) (j : J) (i : I) :
    ((physicalPinChart g)ᴴ * T * physicalPinChart f) j i = T (g j) (f i) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (f i)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (g j)]
    · simp [physicalPinChart, Matrix.conjTranspose_apply]
    · intro x _ hx
      simp [physicalPinChart, Matrix.conjTranspose_apply, hx]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro y _ hy
    simp [physicalPinChart, hy]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The pin of the empty cut. -/
def emptyCutPin (l r : ℕ) : Unit ↪ (Fin 0 → Fin l ⊕ Fin r) := ⟨fun _ => Fin.elim0, fun _ _ _ => rfl⟩

/-- **The chart of the unit object** is the pin chart of the empty cut. -/
theorem unitObj_chart : (unitObj R).chart = physicalPinChart (emptyCutPin l r) := by
  ext x u
  simp only [physicalPinChart, Matrix.of_apply]
  rw [ite_eq_left (Subsingleton.elim _ _)]
  simp [NativePacketCut.empty, MarkedRectangularOperator.emptyPacketChart]

/-- The pin of a pair of sites: the ordered concatenation of the two pinned colours. -/
def pairPin {I : Type} (colour : I ↪ Fin l ⊕ Fin r) : I × I ↪ (Fin (1 + 1) → Fin l ⊕ Fin r) where
  toFun p := Fin.append (fun _ : Fin 1 => colour p.1) (fun _ : Fin 1 => colour p.2)
  inj' p p' h := by
    have h1 := congrFun h (Fin.castAdd 1 0)
    have h2 := congrFun h (Fin.natAdd 1 0)
    simp only [Fin.append_left, Fin.append_right] at h1 h2
    exact Prod.ext (colour.injective h1) (colour.injective h2)

/-- **The ordered product of two pin charts of one site** is the pin chart of the pairs of colours. -/
theorem orderedPin_apply {I : Type} [Fintype I] [DecidableEq I] (colour : I ↪ Fin l ⊕ Fin r)
    (y : Fin (1 + 1) → Fin l ⊕ Fin r) (p : I × I) :
    orderedProductChart (physicalPinChart (singleHostNumbering colour))
      (physicalPinChart (singleHostNumbering colour)) y p = physicalPinChart (pairPin colour) y p := by
  simp only [orderedProductChart, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, id, pin_apply]
  simp only [physicalPinChart, Matrix.of_apply, pairPin, Function.Embedding.coeFn_mk, Fin.appendEquiv,
    Equiv.coe_fn_symm_mk]
  by_cases h : y = Fin.append (fun _ : Fin 1 => colour p.1) (fun _ : Fin 1 => colour p.2)
  · have h1 : y (Fin.castAdd 1 0) = colour p.1 := by rw [h, Fin.append_left]
    have h2 : y (Fin.natAdd 1 0) = colour p.2 := by rw [h, Fin.append_right]
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h, mul_one]
  · rw [ite_eq_right h]
    by_cases h1 : y (Fin.castAdd 1 0) = colour p.1
    · have h2 : ¬ y (Fin.natAdd 1 0) = colour p.2 := by
        intro h2
        refine h (funext fun k => Fin.addCases (fun a => ?_) (fun b => ?_) k)
        · rw [Fin.append_left, Subsingleton.elim a 0]
          exact h1
        · rw [Fin.append_right, Subsingleton.elim b 0]
          exact h2
      rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- **The chart of two sites** is the pin chart of the pairs of colours. -/
theorem siteTensor_chart {side : Bool} {I : Type} [Fintype I] [DecidableEq I] {colour : I ↪ Fin l ⊕ Fin r}
    (control : CheckerboardEncoderControl R side colour P.field.complexEmbedding) :
    ((siteObj control).tensor (siteObj control)).chart = physicalPinChart (pairPin colour) := by
  ext y p
  exact orderedPin_apply colour y p

/-- The contour of a one-input one-output operator at two colours. -/
theorem operatorContour_one_one {S : Type} (a b : S) :
    operatorContour (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) = ![a, b] := by
  funext i
  fin_cases i <;> rfl

/-- The contour of a two-input effect at two colours. -/
theorem operatorContour_two_zero {S : Type} (a b : S) :
    operatorContour (Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)) (Fin.elim0 : Fin 0 → S) = ![b, a] := by
  funext i
  fin_cases i <;> rfl

end Charts

/-! ### The flat family of exchanged two-port tables -/

section Swap

variable {q₀ : ℕ} {Po : Presentation q₀ q₀} {Ro : ResiduePalette Po}

/-- **The native two-port tables with their ports exchanged.** -/
def swapNative (D₀ : FramedProductData Po Ro) : Set (Fin q₀ × Fin q₀ → ℂ) :=
  {τ | ∃ τ' ∈ twoPortNative D₀, ∀ p, τ p = τ' (p.2, p.1)}

/-- The swapped native family is flat when the two-port native family is. -/
theorem swapNative_flat {D₀ : FramedProductData Po Ro} {N : ℕ} (h : FlatFamily N (twoPortNative D₀)) :
    FlatFamily N (swapNative D₀) := by
  rintro τ ⟨τ', hτ', e⟩ x y hx hy
  rw [e] at hx hy ⊢
  rw [e]
  exact h τ' hτ' _ _ hx hy

end Swap

/-- The components of a head tuple of pairs. -/
theorem replicaHead_fst {α β : Type} (p : ℕ) (x y : α × β) :
    (fun i => (replicaHead p x y i).1) = replicaHead p x.1 y.1 :=
  replicaHead_comp p Prod.fst x y

/-- The second components of a replica head of pairs are the replica head of the second components. -/
theorem replicaHead_snd {α β : Type} (p : ℕ) (x y : α × β) :
    (fun i => (replicaHead p x y i).2) = replicaHead p x.2 y.2 :=
  replicaHead_comp p Prod.snd x y

/-- The first components of a replica tail of pairs are the replica tail of the first components. -/
theorem replicaTail_fst {α β : Type} (p : ℕ) (x y : α × β) :
    (fun i => (replicaTail p x y i).1) = replicaTail p x.1 y.1 :=
  replicaTail_comp p Prod.fst x y

/-- The second components of a replica tail of pairs are the replica tail of the second components. -/
theorem replicaTail_snd {α β : Type} (p : ℕ) (x y : α × β) :
    (fun i => (replicaTail p x y i).2) = replicaTail p x.2 y.2 :=
  replicaTail_comp p Prod.snd x y

/-! ### The replica test -/

variable {q : ℕ} [Nonempty (Fin q)] {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}

section Reads

variable {q₀ : ℕ} (hq : q₀ ^ 4 = q)

/-- **The read of an endomorphism of the cut of one left site at replica tuples of pairs.** -/
def siteEndRead :
    Matrix (Fin 1 → Fin q ⊕ Fin q) (Fin 1 → Fin q ⊕ Fin q) ℂ →ₗ[ℂ] ((Fin 4 → Fin q₀ × Fin q₀) → ℂ) where
  toFun S w := S (fun _ => .inl (replicaColour hq fun i => (w i).1)) (fun _ => .inl (replicaColour hq fun i => (w i).2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The read of an effect on the cut of two left sites at replica tuples of pairs.** -/
def siteEffectRead :
    Matrix (Fin 0 → Fin q ⊕ Fin q) (Fin (1 + 1) → Fin q ⊕ Fin q) ℂ →ₗ[ℂ] ((Fin 4 → Fin q₀ × Fin q₀) → ℂ) where
  toFun S w := S Fin.elim0 (Fin.append (fun _ : Fin 1 => .inl (replicaColour hq fun i => (w i).1))
    (fun _ : Fin 1 => .inl (replicaColour hq fun i => (w i).2)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Reads

variable {q₀ N : ℕ} {Po : Presentation q₀ q₀} {Ro : ResiduePalette Po} {D₀ : FramedProductData Po Ro}

/-- **The native endomorphisms of one left site read as mixed replicas**: the read of the table of every actual
placed map at replica tuples of pairs is the mixed replica of a field representative of an exchanged two-port table
of `D₀`. -/
theorem siteEndRead_table {hq : q₀ ^ 4 = q} (rep : MixedReplicaOver D₀ D sortedLam hq)
    (hP : RootsAt D₀.presentation N) (h3 : Nat.Coprime 3 N) {p p' : Fin 1 → D.residuePalette.PortCurrent}
    (G : MarkedRectangularOperator D.residuePalette (fun _ : Fin 1 => false) (fun _ : Fin 1 => false) p p') :
    ∃ g ∈ fieldReps N (swapNative D₀), ∃ c : ℂ, c ≠ 0 ∧
      siteEndRead hq (G.table.map D.presentation.field.complexEmbedding) = c • mixedReplica N sortedLam g := by
  obtain ⟨G₀, g, hg, hG₀⟩ :=
    rep.twoPort_replica hP (sortedLam_coprime h3) sortedLam_pos (by norm_num) G.gadget
  refine ⟨fun p => g (p.2, p.1),
    mem_fieldReps_of_read (τ := fun p => D₀.presentation.field.complexEmbedding (G₀.tensor ![.inl p.2, .inl p.1]))
      ⟨_, mem_twoPortNative G₀, fun _ => rfl⟩ fun p => hg p.2 p.1, 1, one_ne_zero, ?_⟩
  funext w
  simp only [siteEndRead, LinearMap.coe_mk, AddHom.coe_mk, Matrix.map_apply, MarkedRectangularOperator.table,
    Matrix.of_apply, operatorContour_one_one, one_smul]
  exact hG₀ _ _

/-- **The native effects on two left sites read as mixed replicas.** -/
theorem siteEffectRead_table {hq : q₀ ^ 4 = q} (rep : MixedReplicaOver D₀ D sortedLam hq)
    (hP : RootsAt D₀.presentation N) (h3 : Nat.Coprime 3 N)
    {p : Fin (1 + 1) → D.residuePalette.PortCurrent} {p' : Fin 0 → D.residuePalette.PortCurrent}
    (G : MarkedRectangularOperator D.residuePalette (Fin.append (fun _ : Fin 1 => false) (fun _ : Fin 1 => false))
      (Fin.elim0 : Fin 0 → Bool) p p') :
    ∃ g ∈ fieldReps N (swapNative D₀), ∃ c : ℂ, c ≠ 0 ∧
      siteEffectRead hq (G.table.map D.presentation.field.complexEmbedding) = c • mixedReplica N sortedLam g := by
  obtain ⟨G₀, g, hg, hG₀⟩ :=
    rep.twoPort_replica hP (sortedLam_coprime h3) sortedLam_pos (by norm_num) G.gadget
  refine ⟨fun p => g (p.2, p.1),
    mem_fieldReps_of_read (τ := fun p => D₀.presentation.field.complexEmbedding (G₀.tensor ![.inl p.2, .inl p.1]))
      ⟨_, mem_twoPortNative G₀, fun _ => rfl⟩ fun p => hg p.2 p.1, 1, one_ne_zero, ?_⟩
  funext w
  simp only [siteEffectRead, LinearMap.coe_mk, AddHom.coe_mk, Matrix.map_apply, MarkedRectangularOperator.table,
    Matrix.of_apply, operatorContour_two_zero, one_smul]
  exact hG₀ _ _

/-- **The replica test on the native maps of the mark leg at FRT** (Theorems 41.3 and 42.2: at FRT
every such native span
in the replica passes the linear test): at a mixed synchronized replica at the digit exponents `(1,1,1,3)` of a
cyclic datum of finite raw type over `q₀` colours, with its block in `μ_N`, its fields in `μ_N ∪ {0}`, `N` even and
prime to `3`. -/
theorem replicaHeadTail_of_frt {period₀ : ℕ} (C₀ : FramedCyclicPresentation D₀ period₀)
    (raw : C₀.HasFiniteRawType) (hq : q₀ ^ 4 = q) (rep : MixedReplicaOver D₀ D sortedLam hq)
    (hP : RootsAt D₀.presentation N) (hEv : Even N) (h3 : Nat.Coprime 3 N) (DL : NativeBankShoreData L) :
    ReplicaHeadTail DL q₀ hq := by
  have htor := FlatFamily.hasTorsionRatios hP.pos
    (swapNative_flat (twoPortNative_flat C₀ raw hP.block hP.left hP.right hEv))
  have hlam := detectsTorsion_sortedLam hP.pos hEv h3
  refine ⟨fun f hf a b c e => ?_, fun g hg a b c e => ?_⟩
  · -- the chart read of the endomorphism lies in the native span of the cut of one site
    have hS := mem_hom_iff.1 hf
    set S := (siteObj DL.control).chart * f * ((siteObj DL.control).chart)ᴴ with hSdef
    have hspan : S ∈ Submodule.span ℂ {u | ∃ g ∈ fieldReps N (swapNative D₀), ∃ c : ℂ, c ≠ 0 ∧
        siteEndRead hq u = c • mixedReplica N sortedLam g} := by
      refine (Submodule.span_le.2 ?_) hS
      rintro _ ⟨G, rfl⟩
      exact Submodule.subset_span (siteEndRead_table rep hP h3 G)
    have key := pass_of_mixedRead hlam htor (siteEndRead hq) hspan (b, a) (e, c)
    have entry : ∀ i j, f i j = S (fun _ => .inl i) (fun _ => .inl j) := by
      intro i j
      rw [eq_chartRead (siteObj DL.control) (siteObj DL.control) f]
      exact pinChart_read _ _ _ i j
    simp only [siteEndRead, LinearMap.coe_mk, AddHom.coe_mk, replicaHead_fst, replicaHead_snd, replicaTail_fst,
      replicaTail_snd] at key
    rw [entry, entry]
    exact key
  · -- the chart read of the effect lies in the native span of the cut of two sites
    have hS := mem_hom_iff.1 hg
    set S := (unitObj D.residuePalette).chart * g * (((siteObj DL.control).tensor (siteObj DL.control)).chart)ᴴ
      with hSdef
    have hspan : S ∈ Submodule.span ℂ {u | ∃ g ∈ fieldReps N (swapNative D₀), ∃ c : ℂ, c ≠ 0 ∧
        siteEffectRead hq u = c • mixedReplica N sortedLam g} := by
      refine (Submodule.span_le.2 ?_) hS
      rintro _ ⟨G, rfl⟩
      exact Submodule.subset_span (siteEffectRead_table rep hP h3 G)
    have key := pass_of_mixedRead hlam htor (siteEffectRead hq) hspan (a, b) (c, e)
    have entry : ∀ i j, g () (i, j) = S Fin.elim0 (Fin.append (fun _ : Fin 1 => .inl i) (fun _ : Fin 1 => .inl j)) := by
      intro i j
      have e := eq_chartRead ((siteObj DL.control).tensor (siteObj DL.control)) (unitObj D.residuePalette) g
      rw [← hSdef] at e
      rw [e, unitObj_chart, siteTensor_chart]
      exact pinChart_read _ _ _ () (i, j)
    simp only [siteEffectRead, LinearMap.coe_mk, AddHom.coe_mk, replicaHead_fst, replicaHead_snd, replicaTail_fst,
      replicaTail_snd] at key
    rw [entry, entry]
    exact key

end SymPlGH.Decision.Even.Exist
