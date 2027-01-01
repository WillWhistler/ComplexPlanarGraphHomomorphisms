module

public import SymPlGH.Decision.Bounded.Combine
public import SymPlGH.Decision.Bounded.Dims
public import SymPlGH.Decision.Bounds.TreeHeight
public import SymPlGH.Paper.OddMomentBounds.PaperBounds
public import SymPlGH.Paper.OddMomentSharp.C.RangeIdeal

/-!
# The stable interval of Lemma 43.8 at the index `ϱ + β`

`exists_stable_interval` finds a stable interval along `m_0 = 6`, `m_(a+1) = 2 (G(m_a) + m_a)` at an index
`a ≤ r + b`, where `r` is the sum of the dimensions of the spaces of maps `End(R̄_i R_j)` and `b` is the first empty
level of the tree of leading monomials. Lemma 43.8 counts more finely, and this file proves its count.

* The growth of the spans `J_(ij)` of the maps through short words is measured by the dimension of the span of
  the ranges of their matrices, under a faithful representation of `End(R̄_i R_j)` by matrices that is
  multiplicative and carries the adjoint to the conjugate transpose (`EndMatRep`). The spans are closed under
  composition on the left and under the adjoint (`isStarIdeal_throughSpan`), so a strict increase of a span is
  a strict increase of the span of its ranges (`EndMatRep.rangeDim_lt`, from the left unit of
  `exists_leftUnit`). This span lies in a space of dimension `dim R̄_i · dim R_j`, so the spans grow on at most
  `ϱ = (∑ dim R_i)²` intervals, the square of the sum of the dimensions of the remainders.
* The index is at most `ϱ + β`, where `β = treeDepth` is the largest length of a sequence in the tree, one less
  than its first empty level `treeHeight` (`treeHeight_eq_treeDepth_succ`).

The forms: `exists_stable_interval_ranges` (the count by ranges), `exists_stable_interval_rho` (Lemma 43.8's
step, with the dimensions of the remainders), and `exists_stable_interval_paper` (at the function `G` of
Theorem 43.9 for the prescribed length `l_pre`, the count `ϱ ≤ (4 m n_Z)²` and the `2 (dim exw)²` variables of the
tree), with `βpaper T m` the first empty level of that tree and `oddMomentβ T m = βpaper T m - 1` its depth.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentSharp

open CategoryTheory MonoidalCategory MvPolynomial
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces.Fibres SymPlGH.Decision.Compile SymPlGH.Decision.Bounded
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Paper.OddMomentBounds
open scoped Matrix

universe u v

/-! ### Matrix representations of endomorphisms and the ranges of ideals -/

section Rep

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]

/-- **A faithful representation of the endomorphisms of `X` by matrices**, multiplicative (composition in
diagrammatic order is the product in the reverse order) and carrying the adjoint to the conjugate transpose. -/
structure EndMatRep (d : ComplexDagger C) (X : C) where
  /-- The index set of the matrices. -/
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  /-- The representation. -/
  ρ : (X ⟶ X) →ₗ[ℂ] Matrix ι ι ℂ
  injective : Function.Injective ρ
  map_comp : ∀ f g : X ⟶ X, ρ (f ≫ g) = ρ g * ρ f
  map_adjoint : ∀ f : X ⟶ X, ρ (d.adjoint f) = (ρ f)ᴴ

attribute [instance] EndMatRep.fin EndMatRep.dec

/-- A space of endomorphisms closed under composition on the left and under the adjoint. -/
structure IsStarIdeal (d : ComplexDagger C) {X : C} (I : Submodule ℂ (X ⟶ X)) : Prop where
  comp_mem : ∀ (h : X ⟶ X) {f : X ⟶ X}, f ∈ I → h ≫ f ∈ I
  adjoint_mem : ∀ {f : X ⟶ X}, f ∈ I → d.adjoint f ∈ I

/-- **The span of the maps through a class of objects is a star ideal.** -/
theorem isStarIdeal_throughSpan (d : ComplexDagger C) {ι' : Type*} (O : ι' → C) (P : ι' → Prop) (X : C) :
    IsStarIdeal d (throughSpan O P X) where
  comp_mem h f hf := comp_mem_span_left (fun w : {w // P w} => O w) h hf
  adjoint_mem {f} hf := by
    change f ∈ Submodule.span ℂ (throughSet (fun w : {w // P w} => O w) X) at hf
    change d.adjoint f ∈ Submodule.span ℂ (throughSet (fun w : {w // P w} => O w) X)
    induction hf using Submodule.span_induction with
    | mem k hk =>
      obtain ⟨w, h, g, rfl⟩ := hk
      exact Submodule.subset_span ⟨w, d.adjoint g, d.adjoint h, d.adjoint_comp h g⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hx

namespace EndMatRep

variable {d : ComplexDagger C} {X : C} (R : EndMatRep d X)

/-- The dimension of the span of the ranges of the matrices of a space of endomorphisms. -/
def rangeDim (I : Submodule ℂ (X ⟶ X)) : ℕ := Module.finrank ℂ (rangeSpan (I.map R.ρ))

theorem rangeDim_le_card (I : Submodule ℂ (X ⟶ X)) : R.rangeDim I ≤ Fintype.card R.ι :=
  finrank_rangeSpan_le _

theorem rangeDim_mono {I I' : Submodule ℂ (X ⟶ X)} (h : I ≤ I') : R.rangeDim I ≤ R.rangeDim I' :=
  Submodule.finrank_mono (rangeSpan_mono (Submodule.map_mono h))

/-- **A star ideal is determined by its ranges among the larger spaces.** -/
theorem le_of_rangeDim_le {I I' : Submodule ℂ (X ⟶ X)} (hI : IsStarIdeal d I) (hle : I ≤ I')
    (hd : R.rangeDim I' ≤ R.rangeDim I) : I' ≤ I := by
  set S := I.map R.ρ
  have hstar : ∀ B ∈ S, Bᴴ ∈ S := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨d.adjoint f, hI.adjoint_mem hf, R.map_adjoint f⟩
  have hmul : ∀ B ∈ S, ∀ B' ∈ S, B * B' ∈ S := by
    rintro _ ⟨f, hf, rfl⟩ B' hB'
    obtain ⟨f', -, rfl⟩ := Submodule.mem_map.1 hB'
    exact ⟨f' ≫ f, hI.comp_mem f' hf, R.map_comp f' f⟩
  obtain ⟨e, ⟨ε, hε, rfl⟩, he⟩ := exists_leftUnit S hstar hmul
  have hspan : rangeSpan S = rangeSpan (I'.map R.ρ) :=
    Submodule.eq_of_le_of_finrank_le (rangeSpan_mono (Submodule.map_mono hle)) hd
  intro h hh
  have h1 : R.ρ ε * R.ρ h = R.ρ h := leftUnit_mul_of_range S he fun u => by
    rw [hspan]; exact mulVec_mem_rangeSpan (I'.map R.ρ) (Submodule.mem_map_of_mem hh) u
  rw [← R.map_comp] at h1
  rw [← R.injective h1]
  exact hI.comp_mem h hε

/-- **A strictly larger space has strictly larger ranges**, below a star ideal. -/
theorem rangeDim_lt {I I' : Submodule ℂ (X ⟶ X)} (hI : IsStarIdeal d I) (hlt : I < I') :
    R.rangeDim I < R.rangeDim I' :=
  (R.rangeDim_mono hlt.le).lt_of_ne fun h =>
    hlt.ne (le_antisymm hlt.le (R.le_of_rangeDim_le hI hlt.le h.ge))

end EndMatRep

end Rep

section Bim

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **The matrix representation of a realization in bimodules.** -/
def EndMatRep.ofBimFunctor (G : BimFunctor d F) (X : C) : EndMatRep d.toComplexDagger X where
  ι := (G.obj X).bim.ι
  ρ :=
    { toFun := fun f => mat (G.map f)
      map_add' := fun f g => by rw [map_add, mat_add]
      map_smul' := fun c f => by rw [map_smul, mat_smul]; rfl }
  injective := fun f g h => G.injective (mat_injective h)
  map_comp f g := by
    change mat (G.map (f ≫ g)) = mat (G.map g) * mat (G.map f)
    rw [G.map_comp, mat_comp]
  map_adjoint f := by
    change mat (G.map (d.adjoint f)) = (mat (G.map f))ᴴ
    rw [G.map_adjoint, mat_adj]

theorem EndMatRep.card_ofBimFunctor (G : BimFunctor d F) (X : C) :
    Fintype.card (EndMatRep.ofBimFunctor G X).ι = Fintype.card (G.obj X).bim.ι := rfl

/-- The matrices of `End(X ⊗ Y)` have at most `dim X · dim Y` rows. -/
theorem EndMatRep.card_ofBimFunctor_tensor_le (G : BimFunctor d F) (X Y : C) :
    Fintype.card (EndMatRep.ofBimFunctor G (X ⊗ Y)).ι ≤
      Fintype.card (G.obj X).bim.ι * Fintype.card (G.obj Y).bim.ι :=
  card_tensor_obj_le G X Y

end Bim

/-! ### The depth of the tree -/

section Depth

open SymPlGH.Decision.Bounds

/-- **The depth of the tree of leading monomials**: the largest length of a sequence in it, one less than its
first empty level. This is the `β` of Lemma 43.8. -/
def treeDepth (k : ℕ) (B : ℕ → ℕ) : ℕ := treeHeight k B - 1

theorem treeHeight_pos (k : ℕ) (B : ℕ → ℕ) : 0 < treeHeight k B :=
  length_lt_treeHeight k B ⟨fun i => i.elim0, fun i => i.elim0, fun j => j.elim0⟩

theorem treeHeight_eq_treeDepth_succ (k : ℕ) (B : ℕ → ℕ) : treeHeight k B = treeDepth k B + 1 := by
  have := treeHeight_pos k B
  unfold treeDepth; omega

/-- **The tree has a sequence of length `treeDepth`**, and none longer. -/
theorem treeDepth_spec (k : ℕ) (B : ℕ → ℕ) :
    Nonempty (ValidList k B (treeDepth k B)) ∧ ∀ ℓ, Nonempty (ValidList k B ℓ) → ℓ ≤ treeDepth k B := by
  classical
  refine ⟨?_, fun ℓ ⟨v⟩ => ?_⟩
  · have hlt : treeDepth k B < treeHeight k B := by rw [treeHeight_eq_treeDepth_succ]; omega
    have hmin : ¬ IsEmpty (ValidList k B (treeDepth k B)) := by
      unfold treeHeight at hlt
      exact Nat.find_min _ hlt
    exact not_isEmpty_iff.1 hmin
  · have := length_lt_treeHeight k B v
    rw [treeHeight_eq_treeDepth_succ] at this; omega

theorem treeDepth_mono {k : ℕ} {B B' : ℕ → ℕ} (h : ∀ j, B j ≤ B' j) : treeDepth k B ≤ treeDepth k B' := by
  unfold treeDepth; have := treeHeight_mono (k := k) h; omega

end Depth

/-! ### The stable interval -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ : Type} {R : κ → C} {D : Bool → C} {d : MonoidalDagger C}

/-- **One of the first intervals is stable, at the index `ϱ + β` counted by ranges** (Lemma 43.8): along
`m_a = mseq g m₀ a` some `a ≤ r + β` has the spans `J` equal at `m_a` and `g(m_a)` and the symmetry stable, where
`r = ∑ dim` of the matrix representations of the spaces `End(R̄_i R_j)` and `β` is the depth of the tree. -/
theorem exists_stable_interval_ranges [Fintype κ] (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (dR : Option κ → C) (dw : Word Bool → Word Bool) (pairW : ∀ V, ExactPairing (real D (dw V)) (real D V))
    (hdw : ∀ V, wlen (dw V) = wlen V)
    {Z : CentralLetters D d} {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false} {p : ℕ}
    (Jr : JointRead Z r s p) (hF : FixedTensorsStatement)
    (Rp : ∀ t : Option κ × Option κ, EndMatRep d.toComplexDagger (dR t.1 ⊗ rem R t.2)) {K : ℕ}
    (ι : (Σ i, Fin (Jr.n i) × Fin (Jr.n i) × Bool) ↪ Fin K) (g : ℕ → ℕ) (hg : ∀ m, m ≤ g m) {m₀ : ℕ}
    (hm₀ : 6 ≤ m₀) :
    ∃ a ≤ (∑ t, Fintype.card (Rp t).ι) +
        treeDepth K (fun j => mseq g m₀ ((∑ t, Fintype.card (Rp t).ι) + (j + 1))),
      (∀ t : Option κ × Option κ, throughSpan (real D) (fun w => wlen w ≤ g (mseq g m₀ a)) (dR t.1 ⊗ rem R t.2) =
          throughSpan (real D) (fun w => wlen w ≤ mseq g m₀ a) (dR t.1 ⊗ rem R t.2)) ∧
        ∀ U V, (stSpaces (d := d) fin r s (mseq g m₀ (a + 1))).S U V ≤
          (stSpaces (d := d) fin r s (mseq g m₀ a)).S U V := by
  classical
  set ms := mseq g m₀ with hms
  set rQ := ∑ t, Fintype.card (Rp t).ι
  set b := SymPlGH.Decision.Bounds.treeHeight K (fun j => ms (rQ + (j + 1)))
  have hb : treeDepth K (fun j => ms (rQ + (j + 1))) + 1 = b := (treeHeight_eq_treeDepth_succ _ _).symm
  have hmono : Monotone ms := mseq_mono g hg m₀
  let X : Option κ × Option κ → C := fun t => dR t.1 ⊗ rem R t.2
  have : ∀ t, FiniteDimensional ℂ (X t ⟶ X t) := fun t => fin _ _
  let J : ∀ t, ℕ → Submodule ℂ (X t ⟶ X t) := fun t m => throughSpan (real D) (fun w => wlen w ≤ m) (X t)
  have hJmono : ∀ t, Monotone (J t) := fun t m m' hm =>
    throughSpan_mono (real D) (fun w hw => hw.trans hm) (X t)
  have hJid : ∀ t m, IsStarIdeal d.toComplexDagger (J t m) := fun t m =>
    isStarIdeal_throughSpan d.toComplexDagger (real D) _ (X t)
  let Qs : ℕ → Bool := fun a => decide (∃ t, J t (g (ms a)) ≠ J t (ms a))
  let Ss : ℕ → Bool := fun a => decide (¬ ∀ U V, (stSpaces (d := d) fin r s (ms (a + 1))).S U V ≤
    (stSpaces (d := d) fin r s (ms a)).S U V)
  set N := rQ + b
  by_contra hno
  push Not at hno
  have hcover : ∀ a < N, Qs a = false → Ss a = true := by
    intro a ha hq
    have hq' : ∀ t, J t (g (ms a)) = J t (ms a) := by simpa [Qs] using hq
    obtain ⟨U, V, h⟩ := hno a (by omega) hq'
    simp only [Ss, decide_eq_true_eq]
    exact fun hall => h (hall U V)
  -- at most `rQ` increases of the ranges
  let Dm : ℕ → ℕ := fun a => ∑ t, (Rp t).rangeDim (J t (ms a))
  have hDm : Monotone Dm := fun a a' h => Finset.sum_le_sum fun t _ =>
    (Rp t).rangeDim_mono (hJmono t (hmono h))
  have hDmle : ∀ a, Dm a ≤ rQ := fun a => Finset.sum_le_sum fun t _ => (Rp t).rangeDim_le_card _
  have hQstrict : ∀ a, Qs a = true → Dm a < Dm (a + 1) := by
    intro a ha
    have ha' : ∃ t, J t (g (ms a)) ≠ J t (ms a) := of_decide_eq_true ha
    obtain ⟨t, ht⟩ := ha'
    have hlt : J t (ms a) < J t (ms (a + 1)) :=
      lt_of_le_of_ne (hJmono t (hg _)) (Ne.symm ht)
    exact Finset.sum_lt_sum (fun t' _ => (Rp t').rangeDim_mono (hJmono t' (hmono (Nat.le_succ a))))
      ⟨t, Finset.mem_univ _, (Rp t).rangeDim_lt (hJid t _) hlt⟩
  have hQcount : ∀ M, ((List.range M).filter Qs).length ≤ rQ := by
    intro M
    have h1 := length_filter_strict_le Dm hDm M
    have h2 : List.countP Qs (List.range M) ≤ List.countP (fun a => decide (Dm a < Dm (a + 1))) (List.range M) :=
      List.countP_mono_left fun a _ ha => by simpa using hQstrict a ha
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at h2
    have := hDmle M
    omega
  -- fewer than `b` symmetry increases
  let SI := (List.range N).filter Ss
  let S' : ℕ → Set (Fin K → ℝ) := fun a =>
    {x | ∃ u : ∀ i, Matrix (Fin (Jr.n i)) (Fin (Jr.n i)) ℂ, (∀ i, u i ∈ Matrix.unitaryGroup (Fin (Jr.n i)) ℂ) ∧
      FixAt fin Jr (ms a) u ∧ x = jcoords Jr ι u}
  have hS' : Antitone S' := fun a a' h x ⟨u, hu, hfx, hx⟩ => ⟨u, hu, fixAt_anti fin Jr (hmono h) hfx, hx⟩
  have hSI : SI.length < b := by
    refine length_lt_treeHeight_of_witnesses S' hS' (fun j => ms (rQ + j)) SI
      ((List.pairwise_lt_range).filter _) fun j hj => ?_
    set a := SI[j]
    have haN : a < N := List.mem_range.1 (List.mem_of_mem_filter (List.getElem_mem hj))
    have hSa : Ss a = true := List.of_mem_filter (List.getElem_mem hj)
    have hstrict : ¬ ∀ U V, (stSpaces (d := d) fin r s (ms (a + 1))).S U V ≤
        (stSpaces (d := d) fin r s (ms a)).S U V := by simpa [Ss] using hSa
    have hm6 : 6 ≤ ms a := hm₀.trans (hmono (Nat.zero_le a))
    obtain ⟨P, hdeg, hvan, u, hu, hfx, hPu⟩ := exists_witness fin Jr ι hF dw pairW hdw hm6 hstrict
    have hidx : a ≤ j + rQ := getElem_filter_range_le Ss Qs N j hj
      (fun a' ha' hs => by
        by_contra hq
        have := hcover a' ha' (by simpa using hq)
        rw [this] at hs; exact Bool.noConfusion hs)
      (fun M _ => hQcount M)
    refine ⟨P, hdeg.trans (hmono (by omega)), ?_, jcoords Jr ι u, ⟨u, hu, hfx, rfl⟩, hPu⟩
    rintro x ⟨u', hu', hfx', rfl⟩
    exact hvan u' hu' hfx'
  -- every index below `N` is a rank or a symmetry increase
  have htotal := List.length_eq_countP_add_countP Ss (l := List.range N)
  rw [List.length_range, List.countP_eq_length_filter] at htotal
  have hnot : List.countP (fun a => decide ¬Ss a = true) (List.range N) ≤ List.countP Qs (List.range N) :=
    List.countP_mono_left fun a ha hs => by
      by_contra hq
      have := hcover a (List.mem_range.1 ha) (by simpa using hq)
      simp [this] at hs
  rw [List.countP_eq_length_filter (p := Qs)] at hnot
  have hQN := hQcount N
  have hSIdef : SI.length = ((List.range N).filter Ss).length := rfl
  have hNdef : N = rQ + b := rfl
  omega

/-- **The stable interval at any bound `ϱ ≥ ∑ dim` of the ranges**: some `a ≤ ϱ + β(ϱ)`, with `β(ϱ)` the depth
of the tree with the degree bounds `m_(ϱ+j+1)`. -/
theorem exists_stable_interval_of_le [Fintype κ] (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (dR : Option κ → C) (dw : Word Bool → Word Bool) (pairW : ∀ V, ExactPairing (real D (dw V)) (real D V))
    (hdw : ∀ V, wlen (dw V) = wlen V)
    {Z : CentralLetters D d} {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false} {p : ℕ}
    (Jr : JointRead Z r s p) (hF : FixedTensorsStatement)
    (Rp : ∀ t : Option κ × Option κ, EndMatRep d.toComplexDagger (dR t.1 ⊗ rem R t.2)) {ϱ : ℕ}
    (hϱ : ∑ t, Fintype.card (Rp t).ι ≤ ϱ) {K : ℕ}
    (ι : (Σ i, Fin (Jr.n i) × Fin (Jr.n i) × Bool) ↪ Fin K) (g : ℕ → ℕ) (hg : ∀ m, m ≤ g m) {m₀ : ℕ}
    (hm₀ : 6 ≤ m₀) :
    ∃ a ≤ ϱ + treeDepth K (fun j => mseq g m₀ (ϱ + (j + 1))),
      (∀ t : Option κ × Option κ, throughSpan (real D) (fun w => wlen w ≤ g (mseq g m₀ a)) (dR t.1 ⊗ rem R t.2) =
          throughSpan (real D) (fun w => wlen w ≤ mseq g m₀ a) (dR t.1 ⊗ rem R t.2)) ∧
        ∀ U V, (stSpaces (d := d) fin r s (mseq g m₀ (a + 1))).S U V ≤
          (stSpaces (d := d) fin r s (mseq g m₀ a)).S U V := by
  obtain ⟨a, ha, hQ, hS⟩ := exists_stable_interval_ranges fin dR dw pairW hdw Jr hF Rp ι g hg hm₀
  refine ⟨a, ha.trans (Nat.add_le_add hϱ (treeDepth_mono fun j => mseq_mono g hg m₀ (by omega))), hQ, hS⟩

/-- The sum over the pairs of remainders of products of their dimensions is the square of the sum. -/
theorem sum_card_le_sq [Fintype κ] {dR : Option κ → C}
    (Rp : ∀ t : Option κ × Option κ, EndMatRep d.toComplexDagger (dR t.1 ⊗ rem R t.2)) (dim : Option κ → ℕ)
    (hdim : ∀ i j, Fintype.card (Rp (i, j)).ι ≤ dim i * dim j) :
    ∑ t, Fintype.card (Rp t).ι ≤ (∑ i, dim i) ^ 2 := by
  calc ∑ t, Fintype.card (Rp t).ι ≤ ∑ t : Option κ × Option κ, dim t.1 * dim t.2 :=
        Finset.sum_le_sum fun t _ => hdim t.1 t.2
    _ = (∑ i, dim i) ^ 2 := by
        rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]

/-- **Lemma 43.8, the index `ϱ + β`**: for remainders `R_i` with duals `R̄_i` whose products are represented
in dimension at most `dim i · dim j`, some interval with index `a ≤ ϱ + β` is stable for the spans and the
symmetry, where `ϱ = (∑ dim R_i)²` is the square of the sum of the dimensions of the remainders and `β` is the
depth (the largest length of a sequence) of the tree of leading monomials in `K` variables with the degree bounds
`m_(ϱ+j+1)`. -/
theorem exists_stable_interval_rho [Fintype κ] (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (dR : Option κ → C) (dw : Word Bool → Word Bool) (pairW : ∀ V, ExactPairing (real D (dw V)) (real D V))
    (hdw : ∀ V, wlen (dw V) = wlen V)
    {Z : CentralLetters D d} {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false} {p : ℕ}
    (Jr : JointRead Z r s p) (hF : FixedTensorsStatement)
    (Rp : ∀ t : Option κ × Option κ, EndMatRep d.toComplexDagger (dR t.1 ⊗ rem R t.2)) (dim : Option κ → ℕ)
    (hdim : ∀ i j, Fintype.card (Rp (i, j)).ι ≤ dim i * dim j) {K : ℕ}
    (ι : (Σ i, Fin (Jr.n i) × Fin (Jr.n i) × Bool) ↪ Fin K) (g : ℕ → ℕ) (hg : ∀ m, m ≤ g m) {m₀ : ℕ}
    (hm₀ : 6 ≤ m₀) :
    ∃ a ≤ (∑ i, dim i) ^ 2 + treeDepth K (fun j => mseq g m₀ ((∑ i, dim i) ^ 2 + (j + 1))),
      (∀ t : Option κ × Option κ, throughSpan (real D) (fun w => wlen w ≤ g (mseq g m₀ a)) (dR t.1 ⊗ rem R t.2) =
          throughSpan (real D) (fun w => wlen w ≤ mseq g m₀ a) (dR t.1 ⊗ rem R t.2)) ∧
        ∀ U V, (stSpaces (d := d) fin r s (mseq g m₀ (a + 1))).S U V ≤
          (stSpaces (d := d) fin r s (mseq g m₀ a)).S U V :=
  exists_stable_interval_of_le fin dR dw pairW hdw Jr hF Rp (sum_card_le_sq Rp dim hdim) ι g hg hm₀

/-! ### At the numbers of Theorem 43.9 -/

/-- The first empty level of the tree of Lemma 43.8 at the numbers of Theorem 43.9, for a prescribed length `p`
and the order `m`: `2 (dim exw)²` variables and the degree bounds `len_(ϱ+j+1)` with `ϱ = (4 m n_Z)²`. -/
def oddMomentTreeHeight (p m : ℕ) : ℕ :=
  SymPlGH.Decision.Bounds.treeHeight (2 * exwDim m ^ 2) (fun j => oddMomentLen p (rhoBound m + (j + 1)))

/-- **The first empty level `βpaper T m` of the tree of Theorem 43.9**, at the prescribed length `l_pre`. The
paper's `β`, the largest length of a sequence in the tree, is `βpaper T m - 1` (`oddMomentβ`,
`βpaper_eq_oddMomentβ_succ`). -/
def βpaper (T m : ℕ) : ℕ := oddMomentTreeHeight (preLen T m) m

theorem βpaper_def (T m : ℕ) : βpaper T m = SymPlGH.Decision.Bounds.treeHeight (2 * exwDim m ^ 2)
    (fun j => oddMomentLen (preLen T m) (rhoBound m + (j + 1))) := rfl

/-- **The height `β` of the tree of Theorem 43.9**: the largest length of a sequence in it. -/
def oddMomentβ (T m : ℕ) : ℕ :=
  treeDepth (2 * exwDim m ^ 2) (fun j => oddMomentLen (preLen T m) (rhoBound m + (j + 1)))

theorem βpaper_eq_oddMomentβ_succ (T m : ℕ) : βpaper T m = oddMomentβ T m + 1 :=
  treeHeight_eq_treeDepth_succ _ _

theorem oddMomentβ_spec (T m : ℕ) :
    Nonempty (SymPlGH.Decision.Bounds.ValidList (2 * exwDim m ^ 2)
        (fun j => oddMomentLen (preLen T m) (rhoBound m + (j + 1))) (oddMomentβ T m)) ∧
      ∀ ℓ, Nonempty (SymPlGH.Decision.Bounds.ValidList (2 * exwDim m ^ 2)
        (fun j => oddMomentLen (preLen T m) (rhoBound m + (j + 1))) ℓ) → ℓ ≤ oddMomentβ T m :=
  treeDepth_spec _ _

/-- **The stable interval of Theorem 43.9 for a prescribed length `p`**: with the function `G = oddMomentG p` and
the lengths `len_j = oddMomentLen p j`, ranges counted by at most `ϱ ≤ (4 m n_Z)²` and the readings in at most
`2 (dim exw)²` real coordinates, some `a ≤ (4 m n_Z)² + β` has the interval `[len_a, len_(a+1)]` stable. -/
theorem exists_stable_interval_oddMoment [Fintype κ] (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (dR : Option κ → C) (dw : Word Bool → Word Bool) (pairW : ∀ V, ExactPairing (real D (dw V)) (real D V))
    (hdw : ∀ V, wlen (dw V) = wlen V)
    {Z : CentralLetters D d} {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false} {q : ℕ}
    (Jr : JointRead Z r s q) (hF : FixedTensorsStatement) (p m : ℕ)
    (Rp : ∀ t : Option κ × Option κ, EndMatRep d.toComplexDagger (dR t.1 ⊗ rem R t.2))
    (hϱ : ∑ t, Fintype.card (Rp t).ι ≤ rhoBound m) {K : ℕ}
    (ι : (Σ i, Fin (Jr.n i) × Fin (Jr.n i) × Bool) ↪ Fin K) (hK : K ≤ 2 * exwDim m ^ 2) :
    ∃ a ≤ rhoBound m + (oddMomentTreeHeight p m - 1),
      (∀ t : Option κ × Option κ,
          throughSpan (real D) (fun w => wlen w ≤ oddMomentLen p (a + 1)) (dR t.1 ⊗ rem R t.2) =
          throughSpan (real D) (fun w => wlen w ≤ oddMomentLen p a) (dR t.1 ⊗ rem R t.2)) ∧
        ∀ U V, (stSpaces (d := d) fin r s (oddMomentLen p (a + 1))).S U V ≤
          (stSpaces (d := d) fin r s (oddMomentLen p a)).S U V :=
  exists_stable_interval_of_le fin dR dw pairW hdw Jr hF Rp hϱ (ι.trans (Fin.castLEEmb hK))
    (fun l => 2 * (oddMomentG p l + l)) (fun l => by unfold oddMomentG; omega) (le_refl 6)

/-- **The stable interval of Theorem 43.9 at the index `ϱ + β`** (Lemma 43.8 at the numbers of Theorem 43.9): at
the prescribed length `l_pre = preLen T m`, some `a ≤ (4 m n_Z)² + β` with `β = oddMomentβ T m` has the spans of
the maps into the remainders and the symmetry equal at `len_a` and `len_(a+1)`. -/
theorem exists_stable_interval_paper [Fintype κ] (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (dR : Option κ → C) (dw : Word Bool → Word Bool) (pairW : ∀ V, ExactPairing (real D (dw V)) (real D V))
    (hdw : ∀ V, wlen (dw V) = wlen V)
    {Z : CentralLetters D d} {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false} {q : ℕ}
    (Jr : JointRead Z r s q) (hF : FixedTensorsStatement) (T m : ℕ)
    (Rp : ∀ t : Option κ × Option κ, EndMatRep d.toComplexDagger (dR t.1 ⊗ rem R t.2))
    (hϱ : ∑ t, Fintype.card (Rp t).ι ≤ rhoBound m) {K : ℕ}
    (ι : (Σ i, Fin (Jr.n i) × Fin (Jr.n i) × Bool) ↪ Fin K) (hK : K ≤ 2 * exwDim m ^ 2) :
    ∃ a ≤ rhoBound m + oddMomentβ T m,
      (∀ t : Option κ × Option κ,
          throughSpan (real D) (fun w => wlen w ≤ oddMomentLen (preLen T m) (a + 1)) (dR t.1 ⊗ rem R t.2) =
          throughSpan (real D) (fun w => wlen w ≤ oddMomentLen (preLen T m) a) (dR t.1 ⊗ rem R t.2)) ∧
        ∀ U V, (stSpaces (d := d) fin r s (oddMomentLen (preLen T m) (a + 1))).S U V ≤
          (stSpaces (d := d) fin r s (oddMomentLen (preLen T m) a)).S U V :=
  exists_stable_interval_oddMoment fin dR dw pairW hdw Jr hF (preLen T m) m Rp hϱ ι hK

/-- The stable interval of Theorem 43.9 with its index bounded by `ϱ + βpaper`, the first empty level. -/
theorem exists_stable_interval_βpaper [Fintype κ] (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (dR : Option κ → C) (dw : Word Bool → Word Bool) (pairW : ∀ V, ExactPairing (real D (dw V)) (real D V))
    (hdw : ∀ V, wlen (dw V) = wlen V)
    {Z : CentralLetters D d} {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false} {q : ℕ}
    (Jr : JointRead Z r s q) (hF : FixedTensorsStatement) (T m : ℕ)
    (Rp : ∀ t : Option κ × Option κ, EndMatRep d.toComplexDagger (dR t.1 ⊗ rem R t.2))
    (hϱ : ∑ t, Fintype.card (Rp t).ι ≤ rhoBound m) {K : ℕ}
    (ι : (Σ i, Fin (Jr.n i) × Fin (Jr.n i) × Bool) ↪ Fin K) (hK : K ≤ 2 * exwDim m ^ 2) :
    ∃ a ≤ rhoBound m + βpaper T m,
      (∀ t : Option κ × Option κ,
          throughSpan (real D) (fun w => wlen w ≤ oddMomentLen (preLen T m) (a + 1)) (dR t.1 ⊗ rem R t.2) =
          throughSpan (real D) (fun w => wlen w ≤ oddMomentLen (preLen T m) a) (dR t.1 ⊗ rem R t.2)) ∧
        ∀ U V, (stSpaces (d := d) fin r s (oddMomentLen (preLen T m) (a + 1))).S U V ≤
          (stSpaces (d := d) fin r s (oddMomentLen (preLen T m) a)).S U V := by
  obtain ⟨a, ha, h⟩ := exists_stable_interval_paper fin dR dw pairW hdw Jr hF T m Rp hϱ ι hK
  exact ⟨a, by rw [βpaper_eq_oddMomentβ_succ]; omega, h⟩

/-- The stable length `len_a` is at most `len_(ϱ + β)`. -/
theorem oddMomentLen_le_of_index {T m a : ℕ} (ha : a ≤ rhoBound m + oddMomentβ T m) :
    oddMomentLen (preLen T m) a ≤ oddMomentLen (preLen T m) (rhoBound m + oddMomentβ T m) :=
  oddMomentLen_mono _ ha

/-! ### Computability -/

section Comp

open SymPlGH.Algorithm

theorem exwDim_primrec : Primrec exwDim := by
  have hz : Primrec zDim := Primrec.nat_mul.comp (Primrec.const 2) (primrec₂_natPow.comp Primrec.id
    (Primrec.const 2))
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 1) hz) (primrec₂_natPow.comp hz
    (Primrec.const 2))

theorem rhoBound_primrec : Primrec rhoBound := by
  have hz : Primrec zDim := Primrec.nat_mul.comp (Primrec.const 2) (primrec₂_natPow.comp Primrec.id
    (Primrec.const 2))
  exact primrec₂_natPow.comp (Primrec.nat_mul.comp (Primrec.const remCount)
    (Primrec.nat_mul.comp Primrec.id hz)) (Primrec.const 2)

theorem oddMomentLen_primrec : Primrec₂ oddMomentLen := by
  have hG : Primrec₂ fun p l : ℕ => 2 * (oddMomentG p l + l) := by
    unfold oddMomentG
    exact (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 4) (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.snd
          (Primrec.const cmpWires)) (Primrec.const 1)))
        (Primrec.nat_mul.comp (Primrec.const cmpWires) Primrec.fst))
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)) Primrec.snd)).to₂
  have h : Primrec₂ fun p j : ℕ => (fun l => 2 * (oddMomentG p l + l))^[j] 6 :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 6) (hG.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  exact h.of_eq fun p j => (mseq_eq_iterate _ 6 j).symm

/-- **The tree height of Theorem 43.9 is computable** in the prescribed length and the order. -/
theorem oddMomentTreeHeight_computable : Computable₂ oddMomentTreeHeight := by
  have hK : Computable fun x : (Language.Ty.prod .nat .nat).denote => 2 * exwDim x.2 ^ 2 :=
    (Primrec.nat_mul.comp (Primrec.const 2) (primrec₂_natPow.comp (exwDim_primrec.comp Primrec.snd)
      (Primrec.const 2))).to_comp
  have hB : Computable₂ fun (x : (Language.Ty.prod .nat .nat).denote) (j : ℕ) =>
      oddMomentLen x.1 (rhoBound x.2 + (j + 1)) :=
    (oddMomentLen_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.nat_add.comp
      (rhoBound_primrec.comp (Primrec.snd.comp Primrec.fst)) (Primrec.succ.comp Primrec.snd))).to_comp
  exact SymPlGH.Decision.Bounds.treeHeight_computable (σ := .prod .nat .nat) _ _ hK hB

/-- `βpaper` is computable from computable period and order whose prescribed length is computable. -/
theorem βpaper_computable {α : Type} [Primcodable α] {T m : α → ℕ}
    (hpre : Computable fun a => preLen (T a) (m a)) (hm : Computable m) :
    Computable fun a => βpaper (T a) (m a) :=
  oddMomentTreeHeight_computable.comp hpre hm

theorem oddMomentβ_computable {α : Type} [Primcodable α] {T m : α → ℕ}
    (hpre : Computable fun a => preLen (T a) (m a)) (hm : Computable m) :
    Computable fun a => oddMomentβ (T a) (m a) := by
  have h := (βpaper_computable hpre hm)
  refine (Primrec.nat_sub.to_comp.comp h (Computable.const 1)).of_eq fun a => ?_
  rw [βpaper_eq_oddMomentβ_succ]; rfl

end Comp

end SymPlGH.Paper.OddMomentSharp
