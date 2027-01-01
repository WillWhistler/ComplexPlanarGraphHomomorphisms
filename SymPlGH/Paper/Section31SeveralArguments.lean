module

public import SymPlGH.Paper.Section31SeveralArgumentsQuery
public import SymPlGH.Paper.Section32CrossingTestPrintedCSP
public import SymPlGH.Hardness.Sorted.CyclesQP
public import SymPlGH.Paper.Standalone.CSPHard.Statement

/-!
# The component test with several arguments (Section 31.6)

The first form of the component test with several arguments. Let the problem
of the host not be #P-hard, and let a list of binary labels on the colours be
insertable and vanish between the parts of a partition of the colours coming
from a partition of the indices, with a bijection of the indices of one part
with the cube `𝔽₂ᵉ`, `e ≥ 1` (`PartSetting`). Let `𝓕` be a signature set on the
cube, with values in a number field closed under complex conjugation, closed
under conjugate mirror images, each member of which, read on the colours of the
part, is a nonzero multiple of the value on the part of a plane gadget over the
list (`PartSetting.Reads`). If a member of `𝓕` with two legs is a nonzero
multiple of an Ising product with couplings strictly between `0` and `1`, then
every nonzero gadget value of `𝓕` with at least one leg is a tied product of
transformed matchgates, and in particular a product over the bits.

* `componentTest_several`: the statement, with the tied Ising family of the
  two-leg limits (Theorem 21.8) whose groups tie the matchgates;
* `componentTest_several_printed`: the statement with the matrices of the list
  of the two kinds (pullbacks of matrices on indices, and their products with
  the phases of `D` or `D̄`) and gadgets whose terminals and inner vertices are
  neutral;
* `prod_bits_of_prodMG`: a function whose Walsh transform is a product over
  the bits is a product over the bits.

The proof: the atoms reduce to the host (`atomAccess_of_part`, by Lemmas 18.1
and 31.6 and the reading of an input on the colours of the part), and the
last assertion of Theorem 27.1 at a host gives the tied frame and the
matchgate products (as in `CrossingTestPrinted.prodMG_of_atomAccess`).
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.SeveralArguments

open PlanarCounting.Statement
open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles SymPlGH.Hardness.Ordinary.Moments
open SymPlGH.IsingProbes SymPlGH.Paper.Standalone.CSPHard
open scoped Classical BigOperators ComplexConjugate

local notation "Cube" => PlanarHom.Boolean.Cube

/-- **A product over the bits.** A function of `n` bit vectors whose Walsh
transform is a number times a product over the bits of functions of the legs
with that bit is a product over the bits of functions of the bits of the
legs. -/
theorem prod_bits_of_prodMG {e : ℕ} {G : Type} {group : Fin e → G} (he : 0 < e) {n : ℕ}
    {f : Cycles.Tensor e} (h : ProdMG group n fun as => walshL as f) :
    ∃ φ : Fin e → (Fin n → Bool) → ℂ, ∀ x : Fin n → Cube e,
      f (List.ofFn x) = ∏ i, φ i (fun k => x k i) := by
  obtain ⟨c, ψ, -, hc⟩ := h
  let i₀ : Fin e := ⟨0, he⟩
  let H : Fin e → (Fin n → Bool) → ℂ := fun i v =>
    ∑ w : Fin n → Bool, ψ (group i) (Finset.univ.filter fun k => w k = true) * ∏ k, chi (w k) (v k)
  let κ : Fin e → ℂ := fun i => if i = i₀ then c else 1
  have hκ : ∏ i, κ i = c := by
    rw [Finset.prod_ite_eq' Finset.univ i₀ (fun _ => c)]
    simp
  have key : ∀ y : Fin n → Cube e,
      (2 : ℂ) ^ (e * n) * f (List.ofFn y) = c * ∏ i, H i (fun k => y k i) := by
    intro y
    rw [← walsh_inversion n f y]
    let T : Fin e → (Fin n → Bool) → ℂ := fun i w =>
      ψ (group i) (Finset.univ.filter fun k => w k = true) * ∏ k, chi (w k) (y k i)
    have hterm : ∀ a : Fin n → Cube e, walsh n f a * ∏ k, chr (a k) (y k) =
        c * ∏ i, T i (fun k => a k i) := by
      intro a
      have h1 := hc (List.ofFn a) (by simp)
      simp only at h1
      rw [← walshL_ofFn, h1]
      simp only [Cycles.colSet_ofFn, legSet]
      have hch : ∏ k, chr (a k) (y k) = ∏ i, ∏ k, chi (K := ℂ) (a k i) (y k i) := by
        rw [Finset.prod_comm]
        exact Finset.prod_congr rfl fun k _ => chr_eq_prod_chi _ _
      rw [hch, mul_assoc, ← Finset.prod_mul_distrib]
    simp only [hterm]
    rw [← Finset.mul_sum]
    congr 1
    rw [Fintype.sum_equiv (Equiv.piComm fun (_ : Fin n) (_ : Fin e) => Bool)
      (fun a : Fin n → Fin e → Bool => ∏ i, T i (fun k => a k i))
      (fun A : Fin e → Fin n → Bool => ∏ i, T i (A i)) (fun _ => rfl)]
    rw [← Fintype.prod_sum T]
  refine ⟨fun i v => κ i * ((2 : ℂ) ^ n)⁻¹ * H i v, fun x => ?_⟩
  have h2 : (2 : ℂ) ^ (e * n) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hk := key x
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hκ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, inv_pow, ← pow_mul, mul_comm n e]
  rw [mul_comm c, mul_assoc, ← hk, inv_mul_cancel_left₀ h2]

variable {h e : ℕ} {host : SymPlGH.GHStatement.Presentation h} {F : ExactFieldPresentation}

local instance (F : ExactFieldPresentation) : CharZero F.K := F.charZero

/-- **The component test with several arguments.** Let the host not be
#P-hard, let `S` be a part of an insertable list vanishing between the parts,
with a bijection of the indices of the part with the cube `𝔽₂ᵉ`, `e ≥ 1`, and
let `pal` be a signature set on the cube with values in the coefficient field
of `F`, closed under complex conjugation, closed under conjugate mirror images,
each member of which is read on the part by a plane gadget over the list. If a
member `T` of `pal` with two legs is a nonzero multiple `c ∏ⱼ rⱼ^[xⱼ ≠ yⱼ]` of
an Ising product with `0 < rⱼ < 1`, then there is a partition `grp` of the bits
into groups whose tied Ising family is the frame of the two-leg gadget values
(Theorem 21.8), every nonzero gadget value of `pal` with at least one leg is a
tied product of transformed matchgates over these groups (its Walsh transform
is a number times a product over the bits of matchgates equal within a group),
and in particular a product over the bits. -/
theorem componentTest_several (nonhard : ¬ SymPlGH.GHStatement.IsTuringHard host)
    (S : PartSetting host F e) (he : 0 < e)
    (hS : ∀ z ∈ coeffField F, conj z ∈ coeffField F) (pal : ℕ → Set (Cycles.Tensor e))
    (hpal : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → ∀ l : List (Cube e), l.length = n →
      f l ∈ coeffField F)
    (mirror : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → mirrorT f ∈ pal n)
    (reads : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → ∃ G : RawDrawing S.b n, S.Reads f G)
    (T : Cycles.Tensor e) (hT : T ∈ pal 2) (c : ℂ) (hc : c ≠ 0) (r : Fin e → ℝ)
    (strict : ∀ j, 0 < r j ∧ r j < 1)
    (read : ∀ x y : Cube e, T [x, y] = c * (PlanarHom.Boolean.tensor r x y : ℂ)) :
    ∃ (m : ℕ) (grp : Fin e → Fin m) (frame : TiedBinaryFrame grp F.K),
      Function.Surjective grp ∧ frame.matrices = frameZero F pal ∧
      MatchgateProducts grp (coeffField F) pal ∧
      ∀ {n : ℕ} {f : Cycles.Tensor e}, GenPal (coeffField F) pal (n + 1) f →
        (∃ x : Fin (n + 1) → Cube e, f (List.ofFn x) ≠ 0) →
          ProdMG grp (n + 1) (fun as => walshL as f) ∧
            ∃ φ : Fin e → (Fin (n + 1) → Bool) → ℂ, ∀ x : Fin (n + 1) → Cube e,
              f (List.ofFn x) = ∏ i, φ i (fun k => x k i) := by
  let cube : Fin (Fintype.card (Cube e)) ≃ Cube e := (Fintype.equivFin (Cube e)).symm
  have access := atomAccess_of_part S he pal mirror reads cube
  -- the strict Ising member, normalized
  have hdiag : T [fun _ => false, fun _ => false] = c := by
    rw [read]
    simp [PlanarHom.Boolean.tensor_diag]
  have hcS : c ∈ coeffField F := hdiag ▸ hpal hT _ rfl
  have hg : GenPal (coeffField F) pal 2 (fun l => c⁻¹ * T l) :=
    GenPal.smul c⁻¹ ((coeffField F).inv_mem hcS) (GenPal.atom hT)
  have hval : ∀ x y : Cube e, c⁻¹ * T [x, y] ∈ coeffField F := fun x y =>
    (coeffField F).mul_mem ((coeffField F).inv_mem hcS) (hpal hT [x, y] rfl)
  choose A hA using fun x y => RingHom.mem_fieldRange.mp (hval x y)
  let Am : CubeMatrix e F.K := fun x y => A x y
  have member : Am ∈ frameZero F pal := mem_frameZero_of_genPal hg fun x y => (hA x y).symm
  have half := uniformHalf_mem_frameZero F pal Am member r strict fun x y => by
    change F.complexEmbedding (A x y) = _
    rw [hA x y, read x y, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  -- Theorem 27.1 at the host
  have chart := chart_frameZero_of_atoms host nonhard F pal cube (Writer.graphHolantWriter F cube)
    access hS hpal half
  obtain ⟨m, grp, frame, surj, hframe⟩ := exists_frame_frameZero F pal half chart
  have base := baseAccess_of_atoms
    (holantPointPayment_of HolantLadder.holantProductInterpolation CrossingTestPrinted.openGraphWriter')
    (holantTiedPayment_of HolantLadder.holantProductInterpolation)
    host he F pal cube access hS hpal grp frame hframe
  let C := PlaneClass.ofFrame F pal hS hpal frame hframe
  have hmg := Extract.matchgateExtraction host nonhard grp C pal (fun _ _ => Iff.rfl) F rfl cube
    base (cut_binaries C)
  have products : MatchgateProducts grp (coeffField F) pal := fun {n f} hf hnz =>
    C.prodMG_of_cut he (cut_binaries C) (fun _ => hmg (n + 1)) hf hnz
  refine ⟨m, grp, frame, surj, hframe, products, fun {n f} hf hnz => ?_⟩
  have hmem : GenMem grp (coeffField F) pal (n + 1) f :=
    GenFree.to_gen_mem (PumpOne.GenPal.to_gen_free' grp hf)
  have hp := (products hmem hnz).1
  exact ⟨hp, prod_bits_of_prodMG he hp⟩

/-! ### The printed form -/

/-- The degree of a vertex of a gadget: the number of the ends at it of edges
carrying a product with `D` plus `ℓ - 1` times that of edges carrying a product
with `D̄`, through the weights `wt` of the labels (a loop counted twice). -/
def _root_.SymPlGH.RawDrawing.degree {b n : ℕ} (G : RawDrawing b n) (wt : Fin b → ℕ) (v : Fin n ⊕ G.V) : ℕ :=
  ∑ ε, ((if G.graph.src ε = v then wt (G.kind ε) else 0) + (if G.graph.dst ε = v then wt (G.kind ε) else 0))

/-- **The component test with several arguments, as printed.** The list
consists of matrices of the two kinds: with phases `θ` that are `ℓ`th roots of
unity, a label of weight `0` is the pullback of a matrix on indices, and a label
of weight `1` or `ℓ - 1` is the entrywise product of such a pullback with the
phases of `D` or of `D̄`; each member of `pal` is read on the part by a gadget
all of whose terminals and inner vertices are neutral (their degree is divisible
by `ℓ`). The conclusion is that of `componentTest_several`. -/
theorem componentTest_several_printed (nonhard : ¬ SymPlGH.GHStatement.IsTuringHard host)
    (S : PartSetting host F e) (he : 0 < e)
    (θ : S.C → F.K) (ℓ : ℕ) (_hθ : ∀ x, θ x ^ ℓ = 1) (wt : Fin S.b → ℕ)
    (_kinds : ∀ l, (wt l = 0 ∨ wt l = 1 ∨ wt l = ℓ - 1) ∧
      ∃ N : S.I → S.I → F.K, ∀ x y, S.M l x y = θ x ^ wt l * θ y ^ wt l * N (S.idx x) (S.idx y))
    (hS : ∀ z ∈ coeffField F, conj z ∈ coeffField F) (pal : ℕ → Set (Cycles.Tensor e))
    (hpal : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → ∀ l : List (Cube e), l.length = n →
      f l ∈ coeffField F)
    (mirror : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → mirrorT f ∈ pal n)
    (reads : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n →
      ∃ G : RawDrawing S.b n, (∀ v, ℓ ∣ G.degree wt v) ∧ S.Reads f G)
    (T : Cycles.Tensor e) (hT : T ∈ pal 2) (c : ℂ) (hc : c ≠ 0) (r : Fin e → ℝ)
    (strict : ∀ j, 0 < r j ∧ r j < 1)
    (read : ∀ x y : Cube e, T [x, y] = c * (PlanarHom.Boolean.tensor r x y : ℂ)) :
    ∃ (m : ℕ) (grp : Fin e → Fin m) (frame : TiedBinaryFrame grp F.K),
      Function.Surjective grp ∧ frame.matrices = frameZero F pal ∧
      MatchgateProducts grp (coeffField F) pal ∧
      ∀ {n : ℕ} {f : Cycles.Tensor e}, GenPal (coeffField F) pal (n + 1) f →
        (∃ x : Fin (n + 1) → Cube e, f (List.ofFn x) ≠ 0) →
          ProdMG grp (n + 1) (fun as => walshL as f) ∧
            ∃ φ : Fin e → (Fin (n + 1) → Bool) → ℂ, ∀ x : Fin (n + 1) → Cube e,
              f (List.ofFn x) = ∏ i, φ i (fun k => x k i) :=
  componentTest_several nonhard S he hS pal hpal mirror
    (fun hf => let ⟨G, _, hG⟩ := reads hf; ⟨G, hG⟩) T hT c hc r strict read

end SymPlGH.Paper.SeveralArguments
