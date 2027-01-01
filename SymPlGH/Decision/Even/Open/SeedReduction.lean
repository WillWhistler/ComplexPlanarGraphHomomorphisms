module

public import SymPlGH.Decision.Even.Open.SeedCoupons
public import SymPlGH.Decision.Even.Open.SeedTwist
public import SymPlGH.Decision.Even.Open.SeedInv
public import SymPlGH.Decision.Even.Open.SeedTable
public import SymPlGH.Decision.Even.Open.OddMoments
public import SymPlGH.Decision.Even.Open.OpenInduction
public import SymPlGH.Decision.Branch.CycSound
public import SymPlGH.Decision.Branch.PrimCheck

/-!
# The seed of the open reduction

The first step of the containment of Theorem 42.1: a neutral gadget is entered at a fixed colouring of its faces,
which reads its value at every assignment of the marks up to a global scalar; a neutral gadget with a vertex of zero
weight has the value zero, and otherwise all its degrees are even; and the replica table at the replica colours of
the marks is the product of the tables at the coordinates.

A neutral table is the table of a connected gadget with two bare left ports of terminal tag zero. If a vertex carries a
field vanishing at every colour, the table is zero and the seed is empty. Otherwise every mark has a field not
identically zero, so all degrees are even (`OddMoments`), and they are positive since the gadget is connected
(`gadget_degree_pos`). The gadget then has a seed map (`SeedMapsAt`: the map, its laws and selector data, and its
colour sum read on the gadget). At every vertex the fields of its marks are a nonzero multiple of a listed pair of the
code whose residue is the degree (`vertexPair`), so the certificate covers it by a vertex coupon of grade `m mod N`,
`m` its half-degree. Through the twisted embedding the edge and the patterns take values zero or roots of unity of
order dividing `2^t`, so the colour sum of the seed map is the reading of a table `g` with values in `ℚ(ζ_h)`, `h` the
tag period, whose twist `σ_a` reads the colour sum of the `a`-th powers (`SeedMap.exists_cycTable`). The table is a
fixed nonzero multiple of `g`; the seed state of the coupons has the invariant, and on the replica colours `σ x, σ y`
of the marks its value is the constant of the seed times the product over the four coordinates of the colour sums at
the digit exponents `(1,1,1,3)`, that is, the constant times the mixed replica of `g` (`seed_reduction`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.TwoSorted PlanarCounting.Statement
open SymPlGH.Decision.Even.Cert (EvenLayout evenAug)
open SymPlGH.Decision.Arithmetic SymPlGH.Decision.Replica
open scoped BigOperators

/-! ### Arithmetic of the grades -/

/-- A pattern with no entry vanishes at every colour. -/
theorem patVal_of_patZero (z : ℂ) {p : Pat} (h : patZero p = true) (x : ℕ) : patVal z p x = 0 := by
  have hnone : p.getD x none = none := by
    rw [List.getD_eq_getElem?_getD]
    rcases hx : p[x]? with _ | o
    · rfl
    · have hm : o ∈ p := List.mem_of_getElem? hx
      have ho := List.all_eq_true.1 h o hm
      cases o with
      | none => rfl
      | some _ => simp at ho
  simp only [patVal, hnone, Option.elim]

/-- Twice the grade `m mod N` of a half-degree `m ≥ 1` is twice `m` modulo a divisor of `2N`. -/
theorem two_mul_gradeOf_mod {N m g : ℕ} (hm : 1 ≤ m) (hg : g ∣ 2 * N) :
    2 * gradeOf N m % g = 2 * m % g := by
  have hd := Nat.div_add_mod (m - 1) N
  have e : 2 * m = 2 * gradeOf N m + 2 * (N * ((m - 1) / N)) := by
    simp only [gradeOf]
    generalize N * ((m - 1) / N) = X at hd ⊢
    generalize (m - 1) % N = Y at hd ⊢
    omega
  obtain ⟨t, ht⟩ := hg
  rw [e, show 2 * (N * ((m - 1) / N)) = g * (t * ((m - 1) / N)) by rw [← mul_assoc, ht, mul_assoc],
    Nat.add_mul_mod_self_left]

/-- Congruent terms have congruent sums. -/
theorem list_sum_modEq_of_terms {α : Type*} {m : ℕ} (f g : α → ℕ) :
    ∀ l : List α, (∀ e ∈ l, f e ≡ g e [MOD m]) → (l.map f).sum ≡ (l.map g).sum [MOD m]
  | [], _ => rfl
  | e :: l, h => by
      simp only [List.map_cons, List.sum_cons]
      exact (h e List.mem_cons_self).add (list_sum_modEq_of_terms f g l fun e' he' => h e' (List.mem_cons_of_mem _ he'))

/-- A product over `List.range` is a product over `Fin`. -/
theorem prod_list_range_eq_fin {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∀ m, ((List.range m).map f).prod = ∏ i : Fin m, f i
  | 0 => by simp
  | m + 1 => by
      rw [List.range_succ, List.map_append, List.prod_append, prod_list_range_eq_fin f m, Fin.prod_univ_castSucc]
      simp

/-! ### The degrees and the grades of a gadget -/

section Gadget

variable {n : ℕ} {Pr : Presentation n n} {R : ResiduePalette Pr} {period : ℕ}

/-- The degree of a vertex of a gadget. -/
def gadgetDegree (G : CyclicBoundaryGadget R period (fun _ : Fin 2 => false)) : ShoreVertices G.graph.val → ℕ
  | .inl v => G.graph.val.leftDegree v
  | .inr v => G.graph.val.rightDegree v

/-- **The grades of the marks of a left vertex sum to its degree** modulo the order of the shore: at an inner vertex
the tags sum to the degree modulo the period, at a bare port of terminal tag zero the degree is `0` modulo the
period. -/
theorem grades_modEq_left (G : CyclicBoundaryGadget R period (fun _ : Fin 2 => false)) (hdvd : R.leftOrder ∣ period)
    (positive : 0 < period) (hbare : ∀ i v, G.ports i = Sum.inl v → G.left v = [])
    (hterm : G.terminalTag positive = fun _ => ⟨0, positive⟩) (v : Fin G.graph.val.leftVertices) :
    ((G.left v).map fun e => R.left_grade e.1).sum ≡ G.graph.val.leftDegree v [MOD R.leftOrder] := by
  by_cases hp : Sum.inl v ∈ Set.range G.ports
  · obtain ⟨i, hi⟩ := hp
    have h := congrArg Fin.val (congrFun hterm i)
    simp only [CyclicBoundaryGadget.terminalTag, hi, Sum.elim_inl, hbare i v hi, List.map_nil, List.sum_nil,
      Nat.zero_mod, Nat.sub_zero, TwinPhaseCompletionData.boundaryVertexDegree] at h
    rw [Nat.add_mod_right] at h
    rw [hbare i v hi, List.map_nil, List.sum_nil]
    exact ((Nat.modEq_zero_iff_dvd.2 (hdvd.trans (Nat.dvd_of_mod_eq_zero h))).symm)
  · have h₁ := (G.leftClosed v hp).of_dvd hdvd
    have h₂ := list_sum_modEq_of_terms (m := R.leftOrder) (fun e => e.2.val) (fun e => R.left_grade e.1) (G.left v)
      fun e he => G.leftLift v e he
    exact h₂.symm.trans h₁

/-- **The grades of the marks of a right vertex sum to its degree** modulo the order of the shore (no port is on the
right). -/
theorem grades_modEq_right (G : CyclicBoundaryGadget R period (fun _ : Fin 2 => false))
    (hdvd : R.rightOrder ∣ period) (v : Fin G.graph.val.rightVertices) :
    ((G.right v).map fun e => R.right_grade e.1).sum ≡ G.graph.val.rightDegree v [MOD R.rightOrder] := by
  have hp : Sum.inr v ∉ Set.range G.ports := by
    obtain ⟨p₀, p₁, h₀, h₁, -⟩ := gadget_ports_left G
    rintro ⟨i, hi⟩
    fin_cases i
    · exact Sum.inl_ne_inr (h₀.symm.trans hi)
    · exact Sum.inl_ne_inr (h₁.symm.trans hi)
  have h₁ := (G.rightClosed v hp).of_dvd hdvd
  have h₂ := list_sum_modEq_of_terms (m := R.rightOrder) (fun e => e.2.val) (fun e => R.right_grade e.1) (G.right v)
    fun e he => G.rightLift v e he
  exact h₂.symm.trans h₁

end Gadget

/-! ### The seed maps of the gadgets -/

/-- **The seed maps of the gadgets** (Theorem 42.1, the entrance at a fixed colouring: the faces are
coloured by the parity of dual paths, and at a vertex of degree `2m > 0` the `m` black corners alternate with the `m`
incident edges): a connected gadget with even positive degrees
and two left ports has a seed map with its laws, its half-degrees, shores and ports, the selector data of the states on
it, and the colour sum of the seed map at a matrix and fields is the colour sum of the gadget. -/
def SeedMapsAt : Prop :=
  ∀ {n : ℕ} {Pr : Presentation n n} {R : ResiduePalette Pr} {period : ℕ}
    (G : CyclicBoundaryGadget R period (fun _ : Fin 2 => false)),
    CyclicBoundaryGadget.Connected R period G →
    (∀ v, Even (G.graph.val.leftDegree v) ∧ 0 < G.graph.val.leftDegree v) →
    (∀ v, Even (G.graph.val.rightDegree v) ∧ 0 < G.graph.val.rightDegree v) →
    ∃ SM : SeedMap (ShoreVertices G.graph.val), SM.Good ∧
      (∀ v, 2 * SM.half (Sum.inl v) = G.graph.val.leftDegree v) ∧
      (∀ v, 2 * SM.half (Sum.inr v) = G.graph.val.rightDegree v) ∧
      (∀ v, SM.shore v = v.isRight) ∧ SM.port₁ = G.ports 0 ∧ SM.port₂ = G.ports 1 ∧
      (∀ (Kt : OpenKit) (EK : EntKit Kt) (vcp : ShoreVertices G.graph.val → VCoupon),
        OpenSelectorData (SM.state EK vcp).S (SM.state EK vcp).C (SM.state EK vcp).OuterP
          (SM.state EK vcp).markedP) ∧
      ∀ {q : ℕ} (Bq : Matrix (Fin q) (Fin q) ℂ) (Fv : ShoreVertices G.graph.val → ℕ → ℂ) (a b : ℕ),
        SM.mapSum Bq Fv a b = ∑ x : ShoreVertices G.graph.val → Fin q,
          (if (x SM.port₁).val = a then (1 : ℂ) else 0) * (if (x SM.port₂).val = b then (1 : ℂ) else 0) *
            (∏ v, Fv v (x v).val) * ∏ e, Bq (x (gadgetL G e)) (x (gadgetR G e))

/-- The colour sum of a seed map reads its fields only below the number of colours. -/
theorem SeedMap.mapSum_congr {V : Type} [Fintype V] [DecidableEq V] (SM : SeedMap V) {q : ℕ}
    (Bq : Matrix (Fin q) (Fin q) ℂ) {F F' : V → ℕ → ℂ} (h : ∀ v a, a < q → F v a = F' v a) (a b : ℕ) :
    SM.mapSum Bq F a b = SM.mapSum Bq F' a b := by
  unfold SeedMap.mapSum
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : ∏ v, F v (x v).val = ∏ v, F' v (x v).val := Finset.prod_congr rfl fun v _ => h v (x v).val (x v).isLt
  rw [hx]

/-! ### The cyclic datum -/

section Datum

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}

/-- The block of the cyclic datum is the edge `C` scaled by the inverse root. -/
theorem cycPres_block_eq (P : PrimaryData F B) (x y : Fin P.n) :
    P.cycPres.block x y = P.cyclic.root⁻¹ * P.cyclic.embed (P.C x y) := by
  have hC : P.frame.presentation.block x y = P.C x y :=
    Primary.primaryFrame_block P.D P.A P.C P.row P.column P.positive P.oddPeriod P.oddPeriodOdd P.t P.tensor
      P.outerRoots P.innerRoots P.hadC P.oddRows P.oddColumns P.parentPeriod P.roots P.laws x y
  rw [← hC]
  rfl

/-- The entry code of the primary data at two indices is the embedded entry `C x y`. -/
theorem cEntry_fin (P : PrimaryData F B) (x y : Fin P.n) : Cert.cEntry P x.val y.val = P.cyclic.embed (P.C x y) := by
  simp [Cert.cEntry]

/-- **The pair of a vertex** (Theorem 42.1, the vertex coupons): through a twisted embedding the weight of a vertex of
a neutral gadget is a nonzero multiple of a listed pair of the code of its shore, whose residue is its degree. -/
theorem vertexPair {c : SheetCode} {w : PrimCert} {P : PrimaryData F B} (hm : CertMatches w P)
    (ι : P.cyclic.field.K →+* ℂ) (Z : ℂ)
    (hι : ∀ (a : P.cyclic.field.K) (k : ℕ), P.cyclic.field.complexEmbedding a = zetaTwo P.t ^ k → ι a = Z ^ k)
    {d : CycCode} (hd : cycOf c w = some d)
    (G : CyclicBoundaryGadget P.cycPal P.cyclic.tagPeriod (fun _ : Fin 2 => false))
    (hbare : ∀ i v, G.ports i = Sum.inl v → G.left v = [])
    (hterm : G.terminalTag P.cyclic.tag_period_positive = fun _ => ⟨0, P.cyclic.tag_period_positive⟩)
    (v : ShoreVertices G.graph.val) :
    ∃ p < (Cert.shorePairs d v.isRight).length, ∃ C : ℂ, C ≠ 0 ∧
      (∀ x : Fin P.n, ι (gadgetWeight G v x) = C * patVal Z ((Cert.shorePairs d v.isRight).getD p (0, [])).2 x.val) ∧
      ((Cert.shorePairs d v.isRight).getD p (0, [])).1 % d.2.1 = gadgetDegree G v % d.2.1 := by
  have hd' : d = cycData w.couponExponent w.period w.t w.n w.cExp w.moments := by
    simp only [cycOf, Option.some.injEq] at hd
    exact hd.symm
  have hL : d.2.1 = P.cycPal.leftOrder := by rw [hd', cycLeft_order P, ← gradeMod_eq hm]; rfl
  have hR : d.2.1 = P.cycPal.rightOrder := by rw [hd', cycRight_order P, ← gradeMod_eq hm]; rfl
  rcases v with v | v
  · obtain ⟨p, hp, C, hC, hval, hgr⟩ := vertexField_left hm ι Z hι hd ((G.left v).map Prod.fst)
    refine ⟨p, hp, C, hC, fun x => ?_, ?_⟩
    · have h := hval x
      rw [List.map_map] at h
      exact h
    · have hdvd : P.cycPal.leftOrder ∣ P.cyclic.tagPeriod :=
        (Nat.gcd_dvd_left P.frame.leftFramedOrder (2 ^ P.t)).trans P.cyclic.leftDivides
      have h := grades_modEq_left G hdvd P.cyclic.tag_period_positive hbare hterm v
      rw [← hL] at h
      show ((Cert.shorePairs d false).getD p (0, [])).1 % d.2.1 = G.graph.val.leftDegree v % d.2.1
      rw [hgr, Nat.mod_mod, List.map_map]
      exact h
  · obtain ⟨p, hp, C, hC, hval, hgr⟩ := vertexField_right hm ι Z hι hd ((G.right v).map Prod.fst)
    refine ⟨p, hp, C, hC, fun x => ?_, ?_⟩
    · have h := hval x
      rw [List.map_map] at h
      exact h
    · have hdvd : P.cycPal.rightOrder ∣ P.cyclic.tagPeriod :=
        (Nat.gcd_dvd_left P.frame.rightFramedOrder (2 ^ P.t)).trans P.cyclic.rightDivides
      have h := grades_modEq_right G hdvd v
      rw [← hR] at h
      show ((Cert.shorePairs d true).getD p (0, [])).1 % d.2.1 = G.graph.val.rightDegree v % d.2.1
      rw [hgr, Nat.mod_mod, List.map_map]
      exact h

end Datum

/-! ### The seed -/

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}

/-- The edge `C` of the cyclic datum read through an embedding. -/
def cycBlock (P : PrimaryData F B) (ι : P.cyclic.field.K →+* ℂ) : Matrix (Fin P.n) (Fin P.n) ℂ :=
  Matrix.of fun u u' => ι (P.cyclic.embed (P.C u u'))

/-- **The Hadamard slot on the replica coordinates**: through the twist the slot reads the edge `C` at the four
digits of the two colours, raised to the digit exponents `(1,1,1,3)`. -/
theorem kitH_coords {s : Shape} {A : ℕ → FM} {P : PrimaryData F B} (ι : P.cyclic.field.K →+* ℂ)
    (hH : ∀ x y, x < (Cert.layOf s).P → y < (Cert.layOf s).P →
      (evenAug s (Cert.layOf s)).mat A (Cert.rolesOf s).hslot x y = ι (Cert.replicaBlock P x y))
    (σ : (Fin 4 → Fin P.n) ≃ Fin (Cert.layOf s).P)
    (hσ : ∀ a i, ((σ.symm a) i).val = Cert.digit P.n a.val i) :
    (kitOf s (Cert.layOf s) A (Cert.rolesOf s)).H =
      Matrix.of fun a b => ∏ i : Fin 4, ((cycBlock P ι).map (· ^ sortedWeight i)) (σ.symm a i) (σ.symm b i) := by
  refine Matrix.ext fun (a b : Fin (Cert.layOf s).P) => ?_
  show (evenAug s (Cert.layOf s)).mat A (Cert.rolesOf s).hslot a b = _
  rw [hH a b a.isLt b.isLt, Cert.replicaBlock, map_list_prod, List.map_map, prod_list_range_eq_fin,
    Matrix.of_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Function.comp_apply, map_pow, ← hσ a i, ← hσ b i, cEntry_fin, Matrix.map_apply]
  rfl

/-- **The field of a vertex coupon on the replica coordinates**: the product of the values of its pattern at the
four coordinates, raised to the digit exponents `(1,1,1,3)`. -/
theorem vcpField_coords {s : Shape} {A : ℕ → FM} {P : PrimaryData F B} {d : CycCode} (hdn : d.2.2.1 = P.n)
    (σ : (Fin 4 → Fin P.n) ≃ Fin (Cert.layOf s).P)
    (hσ : ∀ a i, ((σ.symm a) i).val = Cert.digit P.n a.val i) (sh : Bool) (vr : Cert.VnRole) {a : ℕ}
    (ha : a < (Cert.layOf s).P) :
    (vcpOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s) d sh vr).field a =
      ∏ i : Fin 4, patVal ((evenAug s (Cert.layOf s)).mat A (Cert.entRolesOf s).zslot 0 0)
        ((Cert.shorePairs d sh).getD vr.2.2.2.2.2 (0, [])).2 (σ.symm ⟨a, ha⟩ i).val ^ sortedWeight i := by
  show (Cert.replicaPat d.2.2.1 ((Cert.shorePairs d sh).getD vr.2.2.2.2.2 (0, [])).2
    a).elim 0 (fun e => (evenAug s (Cert.layOf s)).mat A (Cert.entRolesOf s).zslot 0 0 ^ e) = _
  rw [replicaPat_elim, prod_list_range_eq_fin, hdn]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hσ]

/-- **The colour sum of the seed at replica colours** (Theorem 42.1, the sums over the coordinates
separated): the product over the four coordinates of the colour sums of the edge `C` and the patterns of the
coupons, raised to the digit exponents `(1,1,1,3)`. -/
theorem seed_mapSum_coords {V : Type} [Fintype V] [DecidableEq V] (SM : SeedMap V) {s : Shape} {A : ℕ → FM}
    {P : PrimaryData F B} {d : CycCode} (ι : P.cyclic.field.K →+* ℂ)
    (hH : ∀ x y, x < (Cert.layOf s).P → y < (Cert.layOf s).P →
      (evenAug s (Cert.layOf s)).mat A (Cert.rolesOf s).hslot x y = ι (Cert.replicaBlock P x y))
    (hdn : d.2.2.1 = P.n) (σ : (Fin 4 → Fin P.n) ≃ Fin (Cert.layOf s).P)
    (hσ : ∀ a i, ((σ.symm a) i).val = Cert.digit P.n a.val i) (sh : V → Bool) (vr : V → Cert.VnRole)
    (x y : Fin 4 → Fin P.n) :
    SM.mapSum (kitOf s (Cert.layOf s) A (Cert.rolesOf s)).H
        (fun v => (vcpOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s) d (sh v) (vr v)).field)
        (σ x).val (σ y).val =
      ∏ i : Fin 4, SM.mapSum ((cycBlock P ι).map (· ^ sortedWeight i))
        (fun v u => patVal ((evenAug s (Cert.layOf s)).mat A (Cert.entRolesOf s).zslot 0 0)
          ((Cert.shorePairs d (sh v)).getD (vr v).2.2.2.2.2 (0, [])).2 u ^ sortedWeight i) (x i).val (y i).val := by
  have hF : ∀ v a, a < (kitOf s (Cert.layOf s) A (Cert.rolesOf s)).q →
      (vcpOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s) d (sh v) (vr v)).field a =
        if h : a < (Cert.layOf s).P then
          ∏ i : Fin 4, patVal ((evenAug s (Cert.layOf s)).mat A (Cert.entRolesOf s).zslot 0 0)
            ((Cert.shorePairs d (sh v)).getD (vr v).2.2.2.2.2 (0, [])).2 (σ.symm ⟨a, h⟩ i).val ^ sortedWeight i
        else 0 := by
    intro v a ha
    have ha' : a < (Cert.layOf s).P := ha
    simp only [ha', ↓reduceDIte]
    exact vcpField_coords hdn σ hσ (sh v) (vr v) ha'
  rw [SM.mapSum_congr _ hF, kitH_coords ι hH σ hσ]
  exact SM.mapSum_coords σ (fun i => (cycBlock P ι).map (· ^ sortedWeight i))
    (fun i v u => patVal ((evenAug s (Cert.layOf s)).mat A (Cert.entRolesOf s).zslot 0 0)
      ((Cert.shorePairs d (sh v)).getD (vr v).2.2.2.2.2 (0, [])).2 u ^ sortedWeight i) x y

/-- **The colour sum of zeros and roots of unity in `ℚ(ζ_N)`** (Section 41.2, the twists `σ_a`): when the matrix and
the fields take values that are zero or `N`-th roots of unity, the colour sums are the readings of a table `g` with
values in `ℚ(ζ_N)`, and at an exponent `a > 0` prime to `N` the twist `σ_a` of `g` reads the colour sum of the `a`-th
powers. -/
theorem SeedMap.exists_cycTable {V : Type} [Fintype V] [DecidableEq V] (SM : SeedMap V) {N q : ℕ} (hN : 0 < N)
    (β : Matrix (Fin q) (Fin q) ℂ) (φ : V → ℕ → ℂ) (hβ : ∀ u u', β u u' = 0 ∨ β u u' ^ N = 1)
    (hφ : ∀ v u, φ v u = 0 ∨ φ v u ^ N = 1) :
    ∃ g : ℕ → ℕ → cycField N, ∀ a : ℕ, a.Coprime N → 0 < a → ∀ u u' : ℕ,
      ((cycTwist N a (g u u') : cycField N) : ℂ) = SM.mapSum (β.map (· ^ a)) (fun v x => φ v x ^ a) u u' := by
  have lift : ∀ z : ℂ, z = 0 ∨ z ^ N = 1 → ∃ w : cycField N, (w : ℂ) = z ∧ (w = 0 ∨ w ^ N = 1) := by
    intro z hz
    refine ⟨⟨z, mem_cycField_of_rootOrZero hN hz⟩, rfl, ?_⟩
    rcases hz with h | h
    · exact Or.inl (Subtype.ext (by simpa using h))
    · exact Or.inr (Subtype.ext (by simpa using h))
  choose βc hβc hβr using fun u u' => lift (β u u') (hβ u u')
  choose φc hφc hφr using fun v u => lift (φ v u) (hφ v u)
  refine ⟨fun u u' => SM.mapSumIn (Matrix.of βc) φc u u', fun a ha ha0 u u' => ?_⟩
  show ((cycTwist N a (SM.mapSumIn (Matrix.of βc) φc u u') : cycField N) : ℂ) = _
  rw [SM.map_mapSumIn (cycTwist N a)]
  have e1 : (Matrix.of βc).map (cycTwist N a) = Matrix.of fun u u' => βc u u' ^ a :=
    Matrix.ext fun u u' => cycTwist_rootOrZero hN ha ha0 (hβr u u')
  have e2 : (fun v x => cycTwist N a (φc v x)) = fun v x => φc v x ^ a := by
    funext v x
    exact cycTwist_rootOrZero hN ha ha0 (hφr v x)
  rw [e1, e2]
  show (cycField N).val (SM.mapSumIn _ _ u u') = _
  rw [SM.map_mapSumIn (cycField N).val, SM.mapSum_eq_mapSumIn]
  have eB : (Matrix.of fun u u' => βc u u' ^ a).map (cycField N).val = β.map (· ^ a) :=
    Matrix.ext fun u u' => (map_pow (cycField N).val (βc u u') a).trans (congrArg (· ^ a) (hβc u u'))
  have eF : (fun v u => (cycField N).val (φc v u ^ a)) = fun v x => φ v x ^ a := by
    funext v u
    simp only [map_pow]
    exact congrArg (· ^ a) (hφc v u)
  rw [eB, eF]

/-- **The table of a neutral gadget through the embedding** (Section 41.2): a fixed multiple of the colour sum of the
seed map with the edge `C` and the patterns of the vertices, the block of the datum being `C` over the root. -/
theorem gadget_table_eq {P : PrimaryData F B} (ι : P.cyclic.field.K →+* ℂ)
    (G : CyclicBoundaryGadget P.cycPal P.cyclic.tagPeriod (fun _ : Fin 2 => false))
    (SM : SeedMap (ShoreVertices G.graph.val)) (hp₁ : SM.port₁ = G.ports 0) (hp₂ : SM.port₂ = G.ports 1)
    (hsum : ∀ (Bq : Matrix (Fin P.n) (Fin P.n) ℂ) (Fv : ShoreVertices G.graph.val → ℕ → ℂ) (a b : ℕ),
      SM.mapSum Bq Fv a b = ∑ x : ShoreVertices G.graph.val → Fin P.n,
        (if (x SM.port₁).val = a then (1 : ℂ) else 0) * (if (x SM.port₂).val = b then (1 : ℂ) else 0) *
          (∏ v, Fv v (x v).val) * ∏ e, Bq (x (gadgetL G e)) (x (gadgetR G e)))
    (Cv : ShoreVertices G.graph.val → ℂ) (ψ : ShoreVertices G.graph.val → ℕ → ℂ)
    (hval : ∀ v (x : Fin P.n), ι (gadgetWeight G v x) = Cv v * ψ v x.val)
    (ld : P.cycPal.leftOrder ∣ P.cyclic.tagPeriod) (rd : P.cycPal.rightOrder ∣ P.cyclic.tagPeriod)
    (u u' : Fin P.n) :
    ι ((G.toLocal ld rd).tensor ![Sum.inl u, Sum.inl u']) =
      (∏ v, Cv v) * (ι P.cyclic.root)⁻¹ ^ G.graph.val.edges.length * SM.mapSum (cycBlock P ι) ψ u.val u'.val := by
  -- the embedding read on the field of the presentation of the datum
  let ι' : P.cycPres.field.K →+* ℂ := ι
  have hval' : ∀ v (x : Fin P.n), ι' (gadgetWeight G v x) = Cv v * ψ v x.val := hval
  have hblk : ∀ x y : Fin P.n, ι' (P.cycPres.block x y) = (ι P.cyclic.root)⁻¹ * cycBlock P ι x y := fun x y => by
    have h := congrArg ι (cycPres_block_eq P x y)
    rw [map_mul, map_inv₀] at h
    exact h
  show ι' ((G.toLocal ld rd).tensor ![Sum.inl u, Sum.inl u']) = _
  rw [gadget_tensor_map_eq ι' G ld rd u u', hsum (cycBlock P ι) ψ u.val u'.val, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [hp₁, hp₂, Fin.val_inj, hval', hblk, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  ring

/-- **The constant of the seed is nonzero.** -/
theorem SeedMap.seedConst_ne_zero {V : Type} [Fintype V] [DecidableEq V] (SM : SeedMap V) {Kt : OpenKit}
    (EK : EntKit Kt) (vcp : V → VCoupon) (hc : ∀ v, (vcp v).const ≠ 0) (he : EK.econst ≠ 0)
    (hq : (Kt.q : ℂ) ≠ 0) : SM.seedConst EK vcp ≠ 0 := by
  unfold SeedMap.seedConst
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun v _ => hc v) ?_
  refine List.prod_ne_zero fun h0 => ?_
  obtain ⟨dd, -, hdd0⟩ := List.mem_map.1 h0
  split_ifs at hdd0
  · exact he hdd0
  · exact inv_ne_zero hq hdd0

/-- **The degrees of a neutral gadget without a vertex of zero weight are even and positive** (Theorem 42.1: a gadget
with a vertex of zero weight has the value zero, and otherwise all its degrees are even). -/
theorem neutral_degrees {w : PrimCert} {P : PrimaryData F B} (hvan : P.D.HasVanishingOddMoments)
    (hm : CertMatches w P) (hGe : 2 ∣ Nat.gcd P.D.gradeOrder (2 ^ P.t))
    (G : CyclicBoundaryGadget P.cycPal P.cyclic.tagPeriod (fun _ : Fin 2 => false))
    (hconn : CyclicBoundaryGadget.Connected P.cycPal P.cyclic.tagPeriod G)
    (hbare : ∀ i v, G.ports i = Sum.inl v → G.left v = [])
    (hterm : G.terminalTag P.cyclic.tag_period_positive = fun _ => ⟨0, P.cyclic.tag_period_positive⟩)
    (hz : ∀ v, ∃ u, gadgetWeight G v u ≠ 0) :
    (∀ v, Even (G.graph.val.leftDegree v) ∧ 0 < G.graph.val.leftDegree v) ∧
      ∀ v, Even (G.graph.val.rightDegree v) ∧ 0 < G.graph.val.rightDegree v := by
  have hnzL : ∀ v, ∀ e ∈ G.left v, ∃ x, P.cycPres.leftFields.get e.1 x ≠ 0 := by
    intro v e he
    obtain ⟨u, hu⟩ := hz (Sum.inl v)
    exact ⟨u, fun h0 => hu (List.prod_eq_zero (List.mem_map.2 ⟨e, he, h0⟩))⟩
  have hnzR : ∀ v, ∀ e ∈ G.right v, ∃ x, P.cycPres.rightFields.get e.1 x ≠ 0 := by
    intro v e he
    obtain ⟨u, hu⟩ := hz (Sum.inr v)
    exact ⟨u, fun h0 => hu (List.prod_eq_zero (List.mem_map.2 ⟨e, he, h0⟩))⟩
  obtain ⟨p₀, p₁, h₀, h₁, -⟩ := gadget_ports_left G
  refine ⟨fun v => ⟨?_, (gadget_degree_pos G hconn).1 v⟩,
    fun v => ⟨rightDegree_even hvan hm hGe G v ?_ (hnzR v), (gadget_degree_pos G hconn).2 v⟩⟩
  · by_cases hpv : Sum.inl v ∈ Set.range G.ports
    · obtain ⟨i, hi⟩ := hpv
      exact portDegree_even G i hi (hbare i v hi) (congrFun hterm i)
    · exact leftDegree_even hvan hm hGe G v hpv (hnzL v)
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Sum.inl_ne_inr (h₀.symm.trans hi)
    · exact Sum.inl_ne_inr (h₁.symm.trans hi)

/-- **The vertex coupons of the seed** (Theorem 42.1: a vertex of degree `2m > 0` is served by the
coupon of grade `j ≡ m mod h`, whose double agrees with the degree modulo `h`): every vertex of a neutral
gadget without a vertex of zero weight has a listed vertex coupon of grade `m mod N` serving the pair of its weight,
which reads the weight as a nonzero multiple of its pattern. -/
theorem seed_vertexCoupons {c : SheetCode} {s : Shape} {w : PrimCert} {d : CycCode} {A : ℕ → FM} {L : List ℝ}
    (hv : Cert.evenValid Cert.moreQ c (some d) s = true) (hlits : (evenAug s (Cert.layOf s)).Lits L A)
    (hex : (evenAug s (Cert.layOf s)).Extra A) {P : PrimaryData F B} (hm : CertMatches w P)
    (ι : P.cyclic.field.K →+* ℂ)
    (hZ : ∀ (a : P.cyclic.field.K) (k : ℕ), P.cyclic.field.complexEmbedding a = zetaTwo P.t ^ k →
      ι a = (evenAug s (Cert.layOf s)).mat A (Cert.entRolesOf s).zslot 0 0 ^ k)
    (hdd : cycOf c w = some d)
    (G : CyclicBoundaryGadget P.cycPal P.cyclic.tagPeriod (fun _ : Fin 2 => false))
    (hbare : ∀ i v, G.ports i = Sum.inl v → G.left v = [])
    (hterm : G.terminalTag P.cyclic.tag_period_positive = fun _ => ⟨0, P.cyclic.tag_period_positive⟩)
    (hz : ∀ v, ∃ u, gadgetWeight G v u ≠ 0) (half : ShoreVertices G.graph.val → ℕ)
    (hhalf : ∀ v, 2 * half v = gadgetDegree G v) (hpos : ∀ v, 1 ≤ half v) :
    ∃ (vr : ShoreVertices G.graph.val → Cert.VnRole) (Cv : ShoreVertices G.graph.val → ℂ),
      (∀ v, vr v ∈ (Cert.cpnRolesOf s).vns v.isRight) ∧
      (∀ v, (vr v).2.2.1 = gradeOf (Cert.layOf s).N (half v)) ∧ (∀ v, Cv v ≠ 0) ∧
      ∀ v (x : Fin P.n), ι (gadgetWeight G v x) = Cv v *
        patVal ((evenAug s (Cert.layOf s)).mat A (Cert.entRolesOf s).zslot 0 0)
          ((Cert.shorePairs d v.isRight).getD (vr v).2.2.2.2.2 (0, [])).2 x.val := by
  have hC := Cert.cpnLaws_of_moreT (evenValid_moreT_of_moreQ' hv) hlits hex
  have hN : 0 < (Cert.layOf s).N := (entKitOf_laws hv hlits hex).npos
  choose pv hpv Cv hCv hval hres using fun v => vertexPair hm ι _ hZ hdd G hbare hterm v
  have hnz : ∀ v, patZero ((Cert.shorePairs d v.isRight).getD (pv v) (0, [])).2 = false := by
    intro v
    obtain ⟨u, hu⟩ := hz v
    by_contra h0
    rw [Bool.not_eq_false] at h0
    apply hu
    have h := hval v u
    rw [patVal_of_patZero _ h0, mul_zero] at h
    exact (map_eq_zero_iff ι ι.injective).1 h
  have hcov : ∀ v, ∃ vr ∈ (Cert.cpnRolesOf s).vns v.isRight, vr.2.2.2.2.2 = pv v ∧
      vr.2.2.1 = gradeOf (Cert.layOf s).N (half v) := by
    intro v
    refine hC.cover v.isRight (pv v) (hpv v) (hnz v) _ (gradeOf_range hN _).1 (gradeOf_range hN _).2 ?_
    rw [two_mul_gradeOf_mod (hpos v) hC.modDvd, hhalf v, hres v]
  choose vr hvr hvrp hvrg using hcov
  refine ⟨vr, Cv, hvr, hvrg, hCv, fun v x => ?_⟩
  rw [hvrp v]
  exact hval v x

/-- **The seed state of a neutral gadget** (Theorem 42.1): without a vertex of zero weight the
seed map of the gadget with the vertex coupons of the certificate gives a state with the invariant and the marks once.
Through the embedding, the table is a fixed nonzero multiple of a table `g` with values in `ℚ(ζ_N)` (`2^t ∣ N`, `N`
prime to `3`), and the value of the state on the replica colours is a fixed nonzero multiple of the product over the
four coordinates of the twists of `g` at the digit exponents `(1,1,1,3)`. -/
theorem seed_state {c : SheetCode} {s : Shape} {w : PrimCert} {d : CycCode} {A : ℕ → FM} {L : List ℝ}
    (hv : Cert.evenValid Cert.moreQ c (some d) s = true) (hlits : (evenAug s (Cert.layOf s)).Lits L A)
    (hex : (evenAug s (Cert.layOf s)).Extra A) {P : PrimaryData F B} (hm : CertMatches w P)
    (hvan : P.D.HasVanishingOddMoments) (hGe : 2 ∣ Nat.gcd P.D.gradeOrder (2 ^ P.t)) (hmaps : SeedMapsAt)
    (PM : SymPlGH.Decision.Even.PlaneMaps (Cert.rolesOf s).dim ℂ) (hcp : CouponsPlane s A d PM)
    (ι : P.cyclic.field.K →+* ℂ)
    (hH : ∀ x y, x < (Cert.layOf s).P → y < (Cert.layOf s).P →
      (evenAug s (Cert.layOf s)).mat A (Cert.rolesOf s).hslot x y = ι (Cert.replicaBlock P x y))
    (hZ : ∀ (a : P.cyclic.field.K) (k : ℕ), P.cyclic.field.complexEmbedding a = zetaTwo P.t ^ k →
      ι a = (evenAug s (Cert.layOf s)).mat A (Cert.entRolesOf s).zslot 0 0 ^ k)
    (hdd : cycOf c w = some d) (σ : (Fin 4 → Fin P.n) ≃ Fin (Cert.layOf s).P)
    (hσ : ∀ a i, ((σ.symm a) i).val = Cert.digit P.n a.val i)
    (G : CyclicBoundaryGadget P.cycPal P.cyclic.tagPeriod (fun _ : Fin 2 => false))
    (hconn : CyclicBoundaryGadget.Connected P.cycPal P.cyclic.tagPeriod G)
    (hbare : ∀ i v, G.ports i = Sum.inl v → G.left v = [])
    (hterm : G.terminalTag P.cyclic.tag_period_positive = fun _ => ⟨0, P.cyclic.tag_period_positive⟩)
    (hz : ∀ v, ∃ u, gadgetWeight G v u ≠ 0) (ld : P.cycPal.leftOrder ∣ P.cyclic.tagPeriod)
    (rd : P.cycPal.rightOrder ∣ P.cyclic.tagPeriod) {N : ℕ} (hN : 0 < N) (hNt : 2 ^ P.t ∣ N)
    (h3 : Nat.Coprime 3 N) :
    ∃ (SM : SeedMap (ShoreVertices G.graph.val)) (vcp : ShoreVertices G.graph.val → VCoupon),
      StateInv (kitOf s (Cert.layOf s) A (Cert.rolesOf s)) (List.range (Cert.rolesOf s).letters.length)
        (decsOf (Cert.rolesOf s)) PM
        (SM.state (entKitOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s) (Cert.cpnRolesOf s)) vcp) ∧
      (SM.state (entKitOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s) (Cert.cpnRolesOf s))
        vcp).MarksOnce ∧
      ∃ (g : ℕ → ℕ → cycField N) (κ C : ℂ), κ ≠ 0 ∧ C ≠ 0 ∧
        (∀ u u' : Fin P.n, ι ((G.toLocal ld rd).tensor ![Sum.inl u, Sum.inl u']) = κ * (g u.val u'.val : ℂ)) ∧
        ∀ x y : Fin 4 → Fin P.n,
          (SM.state (entKitOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s) (Cert.cpnRolesOf s)) vcp).value
            (kitOf s (Cert.layOf s) A (Cert.rolesOf s)) (σ x).val (σ y).val =
            C * ∏ i, ((cycTwist N (sortedLam i) (g (x i).val (y i).val) : cycField N) : ℂ) := by
  have hvT := evenValid_moreT_of_moreQ' hv
  have hKL := kitLaws_of_cert hvT hlits hex
  have laws := entKitOf_laws hv hlits hex
  have hEL := Cert.entLaws_of_moreT hvT hlits hex
  have hN' : 0 < (Cert.layOf s).N := laws.npos
  obtain ⟨hLdeg, hRdeg⟩ := neutral_degrees hvan hm hGe G hconn hbare hterm hz
  obtain ⟨SM, hGood, hhL, hhR, hshore, hp₁, hp₂, hsel, hsum⟩ := hmaps G hconn hLdeg hRdeg
  have hhalf : ∀ v, 2 * SM.half v = gadgetDegree G v := by
    rintro (v | v)
    · exact hhL v
    · exact hhR v
  obtain ⟨vr, Cv, hvr, hvrg, hCv, hval⟩ :=
    seed_vertexCoupons hv hlits hex hm ι hZ hdd G hbare hterm hz SM.half hhalf SM.half_pos
  let EK := entKitOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s) (Cert.cpnRolesOf s)
  let vcp : ShoreVertices G.graph.val → VCoupon := fun v =>
    vcpOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s) d v.isRight (vr v)
  have hV : ∀ v, (vcp v).Law EK (SM.shore v) := fun v => by
    rw [hshore v]
    exact vcpOf_law hv hlits hex (hvr v)
  have hg : ∀ v, ChainGrades EK.N (SM.gr EK vcp v) (SM.half v) := by
    intro v
    have h := chainGrades_gradeOf hN' (SM.half_pos v)
    rw [← hvrg v] at h
    exact h
  have hd' : d = cycData w.couponExponent w.period w.t w.n w.cExp w.moments := by
    simp only [cycOf, Option.some.injEq] at hdd
    exact hdd.symm
  have hdn : d.2.2.1 = P.n := by rw [hd']; exact hm.2.2.1.symm
  have hsc := SM.seedConst_ne_zero EK vcp (fun v => vcpOf_const hv hlits hex (hvr v))
    (left_ne_zero_of_mul_eq_one hEL.einv) hKL.q_ne
  obtain ⟨K, hK⟩ : ∃ K : ℂ, K = (∏ v, Cv v) * (ι P.cyclic.root)⁻¹ ^ G.graph.val.edges.length := ⟨_, rfl⟩
  have hK0 : K ≠ 0 := by
    rw [hK]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun v _ => hCv v)
      (pow_ne_zero _ (inv_ne_zero ((map_ne_zero ι).2 P.cyclic.rootNonzero)))
  -- the slot `Z` is a `2^t`-th root of unity, and the edge and the patterns take the values zero or powers of `Z`
  have hZt : (evenAug s (Cert.layOf s)).mat A (Cert.entRolesOf s).zslot 0 0 ^ 2 ^ P.t = 1 := by
    have h := hZ 1 (2 ^ P.t) (by rw [map_one, (Cert.zetaTwo_primitive P.t).pow_eq_one])
    rw [map_one] at h
    exact h.symm
  have hZN : ∀ k, ((evenAug s (Cert.layOf s)).mat A (Cert.entRolesOf s).zslot 0 0 ^ k) ^ N = 1 := by
    obtain ⟨m, hm'⟩ := hNt
    intro k
    rw [← pow_mul, mul_comm, pow_mul, hm', pow_mul, hZt, one_pow, one_pow]
  have hψ : ∀ (p : Pat) (u : ℕ), patVal ((evenAug s (Cert.layOf s)).mat A (Cert.entRolesOf s).zslot 0 0) p u = 0 ∨
      patVal ((evenAug s (Cert.layOf s)).mat A (Cert.entRolesOf s).zslot 0 0) p u ^ N = 1 := by
    intro p u
    unfold patVal
    cases p.getD u none with
    | none => exact Or.inl rfl
    | some e => exact Or.inr (hZN e)
  have hB : ∀ u u' : Fin P.n, cycBlock P ι u u' = 0 ∨ cycBlock P ι u u' ^ N = 1 := by
    intro u u'
    right
    have e : P.cyclic.field.complexEmbedding (P.cyclic.embed (P.C u u')) =
        zetaTwo P.t ^ ((w.cExp.getD u.val []).getD u'.val 0) := by
      change P.cycPres.field.complexEmbedding (P.cyclic.embed _) = _
      rw [cyc_embed, hm.2.2.2.2.2.2.2.2.2.2.2.1]
    show ι (P.cyclic.embed (P.C u u')) ^ N = 1
    rw [hZ _ _ e]
    exact hZN _
  -- the colour sums as readings of a table with values in `ℚ(ζ_N)`
  let ψ : ShoreVertices G.graph.val → ℕ → ℂ := fun v u =>
    patVal ((evenAug s (Cert.layOf s)).mat A (Cert.entRolesOf s).zslot 0 0)
      ((Cert.shorePairs d v.isRight).getD (vr v).2.2.2.2.2 (0, [])).2 u
  obtain ⟨g, hgt⟩ := SM.exists_cycTable hN (cycBlock P ι) ψ hB fun v u => hψ _ u
  have hg1 : ∀ u u' : ℕ, (g u u' : ℂ) = SM.mapSum (cycBlock P ι) ψ u u' := by
    intro u u'
    have h := hgt 1 (Nat.coprime_one_left N) one_pos u u'
    have eB : (cycBlock P ι).map (· ^ 1) = cycBlock P ι := by
      ext u u'
      simp only [Matrix.map_apply, pow_one]
    have eF : (fun v x => ψ v x ^ 1) = ψ := by
      funext v x
      exact pow_one _
    rw [cycTwist_one, AlgHom.id_apply, eB, eF] at h
    exact h
  refine ⟨SM, vcp, SM.stateInv EK vcp hGood laws (fun v => by rw [hshore v]; exact vcpOf_dec hv hex (hvr v)) _
      hcp.1 (fun v => by rw [hshore v]; exact hcp.2.1 _ _ (hvr v)) hcp.2.2 hg (hsel _ EK vcp),
    SM.marksOnce_state EK vcp hGood, g, K, SM.seedConst EK vcp, hK0, hsc, fun u u' => ?_, fun x y => ?_⟩
  · rw [hg1, hK]
    exact gadget_table_eq ι G SM hp₁ hp₂ (fun Bq Fv a b => hsum Bq Fv a b) Cv ψ hval ld rd u u'
  have hco : SM.mapSum (kitOf s (Cert.layOf s) A (Cert.rolesOf s)).H (fun v => (vcp v).field) (σ x).val (σ y).val =
      ∏ i : Fin 4, SM.mapSum ((cycBlock P ι).map (· ^ sortedWeight i))
        (fun v u => patVal ((evenAug s (Cert.layOf s)).mat A (Cert.entRolesOf s).zslot 0 0)
          ((Cert.shorePairs d v.isRight).getD (vr v).2.2.2.2.2 (0, [])).2 u ^ sortedWeight i) (x i).val (y i).val :=
    seed_mapSum_coords SM ι hH hdn σ hσ (fun v => v.isRight) vr x y
  rw [SM.value_state EK vcp hGood laws hKL.mate hV hg hKL.hadamard, hco]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (hgt _ (sortedLam_coprime h3 i) (sortedLam_pos i) _ _).symm

/-- **The seed of the open reduction at a given embedding** (Theorem 42.1, the containment): the statement of
`seed_reduction_law` at an embedding that sends every element read as `ζ^j` to the `j`-th power of the entry of the
certificate that stands for `ζ`. -/
theorem seed_reduction_at {c : SheetCode} {s : Shape} {w : PrimCert} {d : CycCode}
    (hb : branchOf c = .sortedEven) (hdn : Denotes c (.sorted F B))
    (hS : (SymPlGH.Assembly.EdgeProblem.sorted F B).IsSheet)
    (hw : primaryCertFull c w = true) (hdd : cycOf c w = some d) (hv : Cert.evenValid Cert.moreQ c (some d) s = true)
    (P : PrimaryData F B) (hm : CertMatches w P) (hmaps : SeedMapsAt) {A : ℕ → FM} {L : List ℝ}
    (hlits : (evenAug s (Cert.layOf s)).Lits L A) (hex : (evenAug s (Cert.layOf s)).Extra A)
    (PM : SymPlGH.Decision.Even.PlaneMaps (Cert.rolesOf s).dim ℂ) (hcp : CouponsPlane s A d PM)
    (Inv : ∀ {D : Type} [Fintype D] [DecidableEq D], OState D → Prop)
    (hInv : ∀ {D : Type} [Fintype D] [DecidableEq D] (st : OState D),
      StateInv (kitOf s (Cert.layOf s) A (Cert.rolesOf s)) (List.range (Cert.rolesOf s).letters.length)
        (decsOf (Cert.rolesOf s)) PM st → st.MarksOnce → st.RootsFirst → Supply st.ltr → Inv st)
    {k : ℕ} (hk : P.n = k) (σ : (Fin 4 → Fin k) ≃ Fin (Cert.layOf s).P)
    (hσ : ∀ a i, ((σ.symm a) i).val = Cert.digit k a.val i) (e : (Cert.cycAt P hk).2.2.2.field.K →+* ℂ)
    (hZ : ∀ (a : (Cert.cycAt P hk).2.2.2.field.K) (j : ℕ),
        (Cert.cycAt P hk).2.2.2.field.complexEmbedding a = zetaTwo P.t ^ j →
          e a = (evenAug s (Cert.layOf s)).mat A (Cert.entRolesOf s).zslot 0 0 ^ j) :
      ∀ f ∈ (Cert.cycAt P hk).2.2.2.leftNeutralTables,
      ∃ (g : Fin k × Fin k → cycField (Cert.cycAt P hk).2.2.2.tagPeriod) (κ : ℂ), κ ≠ 0 ∧
        (∀ z, e (f z) = κ * (g z : ℂ)) ∧ ∃ c₀ : ℂ, c₀ ≠ 0 ∧
        ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (sts : List (OState D)) (b : ℕ),
          (∀ st ∈ sts, Inv st) ∧ (∀ st ∈ sts, st.blacks.length = b) ∧
          zipL 4 (Matrix.of fun x y =>
            (sts.map fun st => st.value (kitOf s (Cert.layOf s) A (Cert.rolesOf s)) (σ x).val (σ y).val).sum) =
            c₀ • mixedReplica (Cert.cycAt P hk).2.2.2.tagPeriod sortedLam g := by
  have hNt := Cert.cycAt_tagPeriod P hk
  have h3 := Cert.coprime_three_cycAt P hk
  have hN := (Cert.cycAt P hk).2.2.2.tag_period_positive
  subst hk
  have hv' : Cert.evenValid Cert.moreQ c (cycOf c w) s = true := by rw [hdd]; exact hv
  have hzl := (Cert.entLaws_of_moreT (evenValid_moreT_of_moreQ' hv') hlits hex).zeta
  rw [← hm.2.2.1] at hzl
  have hH := hslot_of_twist hm hzl e (fun a k ha => hZ a k (by rw [congrArg zetaTwo hm.2.2.2.1]; exact ha))
  have hvan := vanishingOddMoments hb hdn hS P (leftClass_surj hdn hS hw P hm) (rightClass_surj hdn hS hw P hm)
  have hp : primaryCert c w = true := by
    simp only [primaryCertFull, Bool.and_eq_true] at hw
    exact hw.1
  have htw := gradeMod_eq_two_pow hm (primaryCert_twoPow hp)
  have hGe : 2 ∣ Nat.gcd P.D.gradeOrder (2 ^ P.t) := by
    rw [← gradeMod_eq hm, htw.2.1]
    exact dvd_pow_self 2 (by have := htw.1; omega)
  intro f hf
  change f ∈ P.cyclic.leftNeutralTables at hf
  obtain ⟨G, hconn, hbare, hterm, hfG⟩ := hf
  have e1 : ∀ (T : Matrix (Fin 4 → Fin P.n) (Fin 4 → Fin P.n) ℂ) z,
      zipL 4 T z = T (fun i => (z i).1) (fun i => (z i).2) := fun _ _ => rfl
  by_cases hz : ∃ v, ∀ u, gadgetWeight G v u = 0
  · -- a vertex of zero weight: the table is zero and the seed is empty
    obtain ⟨v₀, hv₀⟩ := hz
    refine ⟨0, 1, one_ne_zero, fun z => ?_, 1, one_ne_zero, Empty, inferInstance, inferInstance, [], 0,
      fun st hst => absurd hst List.not_mem_nil, fun st hst => absurd hst List.not_mem_nil, ?_⟩
    · rw [hfG, Pi.zero_apply, IntermediateField.coe_zero, mul_zero]
      exact (map_eq_zero_iff e e.injective).2 (gadget_tensor_eq_zero G _ _ hv₀ _ _)
    · rw [mixedReplica_zero (d := 4) (by norm_num) sortedLam, smul_zero]
      funext z
      rw [e1]
      simp only [Matrix.of_apply, List.map_nil, List.sum_nil, Pi.zero_apply]
  replace hz : ∀ v, ∃ u, gadgetWeight G v u ≠ 0 := fun v => by
    by_contra h
    exact hz ⟨v, fun u => by
      by_contra hu
      exact h ⟨u, hu⟩⟩
  obtain ⟨ld, rd, hfG'⟩ : ∃ (ld : P.cycPal.leftOrder ∣ P.cyclic.tagPeriod)
      (rd : P.cycPal.rightOrder ∣ P.cyclic.tagPeriod),
      f = fun p => (G.toLocal ld rd).tensor ![Sum.inl p.1, Sum.inl p.2] := ⟨_, _, hfG⟩
  obtain ⟨SM, vcp, hinv, hmo, g, κ, C, hκ, hC, htab, hval⟩ :=
    seed_state hv hlits hex hm hvan hGe hmaps PM hcp e hH hZ hdd σ hσ G hconn hbare hterm hz ld rd hN
      (by rw [hNt]; exact pow_dvd_pow 2 (Nat.le_succ _)) h3
  refine ⟨fun z => g z.1.val z.2.val, κ, hκ, fun z => ?_, C, hC, SM.D, inferInstance, inferInstance,
    [SM.state (entKitOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s) (Cert.cpnRolesOf s)) vcp],
    (SM.state (entKitOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s) (Cert.cpnRolesOf s))
      vcp).blacks.length, fun st hst => ?_, fun st hst => ?_, ?_⟩
  · rw [hfG']
    exact htab z.1 z.2
  · rw [List.mem_singleton] at hst
    subst hst
    exact hInv _ hinv hmo (SM.rootsFirst_state _ vcp) (SM.supply_ltr _ vcp)
  · rw [List.mem_singleton] at hst
    subst hst
    rfl
  · funext z
    rw [e1]
    simp only [Matrix.of_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Pi.smul_apply, smul_eq_mul, mixedReplica_apply]
    exact hval _ _

/-- **The seed of the open reduction** (Theorem 42.1, the containment): through one twisted embedding of the field of
the datum, which sends every element read as the power `ζ^j` of the root of unity of the datum to the `j`-th power of
the entry of the certificate that stands for that root, every neutral table of the cyclic datum is a nonzero multiple of
a table `g` with values in `ℚ(ζ_h)`, `h` the tag period, and a list of states with the invariant, all with one number of
black faces, reads on the replica colours of the marks a nonzero multiple of the mixed replica of `g` at the digit
exponents `(1,1,1,3)`. -/
theorem seed_reduction_law {c : SheetCode} {s : Shape} {w : PrimCert} {d : CycCode}
    (hb : branchOf c = .sortedEven) (hdn : Denotes c (.sorted F B))
    (hS : (SymPlGH.Assembly.EdgeProblem.sorted F B).IsSheet)
    (hw : primaryCertFull c w = true) (hdd : cycOf c w = some d) (hv : Cert.evenValid Cert.moreQ c (some d) s = true)
    (P : PrimaryData F B) (hm : CertMatches w P) (hmaps : SeedMapsAt) {A : ℕ → FM} {L : List ℝ}
    (hlits : (evenAug s (Cert.layOf s)).Lits L A) (hex : (evenAug s (Cert.layOf s)).Extra A)
    (PM : SymPlGH.Decision.Even.PlaneMaps (Cert.rolesOf s).dim ℂ) (hcp : CouponsPlane s A d PM)
    (Inv : ∀ {D : Type} [Fintype D] [DecidableEq D], OState D → Prop)
    (hInv : ∀ {D : Type} [Fintype D] [DecidableEq D] (st : OState D),
      StateInv (kitOf s (Cert.layOf s) A (Cert.rolesOf s)) (List.range (Cert.rolesOf s).letters.length)
        (decsOf (Cert.rolesOf s)) PM st → st.MarksOnce → st.RootsFirst → Supply st.ltr → Inv st)
    {k : ℕ} (hk : P.n = k) (σ : (Fin 4 → Fin k) ≃ Fin (Cert.layOf s).P)
    (hσ : ∀ a i, ((σ.symm a) i).val = Cert.digit k a.val i) :
    ∃ e : (Cert.cycAt P hk).2.2.2.field.K →+* ℂ,
      (∀ (a : (Cert.cycAt P hk).2.2.2.field.K) (j : ℕ),
        (Cert.cycAt P hk).2.2.2.field.complexEmbedding a = zetaTwo P.t ^ j →
          e a = (evenAug s (Cert.layOf s)).mat A (Cert.entRolesOf s).zslot 0 0 ^ j) ∧
      ∀ f ∈ (Cert.cycAt P hk).2.2.2.leftNeutralTables,
      ∃ (g : Fin k × Fin k → cycField (Cert.cycAt P hk).2.2.2.tagPeriod) (κ : ℂ), κ ≠ 0 ∧
        (∀ z, e (f z) = κ * (g z : ℂ)) ∧ ∃ c₀ : ℂ, c₀ ≠ 0 ∧
        ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (sts : List (OState D)) (b : ℕ),
          (∀ st ∈ sts, Inv st) ∧ (∀ st ∈ sts, st.blacks.length = b) ∧
          zipL 4 (Matrix.of fun x y =>
            (sts.map fun st => st.value (kitOf s (Cert.layOf s) A (Cert.rolesOf s)) (σ x).val (σ y).val).sum) =
            c₀ • mixedReplica (Cert.cycAt P hk).2.2.2.tagPeriod sortedLam g := by
  subst hk
  obtain ⟨ι, -, hZ⟩ := exists_twist hm (by rw [hdd]; exact hv) hlits hex
  exact ⟨ι, hZ, seed_reduction_at hb hdn hS hw hdd hv P hm hmaps hlits hex PM hcp Inv hInv rfl σ hσ ι hZ⟩

/-- **The seed of the open reduction** (Theorem 42.1, the containment): the statement of `seed_reduction_law`
without the law of the twisted embedding. -/
theorem seed_reduction {c : SheetCode} {s : Shape} {w : PrimCert} {d : CycCode}
    (hb : branchOf c = .sortedEven) (hdn : Denotes c (.sorted F B))
    (hS : (SymPlGH.Assembly.EdgeProblem.sorted F B).IsSheet)
    (hw : primaryCertFull c w = true) (hdd : cycOf c w = some d) (hv : Cert.evenValid Cert.moreQ c (some d) s = true)
    (P : PrimaryData F B) (hm : CertMatches w P) (hmaps : SeedMapsAt) {A : ℕ → FM} {L : List ℝ}
    (hlits : (evenAug s (Cert.layOf s)).Lits L A) (hex : (evenAug s (Cert.layOf s)).Extra A)
    (PM : SymPlGH.Decision.Even.PlaneMaps (Cert.rolesOf s).dim ℂ) (hcp : CouponsPlane s A d PM)
    (Inv : ∀ {D : Type} [Fintype D] [DecidableEq D], OState D → Prop)
    (hInv : ∀ {D : Type} [Fintype D] [DecidableEq D] (st : OState D),
      StateInv (kitOf s (Cert.layOf s) A (Cert.rolesOf s)) (List.range (Cert.rolesOf s).letters.length)
        (decsOf (Cert.rolesOf s)) PM st → st.MarksOnce → st.RootsFirst → Supply st.ltr → Inv st)
    {k : ℕ} (hk : P.n = k) (σ : (Fin 4 → Fin k) ≃ Fin (Cert.layOf s).P)
    (hσ : ∀ a i, ((σ.symm a) i).val = Cert.digit k a.val i) :
    ∃ e : (Cert.cycAt P hk).2.2.2.field.K →+* ℂ, ∀ f ∈ (Cert.cycAt P hk).2.2.2.leftNeutralTables,
      ∃ (g : Fin k × Fin k → cycField (Cert.cycAt P hk).2.2.2.tagPeriod) (κ : ℂ), κ ≠ 0 ∧
        (∀ z, e (f z) = κ * (g z : ℂ)) ∧ ∃ c₀ : ℂ, c₀ ≠ 0 ∧
        ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (sts : List (OState D)) (b : ℕ),
          (∀ st ∈ sts, Inv st) ∧ (∀ st ∈ sts, st.blacks.length = b) ∧
          zipL 4 (Matrix.of fun x y =>
            (sts.map fun st => st.value (kitOf s (Cert.layOf s) A (Cert.rolesOf s)) (σ x).val (σ y).val).sum) =
            c₀ • mixedReplica (Cert.cycAt P hk).2.2.2.tagPeriod sortedLam g :=
  (seed_reduction_law hb hdn hS hw hdd hv P hm hmaps hlits hex PM hcp Inv hInv hk σ hσ).imp fun _ h => h.2

end SymPlGH.Decision.Even.Open
