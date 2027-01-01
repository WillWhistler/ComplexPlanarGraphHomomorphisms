module

public import SymPlGH.Structure.Primary.FieldChainNetwork

/-!
# The value of the palette network of a planar edge gadget

Lemma 10.3, for two ports. A planar edge gadget whose vertices all meet an
edge and whose edges are connected through shared ends (`FieldGadget`), with the vertex laws
of the orientation residues on the odd factor (`FieldGadget.Signed`), is a field network
with a legal palette network (`gadgetPalette`). The moment `h` sits `o` times at the
midpoints of `L` and `o (2T - 1)` times at the conjugate midpoints. Over a split block
`K = A ⊗ C` with `A^o = 1` and `C^T = 1` its value at ports coloured `(b₀, y₀)`, `(b₁, y₁)` is
`c · Σ_x C(x, y₀) C(x, y₁)^S · sig_x(b₀, b₁)` (`gadgetPalette_tensor`), where `sig_x` is the
coloured signature of the gadget with `X_x(b, b') = Σ_a h(a, x)^o A(a, b) A(a, b')^(o-1)` on
the edges of `L` and `Y_x` on the conjugate edges.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Structure.Primary

open SymPlGH SymPlGH.TwoSorted PlanarHom
open scoped Classical BigOperators

/-- Powers of an `o`-th root of unity depend only on the exponent modulo `o`. -/
theorem pow_eq_of_modEq {M : Type} [Monoid M] {z : M} {o a b : ℕ} (hz : z ^ o = 1)
    (h : (a : ZMod o) = b) : z ^ a = z ^ b := by
  rw [pow_eq_pow_mod a hz, pow_eq_pow_mod b hz, (ZMod.natCast_eq_natCast_iff' a b o).mp h]

/-- An `o`-th root of unity raised to the CRT exponent equals its power at the first exponent. -/
theorem pow_crtExp_left {M : Type} [Monoid M] {z : M} {o T : ℕ} (hco : Nat.Coprime o T)
    (hz : z ^ o = 1) (a b : ℕ) : z ^ crtExp hco a b = z ^ a :=
  pow_eq_of_modEq hz (crtExp_left hco a b)

/-- A `T`-th root of unity raised to the CRT exponent equals its power at the second exponent. -/
theorem pow_crtExp_right {M : Type} [Monoid M] {z : M} {o T : ℕ} (hco : Nat.Coprime o T)
    (hz : z ^ T = 1) (a b : ℕ) : z ^ crtExp hco a b = z ^ b :=
  pow_eq_of_modEq hz (crtExp_right hco a b)

/-- A repeated mark has the multiplied grade. -/
theorem markGrade_replicate {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P) (c : ℕ)
    (md : Fin P.leftFields.length) :
    PlaneNetwork.markGrade R false (@List.replicate (Fin P.leftFields.length) c md) = c * R.left_grade md := by
  induction c with
  | zero => rw [zero_mul]; rfl
  | succ c ih =>
    change R.left_grade md + PlaneNetwork.markGrade R false (@List.replicate (Fin P.leftFields.length) c md) = _
    rw [ih]
    ring

/-- A repeated mark has the powered value. -/
theorem markValue_replicate {l r : ℕ} (P : Presentation l r) (c : ℕ)
    (md : Fin P.leftFields.length) (i : Fin l) :
    PlaneNetwork.markValue P false (@List.replicate (Fin P.leftFields.length) c md) (.inl i) =
      P.leftFields.get md i ^ c := by
  induction c with
  | zero => rw [pow_zero]; rfl
  | succ c ih =>
    change P.leftFields.get md i *
      PlaneNetwork.markValue P false (@List.replicate (Fin P.leftFields.length) c md) (.inl i) = _
    rw [ih, pow_succ, mul_comm]

/-- A planar edge gadget with conjugation marks whose vertices all meet an edge and whose edges
are connected through shared ends. -/
structure FieldGadget where
  C : Chain
  plane : TwoTerminal.PlanarEdgeGadget C.H
  incident : GadgetIncident C.H
  connected : GadgetConnected C.H

namespace FieldGadget

variable (G : FieldGadget)

/-- The field network of the gadget. -/
abbrev network : FieldNetwork 2 := gadgetNetwork G.C G.plane

/-- The vertex laws on the odd factor: the orientation residues `1, -1` of the half-edges
sum to zero modulo `o` at every inner vertex. -/
def Signed (o : ℕ) : Prop :=
  ∀ v : G.C.I, ∑ h ∈ Finset.univ.filter (fun h => G.network.halfEnd h = .inr v),
    ((gadgetSigma o G.C h : ℕ) : ZMod o) = 0

end FieldGadget

/-- The chain of `k + 1` steps as a field gadget. -/
def chainGadget (k : ℕ) : FieldGadget := ⟨chain k, chain_plane k, chain_incident k, chain_connected k⟩

/-- Every chain gadget is signed. -/
theorem chainGadget_signed (o : ℕ) [NeZero o] (k : ℕ) : (chainGadget k).Signed o :=
  chain_sigma_old k

/-- The number of copies of the moment at a midpoint: `o` for `L`, `o (2T - 1)` for its
conjugate. -/
def gadgetCount (o T : ℕ) (C : Chain) (μ : C.E) : ℕ := if C.conj μ then o * (2 * T - 1) else o

section Palette

variable {q : ℕ} (P : Presentation q q) (R : ResiduePalette P) {o T : ℕ} [NeZero o] [NeZero T]
  (hco : Nat.Coprime o T) (hleft : R.leftOrder ∣ o * T) (hright : R.rightOrder ∣ o * T)
  (md : Fin P.leftFields.length) (G : FieldGadget) (signed : G.Signed o)

/-- The marks of the gadget. -/
def gadgetMark (C : Chain) (μ : C.E) : List (Fin P.leftFields.length) :=
  List.replicate (gadgetCount o T C μ) md

include hco hleft hright signed in
/-- The gadget network has a legal flow. -/
theorem gadget_exists_flow :
    ∃ f : G.C.E × Bool → ZMod T,
      (G.network.linkNetwork P (fun h => crtExp hco (gadgetSigma o G.C h) (f h).val)
        (fun _ => (crtExp hco 0 1, crtExp hco 0 (T - 1))) (gadgetMark P md (o := o) (T := T) G.C)).Legal R ∧
      ∑ h ∈ Finset.univ.filter (fun h => G.network.halfEnd h = .inl 0), f h = 1 ∧
      ∀ v : G.C.I, ∑ h ∈ Finset.univ.filter (fun h => G.network.halfEnd h = .inr v), f h = 0 := by
  refine G.network.exists_legal_flow P R hco hleft hright (gadgetSigma o G.C)
    (gadgetMark P md (o := o) (T := T) G.C)
    (fun v => by
      simpa using (zmod_sum_cast_of_dvd _ _ 0 (Nat.gcd_dvd_left o R.rightOrder) (by simpa using signed v)))
    (fun μ => zmod_eq_sum_cast_of_dvd _ _ _ (Nat.gcd_dvd_left _ _) ?_)
    (gadgetNetwork_connected _ _ G.connected)
    (gadgetNetwork_incident _ _ G.incident) 0 1 (by decide)
  rw [gadgetMark, markGrade_replicate, gadgetNetwork_mid_filter, Finset.sum_pair (by simp)]
  rw [gadgetSigma_cast, gadgetSigma_cast]
  have zero : ((gadgetCount o T G.C μ : ℕ) : ZMod o) = 0 := by
    unfold gadgetCount
    split_ifs <;> simp
  push_cast
  rw [zero, zero_mul]
  cases G.C.conj μ <;> simp

/-- The flow of the gadget. -/
def gadgetFlow : G.C.E × Bool → ZMod T :=
  Classical.choose (gadget_exists_flow P R hco hleft hright md G signed)

/-- **The palette network of a field gadget.** -/
abbrev gadgetPalette : PlaneNetwork P 2 :=
  G.network.linkNetwork P
    (fun h => crtExp hco (gadgetSigma o G.C h) (gadgetFlow P R hco hleft hright md G signed h).val)
    (fun _ => (crtExp hco 0 1, crtExp hco 0 (T - 1))) (gadgetMark P md (o := o) (T := T) G.C)

/-- The gadget palette satisfies the residue law. -/
theorem gadgetPalette_legal : (gadgetPalette P R hco hleft hright md G signed).Legal R :=
  (Classical.choose_spec (gadget_exists_flow P R hco hleft hright md G signed)).1

/-- The gadget flow has total one at the first terminal. -/
theorem gadgetFlow_first :
    ∑ h ∈ Finset.univ.filter (fun h => G.network.halfEnd h = .inl 0),
      gadgetFlow P R hco hleft hright md G signed h = 1 :=
  (Classical.choose_spec (gadget_exists_flow P R hco hleft hright md G signed)).2.1

/-- The gadget flow has total zero at old vertices. -/
theorem gadgetFlow_old (v : G.C.I) :
    ∑ h ∈ Finset.univ.filter (fun h => G.network.halfEnd h = .inr v),
      gadgetFlow P R hco hleft hright md G signed h = 0 :=
  (Classical.choose_spec (gadget_exists_flow P R hco hleft hright md G signed)).2.2 v

end Palette

/-- The operator of a midpoint at the two-power label `x0`:
`b, b' ↦ Σ_a w(a, x0) A(a, b)^s A(a, b')^s'`. -/
def midOperator {K : Type} [Field K] {m n' q : ℕ} (A : Fin m → Fin m → K) (row : Fin q ≃ Fin m × Fin n')
    (w : Fin q → K) (x0 : Fin n') (s s' : ℕ) : Matrix (Fin m) (Fin m) K :=
  fun b b' => ∑ a, w (row.symm (a, x0)) * (A a b ^ s * A a b' ^ s')

/-- Old gadget vertices read the extended colouring. -/
theorem oldFirst_gadgetOld {m n' q : ℕ} {V : Type} (col : Fin q ≃ Fin m × Fin n')
    (xp : Fin 2 → Fin q) (b : V → Fin m) (u : Bool ⊕ V) :
    oldFirst col xp b (gadgetOld u) = TwoTerminal.extend (col (xp 0)).1 (col (xp 1)).1 b u := by
  rcases u with (_ | _) | v <;> rfl

/-- The operators on the edges of a gadget: `X` on the edges of `L`, `Y` on the conjugate edges. -/
def edgeOperators {K : Type} {m' : ℕ} (C : Chain) (X Y : Matrix (Fin m') (Fin m') K) (e : C.E) :
    Matrix (Fin m') (Fin m') K :=
  if C.conj e then Y else X

section Tensor

variable {q m n' : ℕ} (P : Presentation q q) (R : ResiduePalette P) {o T : ℕ} [NeZero o] [NeZero T]
  (hco : Nat.Coprime o T) (hleft : R.leftOrder ∣ o * T) (hright : R.rightOrder ∣ o * T)
  (md : Fin P.leftFields.length) (G : FieldGadget) (signed : G.Signed o)
  (A : Fin m → Fin m → P.field.K) (C : Fin n' → Fin n' → P.field.K) (row col : Fin q ≃ Fin m × Fin n')

/-- The residue of the last port. -/
def gadgetLastResidue : ℕ :=
  ∑ h ∈ Finset.univ.filter (fun h => G.network.halfEnd h = .inl 1),
    (gadgetFlow P R hco hleft hright md G signed h).val

/-- The operator `L` at the two-power label `x0`. -/
abbrev fieldOperator (x0 : Fin n') : Matrix (Fin m) (Fin m) P.field.K :=
  midOperator A row (fun i => P.leftFields.get md i ^ o) x0 1 (o - 1)

/-- The conjugate operator at the two-power label `x0`. -/
abbrev conjOperator (x0 : Fin n') : Matrix (Fin m) (Fin m) P.field.K :=
  midOperator A row (fun i => P.leftFields.get md i ^ (o * (2 * T - 1))) x0 (o - 1) 1

/-- **The value of the palette network of a field gadget** at column colours of its two ports. -/
theorem gadgetPalette_tensor
    (split : ∀ i j, P.block i j = A (row i).1 (col j).1 * C (row i).2 (col j).2)
    (Aroot : ∀ a b, A a b ^ o = 1) (Croot : ∀ x y, C x y ^ T = 1)
    (orth : ∀ x x', ∑ y, C x y * C x' y ^ (T - 1) = if x = x' then (n' : P.field.K) else 0)
    (xp : Fin 2 → Fin q) :
    (gadgetPalette P R hco hleft hright md G signed).tensor (fun i => .inr (xp i)) =
      ((m : P.field.K) * n') ^ Fintype.card G.network.InnerLink *
        (n' : P.field.K) ^ Fintype.card G.C.I *
        ∑ x0 : Fin n', (C x0 (col (xp 0)).2 * C x0 (col (xp 1)).2 ^ gadgetLastResidue P R hco hleft hright md G signed) *
          TwoTerminal.coloredSignature G.C.H
            (edgeOperators G.C (fieldOperator P md (o := o) A row x0) (conjOperator P md (o := o) (T := T) A row x0))
            (fun _ => 1) (col (xp 0)).1 (col (xp 1)).1 := by
  let f := gadgetFlow P R hco hleft hright md G signed
  let σ := gadgetSigma o G.C
  let τ : G.C.E × Bool → ℕ := fun h => (f h).val
  let bexp : G.C.E × Bool → ℕ := fun h => crtExp hco (σ h) (f h).val
  let α : G.network.InnerLink → ℕ := fun _ => crtExp hco 0 1
  let β : G.network.InnerLink → ℕ := fun _ => crtExp hco 0 (T - 1)
  let W : G.C.E → Fin q → P.field.K := fun μ i =>
    PlaneNetwork.markValue P false (gadgetMark P md (o := o) (T := T) G.C μ) (.inl i)
  have toLink : (gadgetPalette P R hco hleft hright md G signed).tensor (fun i => .inr (xp i)) =
      linkValue A C row col G.network.mid G.network.halfEnd G.network.linkSrcMid G.network.linkDstMid bexp α β W xp := by
    rw [FieldNetwork.linkNetwork_tensor]
    simp only [linkValue, splitBlock, split]
    rfl
  have orthLink : ∀ ℓ x x', ∑ y, C x y ^ α ℓ * C x' y ^ β ℓ = if x = x' then (n' : P.field.K) else 0 := by
    intro ℓ x x'
    simp only [α, β, pow_crtExp_right hco (Croot _ _), pow_one]
    exact orth x x'
  have private_ : ∀ v x y', ∏ h ∈ Finset.univ.filter (fun h => G.network.halfEnd h = .inr v), C x y' ^ τ h = 1 := by
    intro v x y'
    rw [Finset.prod_pow_eq_pow_sum, pow_eq_of_modEq (Croot x y') (b := 0) ?_, pow_zero]
    push_cast [τ, ZMod.natCast_zmod_val]
    exact gadgetFlow_old P R hco hleft hright md G signed v
  obtain ⟨μ0⟩ : Nonempty G.C.E := by
    obtain ⟨p, _⟩ := G.incident (.inl false)
    exact ⟨p.1⟩
  rw [toLink, linkValue_eq A C row col G.network.mid G.network.halfEnd G.network.linkSrcMid G.network.linkDstMid bexp α β W xp σ τ
    (fun h a b => pow_crtExp_left hco (Aroot a b) _ _) (fun h x y => pow_crtExp_right hco (Croot x y) _ _)
    (fun ℓ a b => by simp only [α, pow_crtExp_left hco (Aroot a b), pow_zero])
    (fun ℓ a b => by simp only [β, pow_crtExp_left hco (Aroot a b), pow_zero]) orthLink
    (G.network.midpoints_linked (gadgetNetwork_connected _ _ G.connected)) μ0 private_]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun x0 _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  · rw [Fin.prod_univ_two, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [pow_eq_of_modEq (Croot _ _) (b := 1), pow_one]
    push_cast [τ, ZMod.natCast_zmod_val]
    exact gadgetFlow_first P R hco hleft hright md G signed
  · unfold TwoTerminal.coloredSignature
    simp only [Finset.prod_const_one, one_mul]
    refine Finset.sum_congr (by ext; simp) fun b _ => Finset.prod_congr rfl fun μ _ => ?_
    simp only [filter_fst_eq_pair]
    rw [Finset.sum_congr rfl fun a' _ => by rw [Finset.prod_pair (by simp)]]
    have hf : G.network.halfEnd (μ, false) = gadgetOld (G.C.H.src μ) :=
      gadgetNetwork_halfEnd G.C G.plane (μ, false)
    have ht : G.network.halfEnd (μ, true) = gadgetOld (G.C.H.dst μ) :=
      gadgetNetwork_halfEnd G.C G.plane (μ, true)
    rw [hf, ht, oldFirst_gadgetOld, oldFirst_gadgetOld]
    simp only [W, gadgetMark]
    simp only [markValue_replicate]
    simp only [σ, gadgetSigma, gadgetCount, edgeOperators]
    cases G.C.conj μ <;> simp [midOperator]

end Tensor

end SymPlGH.Structure.Primary
