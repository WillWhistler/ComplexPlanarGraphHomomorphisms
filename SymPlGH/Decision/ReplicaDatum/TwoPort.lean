module

public import SymPlGH.Decision.ReplicaDatum.Statement
public import SymPlGH.Decision.ReplicaDatum.Gadget
public import SymPlGH.Problem.TwoSorted.TwoSortedStripTerminalMarks
public import SymPlGH.Problem.Marked.MarkedBinaryPower
public import SymPlGH.FiniteType.Neutral
public import SymPlGH.Decision.ReplicaPass
public import SymPlGH.Decision.Arithmetic.CyclotomicTorsion

/-!
# The two-port tables of a synchronized replica of a cyclic datum

Lemma 41.2, the synchronised power (every new diagram comes from an old one with the same incidences, since
the sum over internal tuples separates into `d` sums and each embedding preserves sums and products), and
Section 42, the replica of a cyclic datum (at finite type every such native span in the replica passes the
linear test of Theorem 41.3, since each contributing original diagram has a table in the entry field up to
scale and has torsion ratios by parallel powers at the two bare terminals).

* `ReplicaOver D₀ D d hq`: `D` is a synchronized replica of degree `d` of `D₀`, with `q = q₀ ^ d` colours: a
  field map keeping the complex reading, along which the block and every field of `D` are the replicas of the
  block and of an original field of `D₀` with the same grade; `ReplicaOver.ofReplica` for the replica of
  Section 42 (`FramedProductData.replica`).
* `ReplicaOver.exists_origin`: every gadget of `D` has an original gadget of `D₀`, and its complex tensor is the
  product over the coordinates of the complex tensor of the original (`tensor_originGadget`);
  `ReplicaOver.twoPort_replica`: at replica colours a two-port tensor of `D` is the replica of a two-port table of
  `D₀`.
* `tensor_mem_cyclotomicClosure`: at a block of `N`-th roots of unity and fields of `N`-th power one or zero, every
  gadget tensor is read in `ℚ(ζ_N)`; `terminalMarkProduct_zeroOrRoot`: the product of the exposed marks is zero
  or has `N`-th power one.
* `hasTorsionRatios_strip`: at FRT, a two-port tensor with its exposed marks deleted has torsion ratios, by
  parallel powers at the two bare terminals (`exists_tensor_power`): the stripped powers have finitely many rays
  (`finiteRawType_iff_local`), and the `N`-th powers of the powers are read from them through the homogeneous map
  of `N`-th powers on the support.
* `twoPortNative D₀`: the complex two-port tables of `D₀` up to nonzero scalars; `twoPortNative_flat`: at FRT, with
  the block and the fields of `D₀` in `μ_N ∪ {0}` and `N` even, they are flat at `N` (`flat_of_cyclotomicClosure`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.ReplicaDatum

open SymPlGH.TwoSorted SymPlGH SymPlGH.Decision.Arithmetic SymPlGH.Decision.Replica
open scoped BigOperators

/-! ### Synchronized replicas -/

section Over

variable {q₀ q : ℕ} {Po : Presentation q₀ q₀} {Ro : ResiduePalette Po} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}

/-- **A synchronized replica of degree `d` over `q₀` colours** (Section 41): a field map keeping the
complex reading, along which the block of `D` is the replica of the block of `D₀`, and every field of `D` is the
replica of an original field of `D₀` of the same grade, with the same residue orders. -/
structure ReplicaOver (D₀ : FramedProductData Po Ro) (D : FramedProductData P₀ R₀) (d : ℕ)
    (hq : q₀ ^ d = q) where
  φ : D₀.presentation.field.K →+* D.presentation.field.K
  read : ∀ z, D.presentation.field.complexEmbedding (φ z) = D₀.presentation.field.complexEmbedding z
  block : ∀ x y, D.presentation.block x y =
    ∏ i, φ (D₀.presentation.block (digits q₀ d (Fin.cast hq.symm x) i) (digits q₀ d (Fin.cast hq.symm y) i))
  σL : Fin D.presentation.leftFields.length → Fin D₀.presentation.leftFields.length
  σR : Fin D.presentation.rightFields.length → Fin D₀.presentation.rightFields.length
  fieldL : ∀ μ x, D.presentation.leftFields.get μ x =
    ∏ i, φ (D₀.presentation.leftFields.get (σL μ) (digits q₀ d (Fin.cast hq.symm x) i))
  fieldR : ∀ μ y, D.presentation.rightFields.get μ y =
    ∏ i, φ (D₀.presentation.rightFields.get (σR μ) (digits q₀ d (Fin.cast hq.symm y) i))
  orderL : D.residuePalette.leftOrder = D₀.residuePalette.leftOrder
  orderR : D.residuePalette.rightOrder = D₀.residuePalette.rightOrder
  gradeL : ∀ μ, D₀.residuePalette.left_grade (σL μ) = D.residuePalette.left_grade μ
  gradeR : ∀ μ, D₀.residuePalette.right_grade (σR μ) = D.residuePalette.right_grade μ

/-- The colour of coordinate `i` of a replica colour. -/
def repCoord {d : ℕ} (hq : q₀ ^ d = q) (i : Fin d) : Fin q ⊕ Fin q → Fin q₀ ⊕ Fin q₀ :=
  Sum.map (fun x => digits q₀ d (Fin.cast hq.symm x) i) (fun y => digits q₀ d (Fin.cast hq.symm y) i)

/-- **Every gadget of the replica has an original** (Lemma 41.2: every new diagram comes from an old
one with the same incidences): its complex tensor is the product over the coordinates of the complex tensor of
the original. -/
theorem ReplicaOver.exists_origin {D₀ : FramedProductData Po Ro} {D : FramedProductData P₀ R₀} {d : ℕ}
    {hq : q₀ ^ d = q} (rep : ReplicaOver D₀ D d hq) (hd : 0 < d) {n : ℕ} {word : Fin n → Bool}
    (H : ResidueBoundaryGadget D.residuePalette word) :
    ∃ G : ResidueBoundaryGadget D₀.residuePalette word, ∀ c : Fin n → Fin q ⊕ Fin q,
      D.presentation.field.complexEmbedding (H.tensor c) =
        ∏ i, D₀.presentation.field.complexEmbedding (G.tensor (repCoord hq i ∘ c)) := by
  subst hq
  refine ⟨originGadget rep.σL rep.σR rep.orderL rep.orderR rep.gradeL rep.gradeR H, fun c => ?_⟩
  rw [tensor_originGadget rep.φ hd rep.block rep.σL rep.σR rep.fieldL rep.fieldR rep.orderL rep.orderR
    rep.gradeL rep.gradeR H]
  unfold repTensor
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => rep.read _

/-- **A two-port tensor of the replica at replica colours** is the replica of a two-port table of the original:
the complex tensor of the original gadget at the coordinates. -/
theorem ReplicaOver.twoPort_replica {D₀ : FramedProductData Po Ro} {D : FramedProductData P₀ R₀} {d : ℕ}
    {hq : q₀ ^ d = q} (rep : ReplicaOver D₀ D d hq) (hd : 0 < d) {word : Fin 2 → Bool}
    (H : ResidueBoundaryGadget D.residuePalette word) :
    ∃ G : ResidueBoundaryGadget D₀.residuePalette word, ∀ X Y : Fin d → Fin q₀,
      D.presentation.field.complexEmbedding
          (H.tensor ![.inl (Fin.cast hq (finFunctionFinEquiv X)), .inl (Fin.cast hq (finFunctionFinEquiv Y))]) =
        ∏ i, D₀.presentation.field.complexEmbedding (G.tensor ![.inl (X i), .inl (Y i)]) := by
  obtain ⟨G, hG⟩ := rep.exists_origin hd H
  refine ⟨G, fun X Y => ?_⟩
  rw [hG]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 2
  funext j
  fin_cases j <;> simp [repCoord, digits]

end Over

section OfReplica

variable {q₀ : ℕ} {Po : Presentation q₀ q₀} {Ro : ResiduePalette Po}

end OfReplica

/-! ### Tensors in the cyclotomic field and exposed marks -/

section Roots

/-- The numbers that are zero or have `N`-th power one are closed under products. -/
theorem zeroOrRoot_mul {K : Type*} [CommMonoidWithZero K] {N : ℕ} {a b : K} (ha : a = 0 ∨ a ^ N = 1)
    (hb : b = 0 ∨ b ^ N = 1) : a * b = 0 ∨ (a * b) ^ N = 1 := by
  rcases ha with ha | ha
  · left
    rw [ha, zero_mul]
  rcases hb with hb | hb
  · left
    rw [hb, mul_zero]
  right
  rw [mul_pow, ha, hb, one_mul]

/-- A product of fields that are zero or have `N`-th power one is zero or has `N`-th power one. -/
theorem gradedProductTable_zeroOrRoot {α K : Type*} [Field K] {N : ℕ} {fields : List (α → K)}
    (h : ∀ (m : Fin fields.length) x, fields.get m x = 0 ∨ fields.get m x ^ N = 1)
    (word : List (Fin fields.length)) (x : α) :
    gradedProductTable fields word x = 0 ∨ gradedProductTable fields word x ^ N = 1 := by
  rw [gradedProductTable_apply]
  refine List.prod_induction (fun z => z = 0 ∨ z ^ N = 1) (fun a b ha hb => zeroOrRoot_mul ha hb)
    (Or.inr (one_pow N)) ?_
  intro z hz
  obtain ⟨m, -, rfl⟩ := List.mem_map.1 hz
  exact h m x

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin n → Bool}

/-- **The product of the exposed marks** is zero or has `N`-th power one, at fields of `N`-th power one or
zero. -/
theorem terminalMarkProduct_zeroOrRoot {N : ℕ}
    (hL : ∀ (m : Fin P.leftFields.length) x, P.leftFields.get m x = 0 ∨ P.leftFields.get m x ^ N = 1)
    (hR : ∀ (m : Fin P.rightFields.length) y, P.rightFields.get m y = 0 ∨ P.rightFields.get m y ^ N = 1)
    (G : ResidueBoundaryGadget R word) (c : Fin n → Fin l ⊕ Fin r) :
    G.terminalMarkProduct c = 0 ∨ G.terminalMarkProduct c ^ N = 1 := by
  have e : G.terminalMarkProduct c = ∏ i, (match G.ports i, c i with
      | .inl v, .inl x => gradedProductTable P.leftFields (G.input.leftMarks v) x
      | .inr v, .inr y => gradedProductTable P.rightFields (G.input.rightMarks v) y
      | _, _ => 1) := rfl
  rw [e]
  refine Finset.prod_induction _ (fun z => z = 0 ∨ z ^ N = 1) (fun a b ha hb => zeroOrRoot_mul ha hb)
    (Or.inr (one_pow N)) fun i _ => ?_
  split
  · exact gradedProductTable_zeroOrRoot hL _ _
  · exact gradedProductTable_zeroOrRoot hR _ _
  · exact Or.inr (one_pow N)

/-- **Every gadget tensor is read in `ℚ(ζ_N)`** at a block of `N`-th roots of unity and fields of `N`-th power
one or zero: it is a sum of products of entries, field values and pin indicators. -/
theorem tensor_mem_cyclotomicClosure {N : ℕ} (hE : ∀ x y, P.block x y ^ N = 1)
    (hL : ∀ (m : Fin P.leftFields.length) x, P.leftFields.get m x = 0 ∨ P.leftFields.get m x ^ N = 1)
    (hR : ∀ (m : Fin P.rightFields.length) y, P.rightFields.get m y = 0 ∨ P.rightFields.get m y ^ N = 1)
    (G : ResidueBoundaryGadget R word) (c : Fin n → Fin l ⊕ Fin r) :
    P.field.complexEmbedding (G.tensor c) ∈ cyclotomicClosure N := by
  have root : ∀ z : P.field.K, z = 0 ∨ z ^ N = 1 → P.field.complexEmbedding z ∈ cyclotomicClosure N := by
    rintro z (rfl | hz)
    · rw [map_zero]
      exact zero_mem _
    · exact Subfield.subset_closure (show P.field.complexEmbedding z ^ N = 1 by rw [← map_pow, hz, map_one])
  have pin : ∀ {X : Type} [DecidableEq X] (p : Option X) (x : X),
      (pinIndicator p x : P.field.K) = 0 ∨ (pinIndicator p x : P.field.K) ^ N = 1 := by
    intro X _ p x
    unfold pinIndicator
    split
    · exact Or.inr (one_pow N)
    · split_ifs
      · exact Or.inr (one_pow N)
      · exact Or.inl rfl
  rw [G.tensor_eq_weightedRead]
  unfold ResidueBoundaryGadget.weightedRead
  split_ifs
  · rw [map_weightedBaseValue]
    unfold GraphCode.weightedBaseValue
    refine Subfield.sum_mem _ fun la _ => Subfield.sum_mem _ fun ra _ => ?_
    refine Subfield.mul_mem _ (Subfield.mul_mem _ ?_ ?_) ?_
    · exact Subfield.prod_mem _ fun e _ => root _ (Or.inr (hE _ _))
    · exact Subfield.prod_mem _ fun v _ => root _ (zeroOrRoot_mul (gradedProductTable_zeroOrRoot hL _ _) (pin _ _))
    · exact Subfield.prod_mem _ fun v _ => root _ (zeroOrRoot_mul (gradedProductTable_zeroOrRoot hR _ _) (pin _ _))
  · rw [map_zero]
    exact zero_mem _

end Roots

/-! ### Torsion ratios by parallel powers -/

section Torsion

variable {q₀ : ℕ} {Po : Presentation q₀ q₀} {Ro : ResiduePalette Po} {D₀ : FramedProductData Po Ro}

/-- **Torsion ratios of a stripped two-port tensor at FRT** (Theorem 41.3: torsion ratios by parallel
powers at the two bare terminals): the parallel powers of the stripped gadget, stripped again, have finitely
many rays; on the support the `N`-th powers of the powers are the `N`-th powers of the stripped powers, since the
products of the exposed marks there have `N`-th power one; so the `N`-th power of the tensor has finitely many
power rays and torsion ratios, and so has the tensor. -/
theorem hasTorsionRatios_strip {period₀ N : ℕ} (C₀ : FramedCyclicPresentation D₀ period₀)
    (raw : C₀.HasFiniteRawType)
    (hL : ∀ (m : Fin D₀.presentation.leftFields.length) x,
      D₀.presentation.leftFields.get m x = 0 ∨ D₀.presentation.leftFields.get m x ^ N = 1)
    (hR : ∀ (m : Fin D₀.presentation.rightFields.length) y,
      D₀.presentation.rightFields.get m y = 0 ∨ D₀.presentation.rightFields.get m y ^ N = 1)
    (hN : 0 < N) {word : Fin 2 → Bool} (G : ResidueBoundaryGadget D₀.residuePalette word) :
    SymPlGH.HasTorsionRatios G.stripTerminalMarks.tensor := by
  classical
  choose J hJ using fun j : ℕ => ResidueBoundaryGadget.exists_tensor_power G.stripTerminalMarks j
  by_cases hf0 : G.stripTerminalMarks.tensor = 0
  · intro c _ hc
    exact absurd (congrFun hf0 c) hc
  have hfin : (ResidueBoundaryGadget.unmarkedRays (FramedCyclicPresentation.localPalette D₀ period₀) word).Finite :=
    (ResidueBoundaryGadget.unmarkedRays_finite_iff_all_charges _ word).2
      ((C₀.finiteRawType_iff_local).1 raw 2 word)
  -- the stripped powers, as gadgets of the local palette
  let S : ℕ → ResidueBoundaryGadget (FramedCyclicPresentation.localPalette D₀ period₀) word := fun j =>
    ⟨(J j).stripTerminalMarks.input, (J j).stripTerminalMarks.ports, (J j).stripTerminalMarks.typed,
      (J j).stripTerminalMarks.ordered, D₀.residuePalette.phaseLoosened_lawOffBoundary period₀ _ _
        (J j).stripTerminalMarks.legal⟩
  have hS : ∀ j, (S j).tensor = (J j).stripTerminalMarks.tensor := fun j => rfl
  -- on the support the products of the exposed marks of the powers have `N`-th power one
  have hTJ : ∀ j c, G.stripTerminalMarks.tensor c ≠ 0 → (J j).terminalMarkProduct c ^ N = 1 := by
    intro j c hc
    refine ((terminalMarkProduct_zeroOrRoot hL hR (J j) c).resolve_left fun h0 => ?_)
    have h := (J j).tensor_eq_terminalMarkProduct_mul c
    rw [hJ j c, h0, zero_mul] at h
    exact hc (pow_eq_zero_iff (Nat.succ_ne_zero j) |>.1 h)
  -- the stripped powers are nonzero
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 hf0
  have hSne : ∀ j, (S j).tensor ≠ 0 := by
    intro j h0
    have h := (J j).tensor_eq_terminalMarkProduct_mul c₀
    rw [hJ j c₀, ← hS j, h0, Pi.zero_apply, mul_zero] at h
    exact hc₀ (pow_eq_zero_iff (Nat.succ_ne_zero j) |>.1 h)
  -- the masked `N`-th power map
  let Φ : ((Fin 2 → Fin q₀ ⊕ Fin q₀) → D₀.presentation.field.K) →
      ((Fin 2 → Fin q₀ ⊕ Fin q₀) → D₀.presentation.field.K) :=
    fun v c => if G.stripTerminalMarks.tensor c = 0 then 0 else v c ^ N
  have hΦ : ∀ (a : D₀.presentation.field.K) v, Φ (a • v) = (RingHom.id D₀.presentation.field.K) a ^ N • Φ v := by
    intro a v
    funext c
    simp only [Φ, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · rw [mul_zero]
    · rw [mul_pow]
  have hrays : (projectiveRay D₀.presentation.field.K '' Set.range fun j => (S j).tensor).Finite := by
    refine hfin.subset ?_
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨_, ⟨S j, (J j).stripTerminalMarks_unmarked, hSne j, rfl⟩, rfl⟩
  have hΦrays := finite_projectiveRay_image_of_homogeneous (RingHom.id D₀.presentation.field.K) N Φ hΦ _ hrays
  have hpow : SymPlGH.HasTorsionRatios fun c => G.stripTerminalMarks.tensor c ^ N := by
    refine SymPlGH.FiniteType.hasTorsionRatios_of_finite_powerRays _ (hΦrays.subset ?_)
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    refine ⟨Φ (S j).tensor, ⟨_, ⟨j, rfl⟩, rfl⟩, ?_⟩
    congr 1
    funext c
    simp only [Φ]
    split_ifs with hc
    · simp [hc, zero_pow hN.ne']
    · have e : (G.stripTerminalMarks.tensor c ^ N) ^ (j + 1) = ((J j).tensor c) ^ N := by
        rw [← pow_mul, mul_comm, pow_mul, hJ j c]
      rw [e, (J j).tensor_eq_terminalMarkProduct_mul c, mul_pow, hTJ j c hc, one_mul, hS j]
  intro c c' hc hc'
  have h := hpow c c' (pow_ne_zero _ hc) (pow_ne_zero _ hc')
  rw [← div_pow] at h
  exact h.of_pow hN.ne'

/-- **Equal `N`-th powers of the nonzero values of a two-port tensor at FRT** (for Theorem 41.3): the tensor is the
product of its exposed marks, of `N`-th power one on the support, and of the stripped tensor, which has torsion
ratios (`hasTorsionRatios_strip`) and values in `ℚ(ζ_N)` (`tensor_mem_cyclotomicClosure`). -/
theorem tensor_pow_eq_of_frt {period₀ N : ℕ} (C₀ : FramedCyclicPresentation D₀ period₀)
    (raw : C₀.HasFiniteRawType) (hE : ∀ x y, D₀.presentation.block x y ^ N = 1)
    (hL : ∀ (m : Fin D₀.presentation.leftFields.length) x,
      D₀.presentation.leftFields.get m x = 0 ∨ D₀.presentation.leftFields.get m x ^ N = 1)
    (hR : ∀ (m : Fin D₀.presentation.rightFields.length) y,
      D₀.presentation.rightFields.get m y = 0 ∨ D₀.presentation.rightFields.get m y ^ N = 1)
    (hEv : Even N) {word : Fin 2 → Bool} (G : ResidueBoundaryGadget D₀.residuePalette word)
    (c c' : Fin 2 → Fin q₀ ⊕ Fin q₀) (hc : D₀.presentation.field.complexEmbedding (G.tensor c) ≠ 0)
    (hc' : D₀.presentation.field.complexEmbedding (G.tensor c') ≠ 0) :
    D₀.presentation.field.complexEmbedding (G.tensor c) ^ N =
      D₀.presentation.field.complexEmbedding (G.tensor c') ^ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [pow_zero, pow_zero]
  set ι := D₀.presentation.field.complexEmbedding
  have hT := G.tensor_eq_terminalMarkProduct_mul
  have nz : ∀ x, ι (G.tensor x) ≠ 0 →
      G.terminalMarkProduct x ^ N = 1 ∧ G.stripTerminalMarks.tensor x ≠ 0 := by
    intro x hx
    have hGx : G.tensor x ≠ 0 := fun h => hx (by rw [h, map_zero])
    refine ⟨(terminalMarkProduct_zeroOrRoot hL hR G x).resolve_left fun h => hGx (by rw [hT, h, zero_mul]),
      fun h => hGx (by rw [hT, h, mul_zero])⟩
  obtain ⟨hTc, hBc⟩ := nz c hc
  obtain ⟨hTc', hBc'⟩ := nz c' hc'
  have htor := hasTorsionRatios_strip C₀ raw hL hR hN G c c' hBc hBc'
  have hBc'ι : ι (G.stripTerminalMarks.tensor c') ≠ 0 := (map_ne_zero ι).2 hBc'
  have hflat := pow_eq_pow_of_cyclotomicClosure hEv hN
    (tensor_mem_cyclotomicClosure hE hL hR G.stripTerminalMarks c)
    (tensor_mem_cyclotomicClosure hE hL hR G.stripTerminalMarks c') hBc'ι
    (by rw [← map_div₀]; exact ι.toMonoidHom.isOfFinOrder htor)
  have e1 : ι (G.terminalMarkProduct c) ^ N = 1 := by rw [← map_pow, hTc, map_one]
  have e2 : ι (G.terminalMarkProduct c') ^ N = 1 := by rw [← map_pow, hTc', map_one]
  rw [hT c, hT c', map_mul, map_mul, mul_pow, mul_pow, e1, e2, one_mul, one_mul, hflat]

end Torsion

/-! ### The native two-port tables -/

section Native

variable {q₀ : ℕ} {Po : Presentation q₀ q₀} {Ro : ResiduePalette Po}

/-- **The native two-port tables** of a datum: the complex tensors of its two-port gadgets on the left shore,
up to nonzero scalars, as tables on pairs of colours. -/
def twoPortNative (D₀ : FramedProductData Po Ro) : Set (Fin q₀ × Fin q₀ → ℂ) :=
  {τ | ∃ (w : Fin 2 → Bool) (G : ResidueBoundaryGadget D₀.residuePalette w) (κ : ℂ), κ ≠ 0 ∧
    ∀ a b, τ (a, b) = κ * D₀.presentation.field.complexEmbedding (G.tensor ![.inl a, .inl b])}

/-- **The native two-port tables are flat at `N`** (Theorem 41.3: at finite type every such native span in the replica
passes the linear test): at FRT, with the block and the fields of the datum in `μ_N ∪ {0}` and `N` even. -/
theorem twoPortNative_flat {D₀ : FramedProductData Po Ro} {period₀ N : ℕ}
    (C₀ : FramedCyclicPresentation D₀ period₀) (raw : C₀.HasFiniteRawType)
    (hE : ∀ x y, D₀.presentation.block x y ^ N = 1)
    (hL : ∀ (m : Fin D₀.presentation.leftFields.length) x,
      D₀.presentation.leftFields.get m x = 0 ∨ D₀.presentation.leftFields.get m x ^ N = 1)
    (hR : ∀ (m : Fin D₀.presentation.rightFields.length) y,
      D₀.presentation.rightFields.get m y = 0 ∨ D₀.presentation.rightFields.get m y ^ N = 1)
    (hEv : Even N) : FlatFamily N (twoPortNative D₀) := by
  rintro τ ⟨w, G, κ, -, hτ⟩ ⟨a, b⟩ ⟨a', b'⟩ hx hy
  rw [hτ] at hx hy ⊢
  rw [hτ, mul_pow, mul_pow, tensor_pow_eq_of_frt C₀ raw hE hL hR hEv G _ _ (right_ne_zero_of_mul hx)
    (right_ne_zero_of_mul hy)]

/-- The two-port table of an original gadget is native. -/
theorem mem_twoPortNative {D₀ : FramedProductData Po Ro} {w : Fin 2 → Bool}
    (G : ResidueBoundaryGadget D₀.residuePalette w) :
    (fun p : Fin q₀ × Fin q₀ => D₀.presentation.field.complexEmbedding (G.tensor ![.inl p.1, .inl p.2])) ∈
      twoPortNative D₀ :=
  ⟨w, G, 1, one_ne_zero, fun _ _ => (one_mul _).symm⟩

end Native

end SymPlGH.Decision.ReplicaDatum
