module

public import SymPlGH.Even.Direct.TransportCompress
public import SymPlGH.Even.Direct.LetterRange
public import SymPlGH.Even.Direct.TransportOwnSquare
public import SymPlGH.Even.Direct.Table.TableProducts

/-!
# The letter transports are compressions of placed gadgets

See Section 14. Let `W` be a
physical passage of the strand of a shore through a packet cut `A` (a letter `y` of any length, whose ports may
carry currents), read from the right through its genuine mirror as a charged old word. The two rails of its cable
through `End(A_s)` are placed by one marked gadget `L` on the physical words of `[y, M]` and `[N, y]`
(`exists_placedChargedOldCarrierCable`). Compressed by the coordinates of the letter (the chart of `A`) and of two
currents `M`, `N` of the bank (two ports, no currents), `L` reads, up to its nonzero scale, the letter transport
`β(n, j; b, a)`: the `N`-coordinates of the cable of `e_b ⊗ M_a` (`transportActual_of_packetPassage`).

* `transportActual_of_packetPassage`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped BigOperators Matrix Kronecker

section Passage

variable {K : Type} [Field K] [StarRing K] (φ : K →+* ℂ) (inj : Function.Injective φ)
  (starφ : ∀ z, φ (star z) = star (φ z))
  {q ℓ d : ℕ} {P : Presentation q q} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  (ι : P.field.K →+* K) (hι : ∀ z, φ (ι z) = emb z)
  {u : Fin ℓ → Bool} {cur : Fin ℓ → R.PortCurrent} {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
  (fine : ℕ → List Bool) (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K) (current : ℕ → List R.PortCurrent)

include inj starφ hι in
/-- **A letter transport is a compression of a placed gadget** (Section 14). -/
theorem transportActual_of_packetPassage {A : NativePacketCut R emb u cur (Fin d)} (W : NativePacketPassage A side colour)
    (control : CheckerboardEncoderControl R side colour emb) (y : Letter) (nM nN : ℕ) {dM dN : ℕ}
    (hfy : orFine fine y = List.ofFn u) (hcy : orCurrent R current y = List.ofFn cur)
    (hfM : fine nM = List.ofFn (neutralChannelWord side)) (hfN : fine nN = List.ofFn (neutralChannelWord side))
    (hcM : current nM = List.ofFn (0 : Fin 2 → R.PortCurrent)) (hcN : current nN = List.ofFn (0 : Fin 2 → R.PortCurrent))
    (JM : Matrix (Fin 2 → Fin q ⊕ Fin q) (Fin dM) ℂ) (JN : Matrix (Fin 2 → Fin q ⊕ Fin q) (Fin dN) ℂ)
    (Ey : ∀ (j : Fin d) (w : Fin ℓ → Fin q ⊕ Fin q), φ (orEmbed embed y j.val (List.ofFn w)) = A.chart w j)
    (EM : ∀ (a : Fin dM) (w : Fin 2 → Fin q ⊕ Fin q), φ (embed nM a.val (List.ofFn w)) = JM w a)
    (EN : ∀ (n : Fin dN) (w : Fin 2 → Fin q ⊕ Fin q), φ (embed nN n.val (List.ofFn w)) = JN w n)
    (h : ℕ → ℕ → ℕ → ℕ → K) (hread : ∀ (j i : Fin q) (a b : Fin d), φ (h j.val i.val a.val b.val) =
      passageBlock W.operator j i a b)
    (Mc Nc : ℕ → ℕ → ℕ → K)
    (Mread : ∀ (a : Fin dM) (x z : Fin q), φ (Mc a.val x.val z.val) = JM (physicalChannelNumbering colour (x, z)) a)
    (Nread : ∀ (n : Fin dN) (x z : Fin q), φ (Nc n.val x.val z.val) = JN (physicalChannelNumbering colour (x, z)) n) :
    ∃ (G : MarkedRectangularOperator R (wordFine fine [y, (nM, false)]).get (wordFine fine [(nN, false), y]).get
        (currentAt R (wordCurrent R current [y, (nM, false)])) (currentAt R (wordCurrent R current [(nN, false), y])))
      (c : K), c ≠ 0 ∧ ∀ n j b a, n < dN → j < d → b < d → a < dM →
        TransportLabel.letterTransport q d h Mc Nc n j b a =
          c * compress ι fine embed [y, (nM, false)] [(nN, false), y] G.table [n, j] [b, a] := by
  let old := W.chargedOldWord control
  obtain ⟨L, readL⟩ := exists_placedChargedOldCarrierCable colour control.complete A.chart A.isometry W.operatorᴴ cur
    control.wire old.placed emb control.wireScale old.passageScale control.readWire old.passageRead
  -- the words and currents of the gadget
  have oM : orFine fine (nM, false) = fine nM := rfl
  have oN : orFine fine (nN, false) = fine nN := rfl
  have cM : orCurrent R current (nM, false) = current nM := rfl
  have cN : orCurrent R current (nN, false) = current nN := rfl
  have hU : wordFine fine [y, (nM, false)] = List.ofFn (Fin.append u (neutralChannelWord side)) := by
    have e : wordFine fine [y, (nM, false)] = orFine fine y ++ orFine fine (nM, false) := by
      simp only [wordFine, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [e, oM, hfy, hfM]
    exact (List.ofFn_fin_append u _).symm
  have hV : wordFine fine [(nN, false), y] = List.ofFn (Fin.append (neutralChannelWord side) u) := by
    have e : wordFine fine [(nN, false), y] = orFine fine (nN, false) ++ orFine fine y := by
      simp only [wordFine, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [e, oN, hfy, hfN]
    exact (List.ofFn_fin_append _ u).symm
  have hcU : wordCurrent R current [y, (nM, false)] = List.ofFn (Fin.append cur (0 : Fin 2 → R.PortCurrent)) := by
    have e : wordCurrent R current [y, (nM, false)] = orCurrent R current y ++ orCurrent R current (nM, false) := by
      simp only [wordCurrent, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [e, cM, hcy, hcM]
    exact (List.ofFn_fin_append cur _).symm
  have hcV : wordCurrent R current [(nN, false), y] = List.ofFn (Fin.append (0 : Fin 2 → R.PortCurrent) cur) := by
    have e : wordCurrent R current [(nN, false), y] = orCurrent R current (nN, false) ++ orCurrent R current y := by
      simp only [wordCurrent, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [e, cN, hcy, hcN]
    exact (List.ofFn_fin_append _ cur).symm
  have lU : (wordFine fine [y, (nM, false)]).length = ℓ + 2 := by rw [hU, List.length_ofFn]
  have lV : (wordFine fine [(nN, false), y]).length = 2 + ℓ := by rw [hV, List.length_ofFn]
  have lcU : (wordCurrent R current [y, (nM, false)]).length = ℓ + 2 := by rw [hcU, List.length_ofFn]
  have lcV : (wordCurrent R current [(nN, false), y]).length = 2 + ℓ := by rw [hcV, List.length_ofFn]
  let G := recastOperator L lU lV (comp_cast_of_ofFn _ _ hU lU) (comp_cast_of_ofFn _ _ hV lV)
    (currentAt_comp_cast_ofFn _ _ hcU lU) (currentAt_comp_cast_ofFn _ _ hcV lV)
  set s : P.field.K := ((control.wireScale : P.field.K) ^ 2 * (old.passageScale : P.field.K) *
    (old.passageScale : P.field.K)) with hs
  have sLive : s ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ control.wireScale.ne_zero)
    old.passageScale.ne_zero) old.passageScale.ne_zero
  refine ⟨G, (ι s)⁻¹, inv_ne_zero ((map_ne_zero ι).mpr sLive), fun n j b a hn hj hb ha => ?_⟩
  apply inj
  set Kp := physicalPinChart (physicalChannelNumbering colour)
  set F : Matrix (Fin (2 + ℓ) → Fin q ⊕ Fin q) (Fin (ℓ + 2) → Fin q ⊕ Fin q) ℂ :=
    emb s • (orderedProductChart Kp A.chart * mixedProbePassage W.operatorᴴ (oppositeProbePassage W.operatorᴴ) *
      (orderedProductChart A.chart Kp)ᴴ) with hF
  have hTab : ∀ Y X, emb (G.table Y X) = F (Y ∘ Fin.cast lV.symm) (X ∘ Fin.cast lU.symm) := by
    intro Y X
    rw [recastOperator_table]
    exact congrFun (congrFun readL _) _
  have hfyl : (orFine fine y).length = ℓ := by rw [hfy, List.length_ofFn]
  have hfMl : (fine nM).length = 2 := by rw [hfM, List.length_ofFn]
  have hfNl : (fine nN).length = 2 := by rw [hfN, List.length_ofFn]
  rw [map_mul, compress_transport ι hι starφ fine embed hfyl hfMl hfNl A.chart JM JN Ey EM EN G.table F lV lU hTab
    n j b a hn hj hb ha]
  have chartEq : (orderedProductChart JN A.chart)ᴴ * F * orderedProductChart A.chart JM =
      emb s • (((JNᴴ * Kp) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *
        mixedProbePassage W.operatorᴴ (oppositeProbePassage W.operatorᴴ) *
          ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (Kpᴴ * JM))) := by
    rw [hF, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, orderedProductChart_conj_mul, A.isometry, Matrix.mul_assoc,
      orderedProductChart_conj_mul, A.isometry]
  rw [chartEq, Matrix.smul_apply, smul_eq_mul, map_inv₀, hι, ← mul_assoc, inv_mul_cancel₀ ((map_ne_zero emb).mpr sLive),
    one_mul]
  -- both sides: `Σ_(p, p') conj(J_N(pins p, n)) C((p, j), (b, p')) J_M(pins p', a)`
  set cab := mixedProbePassage W.operatorᴴ (oppositeProbePassage W.operatorᴴ) with hcab
  set pins := physicalChannelNumbering colour
  have hK1 : ∀ p : Fin q × Fin q, (JNᴴ * Kp) ⟨n, hn⟩ p = star (JN (pins p) ⟨n, hn⟩) := by
    intro p
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Kp, physicalPinChart, Matrix.of_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  have hK2 : ∀ p : Fin q × Fin q, (Kpᴴ * JM) p ⟨a, ha⟩ = JM (pins p) ⟨a, ha⟩ := by
    intro p
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Kp, physicalPinChart, Matrix.of_apply]
    rw [Finset.sum_eq_single (pins p) (fun w _ hw => by
      have hw' : ¬ w = physicalChannelNumbering colour p := hw
      simp [hw']) (by simp)]
    simp [pins]
  have rhs : (((JNᴴ * Kp) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * cab *
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (Kpᴴ * JM))) (⟨n, hn⟩, ⟨j, hj⟩) (⟨b, hb⟩, ⟨a, ha⟩) =
      ∑ p : Fin q × Fin q, ∑ p' : Fin q × Fin q,
        star (JN (pins p) ⟨n, hn⟩) * cab (p, ⟨j, hj⟩) (⟨b, hb⟩, p') * JM (pins p') ⟨a, ha⟩ := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ⟨b, hb⟩ (fun c _ hc => by
      refine Finset.sum_eq_zero fun p' _ => ?_
      simp [Matrix.kroneckerMap_apply, hc]) (by simp)]
    symm
    rw [Finset.sum_comm]
    symm
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single ⟨j, hj⟩ (fun c _ hc => by
      have : ¬ (⟨j, hj⟩ : Fin d) = c := fun e => hc e.symm
      simp [Matrix.kroneckerMap_apply, this]) (by simp)]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one, one_mul, hK1, hK2]
  rw [rhs]
  have herm := W.blocks.hermitian
  have Nr : ∀ x z : Fin q, φ (Nc n x.val z.val) = JN (pins (x, z)) ⟨n, hn⟩ := fun x z => Nread ⟨n, hn⟩ x z
  have Mr : ∀ x z : Fin q, φ (Mc a x.val z.val) = JM (pins (x, z)) ⟨a, ha⟩ := fun x z => Mread ⟨a, ha⟩ x z
  have H1 : ∀ (x z : Fin q) (c : Fin d), φ (h x.val z.val j c.val) = passageBlock W.operator x z ⟨j, hj⟩ c :=
    fun x z c => hread x z ⟨j, hj⟩ c
  have H2 : ∀ (x z : Fin q) (c : Fin d), φ (h x.val z.val c.val b) = passageBlock W.operator x z c ⟨b, hb⟩ :=
    fun x z c => hread x z c ⟨b, hb⟩
  have cabE : ∀ (x z x' z' : Fin q), cab ((x, z), ⟨j, hj⟩) (⟨b, hb⟩, (x', z')) =
      ∑ c : Fin d, passageBlock W.operator z' z ⟨j, hj⟩ c * passageBlock W.operator x' x c ⟨b, hb⟩ :=
    fun x z x' z' => cable_inverse_apply W.operator herm x z x' z' ⟨j, hj⟩ ⟨b, hb⟩
  simp only [TransportLabel.letterTransport, TransportLabel.letterCable, map_sum, map_mul, starφ, Nr, Mr, H1, H2,
    Fintype.sum_prod_type, cabE, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x' _ =>
    Finset.sum_congr rfl fun z' _ => Finset.sum_congr rfl fun c _ => by ring

end Passage

end SymPlGH.Record.Direct
