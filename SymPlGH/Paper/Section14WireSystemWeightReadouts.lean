module

public import SymPlGH.Paper.Section14WireSystemTrees
public import SymPlGH.Paper.Section14StepsWeightLemmaRealisable

/-!
# The readouts of the weights are realisable (Section 14.4, law (B6) at the system of Lemma 14.13)

The readout `k_f` of a weight `f` of the right side at the half-degree `j` is the form
`k_{f,y}(λ_1 ⊗ ⋯ ⊗ λ_j ⊗ X) = t^{j/2} λ_1(y) ⋯ λ_j(y) (J^* X)(y)` on the string
`𝕏_f = 𝕎^{(3)∨} ⋯ 𝕎^{(2j+1)∨} 𝕄̂_f`, and that of a weight of the left side the form
`k_{f,x}(χ_1 ⊗ ⋯ ⊗ χ_j ⊗ X) = t^{j/2} (Sχ_1)(x) ⋯ (Sχ_j)(x) (J^* X)(x)` on `𝕎^{(1)} ⋯ 𝕎^{(3-2j)} 𝕄̂_f`
(Lemma 14.19). A readout is a form on its string, so the map `y ↦ k_{f,y}` from the colour wire is a map into the
dual of the frame of the string. It is realisable:

* the complex conjugate of the map is the juxtaposition of `j` legs of the colour into `𝕎^∨` (into `𝕎` on the left
  side) and of the realisable isometry `J` (Lemma 14.18), at one vertex of the colour (`chainMR`, `chainML`,
  `bank_chainMR`, `bank_chainML`); the currents of the legs sum to zero, so the vertex closes
  (`currentCodeMapBank_copyInputs`), and its last leg is bent back to an input (`bend_vector`);
* conjugating, the map itself is realisable into the dual of the frame (`kfR_scaled`, `kfL_scaled`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsSystemBV

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsWireSystem SymPlGH.Paper.LabelWiresFiveWires SymPlGH.Paper.StepsEntranceBoxes
  SymPlGH.Paper.StepsSquareRange
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

local notation "emb" => D.presentation.field.complexEmbedding
local notation "Cur" => D.residuePalette.PortCurrent
local notation "Colour" => Fin q ⊕ Fin q

/-! ## The legs of a string of a weight, with the isometry at the top -/

/-- The input type of `k` colour legs followed by the leg of the top, right-nested. -/
def IMt (q : ℕ) : ℕ → Type
  | 0 => Fin q
  | k + 1 => Fin q × IMt q k

instance instFintypeIMt (q : ℕ) : ∀ k, Fintype (IMt q k)
  | 0 => inferInstanceAs (Fintype (Fin q))
  | k + 1 => @instFintypeProd _ _ _ (instFintypeIMt q k)

instance instDecEqIMt (q : ℕ) : ∀ k, DecidableEq (IMt q k)
  | 0 => inferInstanceAs (DecidableEq (Fin q))
  | k + 1 => @instDecidableEqProd _ _ _ (instDecEqIMt q k)

/-- The number of legs: `k` colour legs and the leg of the top. -/
def lenM : ℕ → ℕ
  | 0 => 1
  | k + 1 => 1 + lenM k

/-- The shores of the legs. -/
def wM (sd sdL : Bool) : ∀ k, Fin (lenM k) → Bool
  | 0 => fun _ => sdL
  | k + 1 => Fin.append (fun _ : Fin 1 => sd) (wM sd sdL k)

/-- The currents of the legs. -/
def pM {V : Type} (cC cL : V) : ∀ k, Fin (lenM k) → V
  | 0 => fun _ => cL
  | k + 1 => Fin.append (fun _ : Fin 1 => cC) (pM cC cL k)

/-- The chart of the legs. -/
def chartM (H HL : Matrix (Fin 1 → Colour) (Fin q) ℂ) : ∀ k, Matrix (Fin (lenM k) → Colour) (IMt q k) ℂ
  | 0 => HL
  | k + 1 => orderedProductChart H (chartM H HL k)

/-- The diagonal `(y, …, y)`. -/
def dgM (y : Fin q) : ∀ k, IMt q k
  | 0 => y
  | k + 1 => ((y, dgM y k) : Fin q × IMt q k)

theorem wM_const (sd : Bool) : ∀ k, wM sd sd k = fun _ => sd
  | 0 => rfl
  | k + 1 => by
    change Fin.append (fun _ : Fin 1 => sd) (wM sd sd k) = _
    rw [wM_const sd k, append_const]
    rfl

theorem sum_pM {V : Type} [AddCommMonoid V] (cC cL : V) : ∀ k, ∑ i, pM cC cL k i = k • cC + cL
  | 0 => by
    change ∑ _i : Fin 1, cL = 0 • cC + cL
    simp
  | k + 1 => by
    change ∑ i : Fin (1 + lenM k), Fin.append (fun _ : Fin 1 => cC) (pM cC cL k) i = _
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Finset.univ_unique, Finset.sum_singleton, sum_pM cC cL k]
    rw [succ_nsmul]
    abel

theorem chartM_colour (col : Fin q ↪ Colour) (y : Fin q) :
    ∀ (k : ℕ) (z : IMt q k), chartM (physicalPinChart (singleHostNumbering col))
      (physicalPinChart (singleHostNumbering col)) k (fun _ => col y) z = if z = dgM y k then 1 else 0
  | 0, z => by
    revert z
    change ∀ z : Fin q, physicalPinChart (singleHostNumbering col) (fun _ => col y) z = if z = y then 1 else 0
    intro z
    rw [pin_const]
    by_cases h : z = y
    · simp [h]
    · simp [h, col.injective.eq_iff, Ne.symm h]
  | k + 1, z => by
    obtain ⟨z1, z2⟩ := z
    change orderedProductChart _ (chartM _ _ k) (fun _ => col y) (z1, z2) = _
    rw [show (fun _ => col y : Fin (1 + lenM k) → Colour) =
      Fin.append (fun _ : Fin 1 => col y) (fun _ : Fin (lenM k) => col y) from (append_const _).symm,
      oPC_entry, chartM_colour col y k z2, pin_const]
    change _ = if (z1, z2) = (y, dgM y k) then (1 : ℂ) else 0
    by_cases h1 : z1 = y <;> by_cases h2 : z2 = dgM y k <;>
      simp [h1, h2, col.injective.eq_iff, eq_comm]

theorem chartM_out (col : Fin q ↪ Colour) (x : Colour) (hx : x ∉ Set.range col) :
    ∀ (k : ℕ) (z : IMt q k), chartM (physicalPinChart (singleHostNumbering col))
      (physicalPinChart (singleHostNumbering col)) k (fun _ => x) z = 0
  | 0, z => by
    revert z
    change ∀ z : Fin q, physicalPinChart (singleHostNumbering col) (fun _ => x) z = 0
    intro z
    rw [pin_const, ite_eq_right_iff.mpr (fun e => absurd ⟨z, e.symm⟩ hx)]
  | k + 1, z => by
    obtain ⟨z1, z2⟩ := z
    change orderedProductChart _ (chartM _ _ k) (fun _ => x) (z1, z2) = _
    rw [show (fun _ => x : Fin (1 + lenM k) → Colour) =
      Fin.append (fun _ : Fin 1 => x) (fun _ : Fin (lenM k) => x) from (append_const _).symm,
      oPC_entry, chartM_out col x hx k z2, mul_zero]

section Chains

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl] {C : Matrix (Fin q) (Fin q) ℂ} (Q : SquareClasses C Cl)
  {top : WireType (Fin q)}

/-- The juxtaposition of `k` maps `c` of a colour leg into `𝕎^∨` with a map `T` of a leg into the top (right
side). -/
def chainMR (c : Matrix Cl (Fin q) ℂ) (T : Matrix top.X (Fin q) ℂ) :
    ∀ (e : ℤ) (k : ℕ), Matrix (chainR Q e k top).X (IMt q k) ℂ
  | _, 0 => T
  | e, k + 1 => (c ⊗ₖ chainMR c T (e + 2) k : Matrix (Cl × (chainR Q (e + 2) k top).X) (Fin q × IMt q k) ℂ)

/-- The juxtaposition of `k` maps `c` of a colour leg into `𝕎` with a map `T` of a leg into the top (left side). -/
def chainML (c : Matrix Cl (Fin q) ℂ) (T : Matrix top.X (Fin q) ℂ) :
    ∀ (e : ℤ) (k : ℕ), Matrix (chainL Q e k top).X (IMt q k) ℂ
  | _, 0 => T
  | e, k + 1 => (c ⊗ₖ chainML c T (e - 2) k : Matrix (Cl × (chainL Q (e - 2) k top).X) (Fin q × IMt q k) ℂ)

/-- **The legs of the string of a right weight, with the top, are realisable.** -/
theorem bank_chainMR {sd sdL : Bool} {cC cL : Cur} {H HL : Matrix (Fin 1 → Colour) (Fin q) ℂ}
    (FW : ChargedWire D Cl) (FM : ChargedWire D top.X) {c : Matrix Cl (Fin q) ℂ}
    (hc : c ∈ D.residuePalette.currentCodeMapBank (fun _ => sd) FW.dual.word (fun _ => cC) FW.dual.cur H
      FW.dual.chart) {T : Matrix top.X (Fin q) ℂ}
    (hT : T ∈ D.residuePalette.currentCodeMapBank (fun _ => sdL) FM.word (fun _ => cL) FM.cur HL FM.chart) :
    ∀ (e : ℤ) (k : ℕ), chainMR Q c T e k ∈ D.residuePalette.currentCodeMapBank (wM sd sdL k)
      (chainFrameR Q FW FM e k).word (pM cC cL k) (chainFrameR Q FW FM e k).cur (chartM H HL k)
      (chainFrameR Q FW FM e k).chart
  | _, 0 => hT
  | e, k + 1 => D.residuePalette.currentCodeMapBank_parallel hc (bank_chainMR FW FM hc hT (e + 2) k)

/-- **The legs of the string of a left weight, with the top, are realisable.** -/
theorem bank_chainML {sd sdL : Bool} {cC cL : Cur} {H HL : Matrix (Fin 1 → Colour) (Fin q) ℂ}
    (FW : ChargedWire D Cl) (FM : ChargedWire D top.X) {c : Matrix Cl (Fin q) ℂ}
    (hc : c ∈ D.residuePalette.currentCodeMapBank (fun _ => sd) FW.word (fun _ => cC) FW.cur H FW.chart)
    {T : Matrix top.X (Fin q) ℂ}
    (hT : T ∈ D.residuePalette.currentCodeMapBank (fun _ => sdL) FM.word (fun _ => cL) FM.cur HL FM.chart) :
    ∀ (e : ℤ) (k : ℕ), chainML Q c T e k ∈ D.residuePalette.currentCodeMapBank (wM sd sdL k)
      (chainFrameL Q FW FM e k).word (pM cC cL k) (chainFrameL Q FW FM e k).cur (chartM H HL k)
      (chainFrameL Q FW FM e k).chart
  | _, 0 => hT
  | e, k + 1 => D.residuePalette.currentCodeMapBank_parallel hc (bank_chainML FW FM hc hT (e - 2) k)

/-- At the diagonal the legs read the conjugate of the tensor product form (right side). -/
theorem chainMR_diag (c : Matrix Cl (Fin q) ℂ) (T : Matrix top.X (Fin q) ℂ) (φ : Fin q → Cl → ℂ)
    (ψ : Fin q → top.X → ℂ) (κ κT : ℂ) (hc : ∀ μ y, c μ y = κ * star (φ y μ))
    (hT : ∀ g y, T g y = κT * star (ψ y g)) :
    ∀ (e : ℤ) (k : ℕ) (o : (chainR Q e k top).X) (y : Fin q),
      chainMR Q c T e k o (dgM y k) = κ ^ k * κT * star (chainFormR Q φ ψ e k y o)
  | _, 0, o, y => by simp only [pow_zero, one_mul]; exact hT o y
  | e, k + 1, ⟨o1, o2⟩, y => by
    change c o1 y * chainMR Q c T (e + 2) k o2 (dgM y k) =
      κ ^ (k + 1) * κT * star (φ y o1 * chainFormR Q φ ψ (e + 2) k y o2)
    rw [chainMR_diag c T φ ψ κ κT hc hT (e + 2) k o2 y, show c o1 y = κ * star (φ y o1) from hc o1 y,
      star_mul', pow_succ]
    ring

/-- At the diagonal the legs read the conjugate of the tensor product form (left side). -/
theorem chainML_diag (c : Matrix Cl (Fin q) ℂ) (T : Matrix top.X (Fin q) ℂ) (φ : Fin q → Cl → ℂ)
    (ψ : Fin q → top.X → ℂ) (κ κT : ℂ) (hc : ∀ μ y, c μ y = κ * star (φ y μ))
    (hT : ∀ g y, T g y = κT * star (ψ y g)) :
    ∀ (e : ℤ) (k : ℕ) (o : (chainL Q e k top).X) (y : Fin q),
      chainML Q c T e k o (dgM y k) = κ ^ k * κT * star (chainFormL Q φ ψ e k y o)
  | _, 0, o, y => by simp only [pow_zero, one_mul]; exact hT o y
  | e, k + 1, ⟨o1, o2⟩, y => by
    change c o1 y * chainML Q c T (e - 2) k o2 (dgM y k) =
      κ ^ (k + 1) * κT * star (φ y o1 * chainFormL Q φ ψ (e - 2) k y o2)
    rw [chainML_diag c T φ ψ κ κT hc hT (e - 2) k o2 y, show c o1 y = κ * star (φ y o1) from hc o1 y,
      star_mul', pow_succ]
    ring


end Chains

/-! ## The vertex of the colour, and the bent leg -/

section Vertex

variable [Nonempty (Fin q)] {side : Bool} {col : Fin q ↪ Fin q ⊕ Fin q}
  (c : CheckerboardEncoderControl D.residuePalette side col D.presentation.field.complexEmbedding)

theorem sum_conj_chart (k : ℕ) (zM : IMt q k) (zc : Fin q) :
    ∑ x : Colour, star (orderedProductChart (chartM (physicalPinChart (singleHostNumbering col))
      (physicalPinChart (singleHostNumbering col)) k) (physicalPinChart (singleHostNumbering col))
      (fun _ => x) (zM, zc)) = if zM = dgM zc k then 1 else 0 := by
  have e : ∀ x : Colour, orderedProductChart (chartM (physicalPinChart (singleHostNumbering col))
      (physicalPinChart (singleHostNumbering col)) k) (physicalPinChart (singleHostNumbering col))
      (fun _ => x) (zM, zc) = if x = col zc then (if zM = dgM zc k then 1 else 0) else 0 := fun x => by
    rw [show (fun _ => x : Fin (lenM k + 1) → Colour) =
      Fin.append (fun _ : Fin (lenM k) => x) (fun _ : Fin 1 => x) from (append_const _).symm, oPC_entry, pin_const]
    by_cases h : x = col zc
    · subst h; rw [chartM_colour col zc k zM]; simp
    · simp [h]
  simp only [e, star_ite, star_one, star_zero]
  rw [Finset.sum_ite_eq' Finset.univ (col zc)]
  simp only [Finset.mem_univ, ite_true]

/-- **The vertex of the colour with charged legs**: a realisable map `M` of `k` colour legs and the leg of a top,
of one shore, whose currents sum to zero, read at the diagonal, is a realisable vector on the frame followed by the
colour wire: `(o, y) ↦ M(o, (y, …, y))`. -/
theorem vertex_bank {Y : Type} [Fintype Y] [DecidableEq Y] (F : ChargedWire D Y) {k : ℕ} {cC cL : Cur}
    {M : Matrix Y (IMt q k) ℂ}
    (hM : M ∈ D.residuePalette.currentCodeMapBank (wM side side k) F.word (pM cC cL k) F.cur
      (chartM (physicalPinChart (singleHostNumbering col)) (physicalPinChart (singleHostNumbering col)) k) F.chart)
    (neutral : D.residuePalette.CurrentNeutral side (k • cC + cL)) :
    (Matrix.of fun (o : Y × Fin q) (_ : Unit) => M o.1 (dgM o.2 k)) ∈ D.residuePalette.currentCodeMapBank
      (Fin.elim0 : Fin 0 → Bool) (Fin.append F.word (controlCWire D c).word) Fin.elim0
      (Fin.append F.cur (controlCWire D c).cur) emptyPacketChart
      (orderedProductChart F.chart (controlCWire D c).chart) := by
  have hp := D.residuePalette.currentCodeMapBank_parallel hM (controlCWire D c).unit
  have shore : ∀ i : Fin (lenM k + 1), Fin.append (wM side side k) (fun _ : Fin 1 => side) i = side := by
    rw [wM_const, append_const]; intro i; rfl
  have neut : D.residuePalette.CurrentNeutral side
      (∑ i : Fin (lenM k + 1), Fin.append (pM cC cL k) (0 : Fin 1 → Cur) i) := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, sum_pM, Pi.zero_apply, Finset.sum_const_zero, add_zero]
    exact neutral
  have hv := currentCodeMapBank_copyInputs (u := Fin.append (wM side side k) (fun _ : Fin 1 => side))
    (p := Fin.append (pM cC cL k) (0 : Fin 1 → Cur)) side shore neut hp
  have hw : (Matrix.of fun (z : IMt q k × Fin q) (_ : Unit) => ∑ x : Colour,
      star (orderedProductChart (chartM (physicalPinChart (singleHostNumbering col))
        (physicalPinChart (singleHostNumbering col)) k) (controlCWire D c).chart (fun (_ : Fin (lenM k + 1)) => x) z)) =
      Matrix.of fun (z : IMt q k × Fin q) (_ : Unit) => if z.1 = dgM z.2 k then (1 : ℂ) else 0 := by
    ext ⟨zM, zc⟩ u
    exact sum_conj_chart k zM zc
  rw [hw] at hv
  refine Eq.subst (motive := fun N => N ∈ _) ?_ hv
  ext ⟨o1, o2⟩ u
  simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

omit [Nonempty (Fin q)] in
/-- Dropping an output factor `Unit` on the empty string, after the output. -/
theorem ScaledBank.dropUnitOutputRight {a b : ℕ} {I J : Type} [Fintype I] [Fintype J] {u : Fin a → Bool}
    {v : Fin b → Bool} {p : Fin a → Cur} {p' : Fin b → Cur}
    {A : Matrix (Fin a → Colour) I ℂ} {B : Matrix (Fin b → Colour) J ℂ} {M : Matrix (J × Unit) I ℂ}
    (h : M ∈ ScaledBank D.residuePalette u (Fin.append v (Fin.elim0 : Fin 0 → Bool)) p
      (Fin.append p' (Fin.elim0 : Fin 0 → Cur)) A
      (orderedProductChart B (emptyPacketChart : Matrix (Fin 0 → Colour) Unit ℂ))) :
    M.submatrix (Equiv.prodUnique J Unit).symm id ∈ ScaledBank D.residuePalette u v p p' A B := by
  refine ScaledBank.recastCuts h rfl (Nat.add_zero b).symm rfl ?_ rfl ?_ (Equiv.refl I)
    (Equiv.prodUnique J Unit).symm ?_ ?_
  · rw [Fin.append_elim0]; funext i; simp
  · rw [Fin.append_elim0]; funext i; simp
  · ext pins i; simp
  · ext pins j
    simp only [Matrix.submatrix_apply, Equiv.prodUnique_symm_apply]
    have e : pins ∘ Fin.cast (Nat.add_zero b).symm.symm = Fin.append pins (Fin.elim0 : Fin 0 → Colour) := by
      rw [Fin.append_elim0]
    rw [e, oPC_entry]
    simp [emptyPacketChart]

/-- **Bending the last leg**: a realisable vector on a frame followed by the colour wire gives the realisable map
from the colour wire to the frame with the same entries. -/
theorem bend_vector {Y : Type} [Fintype Y] [DecidableEq Y] (F : ChargedWire D Y) {v : Matrix (Y × Fin q) Unit ℂ}
    (hv : v ∈ D.residuePalette.currentCodeMapBank (Fin.elim0 : Fin 0 → Bool)
      (Fin.append F.word (controlCWire D c).word) Fin.elim0 (Fin.append F.cur (controlCWire D c).cur)
      emptyPacketChart (orderedProductChart F.chart (controlCWire D c).chart)) :
    (Matrix.of fun (o : Y) (y : Fin q) => v (o, y) ()) ∈ ScaledBank D.residuePalette (controlCWire D c).word
      F.word (controlCWire D c).cur F.cur (controlCWire D c).chart F.chart := by
  set V := controlCWire D c with hV
  have cup0 := V.cupS_holds
  have cup : coordinateCupColumn ∈ D.residuePalette.currentCodeMapBank (Fin.elim0 : Fin 0 → Bool)
      (Fin.append V.word V.word) Fin.elim0 (Fin.append V.cur V.cur) emptyPacketChart
      (orderedProductChart V.chart V.chart) := by
    have e1 := controlCWire_dual_word c
    have e2 := controlCWire_dual_cur c
    have e3 := controlCWire_dual_chart c
    change coordinateCupColumn ∈ D.residuePalette.currentCodeMapBank Fin.elim0 (Fin.append V.word V.dual.word)
      Fin.elim0 (Fin.append V.cur V.dual.cur) emptyPacketChart (orderedProductChart V.chart V.dual.chart) at cup0
    rw [hV, e1, e2, e3] at cup0
    exact cup0
  have cap := D.residuePalette.currentCodeMapBank_adjoint c.mirror c.edge c.left c.right c.conjugate c.compatible cup
  have s1 := D.residuePalette.currentCodeMapBank_parallel hv V.unit
  have s2 := D.residuePalette.currentCodeMapBank_assocOutputRight s1
  have s3 := D.residuePalette.currentCodeMapBank_parallel F.unit cap
  have s4 := D.residuePalette.currentCodeMapBank_series
    (StepsSquareClassWire.cIso (orderedProductChart_isometry _ _ F.iso (orderedProductChart_isometry _ _ V.iso V.iso))
      _) s2 s3
  have s5 := ScaledBank.dropUnitInput (ScaledBank.of_current s4)
  have s6 := ScaledBank.dropUnitOutputRight s5
  refine Eq.subst (motive := fun N => N ∈ _) ?_ s6
  ext o y
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, coordinateCupColumn, Matrix.of_apply, Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply,
    Equiv.prodUnique_symm_apply, Equiv.uniqueProd_symm_apply, id]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', mul_ite, ite_mul]

/-- **Conjugating into the dual**: a realisable map from the colour wire to a frame, conjugated, is a realisable
map into the dual of the frame. -/
theorem conj_toDual {Y : Type} [Fintype Y] [DecidableEq Y] (F : ChargedWire D Y) {M : Matrix Y (Fin q) ℂ}
    (h : M ∈ ScaledBank D.residuePalette (controlCWire D c).word F.word (controlCWire D c).cur F.cur
      (controlCWire D c).chart F.chart) :
    M.map star ∈ ScaledBank D.residuePalette (controlCWire D c).word F.dual.word (controlCWire D c).cur
      F.dual.cur (controlCWire D c).chart F.dual.chart := by
  obtain ⟨e, he, hM⟩ := h
  have d := bank_dualLeg c (H := physicalPinChart (singleHostNumbering col)) (sd := side) (c₀ := 0)
    (SymPlGH.Paper.StepsSystemHolds.pin_real col) F hM
  refine ⟨star e, star_ne_zero.mpr he, ?_⟩
  have e0 : (fun _ : Fin 1 => -(0 : Cur)) = (controlCWire D c).cur := by funext i; simp [controlCWire]
  rw [e0] at d
  refine Eq.subst (motive := fun N => N ∈ _) ?_ d
  ext a b
  simp [Matrix.map_apply]

end Vertex

/-! ## The readouts of the weights -/

section Weights

open SymPlGH.Paper.StepsSystemHolds SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsSquareRange.SquareClasses

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl] {Q : SquareClasses (blockMatrix D) Cl}
  {WL WR : Type} [Fintype WL] [Fintype WR] {jL : WL → ℕ} {jR : WR → ℕ}
  {I : SystemInputs (blockMatrix D) Q jL jR} (F : FrameInputs D I) [Nonempty (Fin q)]

local notation "nn" => (Fintype.card (Fin q) : ℂ)

/-- The leg into `𝕎^∨` is `t^{-1/2}` times the conjugate of the form `φ_y` of the readout. -/
theorem legR_phiR (J : Cl) (y : Fin q) : (Q.eWᴴ).map star J y = Q.st⁻¹ * star (phiR Q y J) := by
  rw [Matrix.map_apply, chainLegR]
  simp only [phiR]
  by_cases h : Q.clR y = J
  · subst h; simp only [ite_true, Pi.single_eq_same]; ring
  · simp only [h, ite_false, Pi.single_eq_of_ne (Ne.symm h)]; simp

/-- The leg into `𝕎` is `√n` times the conjugate of the form `φ_x` of the readout. -/
theorem legL_phiL (J : Cl) (x : Fin q) :
    (Q.eWᴴ * (pw (blockMatrix D) 2)ᴴ) J x = sn (ι := Fin q) * star (phiL Q x J) := by
  rw [eW_pw_apply]
  congr 1
  simp only [SquareClasses.pv, phiL, SquareClasses.T, Pi.smul_apply, smul_eq_mul, mulVec_single_one, col_apply,
    star_mul', Q.star_st]
  rw [← conjTranspose_mul, conjTranspose_apply]

/-- **The readout `k_f` of a weight of the right side is realisable**: the map `y ↦ k_{f,y}` from the right colour
wire, a form on the string `𝕏_f`, is up to a scalar a realisable map into the dual of the frame of `𝕏_f`. -/
theorem kfR_scaled {h : ℕ} (W : WeightInputs F h) (w : WR) :
    readMat (rightSide I.system) (some (Sum.inl w)) ∈ ScaledBank D.residuePalette (controlCWire D F.lcR).word
      (Str.frame (framing F) F.lc (.dual (.lst ((rightSide I.system).str (some (Sum.inl w)))))).word
      (controlCWire D F.lcR).cur
      (Str.frame (framing F) F.lc (.dual (.lst ((rightSide I.system).str (some (Sum.inl w)))))).cur
      (controlCWire D F.lcR).chart
      (Str.frame (framing F) F.lc (.dual (.lst ((rightSide I.system).str (some (Sum.inl w)))))).chart := by
  have pp : 0 < 2 * h := by have := W.h_pos; omega
  have hA : (pw (blockMatrix D) (3 + 2 * jR w - 2)).IsHadamard :=
    I.hadW _ (by rw [show (3 : ℤ) + 2 * jR w - 2 = 1 + 2 * jR w by ring]; exact ⟨jR w, by ring⟩)
  set Kr := StepsWeightChannel.chargedRight D pp W.torsion I.hC W.divL W.divR F.lc hA I.h1
  have hS : RealisableC (controlWire D F.lc).toCharged (prodC (controlWire D F.lc).toCharged Kr)
      (StepsWeightChannel.stineW D (3 + 2 * jR w - 2) 1 (I.fR w)) :=
    StepsWeightChannel.stineW_bank D pp W.torsion I.hC W.divL W.divR F.lc F.lcR _ _ (W.conjMarksR w) (W.hfR' w)
      (by rw [W.gradeR' w]; congr 1; ring)
  obtain ⟨c0, hc0, hcol⟩ := I.colR w
  have hn : nn ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨kJ, hkJ, hJ⟩ := StepsWeightLemmaRealisable.isoJ_realisable D F.lc (I.MR w) (F.projMR w) Kr hS
    (κ := c0 / nn) (div_ne_zero hc0 hn) fun y => by
      rw [hcol y]
      ext p x
      simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul,
        StepsWeightChannel.stineW_eq, star_mul', star_natCast, Complex.star_def]
      field_simp
  have hc := bank_dualLeg F.lc (pin_real _) F.FW (bank_toSquare D F.positive F.lc Q)
  have hT : kJ • I.JR w ∈ D.residuePalette.currentCodeMapBank (fun _ => true) (F.FMR w).word
      (fun _ => StepsWeightChannel.passCur D (3 + 2 * jR w - 2) 1) (F.FMR w).cur
      (physicalPinChart (singleHostNumbering (FieldReaderCycle.rightCarryColour q q))) (F.FMR w).chart := hJ
  have hch := bank_chainMR (top := dispType (I.MR w) (blockMatrix D) (3 + 2 * jR w - 2) 1) Q F.FW (F.FMR w) hc hT 3 (jR w)
  have neutral : D.residuePalette.CurrentNeutral true
      (jR w • -(-(2 : Cur)) + StepsWeightChannel.passCur D (3 + 2 * jR w - 2) 1) := by
    simp only [ResiduePalette.CurrentNeutral, ite_true, StepsWeightChannel.passCur, Prod.snd_add, Prod.smul_snd,
      neg_neg, Prod.snd_ofNat]
    push_cast
    rw [nsmul_eq_mul]
    ring
  have hv := vertex_bank F.lcR _ hch neutral
  have hd := conj_toDual F.lcR _ (bend_vector F.lcR _ hv)
  have hκ0 : star (Q.st⁻¹ ^ jR w) * star kJ ≠ 0 :=
    mul_ne_zero (star_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero Q.st_ne_zero))) (star_ne_zero.mpr hkJ)
  have hs := ScaledBank.smul hd (inv_ne_zero hκ0)
  refine Eq.subst (motive := fun N => N ∈ _) ?_ hs
  ext o y
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  rw [chainMR_diag Q ((Q.eWᴴ).map star) (kJ • I.JR w) (phiR Q) (psiJ (I.JR w)) Q.st⁻¹ kJ
    (fun μ y => legR_phiR μ y) (fun g y => by simp only [psiJ, star_star]; rfl) 3 (jR w) o y]
  simp only [star_mul', star_star]
  rw [← mul_assoc, inv_mul_cancel₀ hκ0, one_mul]
  rfl

/-- **The readout `k_f` of a weight of the left side is realisable**: the map `x ↦ k_{f,x}` from the left colour
wire, a form on the string `𝕏_f`, is up to a scalar a realisable map into the dual of the frame of `𝕏_f`. -/
theorem kfL_scaled {h : ℕ} (W : WeightInputs F h) (w : WL) :
    readMat (leftSide I.system) (some (Sum.inl w)) ∈ ScaledBank D.residuePalette (controlCWire D F.lc).word
      (Str.frame (framing F) F.lc (.dual (.lst ((leftSide I.system).str (some (Sum.inl w)))))).word
      (controlCWire D F.lc).cur
      (Str.frame (framing F) F.lc (.dual (.lst ((leftSide I.system).str (some (Sum.inl w)))))).cur
      (controlCWire D F.lc).chart
      (Str.frame (framing F) F.lc (.dual (.lst ((leftSide I.system).str (some (Sum.inl w)))))).chart := by
  have pp : 0 < 2 * h := by have := W.h_pos; omega
  set Kl := StepsWeightChannelLeft.chargedLeft D pp W.torsion I.hC W.divL W.divR F.lc (I.hadTL w).1 (I.hadTL w).2
  have hS : RealisableC (controlWire D F.lcR).toCharged (prodC (controlWire D F.lcR).toCharged Kl)
      (StepsWeightChannelLeft.stineWL D (2 * jL w - 1) (-1) (I.fL w)) :=
    StepsWeightChannelLeft.stineWL_bank D pp W.torsion I.hC W.divL W.divR F.lc F.lcR _ _ (W.conjMarksL w)
      (W.hfL' w) (by rw [W.gradeL' w]; congr 1; ring)
  obtain ⟨c0, hc0, hcol⟩ := I.colL w
  have hn : nn ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨kJ, hkJ, hJ⟩ := StepsWeightLemmaRealisable.isoJ_realisable D F.lcR (I.ML w) (F.projML w) Kl hS
    (κ := c0 / nn) (div_ne_zero hc0 hn) fun y => by
      rw [hcol y]
      ext p x
      simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul,
        StepsWeightChannelLeft.stineWL_eq, star_mul', star_natCast, Complex.star_def]
      field_simp
  have hc := bank_leftToSquare D F.positive F.lc Q
  have hT : kJ • I.JL w ∈ D.residuePalette.currentCodeMapBank (fun _ => false) (F.FML w).word
      (fun _ => StepsWeightChannelLeft.passCurL D (2 * jL w - 1) (-1)) (F.FML w).cur
      (physicalPinChart (singleHostNumbering (⟨Sum.inl, Sum.inl_injective⟩ : Fin q ↪ Fin q ⊕ Fin q)))
      (F.FML w).chart := hJ
  have hch := bank_chainML (top := dispTypeR (I.ML w) (blockMatrix D) (2 * jL w - 1) (-1)) Q F.FW (F.FML w) hc hT 1
    (jL w)
  have neutral : D.residuePalette.CurrentNeutral false
      (jL w • (2 : Cur) + StepsWeightChannelLeft.passCurL D (2 * jL w - 1) (-1)) := by
    simp only [ResiduePalette.CurrentNeutral, Bool.false_eq_true, ite_false, StepsWeightChannelLeft.passCurL,
      Prod.fst_add, Prod.smul_fst, Prod.fst_ofNat]
    push_cast
    rw [nsmul_eq_mul]
    ring
  have hv := vertex_bank F.lc _ hch neutral
  have hd := conj_toDual F.lc _ (bend_vector F.lc _ hv)
  have hκ0 : star (sn (ι := Fin q) ^ jL w) * star kJ ≠ 0 :=
    mul_ne_zero (star_ne_zero.mpr (pow_ne_zero _ (sn_ne_zero' (ι := Fin q)))) (star_ne_zero.mpr hkJ)
  have hs := ScaledBank.smul hd (inv_ne_zero hκ0)
  refine Eq.subst (motive := fun N => N ∈ _) ?_ hs
  ext o y
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  rw [chainML_diag Q (Q.eWᴴ * (pw (blockMatrix D) 2)ᴴ) (kJ • I.JL w) (phiL Q) (psiJ (I.JL w)) (sn (ι := Fin q)) kJ
    (fun μ y => legL_phiL μ y) (fun g y => by simp only [psiJ, star_star]; rfl) 1 (jL w)
    o y]
  simp only [star_mul', star_star]
  rw [← mul_assoc, inv_mul_cancel₀ hκ0, one_mul]
  rfl

end Weights

end SymPlGH.Paper.StepsSystemBV
