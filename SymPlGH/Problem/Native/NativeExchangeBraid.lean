module

public import SymPlGH.Problem.Native.NativeMatrixProbeHalfBraid
public import SymPlGH.Problem.CurrentFiveRailReturn
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance

/-!
# Braid relations for placed neutral exchanges

The original COPY operations pay the five-rail comparison. Its
common transparent point is the uniform host unit of the two
placed passages through the same carrier.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeProbeExchange

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]
  {p : Fin a → Bool} {q : Fin b → Bool} {x : Fin c → Bool}
  {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ}
  {H : Matrix (Fin c → Fin l ⊕ Fin r) X ℂ}

local notation "emb" => P.field.complexEmbedding

private theorem append_zero_currents (R : ResiduePalette P) (n m : ℕ) :
    Fin.append (0 : Fin n → R.PortCurrent) (0 : Fin m → R.PortCurrent) = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Fin.append_left, Fin.append_right, Pi.zero_apply]

/-- The native probe exchange lies in the current code map bank. -/
theorem mem_currentCodeMapBank (E : NativeProbeExchange R emb p q J K) :
    E.exchange ∈ R.currentCodeMapBank (Fin.append p q) (Fin.append q p)
      (Fin.append 0 0) (Fin.append 0 0) (orderedProductChart J K) (orderedProductChart K J) := by
  rw [append_zero_currents, append_zero_currents]
  exact ⟨E.placement,E.scale,E.scaleLive,E.read⟩

/-- A placed exchange has orthogonal resolutions on both probes. -/
theorem block_resolutions (E : NativeProbeExchange R emb p q J K) :
    CheckerboardBlockProjections E.exchange ∧ CheckerboardBlockProjections (secondProbeExchange E.exchange) := by
  have swapped := reindexPassage_unitary (Equiv.prodComm A B) (Equiv.prodComm B A) E.exchange E.iso E.coiso
  refine ⟨checkerboardBlockProjections_of_copyNatural E.exchange E.iso E.coiso E.copyLeft ?_,
    checkerboardBlockProjections_of_copyNatural (secondProbeExchange E.exchange) swapped.1 swapped.2 E.copyRight ?_⟩
  · intro a
    ext i j
    simpa only [Matrix.sum_apply,Matrix.one_apply,passageBlock] using E.units.first i a j
  · intro a
    ext i j
    simpa only [Matrix.sum_apply,Matrix.one_apply,passageBlock,secondProbeExchange,
      Matrix.submatrix_apply,Equiv.prodComm_apply,Prod.swap_prod_mk] using E.units.second a i j

theorem adjoint_second_blocks {T : Matrix (B × A) (A × B) ℂ}
    (laws : CheckerboardBlockProjections T) : CheckerboardBlockProjections (secondProbeExchange Tᴴ) := by
  have same (a b : A) : passageBlock (secondProbeExchange Tᴴ) a b = passageBlock T b a := by
    ext i j
    exact congrFun₂ (laws.hermitian b a).eq i j
  refine ⟨fun a b => ?_,fun a b c => ?_,fun a b c => ?_,fun a => ?_,fun a => ?_⟩
  · rw [same]
    exact laws.hermitian b a
  · simp only [same]
    exact laws.columnProduct a b c
  · simp only [same]
    exact laws.rowProduct a b c
  · simpa only [same] using laws.columnSum a
  · simpa only [same] using laws.rowSum a

/-- Reverse a paid neutral exchange by the genuine reflected
rectangle, with the same coordinate COPY and unit laws. -/
def inverse (F : NativeProbeExchange R emb p q J K)
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (keep : ∀ t, emb (conj t) = star (emb t))
    (edge : ∀ i j, emb (P.block i j ^ (M.period - 1)) = star (emb (P.block i j)))
    (left : ∀ i a, emb (P.leftFields.get (M.leftLabel i) a) = star (emb (P.leftFields.get i a)))
    (right : ∀ i a, emb (P.rightFields.get (M.rightLabel i) a) = star (emb (P.rightFields.get i a))) :
    NativeProbeExchange R emb q p K J := by
  let T := F.exchange
  have orig := F.block_resolutions
  have flipped : secondProbeExchange (secondProbeExchange T)ᴴ = Tᴴ := by
    ext ⟨i,j⟩ ⟨a,b⟩
    rfl
  have l : CheckerboardBlockProjections Tᴴ := flipped ▸ adjoint_second_blocks orig.2
  have r : CheckerboardBlockProjections (secondProbeExchange Tᴴ) := adjoint_second_blocks orig.1
  refine ⟨Tᴴ,?_,?_,(matrixPassNatural_copyProduct_iff _).mpr l.rowProduct,
    (matrixPassNatural_copyProduct_iff _).mpr r.rowProduct,?_, F.placement.adjoint M,
    conj F.scale,(map_ne_zero conj).mpr F.scaleLive,?_⟩
  · rw [Matrix.conjTranspose_conjTranspose]
    exact F.coiso
  · rw [Matrix.conjTranspose_conjTranspose]
    exact F.iso
  · exact F.units.adjoint (probeExchange_reflection_of_hermitian _ orig.1.hermitian orig.2.hermitian)
  · rw [F.placement.table_map_adjoint M emb edge left right,F.read,Matrix.conjTranspose_smul,← keep]
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,T]

private theorem fixes_hostUnit (E : NativeProbeExchange R emb p x J H) (a : A) :
    passageBlock E.exchange a a *ᵥ (fun _ : X => 1) = fun _ => 1 := by
  funext i
  simpa only [Matrix.mulVec, dotProduct, passageBlock, mul_one, ite_true] using E.units.second i a a

/-- Any three of the original paid exchanges satisfy the mixed
half-braid, at the unchanged host chart and with its uniform point. -/
theorem probeHalfBraid_of_finiteRays [Nonempty A] [Nonempty B] [Nonempty X]
    (F : NativeProbeExchange R emb p q J K) (G : NativeProbeExchange R emb p x J H)
    (E : NativeProbeExchange R emb q x K H)
    (jIso : Jᴴ * J = 1) (kIso : Kᴴ * K = 1) (hIso : Hᴴ * H = 1)
    (copyA : coordinateCopy (C := A) ∈ R.currentCodeMapBank p (Fin.append p p) 0 (Fin.append 0 0)
      J (orderedProductChart J J))
    (copyB : coordinateCopy (C := B) ∈ R.currentCodeMapBank q (Fin.append q q) 0 (Fin.append 0 0)
      K (orderedProductChart K K))
    (wireA : (1 : Matrix A A ℂ) ∈ R.currentCodeMapBank p p 0 0 J J)
    (wireB : (1 : Matrix B B ℂ) ∈ R.currentCodeMapBank q q 0 0 K K)
    (wireX : (1 : Matrix X X ℂ) ∈ R.currentCodeMapBank x x 0 0 H H)
    (M : MarkedMirrorPlacement R)
    (edge : ∀ i j, emb (P.block i j ^ (M.period - 1)) = star (emb (P.block i j)))
    (left : ∀ i a, emb (P.leftFields.get (M.leftLabel i) a) = star (emb (P.leftFields.get i a)))
    (right : ∀ i a, emb (P.rightFields.get (M.rightLabel i) a) = star (emb (P.rightFields.get i a)))
    (conj : P.field.K →+* P.field.K) (keep : ∀ t, emb (conj t) = star (emb t))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (fiveRailWord p q x) (fiveRailWord p q x))).Finite) :
    ProbeHalfBraid F.exchange G.exchange E.exchange := by
  let η : X → ℂ := fun _ => 1
  have live : η ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.choice ‹Nonempty X›))
  exact R.probeHalfBraid_of_currentHost jIso kIso hIso F.exchange G.exchange E.exchange
    F.iso F.coiso G.coiso E.coiso F.copyLeft F.copyRight G.copyLeft E.copyLeft F.units
    η live (fixes_hostUnit G) (fixes_hostUnit E) (mem_currentCodeMapBank F) (mem_currentCodeMapBank G)
    (mem_currentCodeMapBank E) copyA copyB wireA wireB wireX M edge left right conj keep finite

end SymPlGH.TwoSorted.NativeProbeExchange
