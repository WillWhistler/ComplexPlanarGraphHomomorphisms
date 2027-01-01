module

public import SymPlGH.Core.Code.CodeDiagramLocalPairTest
public import SymPlGH.Problem.Native.NativeReferenceCodeCut
public import SymPlGH.Core.Physical.PhysicalCopyPartitionComparison

/-!
# The exact outer regular projection of an original code

The COPY equality tests are individual marked diagrams with
positive integral normalizing traces. Their normalized values
and the occupied identity give the regular projection as a
fixed linear read in the original field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeCodeDiagramPlacement

open SymPlGH CopyPartition Matrix
open scoped Classical Matrix BigOperators

variable {l r width m : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {emb : P.field.K →+* ℂ} {side : Bool} {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  {S : CodeDiagramSeed X} (D : NativeCodeDiagramPlacement R side width emb S)

local notation "K" => P.field.K
local notation "Fine" => (Fin (width * (m+2)) → Fin l ⊕ Fin r)
local notation "Active" => NativeReferenceChart.cut (D.occupiedReference (m+2))

variable (square : S.exchange * S.exchange = 1) (braid : SatisfiesAdjacentBraid S.exchange)
  (self : S.exchangeᴴ = S.exchange)
  (fix : ∀ c x, S.exchange x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (copy : CodeDiagramWord.CopyRead S)
  (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
  (edge : ∀ x y, P.block x y ^ (M.period - 1) = conj (P.block x y))
  (left : ∀ k x, P.leftFields.get (M.leftLabel k) x = conj (P.leftFields.get k x))
  (right : ∀ k x, P.rightFields.get (M.rightLabel k) x = conj (P.rightFields.get k x))
  (compatible : ∀ x, emb (conj x) = star (emb x))

include D self fix copy M conj edge left right compatible in
/-- Recover each individual tested projection in the original
fine coordinates by dividing its trace by the known positive
integer trace of the code diagram. -/
theorem exists_fieldCopyPairTest (i j : Fin (m+2)) :
    ∃ T : Matrix Fine Fine K, T.map emb = (Active).linearTable (Active)
      (physicalCopyPairTest S.exchange square braid i j) := by
  obtain ⟨d,readD⟩ := S.exists_copyPairTestDiagram square braid copy self fix i j
  obtain ⟨k,kpos,traceT⟩ := S.exists_posTrace_copyPairTest square braid i j
  let G := D.realize M conj edge left right compatible d
  let scale := Matrix.trace G.placed.table / (k : K)
  have scaleRead : emb scale = G.scale := by
    have traceRead := congrArg Matrix.trace G.read
    rw [Matrix.trace_smul,Matrix.trace_mul_cycle,D.isometric,Matrix.one_mul] at traceRead
    have normalizedTrace : Matrix.trace (S.read d) = (k : ℂ) :=
      (congrArg Matrix.trace readD).trans traceT
    have rawTrace : Matrix.trace (G.placed.table.map emb) = G.scale * (k : ℂ) := by
      simpa only [normalizedTrace,smul_eq_mul] using traceRead
    have traceField : Matrix.trace (G.placed.table.map emb) = emb (Matrix.trace G.placed.table) := by
      simp only [Matrix.trace,Matrix.diag_apply,Matrix.map_apply,map_sum]
    dsimp only [scale]
    rw [map_div₀,map_natCast,← traceField,rawTrace]
    exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr kpos.ne')
  refine ⟨scale⁻¹ • G.placed.table,?_⟩
  have deScale : (scale⁻¹ • G.placed.table).map emb = (emb scale)⁻¹ • G.placed.table.map emb := by
    ext y x
    change emb (scale⁻¹ * G.placed.table y x) = (emb scale)⁻¹ * emb (G.placed.table y x)
    rw [map_mul,map_inv₀]
  rw [deScale,scaleRead,G.read,smul_smul,inv_mul_cancel₀ G.nonzero,one_smul,readD]
  change _ = (↑((1 : ℂˣ) / 1) : ℂ) •
    (D.inclusion (m+2) * physicalCopyPairTest S.exchange square braid i j * (D.inclusion (m+2))ᴴ)
  simp

variable (natural : SatisfiesCopyNaturality S.exchange)

include D self fix copy M conj edge left right compatible natural in
/-- The full original regular projection is the product of the
complementary equality tests in the occupied corner. Every
operation in this fixed read is carried out over the source field. -/
theorem exists_originalFieldRegularProjection :
    ∃ O : Matrix Fine Fine K, O.map emb = (Active).linearTable (Active)
      (physicalDistinctTupleProjection (n := m) S.exchange square braid self fix natural).val := by
  choose tests read using fun i j : Fin (m+2) =>
    D.exists_fieldCopyPairTest square braid self fix copy M conj edge left right compatible i j
  let E := physicalEqualityAlgebra (n := m) S.exchange square braid
  let _ : CommRing E := physicalEqualityAlgebraCommRing (n := m) S.exchange square braid self fix natural
  let fac (ij : Fin (m+2) × Fin (m+2)) : E := 1 - equalityElement S.exchange square braid ij.1 ij.2
  let typed := (Finset.univ : Finset (Fin (m+2) × Fin (m+2))).filter (fun ij => ij.1 ≠ ij.2)
  let identity : Matrix Fine Fine K := (Active).fieldIdentity
  have identityRead : identity.map emb = (Active).linearTable (Active) 1 :=
    NativePacketCut.fieldIdentity_map (Active)
  let build (pairs : List (Fin (m+2) × Fin (m+2))) : Matrix Fine Fine K :=
    pairs.foldr (fun ij tail => (identity - tests ij.1 ij.2) * tail) identity
  have readFactor (ij : Fin (m+2) × Fin (m+2)) :
      (identity - tests ij.1 ij.2).map emb = (Active).linearTable (Active) (fac ij).val := by
    have mapSub : (identity - tests ij.1 ij.2).map emb = identity.map emb - (tests ij.1 ij.2).map emb := by
      ext y x
      exact map_sub emb (identity y x) (tests ij.1 ij.2 y x)
    rw [mapSub,identityRead,read]
    let T := physicalCopyPairTest S.exchange square braid ij.1 ij.2
    let I : Matrix (Fin (m+2) → X) (Fin (m+2) → X) ℂ := 1
    change (Active).linearTable (Active) I - (Active).linearTable (Active) T = (Active).linearTable (Active) (I - T)
    let J := D.inclusion (m+2)
    let gauge : ℂ := ↑((1 : ℂˣ) / 1)
    change gauge • (J * I * Jᴴ) - gauge • (J * T * Jᴴ) = gauge • (J * (I - T) * Jᴴ)
    rw [Matrix.mul_sub,Matrix.sub_mul,smul_sub]
  have readProduct (pairs : List (Fin (m+2) × Fin (m+2))) :
      (build pairs).map emb = (Active).linearTable (Active) (pairs.map fac).prod.val := by
    induction pairs with
    | nil => exact identityRead
    | cons ij rest ih =>
      change (((identity - tests ij.1 ij.2) * build rest)).map emb = _
      rw [Matrix.map_mul,readFactor,ih,List.map_cons,List.prod_cons]
      exact NativePacketCut.linearTable_mul (Active) (Active) (Active) (rest.map fac).prod.val (fac ij).val
  refine ⟨build typed.toList,?_⟩
  rw [readProduct,Finset.prod_map_toList]
  have equalProduct : typed.prod fac = physicalDistinctTupleProjection (n := m)
      S.exchange square braid self fix natural := by
    unfold physicalDistinctTupleProjection distinctTupleProjection
    dsimp only
    exact Finset.prod_congr (by ext ij; simp [typed]) (fun _ _ => rfl)
  exact congrArg (fun a : E => (Active).linearTable (Active) a.val) equalProduct

end SymPlGH.TwoSorted.NativeCodeDiagramPlacement
