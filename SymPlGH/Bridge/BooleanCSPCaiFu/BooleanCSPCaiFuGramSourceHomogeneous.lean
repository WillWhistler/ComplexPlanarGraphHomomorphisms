module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGramSourceSamples
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGramMultilinearHomogeneous
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWMarkedDiagonalSource
public import SymPlGH.Problem.Nonplanar.NonplanarCSPSelectiveRaw

/-!
# Homogeneous value of the literal right binary mark

The marked rows retain their exact public positions and ordered port
names. Their table may have off-diagonal entries; the coefficient
vector is grouped by subsets of marked rows, independently of the two
scalar coordinates used in any physical sample.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity
open SymPlGH.Problem.CSP (list_prod_filter_map_eq_prod_ite)
open scoped Matrix BigOperators Classical

noncomputable section

variable (P : Presentation 2)

def BooleanCSPCaiFuGramSourceHomogeneous.markedRows (code : RawCode) : List (Row code.edgeCount) :=
  code.right.filter (fun row => decide (row.label = P.palette.right.length))
open BooleanCSPCaiFuGramSourceHomogeneous

def BooleanCSPCaiFuGramSourceHomogeneous.unmarkedRows (code : RawCode) : List (Row code.edgeCount) :=
  code.right.filter (fun row => decide (row.label ≠ P.palette.right.length))

def rowColors {e : ℕ} (assignment : Fin e → Fin 2) (row : Row e) :
    Fin 2 × Fin 2 :=
  ((row.ports[0]?.map assignment).getD 0,
    (row.ports[1]?.map assignment).getD 0)

def BooleanCSPCaiFuGramSourceHomogeneous.baseWeight (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2) : P.K :=
  (code.left.map (rowValue P.palette.left assignment)).prod *
    ((unmarkedRows P code).map (rowValue P.palette.right assignment)).prod

def BooleanCSPCaiFuGramSourceHomogeneous.firstWeight (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2)
    (i : Fin (caiFuMarkedRightDiagonalDegree P.palette code)) : P.K :=
  let pair := rowColors assignment ((markedRows P code).get i)
  if pair.1 = pair.2 then 1 else 0

def BooleanCSPCaiFuGramSourceHomogeneous.secondWeight (G : Matrix (Fin 2) (Fin 2) P.K)
    (code : RawCode) (assignment : Fin code.edgeCount → Fin 2)
    (i : Fin (caiFuMarkedRightDiagonalDegree P.palette code)) : P.K :=
  let pair := rowColors assignment ((markedRows P code).get i)
  G pair.1 pair.2

/-- The same coefficient vector serves every selected Gram-power
query and the virtual right equality target. -/
def caiFuGramMarkedCoefficient (G : Matrix (Fin 2) (Fin 2) P.K)
    (code : RawCode) :
    Fin (caiFuMarkedRightDiagonalDegree P.palette code + 1) → P.K :=
  binaryUniformAssignmentCoefficient (baseWeight P code)
    (firstWeight P code) (secondWeight P G code)

private theorem row_cases {e : ℕ}
    (side : List (Statement.Signature P.K 2)) (sig : Statement.Signature P.K 2)
    (row : Row e) (valid : row.Valid (side ++ [sig])) :
    (row.label = side.length → row.ports.length = sig.arity) ∧
      (row.label ≠ side.length → row.Valid side) := by
  obtain ⟨bound, arity⟩ := valid
  constructor
  · intro marked
    have same : (side ++ [sig]).get ⟨row.label, bound⟩ = sig := by
      rw [List.get_eq_getElem, List.getElem_append_right marked.ge]
      simp [marked]
    simpa only [same] using arity
  · intro unmarked
    have existing : row.label < side.length := by simp at bound; omega
    refine ⟨existing, ?_⟩
    simpa only [List.get_eq_getElem, List.getElem_append_left existing] using arity

private theorem markedRowValue_exact {e : ℕ}
    (side : List (Statement.Signature P.K 2))
    (M G : Matrix (Fin 2) (Fin 2) P.K) (a b : P.K)
    (htable : ∀ x y : Fin 2,
      M x y = a * (if x = y then 1 else 0) + b * G x y)
    (assignment : Fin e → Fin 2) (row : Row e)
    (marked : row.label = side.length) (binary : row.ports.length = 2) :
    rowValue (side ++ [caiFuGramMatrixSignature P M]) assignment row =
      let pair := rowColors assignment row
      a * (if pair.1 = pair.2 then 1 else 0) + b * G pair.1 pair.2 := by
  let sig := caiFuGramMatrixSignature P M
  have bound : row.label < (side ++ [sig]).length := by simp [marked]
  have lookup : (side ++ [sig]).get ⟨row.label, bound⟩ = sig := by
    rw [List.get_eq_getElem, List.getElem_append_right marked.ge]
    simp [marked]
  let evaluate (s : Statement.Signature P.K 2) :=
    if h : row.ports.length = s.arity then
      s.table (fun port => assignment (row.ports.get
        ⟨port.val, by simp [h, port.isLt]⟩))
    else 0
  have eval : rowValue (side ++ [sig]) assignment row = evaluate sig := by
    rw [rowValue, dite_eq_left bound]
    exact congrArg evaluate lookup
  rw [eval]
  simp [evaluate, sig, caiFuGramMatrixSignature, rowColors, binary]
  simpa only [mul_ite, mul_one, mul_zero] using (htable _ _)

private theorem rightProduct_exact (code : RawCode)
    (M G : Matrix (Fin 2) (Fin 2) P.K) (a b : P.K)
    (htable : ∀ x y : Fin 2,
      M x y = a * (if x = y then 1 else 0) + b * G x y)
    (valid : ∀ row ∈ code.right,
      row.Valid (P.palette.right ++ [caiFuGramMatrixSignature P M]))
    (assignment : Fin code.edgeCount → Fin 2) :
    (code.right.map (rowValue
      (P.palette.right ++ [caiFuGramMatrixSignature P M]) assignment)).prod =
      ((unmarkedRows P code).map (rowValue P.palette.right assignment)).prod *
        ∏ i : Fin (caiFuMarkedRightDiagonalDegree P.palette code),
          (a * firstWeight P code assignment i +
            b * secondWeight P G code assignment i) := by
  classical
  let f (row : Row code.edgeCount) : P.K :=
    let pair := rowColors assignment row
    a * (if pair.1 = pair.2 then 1 else 0) + b * G pair.1 pair.2
  have indexed :
      (∏ i : Fin (caiFuMarkedRightDiagonalDegree P.palette code),
        (a * firstWeight P code assignment i +
          b * secondWeight P G code assignment i)) =
        ((markedRows P code).map f).prod := by
    change (∏ i : Fin (markedRows P code).length,
      f (markedRows P code)[i.val]) = _
    calc
      _ = (List.ofFn (fun i : Fin (markedRows P code).length =>
          f (markedRows P code)[i.val])).prod :=
        List.prod_ofFn.symm
      _ = _ := by rw [List.ofFn_getElem_eq_map]
  rw [indexed]
  unfold unmarkedRows markedRows
  rw [list_prod_filter_map_eq_prod_ite, list_prod_filter_map_eq_prod_ite,
    ← List.prod_map_mul]
  congr 1
  apply List.map_congr_left
  intro row member
  let sig := caiFuGramMatrixSignature P M
  obtain ⟨binary, existing⟩ := row_cases P P.palette.right sig row (valid row member)
  by_cases marked : row.label = P.palette.right.length
  · have h := markedRowValue_exact P P.palette.right M G a b htable assignment row
      marked (binary marked)
    simpa [marked, Function.comp_apply, f, mul_ite] using h
  · simpa [marked] using rowValue_append P.palette.right [sig] assignment row
      (existing marked)

/-- Every literal encoded source value at table `aI+bG` is the
homogeneous polynomial of its source-independent coefficient vector. -/
theorem caiFuGramMarkedSource_value_eq_homogeneous
    (G M : Matrix (Fin 2) (Fin 2) P.K) (a b : P.K)
    (htable : ∀ x y : Fin 2,
      M x y = a * (if x = y then 1 else 0) + b * G x y)
    (input : PlaneInput (P.extend [] [caiFuGramMatrixSignature P M])) :
    planarHolantTarget (P.extend [] [caiFuGramMatrixSignature P M]) input =
      guoWilliamsDiagonalHomogeneousValue
        (caiFuGramMarkedCoefficient P G input.val) a b := by
  unfold caiFuGramMarkedCoefficient
  rw [← binaryUniformAssignmentSum_eq_homogeneous]
  change holant (P.palette.extend [] [caiFuGramMatrixSignature P M]) input.val = _
  unfold holant Palette.extend
  simp only [List.append_nil]
  apply Finset.sum_congr rfl
  intro assignment _
  rw [rightProduct_exact P input.val M G a b htable input.property.1.2.1 assignment]
  unfold baseWeight
  ring

private theorem rightEqualitySignature_eq_gramIdentity :
    (caiFuRightEqualitySignature : Statement.Signature P.K 2) =
      caiFuGramMatrixSignature P (1 : Matrix (Fin 2) (Fin 2) P.K) := by
  unfold caiFuRightEqualitySignature caiFuGramMatrixSignature
  congr 1

/-- The temporary right-EQ₂ source is the all-identity evaluation
of exactly the same coefficient vector used by every power query. -/
theorem caiFuVirtualRightEqualitySource_value_eq_homogeneous
    (G : Matrix (Fin 2) (Fin 2) P.K)
    (input : PlaneInput (P.extend [] [caiFuRightEqualitySignature])) :
    planarHolantTarget (P.extend [] [caiFuRightEqualitySignature]) input =
      guoWilliamsDiagonalHomogeneousValue
        (caiFuGramMarkedCoefficient P G input.val) 1 0 := by
  have hsig := rightEqualitySignature_eq_gramIdentity P
  let rew : PlaneInput
      (P.extend [] [caiFuGramMatrixSignature P
        (1 : Matrix (Fin 2) (Fin 2) P.K)]) :=
    ⟨input.val, by
      let code : RawCode := input.val
      have hvalid : code.WellFormed
          (P.palette.extend [] [caiFuRightEqualitySignature]) := input.property.1
      have hnew : code.WellFormed
          (P.palette.extend [] [caiFuGramMatrixSignature P 1]) := by
        simpa only [hsig] using hvalid
      exact ⟨hnew, input.property.2⟩⟩
  have value := caiFuGramMarkedSource_value_eq_homogeneous P G 1 1 0
    (by intro x y; simp [Matrix.one_apply]) rew
  change holant (P.palette.extend [] [caiFuRightEqualitySignature]) input.val = _
  change holant (P.palette.extend [] [caiFuGramMatrixSignature P 1]) rew.val = _ at value
  simpa only [← hsig, rew] using value

/-- The source-paid `i`-th physical query evaluates the same marked-row
polynomial at the two Cayley–Hamilton coordinates of `G^(i+1)`. -/
theorem caiFuBinaryGramSampleQueryProgram_homogeneousValue
    (copy : CaiFuNamedLeftCopyTwo P.palette)
    (right : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (binary : Fin 2 → Fin 2 → P.K)
    (htable : ∀ u v : Fin 2, right.sourceValue ![u,v] = binary u v)
    (rightFree : right.gadget.shape.circles = 0)
    (input : PlaneInput (P.extend [] [caiFuRightEqualitySignature]))
    (i : Fin (caiFuMarkedRightDiagonalDegree P.palette input.val + 1)) :
    let G := caiFuBinaryLeftGramMatrix P binary
    planarHolantTarget P
        ((caiFuBinaryGramSampleQueryProgram P copy right).run (input, i.val)) =
      guoWilliamsDiagonalHomogeneousValue
        (caiFuGramMarkedCoefficient P G input.val)
        (binaryGramSampleIdentityCoefficient G i)
        (binaryGramSampleGramCoefficient G i) := by
  dsimp only
  let G := caiFuBinaryLeftGramMatrix P binary
  let n := (List.replicate i.val ()).length + 1
  let pair := binaryMatrixPowerPair G.trace G.det n
  have hmatrix (u v : Fin 2) :
      (G ^ n) u v =
        pair.1 * (if u = v then 1 else 0) + pair.2 * G u v := by
    have h := congrFun (congrFun (binaryMatrixPower_eq_pair G n) u) v
    simpa only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero] using h
  rw [caiFuBinaryGramSampleQueryProgram_value P copy right binary
    htable rightFree input i]
  change holant
    (P.palette.extend [] [caiFuGramMatrixSignature P (G ^ n)])
    (caiFuGramPowerReweight P binary (List.replicate i.val ()) input).val = _
  have value := caiFuGramMarkedSource_value_eq_homogeneous P G
    (G ^ n) pair.1 pair.2 hmatrix
    (caiFuGramPowerReweight P binary (List.replicate i.val ()) input)
  change holant
    (P.palette.extend [] [caiFuGramMatrixSignature P (G ^ n)])
    (caiFuGramPowerReweight P binary (List.replicate i.val ()) input).val = _ at value
  simpa only [G, n, pair, List.length_replicate,
    caiFuGramPowerReweight_val, binaryGramSampleIdentityCoefficient,
    binaryGramSampleGramCoefficient]
    using value

end

end SymPlGH.Bridge
