module

public import SymPlGH.Paper.Section14RecordProgramOpsM2SizeTokens
public import SymPlGH.Paper.Section14RecordProgramGather

/-!
# The contraction keeps the records small (proof of Lemma 14.23)

The bound of the numbers written by the contraction is at most `2^20 S² (Wb + 1) 2^Lf` for the counts `S` and the
nodes `Lf` of the program after the normal form (`m2OpBound_le`). On a record of the run whose new record is a record
of the run (`MoveSpec` for the contraction), the counts are at most `38 |G|` and the program at most `b` nodes, so the
contraction keeps the records small with the constant `4600 + Wb` (`m2Op_size`), when the wires and scalars of the
rotations of the kit are at most `Wb`; at the kit of the matrix of the datum they are (`routeRot_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem m2OpBound_eq (Y T I D Lr Tn Ib Wb : ℕ) : m2OpBound Y T I D Lr Tn Ib Wb =
    116 * Y + 29 * 2 ^ (Lr + 2 * I) + 29 * Wb + 2 * Lr + 120 * I + 435 * T + 5 * Tn + Ib + 1777 +
      2 * ((D + 1) * (3 * I + 6 * T + 4) * 2 ^ m2Lf T (Lr + 2 * I)) + (9 * T + 6) * 2 ^ m2Lf T (Lr + 2 * I) := by
  unfold m2OpBound m2CoreBound m2NP m2M m2Pm m2Q₁ m2Pb m2Y₁ m2nb
  ring

/-- **The bound of the numbers of the contraction, in powers of two.** -/
theorem m2OpBound_le {Y T I D Lr Tn Ib Wb : ℕ} (hY : Y ≤ 2 ^ Lr) :
    m2OpBound Y T I D Lr Tn Ib Wb ≤
      2 ^ 20 * ((T + I + D + Tn + Ib + 1) ^ 2 * (Wb + 1) * 2 ^ m2Lf T (Lr + 2 * I)) := by
  rw [m2OpBound_eq]
  have hL : m2Lf T (Lr + 2 * I) = Lr + 2 * I + 18 * T + 6 + 3 * m2nb T := rfl
  have h1 : 2 ^ Lr ≤ 2 ^ m2Lf T (Lr + 2 * I) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (Lr + 2 * I) ≤ 2 ^ m2Lf T (Lr + 2 * I) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : Lr < 2 ^ m2Lf T (Lr + 2 * I) := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num)
    (by omega))
  generalize 2 ^ m2Lf T (Lr + 2 * I) = P at *
  generalize 2 ^ (Lr + 2 * I) = Q at *
  set S := T + I + D + Tn + Ib + 1 with hS
  have hS1 : 1 ≤ S := by omega
  have hP : 1 ≤ P := by omega
  have hA1 : S * P ≤ S ^ 2 * (Wb + 1) * P := Nat.mul_le_mul_right _ (by nlinarith)
  have hA2 : (Wb + 1) * P ≤ S ^ 2 * (Wb + 1) * P :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))
  have hA3 : S * S * P ≤ S ^ 2 * (Wb + 1) * P := Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega))
  have hP1 : P ≤ S * P := Nat.le_mul_of_pos_left _ (by omega)
  have hS2 : S ≤ S * P := Nat.le_mul_of_pos_right _ (by omega)
  have hB1 : (D + 1) * (3 * I + 6 * T + 4) * P ≤ 13 * (S * S * P) := by
    have : (D + 1) * (3 * I + 6 * T + 4) ≤ 13 * (S * S) := by nlinarith
    calc (D + 1) * (3 * I + 6 * T + 4) * P ≤ 13 * (S * S) * P := Nat.mul_le_mul_right _ this
      _ = 13 * (S * S * P) := by ring
  have hB2 : (9 * T + 6) * P ≤ 15 * (S * P) := by
    have : 9 * T + 6 ≤ 15 * S := by omega
    calc (9 * T + 6) * P ≤ 15 * S * P := Nat.mul_le_mul_right _ this
      _ = 15 * (S * P) := by ring
  have hB3 : Wb ≤ (Wb + 1) * P := by nlinarith
  generalize S ^ 2 * (Wb + 1) * P = A at *
  generalize (D + 1) * (3 * I + 6 * T + 4) * P = B at *
  generalize (9 * T + 6) * P = C at *
  generalize S * S * P = E at *
  generalize (Wb + 1) * P = F at *
  generalize S * P = G at *
  omega

theorem pow_bound (S W L : ℕ) : 2 ^ 20 * (S ^ 2 * (W + 1) * 2 ^ L) ≤ 2 ^ (20 + 2 * S + (W + 1) + L) := by
  have h1 : S ≤ 2 ^ S := Nat.lt_two_pow_self.le
  have h2 : W + 1 ≤ 2 ^ (W + 1) := Nat.lt_two_pow_self.le
  have h3 : S ^ 2 ≤ 2 ^ (2 * S) := by rw [pow_mul', sq]; exact Nat.mul_le_mul h1 h1 |>.trans (by rw [← sq, ← pow_mul'])
  calc 2 ^ 20 * (S ^ 2 * (W + 1) * 2 ^ L) ≤ 2 ^ 20 * (2 ^ (2 * S) * 2 ^ (W + 1) * 2 ^ L) := by gcongr
    _ = 2 ^ (20 + 2 * S + (W + 1) + L) := by rw [pow_add, pow_add, pow_add]; ring

section Size

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The contraction keeps the records small** (proof of Lemma 14.23), with the constant `4600 + Wb`, when its
records are records of the run (`MoveSpec`) and the wires and scalars of the rotations of the kit are at most `Wb`. -/
theorem m2Op_size (ops : KitFormOps K Kt letters bank Gen)
    (hmove : MoveSpec D K Kt letters decs PM .contraction (m2Op ops)) {Wb : ℕ}
    (hW : ∀ s Q b, ops.rotWire s Q b ≤ Wb) (hR : ∀ R L Q, ops.rotConst R L Q ≤ Wb) :
    MoveSpecSize D K Kt letters decs PM .contraction (m2Op ops) (4600 + Wb) := by
  intro x r r' d hH hA hop
  have hM := hmove x r d hH hA
  rw [hop] at hM
  obtain ⟨hH', -, -, hp, he, -, -⟩ := hM
  have hwl := m2Op_width_le ops hop hH' hp he
  obtain ⟨hparts, -⟩ := width_parts_le hH
  obtain ⟨hparts', -⟩ := width_parts_le hH'
  generalize gsize D x = G at *
  have hsq : G + 1 ≤ (G + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  refine ⟨?_, fun b hb hpn hen ht t htm => ?_⟩
  · have : 400 * (G + 1) ^ 2 ≤ (4600 + Wb) * (G + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
    omega
  · have hb' : 4600 ≤ b := by
      have : 4600 * 1 ≤ (4600 + Wb) * (G + 1) ^ 2 :=
        Nat.mul_le_mul (by omega) (Nat.one_le_pow _ _ (by omega))
      omega
    have hY4 : 4 ≤ 2 ^ b := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    have ht' : AllLe (2 ^ b) r.tokens := fun y hy => (ht y hy).le
    have hLr : r.program.length ≤ b := hpn
    have h1 := m2Op_allLe ops hW hR hY4 hop ht' (T := 38 * G) (I := 38 * G) (D := 38 * G) (Tn := 38 * G)
      (Ib := 38 * G) (by omega) (by omega) (by omega) hLr (by omega) (by omega) t htm
    have h2 := m2OpBound_le (Y := 2 ^ b) (T := 38 * G) (I := 38 * G) (D := 38 * G) (Lr := b) (Tn := 38 * G)
      (Ib := 38 * G) (Wb := Wb) le_rfl
    have h3 := pow_bound (38 * G + 38 * G + 38 * G + 38 * G + 38 * G + 1) Wb (m2Lf (38 * G) (b + 2 * (38 * G)))
    have hL : m2Lf (38 * G) (b + 2 * (38 * G)) = b + 76 * G + 684 * G + 6 + 3 * (1140 * G + 90) := by
      unfold m2Lf m2nb; ring
    have h4 : 2 ^ (20 + 2 * (38 * G + 38 * G + 38 * G + 38 * G + 38 * G + 1) + (Wb + 1) +
        m2Lf (38 * G) (b + 2 * (38 * G))) < 2 ^ (b + (4600 + Wb) * (G + 1)) := by
      apply Nat.pow_lt_pow_right (by norm_num)
      rw [hL]
      have : (4600 + Wb) * (G + 1) = 4600 * G + 4600 + Wb * G + Wb := by ring
      omega
    omega

end Size

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
  SymPlGH.Paper.Section14Record

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- The bound of the wires and scalars of the rotations of the route. -/
def routeRotBound : ℕ := 8 * vacBound X + 8 * (rotPairs X).length + 10

/-- **The wires and scalars of the rotations of the route are bounded.** -/
theorem routeRot_le (r : ℕ) : (∀ s Q b, (routeFormOps X r).rotWire s Q b ≤ routeRotBound X) ∧
    ∀ R L Q, (routeFormOps X r).rotConst R L Q ≤ routeRotBound X := by
  refine ⟨fun s Q b => ?_, fun R L Q => ?_⟩
  · show bankBlock s _ ≤ _
    have := vacuumOf_le X ((routeExtraction X).transported (expandW (routeBlocks X).wl Q)
      ((routeExtraction X).vacLetter ((routeBanks X).vacOf b)))
    unfold bankBlock routeRotBound
    have : s.toNat ≤ 1 := Bool.toNat_le s
    omega
  · have := routeRotConst_lt X r R L Q
    unfold routeRotBound; omega

end Route

end SymPlGH.Paper.Section14RecordKit
