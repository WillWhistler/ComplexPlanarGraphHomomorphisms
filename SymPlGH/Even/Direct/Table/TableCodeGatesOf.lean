module

public import SymPlGH.Even.Direct.Table.TableCurrentCubes
public import SymPlGH.Even.Support.CarryOwnGates

/-!
# The gate squares of the codes of the replay table

See Section 14. The packet of every key has the
cubes of the two codes other than the class code with both strands: a carry by the source cube of its packet
restricted to the atoms of the opposite code (`carryGate_right_left`, `carryGate_left_right`) and by the own square
of the identity current for the own code (`carryGate_right_right`, `carryGate_left_left`); a current at the source
one, a pad and a field current by the own gate and the opposite gate of its bank (`bankL_ownCube`,
`bankL_oppositeCube`, `bankR_ownCube`, `bankR_oppositeCube`). Hence the gate squares of the codes
(`EvenTableLetters.codeGates`), the hypothesis of the code squares of the letter transports
(`EvenTableLetters.transportCodeSquares`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Even.Support FieldReaderCycle
open scoped Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The cubes of the packet of a carry** (Lemma 14.24, at `W` with `P = Q_(s')`, `A = A_s` and with `P = Q_s`,
`A = A_s`). -/
theorem packetCodeCube_carry (tag : RightCarryLabel period phasePeriod) (c : ℕ) (hc : c ≤ 2) (hc2 : c ≠ 2)
    (s : Bool) : E.PacketCodeCube c s (.inl (.inl tag)) := by
  obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
  · cases s
    · exact carryGate_right_left E tag
    · exact carryGate_right_right E tag
  · cases s
    · exact carryGate_left_left E tag
    · exact carryGate_left_right E tag

include fixed finite in
/-- **The cubes of the packet of a current of `Bank_L`** at the source one. -/
theorem packetCodeCube_bankL (x : DL.Label) (c : ℕ) (hc : codeOfNat c ≠ .classCode) (s : Bool) :
    E.PacketCodeCube c s (.inl (.inr (.inl x))) := by
  have hRead : (E.codeReads (.inl (.inr (.inl x))) (codeOfNat c)).operator =
      restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
        (mixedProbePassage (codeStrandL D DL DR C (nativeSourceOne C.large) (codeOfNat c))
          (codeStrandL D DL DR C (nativeSourceOne C.large) (codeOfNat c))) := by
    have h := E.codeRestricted (.inl (.inr (.inl x))) (codeOfNat c)
    change _ = _ at h
    rw [h, E.probeL_pass]
  unfold PacketCodeCube
  rw [hRead]
  cases s
  · have own : (packetPassage (entranceTableSegment D DL DR C (.inl (.inr (.inl x)))).packet false).operator =
        ownPass D DL x :=
      (DL.selectedBankPacket DR.control x (C.source DL.control (nativeSourceOne C.large))).ownRead
    rw [own]
    exact E.bankL_ownCube x _ _ (codeOfNat c) hc
  · have opp : (packetPassage (entranceTableSegment D DL DR C (.inl (.inr (.inl x)))).packet true).operator =
        restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
          (mixedProbePassage (checkerboardSourceCrossing (C.source DL.control (nativeSourceOne C.large)).matrix)
            (checkerboardSourceCrossing (C.source DL.control (nativeSourceOne C.large)).matrix)) :=
      (DL.selectedBankPacket DR.control x (C.source DL.control (nativeSourceOne C.large))).oppositeRead
    rw [opp]
    exact E.bankL_oppositeCube fixed finite x _ _ (codeOfNat c) hc

include fixed finite in
/-- **The cubes of the packet of a current of `Bank_R`** at the source one. -/
theorem packetCodeCube_bankR (y : DR.Label) (c : ℕ) (hc : codeOfNat c ≠ .classCode) (s : Bool) :
    E.PacketCodeCube c s (.inl (.inr (.inr y))) := by
  have hRead : (E.codeReads (.inl (.inr (.inr y))) (codeOfNat c)).operator =
      restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
        (mixedProbePassage (codeStrandR D DL DR C (nativeSourceOne C.large) (codeOfNat c))
          (codeStrandR D DL DR C (nativeSourceOne C.large) (codeOfNat c))) := by
    have h := E.codeRestricted (.inl (.inr (.inr y))) (codeOfNat c)
    change _ = _ at h
    rw [h, E.probeR_pass]
  unfold PacketCodeCube
  rw [hRead]
  cases s
  · have opp : (packetPassage (entranceTableSegment D DL DR C (.inl (.inr (.inr y)))).packet false).operator =
        restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
          (mixedProbePassage
            (checkerboardSourceCrossing ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control).matrix)
            (checkerboardSourceCrossing ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control).matrix)) :=
      (DR.selectedBankPacket DL.control y
        ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control)).oppositeRead
    rw [opp]
    exact E.bankR_oppositeCube fixed finite y _ _ (codeOfNat c) hc
  · have own : (packetPassage (entranceTableSegment D DL DR C (.inl (.inr (.inr y)))).packet true).operator =
        ownPass D DR y :=
      (DR.selectedBankPacket DL.control y ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control)).ownRead
    rw [own]
    exact E.bankR_ownCube y _ _ (codeOfNat c) hc

include fixed finite in
/-- **The cubes of the packet of a pad of the shore L** on the path `a → b`. -/
theorem packetCodeCube_padL (a b : NativeSourceUnit period phasePeriod) (c : ℕ) (hc : codeOfNat c ≠ .classCode)
    (s : Bool) : E.PacketCodeCube c s (.inr (.inl (false, a, b))) := by
  have hRead : (E.codeReads (.inr (.inl (false, a, b))) (codeOfNat c)).operator =
      restrictProbePassage (L.carriedAtomProbeChart DL.identityBankLabel.selected.representative DL.root)
        (mixedProbePassage (codeStrandL D DL DR C a (codeOfNat c)) (codeStrandL D DL DR C b (codeOfNat c))) := by
    have h := E.codeRestricted (.inr (.inl (false, a, b))) (codeOfNat c)
    change _ = _ at h
    rw [h, E.probeL_pass, E.probeL_pass]
  unfold PacketCodeCube
  rw [hRead]
  cases s
  · have own : (packetPassage (entranceTableSegment D DL DR C (.inr (.inl (false, a, b)))).packet false).operator =
        ownPass D DL DL.identityBankLabel :=
      (DL.selectedBankPathPacket DR.control DL.identityBankLabel (C.source DL.control a)
        (C.source DL.control b)).ownRead
    rw [own]
    exact E.bankL_ownCube DL.identityBankLabel a b (codeOfNat c) hc
  · have opp : (packetPassage (entranceTableSegment D DL DR C (.inr (.inl (false, a, b)))).packet true).operator =
        restrictProbePassage (L.carriedAtomProbeChart DL.identityBankLabel.selected.representative DL.root)
          (mixedProbePassage (checkerboardSourceCrossing (C.source DL.control a).matrix)
            (checkerboardSourceCrossing (C.source DL.control b).matrix)) :=
      (DL.selectedBankPathPacket DR.control DL.identityBankLabel (C.source DL.control a)
        (C.source DL.control b)).oppositeRead
    rw [opp]
    exact E.bankL_oppositeCube fixed finite DL.identityBankLabel a b (codeOfNat c) hc

include fixed finite in
/-- **The cubes of the packet of a pad of the shore R** on the path `a → b`. -/
theorem packetCodeCube_padR (a b : NativeSourceUnit period phasePeriod) (c : ℕ) (hc : codeOfNat c ≠ .classCode)
    (s : Bool) : E.PacketCodeCube c s (.inr (.inl (true, a, b))) := by
  have hRead : (E.codeReads (.inr (.inl (true, a, b))) (codeOfNat c)).operator =
      restrictProbePassage (T.carriedAtomProbeChart DR.identityBankLabel.selected.representative DR.root)
        (mixedProbePassage (codeStrandR D DL DR C a (codeOfNat c)) (codeStrandR D DL DR C b (codeOfNat c))) := by
    have h := E.codeRestricted (.inr (.inl (true, a, b))) (codeOfNat c)
    change _ = _ at h
    rw [h, E.probeR_pass, E.probeR_pass]
  unfold PacketCodeCube
  rw [hRead]
  cases s
  · have opp : (packetPassage (entranceTableSegment D DL DR C (.inr (.inl (true, a, b)))).packet false).operator =
        restrictProbePassage (T.carriedAtomProbeChart DR.identityBankLabel.selected.representative DR.root)
          (mixedProbePassage (checkerboardSourceCrossing ((C.source DL.control a).mirrorSource DL.control).matrix)
            (checkerboardSourceCrossing ((C.source DL.control b).mirrorSource DL.control).matrix)) :=
      DR.rightIdentitySourcePath_left DL.control (C.source DL.control) a b
    rw [opp]
    exact E.bankR_oppositeCube fixed finite DR.identityBankLabel a b (codeOfNat c) hc
  · have own : (packetPassage (entranceTableSegment D DL DR C (.inr (.inl (true, a, b)))).packet true).operator =
        ownPass D DR DR.identityBankLabel :=
      DR.rightIdentitySourcePath_right DL.control (C.source DL.control) a b
    rw [own]
    exact E.bankR_ownCube DR.identityBankLabel a b (codeOfNat c) hc

include fixed finite in
/-- **The cubes of the packet of a field current of `Bank_L`** on the path `u → 1`. -/
theorem packetCodeCube_fieldL (x : DL.Label) (u : {u : NativeSourceUnit period phasePeriod // u.val.val ≠ 1})
    (c : ℕ) (hc : codeOfNat c ≠ .classCode) (s : Bool) : E.PacketCodeCube c s (.inr (.inr (.inl (x, u)))) := by
  have hRead : (E.codeReads (.inr (.inr (.inl (x, u)))) (codeOfNat c)).operator =
      restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
        (mixedProbePassage (codeStrandL D DL DR C u.val (codeOfNat c))
          (codeStrandL D DL DR C (nativeSourceOne C.large) (codeOfNat c))) := by
    have h := E.codeRestricted (.inr (.inr (.inl (x, u)))) (codeOfNat c)
    change _ = _ at h
    rw [h, E.probeL_pass, E.probeL_pass]
  unfold PacketCodeCube
  rw [hRead]
  cases s
  · have own : (packetPassage (entranceTableSegment D DL DR C (.inr (.inr (.inl (x, u))))).packet false).operator =
        ownPass D DL x :=
      (DL.selectedBankPathPacket DR.control x (C.source DL.control u.val)
        (C.source DL.control (nativeSourceOne C.large))).ownRead
    rw [own]
    exact E.bankL_ownCube x u.val (nativeSourceOne C.large) (codeOfNat c) hc
  · have opp : (packetPassage (entranceTableSegment D DL DR C (.inr (.inr (.inl (x, u))))).packet true).operator =
        restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
          (mixedProbePassage (checkerboardSourceCrossing (C.source DL.control u.val).matrix)
            (checkerboardSourceCrossing (C.source DL.control (nativeSourceOne C.large)).matrix)) :=
      (DL.selectedBankPathPacket DR.control x (C.source DL.control u.val)
        (C.source DL.control (nativeSourceOne C.large))).oppositeRead
    rw [opp]
    exact E.bankL_oppositeCube fixed finite x u.val (nativeSourceOne C.large) (codeOfNat c) hc

include fixed finite in
/-- **The cubes of the packet of a field current of `Bank_R`** on the path `u → 1`. -/
theorem packetCodeCube_fieldR (y : DR.Label) (u : {u : NativeSourceUnit period phasePeriod // u.val.val ≠ 1})
    (c : ℕ) (hc : codeOfNat c ≠ .classCode) (s : Bool) : E.PacketCodeCube c s (.inr (.inr (.inr (y, u)))) := by
  have hRead : (E.codeReads (.inr (.inr (.inr (y, u)))) (codeOfNat c)).operator =
      restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
        (mixedProbePassage (codeStrandR D DL DR C u.val (codeOfNat c))
          (codeStrandR D DL DR C (nativeSourceOne C.large) (codeOfNat c))) := by
    have h := E.codeRestricted (.inr (.inr (.inr (y, u)))) (codeOfNat c)
    change _ = _ at h
    rw [h, E.probeR_pass, E.probeR_pass]
  unfold PacketCodeCube
  rw [hRead]
  cases s
  · have opp : (packetPassage (entranceTableSegment D DL DR C (.inr (.inr (.inr (y, u))))).packet false).operator =
        restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
          (mixedProbePassage (checkerboardSourceCrossing ((C.source DL.control u.val).mirrorSource DL.control).matrix)
            (checkerboardSourceCrossing
              ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control).matrix)) :=
      (DR.selectedBankPathPacket DL.control y ((C.source DL.control u.val).mirrorSource DL.control)
        ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control)).oppositeRead
    rw [opp]
    exact E.bankR_oppositeCube fixed finite y u.val (nativeSourceOne C.large) (codeOfNat c) hc
  · have own : (packetPassage (entranceTableSegment D DL DR C (.inr (.inr (.inr (y, u))))).packet true).operator =
        ownPass D DR y :=
      (DR.selectedBankPathPacket DL.control y ((C.source DL.control u.val).mirrorSource DL.control)
        ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control)).ownRead
    rw [own]
    exact E.bankR_ownCube y u.val (nativeSourceOne C.large) (codeOfNat c) hc

include fixed finite in
/-- **The packet of every key has the cubes of the two codes other than the class code** (for Lemma 14.13). -/
theorem packetCodeCube_all (c : ℕ) (hc : c ≤ 2) (hc2 : c ≠ 2) (s : Bool)
    (k : EntranceTableKey D period phasePeriod DL DR) : E.PacketCodeCube c s k := by
  have hcc : codeOfNat c ≠ .classCode := by
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · exact fun h => by cases h
    · exact fun h => by cases h
  rcases k with (tag | x | y) | (⟨side, a, b⟩ | ⟨x, u⟩ | ⟨y, u⟩)
  · exact E.packetCodeCube_carry tag c hc hc2 s
  · exact E.packetCodeCube_bankL fixed finite x c hcc s
  · exact E.packetCodeCube_bankR fixed finite y c hcc s
  · cases side
    · exact E.packetCodeCube_padL fixed finite a b c hcc s
    · exact E.packetCodeCube_padR fixed finite a b c hcc s
  · exact E.packetCodeCube_fieldL fixed finite x u c hcc s
  · exact E.packetCodeCube_fieldR fixed finite y u c hcc s

include fixed finite in
/-- **The gate squares of the codes of the replay table** (for Lemma 14.13): every oriented
letter carries, for both strands and the two codes other than the class code, the gate square from the passage of the
code through the strand at the first source of its path to the passage at the last source. -/
theorem codeGates : E.CodeGates :=
  E.codeGates_of_packetCubes fun c hc hc2 s k => E.packetCodeCube_all fixed finite c hc hc2 s k

end EvenTableLetters

end SymPlGH.Record.Direct
