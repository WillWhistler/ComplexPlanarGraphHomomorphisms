/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringEmitterPrivateAddressTables.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringEmitterPrivateAddressWirePrivateChunk0
public import PlanarHom.ColoringEmitterPrivateAddressWirePrivateChunk1
public import PlanarHom.ColoringEmitterPrivateAddressWirePrivateChunk2
public import PlanarHom.ColoringEmitterPrivateAddressWirePrivateChunk3
public import PlanarHom.ColoringEmitterPrivateAddressWirePrivateChunk4
public import PlanarHom.ColoringEmitterPrivateAddressWirePrivateChunk5
public import PlanarHom.ColoringEmitterPrivateAddressWirePrivateChunk6
public import PlanarHom.ColoringEmitterPrivateAddressWirePrivateChunk7
public import PlanarHom.ColoringEmitterPrivateAddressWirePrivateChunk8
public import PlanarHom.ColoringEmitterPrivateAddressWirePrivateChunk9
public import PlanarHom.ColoringEmitterPrivateAddressWirePrivateChunk10
public import PlanarHom.ColoringEmitterPrivateAddressWirePrivateChunk11
public import PlanarHom.ColoringEmitterPrivateAddressWirePrivateChunk12
public import PlanarHom.ColoringEmitterPrivateAddressWirePrivateChunk13
public import PlanarHom.ColoringEmitterPrivateAddressWirePrivateChunk14
public import PlanarHom.ColoringEmitterPrivateAddressWirePrivateChunk15
public import PlanarHom.ColoringEmitterPrivateAddressWirePrivateChunk16
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk0
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk1
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk2
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk3
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk4
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk5
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk6
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk7
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk8
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk9
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk10
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk11
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk12
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk13
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk14
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk15
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk16
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk17
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk18
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk19
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk20
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk21
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk22
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk23
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk24
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk25
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk26
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk27
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk28
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk29
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk30
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk31
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk32
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk33
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk34
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk35
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk36
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk37
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk38
public import PlanarHom.ColoringEmitterPrivateAddressCrossPrivateChunk39
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk0
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk1
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk2
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk3
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk4
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk5
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk6
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk7
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk8
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk9
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk10
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk11
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk12
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk13
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk14
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk15
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk16
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk17
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk18
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk19
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk20
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk21
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk22
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk23
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk24
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk25
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk26
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk27
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk28
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk29
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk30
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk31
public import PlanarHom.ColoringEmitterPrivateAddressFanPrivateChunk32
public import PlanarHom.ColoringEmitterPrivateAddressTestPrivateChunk0
public import PlanarHom.ColoringEmitterPrivateAddressTestPrivateChunk1
public import PlanarHom.ColoringEmitterPrivateAddressTestPrivateChunk2
public import PlanarHom.ColoringEmitterPrivateAddressTestPrivateChunk3

@[expose] public section

namespace PlanarHom.ColoringEmitter.Macro
open PositiveBlockProgram
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def privateAddressTable : Kind → List (ℕ×ℕ)
  | .wire => [wirePrivateChunk0,wirePrivateChunk1,wirePrivateChunk2,wirePrivateChunk3,wirePrivateChunk4,wirePrivateChunk5,wirePrivateChunk6,wirePrivateChunk7,wirePrivateChunk8,wirePrivateChunk9,wirePrivateChunk10,wirePrivateChunk11,wirePrivateChunk12,wirePrivateChunk13,wirePrivateChunk14,wirePrivateChunk15,wirePrivateChunk16].flatten
  | .cross => [crossPrivateChunk0,crossPrivateChunk1,crossPrivateChunk2,crossPrivateChunk3,crossPrivateChunk4,crossPrivateChunk5,crossPrivateChunk6,crossPrivateChunk7,crossPrivateChunk8,crossPrivateChunk9,crossPrivateChunk10,crossPrivateChunk11,crossPrivateChunk12,crossPrivateChunk13,crossPrivateChunk14,crossPrivateChunk15,crossPrivateChunk16,crossPrivateChunk17,crossPrivateChunk18,crossPrivateChunk19,crossPrivateChunk20,crossPrivateChunk21,crossPrivateChunk22,crossPrivateChunk23,crossPrivateChunk24,crossPrivateChunk25,crossPrivateChunk26,crossPrivateChunk27,crossPrivateChunk28,crossPrivateChunk29,crossPrivateChunk30,crossPrivateChunk31,crossPrivateChunk32,crossPrivateChunk33,crossPrivateChunk34,crossPrivateChunk35,crossPrivateChunk36,crossPrivateChunk37,crossPrivateChunk38,crossPrivateChunk39].flatten
  | .fan => [fanPrivateChunk0,fanPrivateChunk1,fanPrivateChunk2,fanPrivateChunk3,fanPrivateChunk4,fanPrivateChunk5,fanPrivateChunk6,fanPrivateChunk7,fanPrivateChunk8,fanPrivateChunk9,fanPrivateChunk10,fanPrivateChunk11,fanPrivateChunk12,fanPrivateChunk13,fanPrivateChunk14,fanPrivateChunk15,fanPrivateChunk16,fanPrivateChunk17,fanPrivateChunk18,fanPrivateChunk19,fanPrivateChunk20,fanPrivateChunk21,fanPrivateChunk22,fanPrivateChunk23,fanPrivateChunk24,fanPrivateChunk25,fanPrivateChunk26,fanPrivateChunk27,fanPrivateChunk28,fanPrivateChunk29,fanPrivateChunk30,fanPrivateChunk31,fanPrivateChunk32].flatten
  | .test => [testPrivateChunk0,testPrivateChunk1,testPrivateChunk2,testPrivateChunk3].flatten

theorem privateAddressTable_eq (k : Kind) : privateAddressTable k=(privateVertices k).zipIdx := by
  cases k <;> decide +kernel

theorem privateAddressTable_valid (k : Kind) : ∀p∈privateAddressTable k,address k p.1=(2,p.2,0) := by
  cases k
  · intro p hp
    obtain ⟨xs,hxs,hp⟩:=List.mem_flatten.mp hp
    simp only [privateAddressTable,List.mem_cons,List.not_mem_nil,or_false] at hxs
    rcases hxs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact wirePrivateChunk0_valid p hp
    · exact wirePrivateChunk1_valid p hp
    · exact wirePrivateChunk2_valid p hp
    · exact wirePrivateChunk3_valid p hp
    · exact wirePrivateChunk4_valid p hp
    · exact wirePrivateChunk5_valid p hp
    · exact wirePrivateChunk6_valid p hp
    · exact wirePrivateChunk7_valid p hp
    · exact wirePrivateChunk8_valid p hp
    · exact wirePrivateChunk9_valid p hp
    · exact wirePrivateChunk10_valid p hp
    · exact wirePrivateChunk11_valid p hp
    · exact wirePrivateChunk12_valid p hp
    · exact wirePrivateChunk13_valid p hp
    · exact wirePrivateChunk14_valid p hp
    · exact wirePrivateChunk15_valid p hp
    · exact wirePrivateChunk16_valid p hp
  · intro p hp
    obtain ⟨xs,hxs,hp⟩:=List.mem_flatten.mp hp
    simp only [privateAddressTable,List.mem_cons,List.not_mem_nil,or_false] at hxs
    rcases hxs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact crossPrivateChunk0_valid p hp
    · exact crossPrivateChunk1_valid p hp
    · exact crossPrivateChunk2_valid p hp
    · exact crossPrivateChunk3_valid p hp
    · exact crossPrivateChunk4_valid p hp
    · exact crossPrivateChunk5_valid p hp
    · exact crossPrivateChunk6_valid p hp
    · exact crossPrivateChunk7_valid p hp
    · exact crossPrivateChunk8_valid p hp
    · exact crossPrivateChunk9_valid p hp
    · exact crossPrivateChunk10_valid p hp
    · exact crossPrivateChunk11_valid p hp
    · exact crossPrivateChunk12_valid p hp
    · exact crossPrivateChunk13_valid p hp
    · exact crossPrivateChunk14_valid p hp
    · exact crossPrivateChunk15_valid p hp
    · exact crossPrivateChunk16_valid p hp
    · exact crossPrivateChunk17_valid p hp
    · exact crossPrivateChunk18_valid p hp
    · exact crossPrivateChunk19_valid p hp
    · exact crossPrivateChunk20_valid p hp
    · exact crossPrivateChunk21_valid p hp
    · exact crossPrivateChunk22_valid p hp
    · exact crossPrivateChunk23_valid p hp
    · exact crossPrivateChunk24_valid p hp
    · exact crossPrivateChunk25_valid p hp
    · exact crossPrivateChunk26_valid p hp
    · exact crossPrivateChunk27_valid p hp
    · exact crossPrivateChunk28_valid p hp
    · exact crossPrivateChunk29_valid p hp
    · exact crossPrivateChunk30_valid p hp
    · exact crossPrivateChunk31_valid p hp
    · exact crossPrivateChunk32_valid p hp
    · exact crossPrivateChunk33_valid p hp
    · exact crossPrivateChunk34_valid p hp
    · exact crossPrivateChunk35_valid p hp
    · exact crossPrivateChunk36_valid p hp
    · exact crossPrivateChunk37_valid p hp
    · exact crossPrivateChunk38_valid p hp
    · exact crossPrivateChunk39_valid p hp
  · intro p hp
    obtain ⟨xs,hxs,hp⟩:=List.mem_flatten.mp hp
    simp only [privateAddressTable,List.mem_cons,List.not_mem_nil,or_false] at hxs
    rcases hxs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fanPrivateChunk0_valid p hp
    · exact fanPrivateChunk1_valid p hp
    · exact fanPrivateChunk2_valid p hp
    · exact fanPrivateChunk3_valid p hp
    · exact fanPrivateChunk4_valid p hp
    · exact fanPrivateChunk5_valid p hp
    · exact fanPrivateChunk6_valid p hp
    · exact fanPrivateChunk7_valid p hp
    · exact fanPrivateChunk8_valid p hp
    · exact fanPrivateChunk9_valid p hp
    · exact fanPrivateChunk10_valid p hp
    · exact fanPrivateChunk11_valid p hp
    · exact fanPrivateChunk12_valid p hp
    · exact fanPrivateChunk13_valid p hp
    · exact fanPrivateChunk14_valid p hp
    · exact fanPrivateChunk15_valid p hp
    · exact fanPrivateChunk16_valid p hp
    · exact fanPrivateChunk17_valid p hp
    · exact fanPrivateChunk18_valid p hp
    · exact fanPrivateChunk19_valid p hp
    · exact fanPrivateChunk20_valid p hp
    · exact fanPrivateChunk21_valid p hp
    · exact fanPrivateChunk22_valid p hp
    · exact fanPrivateChunk23_valid p hp
    · exact fanPrivateChunk24_valid p hp
    · exact fanPrivateChunk25_valid p hp
    · exact fanPrivateChunk26_valid p hp
    · exact fanPrivateChunk27_valid p hp
    · exact fanPrivateChunk28_valid p hp
    · exact fanPrivateChunk29_valid p hp
    · exact fanPrivateChunk30_valid p hp
    · exact fanPrivateChunk31_valid p hp
    · exact fanPrivateChunk32_valid p hp
  · intro p hp
    obtain ⟨xs,hxs,hp⟩:=List.mem_flatten.mp hp
    simp only [privateAddressTable,List.mem_cons,List.not_mem_nil,or_false] at hxs
    rcases hxs with rfl|rfl|rfl|rfl
    · exact testPrivateChunk0_valid p hp
    · exact testPrivateChunk1_valid p hp
    · exact testPrivateChunk2_valid p hp
    · exact testPrivateChunk3_valid p hp

end PlanarHom.ColoringEmitter.Macro
