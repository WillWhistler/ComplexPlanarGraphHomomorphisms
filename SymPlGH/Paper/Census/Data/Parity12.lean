module

public import SymPlGH.Paper.Census.Data.Parity12_0
public import SymPlGH.Paper.Census.Data.Parity12_1
public import SymPlGH.Paper.Census.Data.Parity12_2
public import SymPlGH.Paper.Census.Data.Parity12_3
public import SymPlGH.Paper.Census.Data.Parity12_4
public import SymPlGH.Paper.Census.Data.Parity12_5
public import SymPlGH.Paper.Census.Data.Parity12_6
public import SymPlGH.Paper.Census.Data.Parity12_7
public import SymPlGH.Paper.Census.Data.Parity12_8
public import SymPlGH.Paper.Census.Data.Parity12_9
public import SymPlGH.Paper.Census.Data.Parity12_10
public import SymPlGH.Paper.Census.Data.Parity12_11
public import SymPlGH.Paper.Census.Data.Parity12_12
public import SymPlGH.Paper.Census.Data.Parity12_13
public import SymPlGH.Paper.Census.Data.Parity12_14

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

/-- The representatives with 12 edge occurrences checked directly. -/
def parityIdx12 : List ℕ := [0, 4, 5, 6, 8, 11, 12, 13, 16, 20, 23, 26, 34, 43, 44, 49, 54, 55, 58, 59, 65, 72, 73, 78, 79, 81, 82, 83, 86, 87, 89, 92, 94, 99, 106, 108, 111, 112, 113, 115, 120, 123, 124, 125, 129, 131, 132, 133, 135, 137, 142, 148, 151, 162, 163, 167, 169, 170, 173, 177, 178, 180, 181, 183, 185, 186, 188, 190, 199, 204, 212, 213, 216, 219, 222, 227, 236, 237, 238, 243, 245, 249, 251, 252, 253, 254, 269, 270, 271, 273, 279, 282, 286, 287, 291, 295, 296, 304, 309, 311, 312, 316, 317, 320, 323, 326, 329, 332, 333, 334, 336, 339, 341, 344, 351, 353, 354, 357, 362, 367, 369, 371, 380, 383, 386, 388, 393, 410, 411, 412, 413, 414, 416, 418, 419, 426, 427, 431, 433, 434, 435, 437, 439, 440, 443, 446, 452]

theorem parity12_check : ∀ i ∈ parityIdx12, (fourCheck (level12.getD i ⟨0, []⟩) &&
    threeCheck (level12.getD i ⟨0, []⟩)) = true := by
  intro i hi
  simp only [parityIdx12, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [parity12_0, parity12_4, parity12_5, parity12_6, parity12_8, parity12_11, parity12_12, parity12_13, parity12_16, parity12_20, parity12_23, parity12_26, parity12_34, parity12_43, parity12_44, parity12_49, parity12_54, parity12_55, parity12_58, parity12_59, parity12_65, parity12_72, parity12_73, parity12_78, parity12_79, parity12_81, parity12_82, parity12_83, parity12_86, parity12_87, parity12_89, parity12_92, parity12_94, parity12_99, parity12_106, parity12_108, parity12_111, parity12_112, parity12_113, parity12_115, parity12_120, parity12_123, parity12_124, parity12_125, parity12_129, parity12_131, parity12_132, parity12_133, parity12_135, parity12_137, parity12_142, parity12_148, parity12_151, parity12_162, parity12_163, parity12_167, parity12_169, parity12_170, parity12_173, parity12_177, parity12_178, parity12_180, parity12_181, parity12_183, parity12_185, parity12_186, parity12_188, parity12_190, parity12_199, parity12_204, parity12_212, parity12_213, parity12_216, parity12_219, parity12_222, parity12_227, parity12_236, parity12_237, parity12_238, parity12_243, parity12_245, parity12_249, parity12_251, parity12_252, parity12_253, parity12_254, parity12_269, parity12_270, parity12_271, parity12_273, parity12_279, parity12_282, parity12_286, parity12_287, parity12_291, parity12_295, parity12_296, parity12_304, parity12_309, parity12_311, parity12_312, parity12_316, parity12_317, parity12_320, parity12_323, parity12_326, parity12_329, parity12_332, parity12_333, parity12_334, parity12_336, parity12_339, parity12_341, parity12_344, parity12_351, parity12_353, parity12_354, parity12_357, parity12_362, parity12_367, parity12_369, parity12_371, parity12_380, parity12_383, parity12_386, parity12_388, parity12_393, parity12_410, parity12_411, parity12_412, parity12_413, parity12_414, parity12_416, parity12_418, parity12_419, parity12_426, parity12_427, parity12_431, parity12_433, parity12_434, parity12_435, parity12_437, parity12_439, parity12_440, parity12_443, parity12_446, parity12_452]

end SymPlGH.Paper.Census
