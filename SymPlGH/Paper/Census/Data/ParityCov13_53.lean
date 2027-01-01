module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1325 : 1325 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1325 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 139 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1326 : 1326 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1326 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1327 : 1327 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1327 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 85 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1328 : 1328 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1328 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 8 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1329 : 1329 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1329 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_58.getD 195 ⟨0, .loop 0, 0, []⟩, steps13_sub58 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1330 : 1330 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1330 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1331 : 1331 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1331 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 20 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1332 : 1332 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1332 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 194 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1333 : 1333 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1333 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1334 : 1334 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1334 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 97 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1335 : 1335 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1335 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 152 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1336 : 1336 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1336 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 72 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1337 : 1337 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1337 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 60 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1338 : 1338 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1338 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 68 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1339 : 1339 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1339 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 219 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1340 : 1340 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1340 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_66.getD 210 ⟨0, .loop 0, 0, []⟩, steps13_sub66 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1341 : 1341 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1341 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 189 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1342 : 1342 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1342 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 229 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1343 : 1343 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1343 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1344 : 1344 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1344 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 220 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1345 : 1345 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1345 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 42 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1346 : 1346 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1346 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 63 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1347 : 1347 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1347 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 226 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1348 : 1348 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1348 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 85 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1349 : 1349 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1349 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 165 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk53 : ∀ i ∈ List.range' 1325 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1325 ∨ i = 1326 ∨ i = 1327 ∨ i = 1328 ∨ i = 1329 ∨ i = 1330 ∨ i = 1331 ∨ i = 1332 ∨ i = 1333 ∨ i = 1334 ∨ i = 1335 ∨ i = 1336 ∨ i = 1337 ∨ i = 1338 ∨ i = 1339 ∨ i = 1340 ∨ i = 1341 ∨ i = 1342 ∨ i = 1343 ∨ i = 1344 ∨ i = 1345 ∨ i = 1346 ∨ i = 1347 ∨ i = 1348 ∨ i = 1349 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1325, cov13_1326, cov13_1327, cov13_1328, cov13_1329, cov13_1330, cov13_1331, cov13_1332, cov13_1333, cov13_1334, cov13_1335, cov13_1336, cov13_1337, cov13_1338, cov13_1339, cov13_1340, cov13_1341, cov13_1342, cov13_1343, cov13_1344, cov13_1345, cov13_1346, cov13_1347, cov13_1348, cov13_1349]

end SymPlGH.Paper.Census
