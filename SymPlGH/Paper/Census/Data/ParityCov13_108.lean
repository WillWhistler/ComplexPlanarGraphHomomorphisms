module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2700 : 2700 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2700 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 194 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2701 : 2701 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2701 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_69.getD 28 ⟨0, .loop 0, 0, []⟩, steps13_sub69 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2702 : 2702 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2702 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 145 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2703 : 2703 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2703 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 232 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2704 : 2704 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2704 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 31 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2705 : 2705 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2705 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 127 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2706 : 2706 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2706 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 124 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2707 : 2707 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2707 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 133 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2708 : 2708 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2708 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 77 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2709 : 2709 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2709 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 17 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2710 : 2710 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2710 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 100 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2711 : 2711 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2711 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2712 : 2712 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2712 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 180 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2713 : 2713 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2713 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 222 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2714 : 2714 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2714 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 230 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2715 : 2715 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2715 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 116 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2716 : 2716 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2716 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 91 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2717 : 2717 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2717 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 86 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2718 : 2718 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2718 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2719 : 2719 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2719 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2720 : 2720 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2720 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 162 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2721 : 2721 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2721 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 32 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2722 : 2722 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2722 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 40 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2723 : 2723 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2723 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_61.getD 132 ⟨0, .loop 0, 0, []⟩, steps13_sub61 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2724 : 2724 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2724 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk108 : ∀ i ∈ List.range' 2700 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2700 ∨ i = 2701 ∨ i = 2702 ∨ i = 2703 ∨ i = 2704 ∨ i = 2705 ∨ i = 2706 ∨ i = 2707 ∨ i = 2708 ∨ i = 2709 ∨ i = 2710 ∨ i = 2711 ∨ i = 2712 ∨ i = 2713 ∨ i = 2714 ∨ i = 2715 ∨ i = 2716 ∨ i = 2717 ∨ i = 2718 ∨ i = 2719 ∨ i = 2720 ∨ i = 2721 ∨ i = 2722 ∨ i = 2723 ∨ i = 2724 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2700, cov13_2701, cov13_2702, cov13_2703, cov13_2704, cov13_2705, cov13_2706, cov13_2707, cov13_2708, cov13_2709, cov13_2710, cov13_2711, cov13_2712, cov13_2713, cov13_2714, cov13_2715, cov13_2716, cov13_2717, cov13_2718, cov13_2719, cov13_2720, cov13_2721, cov13_2722, cov13_2723, cov13_2724]

end SymPlGH.Paper.Census
