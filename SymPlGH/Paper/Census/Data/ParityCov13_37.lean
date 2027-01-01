module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_925 : 925 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 925 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 195 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_926 : 926 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 926 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 119 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_927 : 927 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 927 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 116 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_928 : 928 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 928 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_929 : 929 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 929 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 3 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_930 : 930 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 930 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_58.getD 151 ⟨0, .loop 0, 0, []⟩, steps13_sub58 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_931 : 931 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 931 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 230 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_932 : 932 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 932 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 169 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_933 : 933 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 933 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 151 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_934 : 934 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 934 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_935 : 935 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 935 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 245 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_936 : 936 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 936 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_937 : 937 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 937 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 219 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_938 : 938 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 938 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_70.getD 248 ⟨0, .loop 0, 0, []⟩, steps13_sub70 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_939 : 939 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 939 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 59 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_940 : 940 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 940 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 53 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_941 : 941 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 941 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 174 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_942 : 942 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 942 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 59 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_943 : 943 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 943 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_60.getD 1 ⟨0, .loop 0, 0, []⟩, steps13_sub60 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_944 : 944 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 944 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 110 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_945 : 945 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 945 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_61.getD 206 ⟨0, .loop 0, 0, []⟩, steps13_sub61 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_946 : 946 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 946 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 133 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_947 : 947 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 947 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 40 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_948 : 948 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 948 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 184 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_949 : 949 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 949 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 175 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk37 : ∀ i ∈ List.range' 925 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 925 ∨ i = 926 ∨ i = 927 ∨ i = 928 ∨ i = 929 ∨ i = 930 ∨ i = 931 ∨ i = 932 ∨ i = 933 ∨ i = 934 ∨ i = 935 ∨ i = 936 ∨ i = 937 ∨ i = 938 ∨ i = 939 ∨ i = 940 ∨ i = 941 ∨ i = 942 ∨ i = 943 ∨ i = 944 ∨ i = 945 ∨ i = 946 ∨ i = 947 ∨ i = 948 ∨ i = 949 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_925, cov13_926, cov13_927, cov13_928, cov13_929, cov13_930, cov13_931, cov13_932, cov13_933, cov13_934, cov13_935, cov13_936, cov13_937, cov13_938, cov13_939, cov13_940, cov13_941, cov13_942, cov13_943, cov13_944, cov13_945, cov13_946, cov13_947, cov13_948, cov13_949]

end SymPlGH.Paper.Census
