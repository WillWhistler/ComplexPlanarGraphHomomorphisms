module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1925 : 1925 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1925 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 166 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1926 : 1926 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1926 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 46 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1927 : 1927 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1927 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1928 : 1928 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1928 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 27 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1929 : 1929 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1929 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 215 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1930 : 1930 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1930 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_58.getD 184 ⟨0, .loop 0, 0, []⟩, steps13_sub58 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1931 : 1931 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1931 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 55 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1932 : 1932 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1932 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 64 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1933 : 1933 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1933 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 244 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1934 : 1934 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1934 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 148 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1935 : 1935 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1935 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 245 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1936 : 1936 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1936 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1937 : 1937 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1937 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 93 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1938 : 1938 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1938 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1939 : 1939 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1939 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 238 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1940 : 1940 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1940 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 46 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1941 : 1941 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1941 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1942 : 1942 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1942 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 225 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1943 : 1943 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1943 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 13 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1944 : 1944 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1944 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 175 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1945 : 1945 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1945 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_61.getD 11 ⟨0, .loop 0, 0, []⟩, steps13_sub61 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1946 : 1946 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1946 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 137 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1947 : 1947 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1947 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 87 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1948 : 1948 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1948 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1949 : 1949 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1949 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 209 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk77 : ∀ i ∈ List.range' 1925 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1925 ∨ i = 1926 ∨ i = 1927 ∨ i = 1928 ∨ i = 1929 ∨ i = 1930 ∨ i = 1931 ∨ i = 1932 ∨ i = 1933 ∨ i = 1934 ∨ i = 1935 ∨ i = 1936 ∨ i = 1937 ∨ i = 1938 ∨ i = 1939 ∨ i = 1940 ∨ i = 1941 ∨ i = 1942 ∨ i = 1943 ∨ i = 1944 ∨ i = 1945 ∨ i = 1946 ∨ i = 1947 ∨ i = 1948 ∨ i = 1949 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1925, cov13_1926, cov13_1927, cov13_1928, cov13_1929, cov13_1930, cov13_1931, cov13_1932, cov13_1933, cov13_1934, cov13_1935, cov13_1936, cov13_1937, cov13_1938, cov13_1939, cov13_1940, cov13_1941, cov13_1942, cov13_1943, cov13_1944, cov13_1945, cov13_1946, cov13_1947, cov13_1948, cov13_1949]

end SymPlGH.Paper.Census
