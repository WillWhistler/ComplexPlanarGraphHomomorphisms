module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1950 : 1950 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1950 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_62.getD 35 ⟨0, .loop 0, 0, []⟩, steps13_sub62 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1951 : 1951 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1951 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 44 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1952 : 1952 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1952 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1953 : 1953 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1953 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 128 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1954 : 1954 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1954 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_68.getD 99 ⟨0, .loop 0, 0, []⟩, steps13_sub68 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1955 : 1955 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1955 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 173 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1956 : 1956 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1956 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1957 : 1957 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1957 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 19 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1958 : 1958 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1958 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 177 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1959 : 1959 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1959 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 225 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1960 : 1960 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1960 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 130 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1961 : 1961 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1961 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 245 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1962 : 1962 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1962 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1963 : 1963 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1963 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 22 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1964 : 1964 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1964 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 191 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1965 : 1965 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1965 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 201 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1966 : 1966 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1966 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_65.getD 21 ⟨0, .loop 0, 0, []⟩, steps13_sub65 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1967 : 1967 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1967 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1968 : 1968 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1968 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 44 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1969 : 1969 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1969 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 215 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1970 : 1970 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1970 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 236 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1971 : 1971 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1971 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1972 : 1972 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1972 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 79 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1973 : 1973 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1973 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 88 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1974 : 1974 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1974 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 1 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk78 : ∀ i ∈ List.range' 1950 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1950 ∨ i = 1951 ∨ i = 1952 ∨ i = 1953 ∨ i = 1954 ∨ i = 1955 ∨ i = 1956 ∨ i = 1957 ∨ i = 1958 ∨ i = 1959 ∨ i = 1960 ∨ i = 1961 ∨ i = 1962 ∨ i = 1963 ∨ i = 1964 ∨ i = 1965 ∨ i = 1966 ∨ i = 1967 ∨ i = 1968 ∨ i = 1969 ∨ i = 1970 ∨ i = 1971 ∨ i = 1972 ∨ i = 1973 ∨ i = 1974 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1950, cov13_1951, cov13_1952, cov13_1953, cov13_1954, cov13_1955, cov13_1956, cov13_1957, cov13_1958, cov13_1959, cov13_1960, cov13_1961, cov13_1962, cov13_1963, cov13_1964, cov13_1965, cov13_1966, cov13_1967, cov13_1968, cov13_1969, cov13_1970, cov13_1971, cov13_1972, cov13_1973, cov13_1974]

end SymPlGH.Paper.Census
