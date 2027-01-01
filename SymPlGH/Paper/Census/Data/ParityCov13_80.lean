module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2000 : 2000 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2000 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 134 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2001 : 2001 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2001 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2002 : 2002 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2002 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 204 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2003 : 2003 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2003 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2004 : 2004 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2004 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2005 : 2005 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2005 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 74 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2006 : 2006 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2006 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2007 : 2007 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2007 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 244 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2008 : 2008 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2008 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 23 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2009 : 2009 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2009 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 0 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2010 : 2010 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2010 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 199 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2011 : 2011 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2011 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 203 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2012 : 2012 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2012 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2013 : 2013 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2013 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 4 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2014 : 2014 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2014 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 65 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2015 : 2015 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2015 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_69.getD 110 ⟨0, .loop 0, 0, []⟩, steps13_sub69 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2016 : 2016 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2016 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_62.getD 221 ⟨0, .loop 0, 0, []⟩, steps13_sub62 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2017 : 2017 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2017 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 155 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2018 : 2018 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2018 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 82 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2019 : 2019 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2019 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 89 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2020 : 2020 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2020 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2021 : 2021 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2021 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 188 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2022 : 2022 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2022 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 186 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2023 : 2023 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2023 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 193 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2024 : 2024 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2024 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk80 : ∀ i ∈ List.range' 2000 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2000 ∨ i = 2001 ∨ i = 2002 ∨ i = 2003 ∨ i = 2004 ∨ i = 2005 ∨ i = 2006 ∨ i = 2007 ∨ i = 2008 ∨ i = 2009 ∨ i = 2010 ∨ i = 2011 ∨ i = 2012 ∨ i = 2013 ∨ i = 2014 ∨ i = 2015 ∨ i = 2016 ∨ i = 2017 ∨ i = 2018 ∨ i = 2019 ∨ i = 2020 ∨ i = 2021 ∨ i = 2022 ∨ i = 2023 ∨ i = 2024 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2000, cov13_2001, cov13_2002, cov13_2003, cov13_2004, cov13_2005, cov13_2006, cov13_2007, cov13_2008, cov13_2009, cov13_2010, cov13_2011, cov13_2012, cov13_2013, cov13_2014, cov13_2015, cov13_2016, cov13_2017, cov13_2018, cov13_2019, cov13_2020, cov13_2021, cov13_2022, cov13_2023, cov13_2024]

end SymPlGH.Paper.Census
