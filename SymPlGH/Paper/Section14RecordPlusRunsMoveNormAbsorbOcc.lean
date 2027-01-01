module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormAbsorbRuns

/-!
# The occurrences in the string of a readout leaf after absorbing (Lemma 14.40)

The node of the new readout leaf is `X^∨ Z X` for a crossing by the direct passage and `X Z X^∨` for the inverse
passage (`absorbNodes`), `X` the string of the absorbed crossing and `Z` that of the old readout leaf. By the
occurrences of a node in a concatenation and in a dual (`PlusCatalogue.FlatCat`), the occurrences of an old node in
it are those at the near side of the crossing, at the old readout leaf moved on by `|X|`, and at the far side moved
on by `|X Z|`, each side read through the passage; and each of the three new nodes occurs once in it
(`absorbOcc_direct`, `absorbOcc_inverse`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} (Cat : PlusCatalogue Pd)

/-- **The occurrences in the string of the new readout leaf**: the clauses `occRead` and `newKey` of
`Record.AbsorbItems`. -/
structure Record.AbsorbOcc (r : Record) (kc pc z N₀ N₁ P : ℕ) : Prop where
  occRead : ∀ q < r.program.length, q ≠ N₀ → q ≠ N₁ → q ≠ P → ∀ kd : ℕ × Bool,
    kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) (Cat.flatAddr r.program P, false) ↔
    kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program pc, Record.sideDual r kc 0) ∨
    (Record.itemLen Cat r pc ≤ kd.1 ∧ (kd.1 - Record.itemLen Cat r pc, kd.2) ∈
      portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) (Cat.flatAddr r.program z, false)) ∨
    (Record.itemLen Cat r pc + Record.itemLen Cat r z ≤ kd.1 ∧
      (kd.1 - Record.itemLen Cat r pc - Record.itemLen Cat r z, kd.2) ∈
      portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
        (Cat.flatAddr r.program pc, Record.sideDual r kc 1))
  newKey : ∀ q, (q = N₀ ∨ q = N₁ ∨ q = P) → ∃ kd₀ : ℕ × Bool,
    ∀ kd, kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program P, false) ↔ kd = kd₀

theorem shift_or {S T : ℕ × Bool → Prop} {a b : ℕ} (kd : ℕ × Bool) :
    (a ≤ kd.1 ∧ (S (kd.1 - a, kd.2) ∨ (b ≤ kd.1 - a ∧ T (kd.1 - a - b, kd.2)))) ↔
      (a ≤ kd.1 ∧ S (kd.1 - a, kd.2)) ∨ (a + b ≤ kd.1 ∧ T (kd.1 - a - b, kd.2)) := by
  constructor
  · rintro ⟨h₁, h₂ | ⟨h₃, h₄⟩⟩
    · exact .inl ⟨h₁, h₂⟩
    · exact .inr ⟨by omega, h₄⟩
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact ⟨h₁, .inl h₂⟩
    · exact ⟨by omega, .inr ⟨by omega, h₂⟩⟩

theorem singleton_iff {l : List (ℕ × Bool)} {kd₀ : ℕ × Bool} (e : l = [kd₀]) : ∀ kd, kd ∈ l ↔ kd = kd₀ := by
  intro kd; rw [e, List.mem_singleton]

section Facts

variable {Cat} (hF : Cat.FlatCat) {r : Record} (hb : Backward r.program)
include hF hb

/-- **The string `X^∨ Z X` of a readout leaf absorbing a crossing by the direct passage.** -/
theorem absorbOcc_direct {kc pc z N₀ N₁ P : ℕ} (hl : pc < N₀ ∧ z < N₀ ∧ N₀ < N₁ ∧ N₁ < P ∧ P < r.program.length)
    (h₀ : r.program.getD N₀ .empty = .dual pc) (h₁ : r.program.getD N₁ .empty = .cat N₀ z)
    (h₂ : r.program.getD P .empty = .cat N₁ pc) (hk : (Record.crossingInvs r).lookup kc = some false) :
    Record.AbsorbOcc Cat r kc pc z N₀ N₁ P := by
  obtain ⟨hpc, hz, h01, h1P, hPl⟩ := hl
  obtain ⟨s₀, s₁⟩ := sideDual_of_lookup hk
  have hN₀ : N₀ < r.program.length := by omega
  have hN₁ : N₁ < r.program.length := by omega
  have l₀ := plusLen_dual (Cat := Cat) hN₀ hpc h₀
  have l₁ := plusLen_cat (Cat := Cat) hN₁ h01 (by omega) h₁
  have lProgram := plusLen_cat (Cat := Cat) hPl h1P (by omega) h₂
  have i₁ : Record.itemLen Cat r pc = plusLen Cat r.program pc := itemLen_plus (by omega)
  have i₂ : Record.itemLen Cat r z = plusLen Cat r.program z := itemLen_plus (by omega)
  refine ⟨fun q hq q₀ q₁ qP kd => ?_, fun q hq => ?_⟩
  · rw [s₀, s₁, i₁, i₂, Bool.not_false, occ_cat_false hF hb hPl hq (Ne.symm qP) h₂,
      occ_cat_false hF hb hN₁ hq (Ne.symm q₁) h₁, occ_dual_false hF hb hN₀ hq (Ne.symm q₀) h₀, l₁, l₀, or_assoc]
    try simp only [Nat.sub_sub]
  · rcases hq with rfl | rfl | rfl
    · refine ⟨(0, false), singleton_iff ?_⟩
      rw [(hF r.program hb P hPl q hN₀).1 N₁ pc h₂, if_neg (by omega),
        (hF r.program hb N₁ hN₁ q hN₀).1 q z h₁, if_neg (by omega), occ_self_dual hF hb hN₀ hpc h₀,
        portOccs_of_lt _ ((hF r.program hb z (by omega) q hN₀).2.2 hz),
        portOccs_of_lt _ ((hF r.program hb pc (by omega) q hN₀).2.2 hpc)]
      simp
    · refine ⟨(0, false), singleton_iff ?_⟩
      rw [(hF r.program hb P hPl q hN₁).1 q pc h₂, if_neg (by omega), occ_self_cat hF hb hN₁ h01 (by omega) h₁,
        portOccs_of_lt _ ((hF r.program hb pc (by omega) q hN₁).2.2 (by omega))]
      simp
    · exact ⟨(0, false), singleton_iff (occ_self_cat hF hb hPl h1P (by omega) h₂)⟩

/-- **The string `X Z X^∨` of a readout leaf absorbing a crossing by the inverse passage.** -/
theorem absorbOcc_inverse {kc pc z N₀ N₁ P : ℕ} (hl : pc < N₀ ∧ z < N₀ ∧ N₀ < N₁ ∧ N₁ < P ∧ P < r.program.length)
    (h₀ : r.program.getD N₀ .empty = .dual pc) (h₁ : r.program.getD N₁ .empty = .cat pc z)
    (h₂ : r.program.getD P .empty = .cat N₁ N₀) (hk : (Record.crossingInvs r).lookup kc = some true) :
    Record.AbsorbOcc Cat r kc pc z N₀ N₁ P := by
  obtain ⟨hpc, hz, h01, h1P, hPl⟩ := hl
  obtain ⟨s₀, s₁⟩ := sideDual_of_lookup hk
  have hN₀ : N₀ < r.program.length := by omega
  have hN₁ : N₁ < r.program.length := by omega
  have l₁ := plusLen_cat (Cat := Cat) hN₁ (by omega) (by omega) h₁
  have i₁ : Record.itemLen Cat r pc = plusLen Cat r.program pc := itemLen_plus (by omega)
  have i₂ : Record.itemLen Cat r z = plusLen Cat r.program z := itemLen_plus (by omega)
  refine ⟨fun q hq q₀ q₁ qP kd => ?_, fun q hq => ?_⟩
  · rw [s₀, s₁, i₁, i₂, Bool.not_true, occ_cat_false hF hb hPl hq (Ne.symm qP) h₂,
      occ_cat_false hF hb hN₁ hq (Ne.symm q₁) h₁, occ_dual_false hF hb hN₀ hq (Ne.symm q₀) h₀, l₁, or_assoc]
    try simp only [Nat.sub_sub]
  · rcases hq with rfl | rfl | rfl
    · refine ⟨(plusLen Cat r.program N₁, false), singleton_iff ?_⟩
      rw [(hF r.program hb P hPl q hN₀).1 N₁ q h₂, if_neg (by omega),
        (hF r.program hb N₁ hN₁ q hN₀).1 pc z h₁, if_neg (by omega),
        portOccs_of_lt _ ((hF r.program hb pc (by omega) q hN₀).2.2 hpc),
        portOccs_of_lt _ ((hF r.program hb z (by omega) q hN₀).2.2 hz), occ_self_dual hF hb hN₀ hpc h₀]
      simp [plusLen]
    · refine ⟨(0, false), singleton_iff ?_⟩
      rw [(hF r.program hb P hPl q hN₁).1 q N₀ h₂, if_neg (by omega), occ_self_cat hF hb hN₁ (by omega) (by omega) h₁,
        portOccs_of_lt _ ((hF r.program hb N₀ (by omega) q hN₁).2.2 h01)]
      simp
    · exact ⟨(0, false), singleton_iff (occ_self_cat hF hb hPl h1P (by omega) h₂)⟩

end Facts

end SymPlGH.Paper.Section14Record
