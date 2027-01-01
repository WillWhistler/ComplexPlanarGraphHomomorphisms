module

public import SymPlGH.Paper.Section14PlusDiscFamilyCupSize
public import SymPlGH.Paper.Section14PlusDiscFamilyFrontCash

/-! Bit size of a table of symbolic parts, including their front lengths. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CoreProg (wordLens)
open SymPlGH.Paper.Section14Composite

variable {P : PlusData}

/-- Count and payload bound the token list quadratically once the bit
lengths of the front fields have been restored. -/
private theorem table_option_cash {α : Type} (encode : α → List (DTok P))
    (N B : ℕ) (hl : N ≤ B) (hf : ∀ a, NB.size (frontPeak (encode a)) ≤
      N + peakTokens (encode a) + 2 * (encode a).length + 10)
    (s : Option α) (hc : tokCount (s.map encode) ≤ B) (hp : payMax (s.map encode) ≤ B) :
    (optionBitEncoding (dtoksBits P)).size (s.map encode) ≤ 20 * (B + 1)^2 := by
  cases s with
  | none =>
    rw [Option.map_none, optionBitEncoding_size_none]
    ring_nf
    omega
  | some a =>
    change (encode a).length ≤ B at hc
    change peakTokens (encode a) ≤ B at hp
    have hfront : NB.size (frontPeak (encode a)) ≤ 4 * B + 10 := by
      specialize hf a
      omega
    rw [Option.map_some, optionBitEncoding_size_some]
    have hh := cup_dtoks_size_le (encode a) B (4 * B + 10) hp hfront
    calc
      _ ≤ 2 + B * (2 * (B + (4 * B + 10) + 1)) + 1 :=
        Nat.add_le_add_right (hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _)) _
      _ ≤ _ := by ring_nf; omega

variable (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The three optional lists for one node. -/
theorem sParts_token_size (s : SNodeParts P) (B : ℕ)
    (hl : LNB.size (wordLens (Cat.plusProgram ws)) ≤ B)
    (hc : partsCount Cat ws s ≤ B) (hp : partsPay Cat ws s ≤ B) :
    (tokPartsBits P).size (SNodeParts.toks Cat ws s) ≤ 102 * (B + 1)^2 := by
  simp only [partsCount, partsPay, max_le_iff] at hc hp
  have hd := table_option_cash (Disc.stoks Cat ws) _ B hl
    (disc_front_cash Cat ws) s.disc hc.1 hp.1
  have hb := table_option_cash (Body.stoks Cat ws) _ B hl
    (body_front_cash Cat ws) s.body hc.2.1 hp.2.1
  have ht := table_option_cash (Term.stoks (P := P)) _ B hl
    (fun a => by rw [term_front_cash]; exact Nat.zero_le _) s.port hc.2.2 hp.2.2
  simp only [SNodeParts.toks, tokPartsBits, prodBitEncoding_size]
  ring_nf at hd hb ht ⊢
  omega

/-- All encoded parts in the table fit a budget linear in the number of
nodes and quadratic in the common bound for counts, payloads and lengths. -/
theorem sPartsTable_size (ss : List (SNodeParts P)) (B : ℕ)
    (hl : LNB.size (wordLens (Cat.plusProgram ws)) ≤ B)
    (hc : ∀ s ∈ ss, partsCount Cat ws s ≤ B)
    (hp : ∀ s ∈ ss, partsPay Cat ws s ≤ B) :
    (LTB P).size (ss.map (SNodeParts.toks Cat ws)) ≤ 1000 * (ss.length + 1) * (B + 1)^2 := by
  induction ss with
  | nil =>
    rw [List.map_nil, LTB, lsize_nil, List.length_nil]
    ring_nf
    omega
  | cons s ss ih =>
    specialize ih (fun t h => hc t (List.mem_cons_of_mem s h))
      (fun t h => hp t (List.mem_cons_of_mem s h))
    have hs := sParts_token_size Cat ws s B hl (hc s List.mem_cons_self) (hp s List.mem_cons_self)
    rw [List.map_cons, LTB, listBitEncoding_size_cons', List.length_cons]
    apply (Nat.add_le_add ih (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hs 1))).trans
    ring_nf
    omega


end SymPlGH.Paper.Section14Record
