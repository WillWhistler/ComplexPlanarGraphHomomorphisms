module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKKSize
public import SymPlGH.Paper.Section14PlusDiscFamilyRows

/-!
# Charging the keys introduced at a node (Lemma 14.36)

The fixed costs can be calculated on the empty table. Each child reference
contributes at most one additional charge.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CoreProg (wordLens mapWithProgram_run inProgram_run)

section
variable {A B : Type} {eA : BitEncoding A} {eB : BitEncoding B}

def kAllowance (e : BitEncoding A) (f : A → ℕ) : Prop :=
  ∃ g, dPoly g ∧ ∀ (n : ℕ) (a : A), e.size a ≤ n → f a ≤ g n

theorem kAllowance_const (e : BitEncoding A) (k : ℕ) : kAllowance e (fun _ => k) :=
  ⟨_, dPoly_const k, fun _ _ _ => le_rfl⟩

theorem kAllowance.add {f g : A → ℕ} (hf : kAllowance eA f) (hg : kAllowance eA g) :
    kAllowance eA (fun a => f a + g a) := by
  obtain ⟨_, h, h'⟩ := hf
  obtain ⟨_, j, j'⟩ := hg
  exact ⟨_, h.add j, fun n a ha => Nat.add_le_add (h' n a ha) (j' n a ha)⟩

theorem kAllowance.mul {f g : A → ℕ} (hf : kAllowance eA f) (hg : kAllowance eA g) :
    kAllowance eA (fun a => f a * g a) := by
  obtain ⟨_, h, h'⟩ := hf
  obtain ⟨_, j, j'⟩ := hg
  exact ⟨_, h.mul j, fun n a ha => Nat.mul_le_mul (h' n a ha) (j' n a ha)⟩

theorem kAllowance.mono {f g : A → ℕ} (hf : kAllowance eA f) (hl : ∀ a, g a ≤ f a) :
    kAllowance eA g := by
  obtain ⟨_, h, h'⟩ := hf
  exact ⟨_, h, fun n a ha => (hl a).trans (h' n a ha)⟩

theorem kAllowance_size (p : Program A B eA eB) : kAllowance eA (fun a => eB.size (p.run a)) := by
  obtain ⟨C, k, h⟩ := p.outputSize
  exact ⟨fun n => C * (n + 1) ^ k, ⟨C, k, fun _ => le_rfl⟩, fun _ a ha =>
    (h a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right ha 1) k))⟩

theorem kAllowance_length (p : Program A (List B) eA (listBitEncoding eB)) :
    kAllowance eA (fun a => (p.run a).length) :=
  (kAllowance_size p).mono fun _ => length_le_listBitEncodingSize _ _

end

open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run
  isNatProgram isNatProgram_run boundedFold boundedFold_run)

variable {P : PlusData} (Cat : PlusCatalogue P) (CP : Cat.Programs) (K : RecordKit)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData) (lensI : Program I (List ℕ) eI LNB)
  (offP : Program (I × (ℕ × List Step)) ℕ (prodBitEncoding eI (prodBitEncoding NB stepsBits)) NB)
  (gapP : Program I (List ℕ) eI LNB)
  (bodyP : Program (I × (ℕ × ℕ)) (List Item) (prodBitEncoding eI (prodBitEncoding NB NB)) ItemsB)
  (tracesP : Program (I × ℕ) (Option (List (List Step × ℕ))) (prodBitEncoding eI NB)
    (optionBitEncoding (listBitEncoding traceBits)))
  (rotItemsP : Program (I × ℕ) (Option (List Item)) (prodBitEncoding eI NB) (optionBitEncoding ItemsB))
  (mcompP : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB)
  (detSrcP : Program (I × ℕ) (Option (Bool × ℕ)) (prodBitEncoding eI NB) (optionBitEncoding (prodBitEncoding BB NB)))
  (cntP lcP : Program ((I × (ℕ × Bool)) × (RTree × ℕ)) ℕ
    (prodBitEncoding (prodBitEncoding eI (prodBitEncoding NB BB)) (prodBitEncoding rtreeBits NB)) NB)
  (rotMapP : Program (I × ℕ) (Option (List Item × Bool × Bool × ℕ)) (prodBitEncoding eI NB)
    (optionBitEncoding (prodBitEncoding ItemsB (prodBitEncoding BB (prodBitEncoding BB NB)))))

abbrev kEmptyP : Program (KElem I) (KJ I) (kelemB eI) (kjB eI) :=
  (constant _ (listBitEncoding kkB) []).fanout (Program.identity _)

def kOffset (p : List Step) (y : KElem I) : ℕ := NB.size (offP.run (y.2, y.1.2.1, p))

def kLocalBill (y : KElem I) : ℕ :=
  100 + 100 * kkCost ((keyNodeP Cat CP recP lensI offP gapP bodyP tracesP rotItemsP mcompP detSrcP cntP lcP rotMapP).run ([], y)) +
    (bodyP.run (y.2, y.1.2.1, y.1.2.2.fields.2.1.getD 0 0)).length +
    10 * ((tracesP.run (y.2, y.1.2.1)).getD []).length +
    kOffset offP [] y + kOffset offP [Step.tens_l] y + kOffset offP [Step.tens_r] y +
    kOffset offP [Step.compL] y + kOffset offP [Step.compR] y + kOffset offP [Step.compR, Step.tens_r] y +
    kOffset offP [Step.compR, Step.compL, Step.tens_r, Step.tens_l] y +
    kOffset offP [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] y

theorem kOffset_bound (p : List Step) : kAllowance (kelemB eI) (kOffset offP p) := by
  unfold kOffset
  simpa only [kOffP, kEmptyP, kXP, kIP, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, constant_run, Program.identity_run] using
    kAllowance_size ((kOffP offP p).comp kEmptyP)

theorem kBody_bound : kAllowance (kelemB eI) (fun y =>
    (bodyP.run (y.2, y.1.2.1, y.1.2.2.fields.2.1.getD 0 0)).length) := by
  simpa only [kEmptyP, kXP, kIP, kArgP, kNodeEP, Program.comp_run, Program.fanout_run, getDP_run,
    enodeFieldsP_run, natProgram_run, projectFirst_run, projectSecond_run, constant_run, Program.identity_run] using
    kAllowance_length ((bodyP.comp (kXP.fanout (kIP.fanout (kArgP 0)))).comp kEmptyP)

theorem kTraces_bound : kAllowance (kelemB eI) (fun y =>
    ((tracesP.run (y.2, y.1.2.1)).getD []).length) := by
  simpa only [kEmptyP, kXP, kIP, Program.comp_run, Program.fanout_run, optionGetD_run,
    projectFirst_run, projectSecond_run, constant_run, Program.identity_run] using
    kAllowance_length (((optionGetD _ []).comp (tracesP.comp (kXP.fanout kIP))).comp kEmptyP)

theorem kEmpty_bound (p : Program (KJ I) KK (kjB eI) kkB) :
    kAllowance (kelemB eI) (fun y => kkCost (p.run ([], y))) := by
  refine ((kAllowance_const _ 100).mul ((kAllowance_size (p.comp kEmptyP)).add (kAllowance_const _ 1))).mono ?_
  intro y
  simp only [kEmptyP, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run]
  exact kkCost_le_size _

theorem kLocalBill_bound : kAllowance (kelemB eI) (kLocalBill Cat CP recP lensI offP gapP bodyP tracesP rotItemsP mcompP detSrcP cntP lcP rotMapP) := by
  unfold kLocalBill
  repeat' first | apply kAllowance.add | apply kAllowance.mul | apply kAllowance_const |
    apply kEmpty_bound | apply kOffset_bound | apply kBody_bound | apply kTraces_bound

end SymPlGH.Paper.Section14Composite
